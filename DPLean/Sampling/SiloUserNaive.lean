import DPLean.Core.Training
import DPLean.Core.GaussianTight
import DPLean.Core.GaussianComposition
import DPLean.Core.Sensitivity
import DPLean.Core.GDPTest

/-!
# Clipping the whole silo update: the user-level privacy of ULDP-NAIVE

This file is about one printed statement: the privacy theorem of the baseline ULDP-NAIVE (Algorithm 1) of
"Uldp-FL", arXiv 2308.12210. It is Theorem 3 in the arXiv v3 HTML text and Theorem 1 in the typeset v3 and in the
PVLDB 2024 paper. The inequality as printed fails for the parameters below under replacement of the records of one
user and under replacement by zero-valued records. Both examples keep the user identities and the record counts. The
removal example assumes that a user without records stays on the public roster. The paper does not specify this
convention.
The Lean file proves statements about its own definitions. We did not read the paper for this file. The source is
the referee report `reviews/codex_scan8_train_check.md`, Section 2. A later external audit compared the definitions
with the arXiv v2 and v3 HTML texts. The verdicts for v1 and for the PVLDB paper are those of the referee report.

## The setting

There are `|S|` silos. The records of several users are in one silo, and one user can have records in each silo.
In each of `T` rounds, each silo trains on ALL its records, clips its WHOLE update to norm `C`, and adds
independent noise `N(0, σ² C² |S| I)`. The server sees the sum, divides it by `|S|`, multiplies it by the global
learning rate, and updates the model. The privacy unit is one user, in all silos together.

The printed guarantee: for `0 < δ < 1` and `α > 1`, `T` rounds are `(ε, δ)`-DP at user level with
`ε = T α / (2 σ²) + log ((α - 1) / α) - (log δ + log α) / (α - 1)` (`sunPrintedEps`).
Its proof uses the sensitivity `C |S|` for the sum. This is the step that does not go through.

## The results

* `sun_silo_sens_isGreatest`, `sun_sum_sens_isGreatest`: each clipped silo update can change by at most `2 C`, and
  their sum by at most `2 C |S|`. The scalar linear example with two users, local learning rate `2 C` and `Q ≥ 1` local
  steps attains both bounds for each of the three relations.
  `sun_only_user_removed`: for the full-gradient rule `sunGD`, a removal that leaves a silo empty changes its clipped
  update by at most `C`. (This is not true for each measurable training rule.)
* `sun_transcript_gdp`, `sun_final_gdp`: for `C, σ > 0`, each measurable training rule whose local randomness has the
  same law for all datasets and is independent of the Gaussian noise, a common initial model, a common global learning
  rate, independent noises of the silos and of the rounds, each finite model size and each two datasets, the
  released aggregates and the final model of `T` adaptive rounds are `(2 √T / σ)`-GDP.
* `sun_transcript_isLeast`, `sun_final_isLeast`: these two theorems fix ONE training rule, the scalar linear example
  with two users and local learning rate `2 C`. For this rule, each `T, Q ≥ 1` and each global learning rate that is not
  zero, `2 √T / σ` is the smallest GDP parameter, and it is attained. Together with the upper bound: `2 √T / σ` is the
  smallest GDP parameter that is valid for all mechanisms of the class. A different training rule can have a smaller
  one. GDP means Gaussian differential privacy here. (The paper also uses the letters GDP for group differential
  privacy.)
* `sun_printed_fails_concrete`: two silos, one local step, initial model `0`, global learning rate `1`, `T = C = 1`,
  `σ = 1/2`, `α = 2`, `δ = 1/4`, replacement. The printed epsilon is `4`. The two laws of the final model are
  `N(1, 1/4)` and `N(-1, 1/4)`. The event `[1, ∞)` has `P(A) - e⁴ Q(A) ≥ 1/2 - e⁻⁴ > 1/4`. So the inequality as printed
  fails for these parameters.
* `sun_printed_fails`: the same failure (with `α = 2`, `δ = 1/4`) for each `T, Q ≥ 1`, each `C > 0`, each positive global
  learning rate, `σ = √T / 2`, local learning rate `2 C`, each number of silos (at least one; the paper has at least
  two), and all three relations.
* `sun_repair`: for `C, σ > 0`, `α > 1` and `δ > 0`, the printed expression at `σ / 2` gives a valid event inequality for
  the released aggregates, and so for the final model, which is a function of them. `sun_repaired_eps`: the first term
  is then `2 T α / σ²`. The value can be negative. If a privacy parameter must be nonnegative, use the maximum with `0`.

## The proof

Upper bound: each clipped update is in the ball of radius `C`, so it moves by at most `2 C`. The sum moves by at
most `2 C |S|`, and the summed noise has the standard deviation `σ C |S|` (`sun_noise_sum`). The ratio is `2 / σ` for
each round. Adaptive GDP composition gives the factor `√T`.

The example: the loss is `F(x; z) = z x`. In each silo the protected user has the record `3` and another user has the
record `-1`. The mean gradient is `1`. It is `-1` after removal, `-1` after replacement of `3` by `-1`, and `-1/2` after
zero-out. With the local learning rate `2 C` the clipped update is `C` before the change and `-C` after it, at each
model. So all rounds move in the same direction.

Repair: for `L = dP/dQ`, `(L - t)₊ ≤ ((α - 1)^(α - 1) / α^α) t^(1 - α) L^α`. For the Gaussian pair with separation
`2 √T / σ` the moment of order `α` is explicit. The repaired epsilon makes the resulting moment upper bound equal to `δ`.
The exact `δ` of the pair can be smaller.

## Verdicts for each version (from the report, Section 2.1)

The table follows the referee report. The privacy statement of the baseline is Theorem 3 in the HTML text of v2 and v3
and Theorem 1 in their typeset versions. The baseline is Algorithm 3 in v1 and Algorithm 1 in v2 and v3. "Zero-out" means
that the record values become zero and the records stay.

| Version and example | Verdict |
|---|---|
| arXiv v1, Theorem 1, Algorithm 3, replacement | the inequality as printed fails |
| v1, zero-out through zero-valued records | the inequality as printed fails |
| v1, removal with a changing public user count | depends on a reading |
| arXiv v2, Theorem 1, Algorithm 1, replacement and zero-out | the inequality as printed fails |
| v2, removal with a fixed public roster | the inequality as printed fails |
| arXiv v3 typeset, Theorem 1, Algorithm 1, replacement and zero-out | the inequality as printed fails |
| arXiv v3 HTML, Theorem 3, replacement and zero-out | the inequality as printed fails |
| v3, removal with a fixed public roster | the inequality as printed fails |
| PVLDB 2024, Theorem 1, Algorithm 1, replacement and zero-out | the inequality as printed fails |
| PVLDB 2024, removal with a fixed public roster | the inequality as printed fails |
| any version, removal with disclosure of the changed user count | depends on a reading |

The report also gives the verdict "fails" for `(T, σ) = (1, 5), (10, 5), (100, 5), (100, 10)` with `δ = 10⁻⁵`. These
four cases are numerical and are outside the Lean theorems. The script (`check.py`, not certified) minimizes the printed
and the repaired expression separately over real `α > 1`. The fourth column is the exact Gaussian privacy curve,
evaluated numerically at the smallest printed epsilon.

| `T` | `σ` | smallest printed `ε` | Gaussian `δ` at this `ε` | smallest repaired `ε` |
|---|---|---|---|---|
| 1 | 5 | 0.7943 | 0.005166 | 1.6927 |
| 10 | 5 | 2.8136 | 0.02004 | 6.2081 |
| 100 | 5 | 10.7248 | 0.1830 | 25.9194 |
| 100 | 10 | 4.7284 | 0.04284 | 10.7248 |

## Modelling choices (from the report, Section 2.3)

| Choice | Verdict of the report |
|---|---|
| two silos; two registered users; the same protected user in both silos; another user in both silos | matches the paper |
| dimension one; linear loss for each record; exact mean gradient; one local epoch | matches the paper |
| local learning rate `2 C`; global learning rate one | matches the paper (no upper bound in the theorem) |
| update `x_t - x_s`; clipping of the whole silo update; variance `σ² C² |S|` for each silo | matches the paper |
| independent noises of the silos and of the rounds | matches the paper |
| the server sees the aggregate; an external observer sees only the final model | matches the paper |
| replacement of the records of one user (`SunReplace`) | the example satisfies the one-user difference of the paper |
| zeroing the record values of the protected user (`SunZeroOut`) | the example satisfies the same difference |
| removal with a public fixed roster (`SunRemove`) | cannot tell: the paper does not say how to treat absent users |
| removal with public disclosure of the changed count | cannot tell; not in this file; the count alone can distinguish |
| Gaussian GDP identified with the group-privacy abbreviation of the paper | differs: two different notions |

`SunZeroOut` is not the zero-out in the argument for ULDP-AVG: there the clipped contribution of the user is removed.
Here a zero-valued record still counts in the mean gradient of the silo.

The paper assumes completed record linkage, shared user identifiers, known numbers of users and silos, participants that
follow the protocol, and no collusion. This file models the exact aggregate and the final model.

Choices of this file. The upper bounds need one silo or more; the paper has at least two. The gradient of an
empty silo is `0`. The local randomness has the same law for the two datasets and is independent of the noise (the
training rule can use it in any measurable way, so minibatches are included). The sum of the noisy updates is
released exactly: there is no model of the cryptography of secure aggregation. The numbers are real, not rounded.
The new model is the old model PLUS `ηg` times the average; the exact values hold for each `ηg ≠ 0`, so the sign
convention of the update has no effect on them.

## What stays valid

* ULDP-AVG, the main method (Theorem 5 in the HTML text, Theorem 3 in the typeset papers). Section 2.8 of the report
  gives its accounting argument on paper under these conditions: the public roster and the server normalization are
  fixed; the contribution of each user does not depend on the private records of other users, given the public history;
  the weights are nonnegative and sum to one over the silos for each user; the clipped contributions of the protected
  user are removed and nothing else changes. Then the sensitivity is at most `C`. The same calculation applies to the
  per-user SGD variant under the corresponding conditions. `uldp_user_and_silo` in `DPLean/Literature/PrivacyUnits.lean`
  formalizes only one round with one central Gaussian noise for weighted clipped vectors (its `σ` is `σ C` here). It
  does not formalize the distributed training or the accounting of many rounds. For replacement, opposite contributions
  can differ by `2 C` also there, so this part depends on the neighbouring relation.
* The group-privacy baseline has a different argument. The example does not apply to its group conversion. The report did
  not check all its hypotheses.
* The report did not audit the cryptographic statements.
* Experiments: the paper reports experiments with `σ = 5` and `δ = 10⁻⁵`. The privacy plots of the baseline use the
  accounting above, so their privacy interpretation is affected. The accuracy measurements do not change. The example
  does not give the exact leakage of those trained models.

## Limits

* The example is a mathematical instance with a linear loss. It is not an attack on a trained model.
* The values are worst-case values over the datasets. A specific training task can leak less.
* The report also gives the smallest Rényi parameter `2 T α / σ²`. This file does not state it as a Rényi divergence. It
  proves the resulting `(ε, δ)` guarantee (`sun_repair`).

## Earlier work

The observation is partly known. arXiv 2303.00654 (How to DP-fy ML, March 2023), Section 5.6, describes the sensitivity
`2 C` of a clipped microbatch average with add-or-remove neighbours. arXiv 2306.12608 (DP-BREM), Lemma 2, also has a bound
with `2 C`. The report did not find a published correction of the ULDP-NAIVE privacy inequality. It checked the arXiv
versions, the published paper, searches for corrections, and the landing page of the public repository.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

/-! ### The model -/

section Model

variable {S U Z Ξ : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The records: `D s u` is the list of the records of user `u` in silo `s`. The silos and the users are a fixed
public roster. A user can have records in each silo, and a silo can have the records of many users. -/
abbrev SunData (S U Z : Type*) := S → U → List Z

/-- A local training rule. `L D s t ξ x` is the update of silo `s` in round `t` BEFORE clipping, from the model `x`, with
the local randomness `ξ` (minibatches, order of the records). The type gives the rule the full database `D`, so the upper
bounds cover each measurable dependence on it. The example uses only the records of silo `s`. -/
abbrev SunRule (S U Z Ξ E : Type*) := SunData S U Z → S → ℕ → Ξ → E → E

/-- The mean of the per-record gradients `g x z` over ALL records of silo `s` (all users together). For a silo
without records the value is `0`. -/
noncomputable def sunMeanGrad [Fintype U] (g : E → Z → E) (D : SunData S U Z) (s : S) (x : E) : E :=
  (((∑ u, (D s u).length : ℕ) : ℝ))⁻¹ • ∑ u, ((D s u).map (g x)).sum

/-- `Q` full-gradient steps with learning rate `η`; the update of the silo is `x - x_s`. -/
noncomputable def sunGD [Fintype U] (g : E → Z → E) (η : ℝ) (Q : ℕ) : SunRule S U Z Unit E :=
  fun D s _ _ x => x - (fun y => y - η • sunMeanGrad g D s y)^[Q] x

/-- The global model before round `t`, from the released aggregates `ω 0, …, ω (t - 1)`: start at `x₀`, and in
each round add the global learning rate `ηg` times the average (the aggregate divided by the number of silos). -/
noncomputable def sunModel (S : Type*) [Fintype S] (x₀ : E) (ηg : ℝ) (t : ℕ) (ω : ℕ → E) : E :=
  x₀ + (ηg / Fintype.card S) • ∑ i ∈ Finset.range t, ω i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype S]
  [MeasurableSpace Ξ]

/-- **One round.** The state is (local randomness, released aggregates). Silo `s` clips its whole update to norm `C`
and adds its own independent noise `N(0, σ² C² |S| I)`. The sum over the silos is written at position `t`. -/
noncomputable def sunRound (L : SunRule S U Z Ξ E) (C σ : ℝ) (x₀ : E) (ηg : ℝ)
    (D : SunData S U Z) (t : ℕ) : Kernel (Ξ × (ℕ → E)) (Ξ × (ℕ → E)) :=
  noisyStep (Measure.pi fun _ : S => isoGaussian E (σ * C * √(Fintype.card S)))
    (fun h D' s => clip C (L D' s t h.1 (sunModel S x₀ ηg t h.2)))
    (fun p => (p.1.1, Function.update p.1.2 t (∑ s, p.2 s))) D

/-- **The law of all released aggregates of `T` rounds** (positions `0, …, T - 1`; the other positions are `0`). The local
randomness has the law `ρ` for each dataset, and it is hidden. -/
noncomputable def sunTranscript (ρ : Measure Ξ) (L : SunRule S U Z Ξ E) (C σ : ℝ) (x₀ : E) (ηg : ℝ)
    (T : ℕ) (D : SunData S U Z) : Measure (ℕ → E) :=
  (runStages (ρ.prod (Measure.dirac 0)) ((List.range T).map (sunRound L C σ x₀ ηg D))).map Prod.snd

/-- **The law of the final model** after `T` rounds. -/
noncomputable def sunFinal (ρ : Measure Ξ) (L : SunRule S U Z Ξ E) (C σ : ℝ) (x₀ : E) (ηg : ℝ)
    (T : ℕ) (D : SunData S U Z) : Measure E :=
  (sunTranscript ρ L C σ x₀ ηg T D).map (sunModel S x₀ ηg T)

/-- Measurability of a local training rule in (local randomness, model). -/
def SunMeas (L : SunRule S U Z Ξ E) : Prop :=
  ∀ D s t, Measurable fun p : Ξ × E => L D s t p.1 p.2

/-! ### The noise and the law of one round -/

/-- The characteristic function of `N(0, σ² I)`. -/
private theorem sun_charFun_iso (σ : ℝ) (t : E) :
    charFun (isoGaussian E σ) t = Complex.exp (((-(σ ^ 2 * ‖t‖ ^ 2) / 2 : ℝ)) : ℂ) := by
  rw [isoGaussian, charFun_map_smul, charFun_stdGaussian, norm_smul, ← Complex.ofReal_pow, mul_pow,
    Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

/-- **The sum of the silo noises.** The sum of `|S|` independent noises `N(0, s² I)` is `N(0, |S| s² I)`. -/
theorem sun_noise_sum (s : ℝ) :
    (Measure.pi fun _ : S => isoGaussian E s).map (fun z => ∑ i, z i)
      = isoGaussian E (s * √(Fintype.card S)) := by
  have hm : Measurable fun z : S → E => ∑ i, z i := by fun_prop
  have : IsProbabilityMeasure ((Measure.pi fun _ : S => isoGaussian E s).map fun z => ∑ i, z i) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [sun_charFun_iso, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ z : S → E, Complex.exp ((inner ℝ (∑ i, z i) t : ℝ) * Complex.I)
        = ∏ i, Complex.exp ((inner ℝ (z i) t : ℝ) * Complex.I) := by
    intro z
    rw [← Complex.exp_sum, sum_inner, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod
    (f := fun _ (x : E) => Complex.exp ((inner ℝ x t : ℝ) * Complex.I))]
  simp_rw [← charFun_apply, sun_charFun_iso]
  rw [Finset.prod_const, ← Complex.exp_nat_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.card_univ]
  congr 1
  push_cast
  ring

/-- The standard deviation of the summed noise is `σ C |S|`. -/
theorem sun_scale {σ C : ℝ} :
    σ * C * √(Fintype.card S : ℝ) * √(Fintype.card S : ℝ) = σ * C * Fintype.card S := by
  rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

omit [Fintype S] [FiniteDimensional ℝ E] [MeasurableSpace Ξ] in
/-- Clipping is measurable. -/
theorem sun_measurable_clip {C : ℝ} (hC : 0 ≤ C) : Measurable (clip C : E → E) :=
  (lipschitzWith_clip hC).continuous.measurable

/-- The model is a measurable function of the aggregates. -/
theorem sun_measurable_model (x₀ : E) (ηg : ℝ) (t : ℕ) : Measurable (sunModel S x₀ ηg t) := by
  unfold sunModel; fun_prop

/-- The transition of one round is measurable. -/
theorem sun_round_meas {L : SunRule S U Z Ξ E} (hL : SunMeas L) {C : ℝ} (hC : 0 ≤ C) (x₀ : E)
    (ηg : ℝ) (D : SunData S U Z) (t : ℕ) :
    Measurable fun p : (Ξ × (ℕ → E)) × (S → E) =>
      ((p.1.1, Function.update p.1.2 t (∑ s, (((fun s => clip C (L D s t p.1.1
        (sunModel S x₀ ηg t p.1.2))) : S → E) + p.2) s)) : Ξ × (ℕ → E)) := by
  have h1 : ∀ s, Measurable fun p : (Ξ × (ℕ → E)) × (S → E) =>
      clip C (L D s t p.1.1 (sunModel S x₀ ηg t p.1.2)) := fun s =>
    (sun_measurable_clip hC).comp ((hL D s t).comp
      (measurable_fst.fst.prodMk ((sun_measurable_model x₀ ηg t).comp measurable_fst.snd)))
  refine measurable_fst.fst.prodMk ?_
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = t
  · subst hi
    simp only [Function.update_self, Pi.add_apply]
    exact Finset.measurable_sum _ fun s _ => (h1 s).add ((measurable_pi_apply s).comp measurable_snd)
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_fst.snd

/-- **The law of one round** from the state `h`: the released aggregate is the sum of the clipped updates plus
`N(0, (σ C |S|)² I)`. -/
theorem sun_round_apply {L : SunRule S U Z Ξ E} (hL : SunMeas L) {C σ : ℝ} (hC : 0 ≤ C) (x₀ : E)
    (ηg : ℝ) (D : SunData S U Z) (t : ℕ) (h : Ξ × (ℕ → E)) :
    sunRound L C σ x₀ ηg D t h = (isoGaussian E (σ * C * Fintype.card S)).map fun z =>
      (h.1, Function.update h.2 t
        (∑ s, clip C (L D s t h.1 (sunModel S x₀ ηg t h.2)) + z)) := by
  have hu : Measurable fun z : E => ((h.1, Function.update h.2 t
        (∑ s, clip C (L D s t h.1 (sunModel S x₀ ηg t h.2)) + z)) : Ξ × (ℕ → E)) :=
    measurable_const.prodMk ((measurable_update h.2).comp (measurable_const_add _))
  rw [sunRound, noisyStep_apply _ _ _ _ (sun_round_meas hL hC x₀ ηg D t), ← sun_scale,
    ← sun_noise_sum (S := S) (E := E) (σ * C * √(Fintype.card S)), Measure.map_map hu (by fun_prop)]
  congr 1
  funext z
  simp [Finset.sum_add_distrib]

/-- One round is a Markov kernel. -/
theorem sun_round_markov {L : SunRule S U Z Ξ E} (hL : SunMeas L) {C σ : ℝ} (hC : 0 ≤ C) (x₀ : E)
    (ηg : ℝ) (D : SunData S U Z) (t : ℕ) : IsMarkovKernel (sunRound L C σ x₀ ηg D t) :=
  noisyStep_isMarkovKernel _ _ _ _ (sun_round_meas hL hC x₀ ηg D t)

/-! ### The upper bound -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Upper bound for the sensitivity.** The sum of the clipped updates moves by at most `2 C |S|`, for each two
datasets. -/
theorem sun_sum_le {C : ℝ} (hC : 0 ≤ C) (r r' : S → E) :
    ‖∑ s, clip C (r s) - ∑ s, clip C (r' s)‖ ≤ 2 * C * Fintype.card S := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun s _ => norm_clip_sub_clip_le_two hC (r s) (r' s)).trans ?_
  simp [mul_comm]

/-- One round is `(2 / σ)`-GDP from each state, for each two datasets. -/
theorem sun_round_indist [Nonempty S] {L : SunRule S U Z Ξ E} (hL : SunMeas L) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) (x₀ : E) (ηg : ℝ) (D D' : SunData S U Z) (t : ℕ)
    (h : Ξ × (ℕ → E)) :
    Indist (Curve.gdp (2 / σ)) (sunRound L C σ x₀ ηg D t h) (sunRound L C σ x₀ ηg D' t h) := by
  have hn : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hs : 0 < σ * C * Fintype.card S := by positivity
  rw [sun_round_apply hL hC.le, sun_round_apply hL hC.le]
  have h1 := (ShiftNoise.ofGDP (isoGaussian E _) _ hs (isoGaussian_isGDPNoise hs)).indist_of_dist_le
    ((dist_eq_norm _ _).trans_le (sun_sum_le hC.le
      (fun s => L D s t h.1 (sunModel S x₀ ηg t h.2))
      (fun s => L D' s t h.1 (sunModel S x₀ ηg t h.2))))
  have hu : Measurable fun y : E => ((h.1, Function.update h.2 t y) : Ξ × (ℕ → E)) :=
    measurable_const.prodMk (measurable_update h.2)
  have h2 := h1.map hu
  rw [ShiftNoise.ofGDP_curve] at h2
  simp only [ShiftNoise.ofGDP] at h2
  rw [Measure.map_map hu (by fun_prop), Measure.map_map hu (by fun_prop)] at h2
  have e : 2 * C * Fintype.card S / (σ * C * Fintype.card S) = 2 / σ := by field_simp
  rwa [e] at h2

/-- **Upper bound for `T` rounds.** For each local training rule (with local randomness), each model size and each
two datasets, the released aggregates of `T` rounds are `(2 √T / σ)`-GDP. The composition is adaptive. -/
theorem sun_transcript_gdp [Nonempty S] (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    {L : SunRule S U Z Ξ E} (hL : SunMeas L) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) (x₀ : E) (ηg : ℝ) (T : ℕ) (D D' : SunData S U Z) :
    Indist (Curve.gdp (2 * √T / σ)) (sunTranscript ρ L C σ x₀ ηg T D)
      (sunTranscript ρ L C σ x₀ ηg T D') := by
  have m := fun D t => sun_round_markov (σ := σ) hL hC.le x₀ ηg D t
  let st : ℕ → Stage (Ξ × (ℕ → E)) gdpFam := fun t =>
    { κ := sunRound L C σ x₀ ηg D t
      η := sunRound L C σ x₀ ηg D' t
      θ := ⟨2 / σ, by positivity⟩
      markov_κ := m D t
      markov_η := m D' t
      indist := fun h => sun_round_indist hL hC hσ x₀ ηg D D' t h }
  have h0 : Indist (Curve.gdp ((0 : ℝ≥0) : ℝ)) (ρ.prod (Measure.dirac (0 : ℕ → E)))
      (ρ.prod (Measure.dirac 0)) := by
    rw [NNReal.coe_zero, Curve.gdp_zero]; exact Indist.refl _
  have h := (runStages_indist_gdp ((List.range T).map st) h0).map measurable_snd
  simp only [List.map_map] at h
  have e : √(((0 : ℝ≥0) : ℝ) ^ 2 + (List.map ((fun s : Stage (Ξ × (ℕ → E)) gdpFam =>
      ((s.θ : ℝ≥0) : ℝ) ^ 2) ∘ st) (List.range T)).sum) = 2 * √T / σ := by
    have : ((fun s : Stage (Ξ × (ℕ → E)) gdpFam => ((s.θ : ℝ≥0) : ℝ) ^ 2) ∘ st)
        = fun _ => (2 / σ) ^ 2 := by funext t; rfl
    rw [this, List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
    rw [NNReal.coe_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity)]
    ring
  rw [e] at h
  exact h

/-- The law of the released aggregates is a probability measure. -/
theorem sun_transcript_prob (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    {L : SunRule S U Z Ξ E} (hL : SunMeas L) {C σ : ℝ} (hC : 0 ≤ C) (x₀ : E) (ηg : ℝ) (T : ℕ)
    (D : SunData S U Z) : IsProbabilityMeasure (sunTranscript ρ L C σ x₀ ηg T D) := by
  have h : ∀ (l : List ℕ) (μ : Measure (Ξ × (ℕ → E))), IsProbabilityMeasure μ →
      IsProbabilityMeasure (runStages μ (l.map (sunRound L C σ x₀ ηg D))) := by
    intro l
    induction l with
    | nil => intro μ h; exact h
    | cons t l ih =>
      intro μ h
      have := sun_round_markov (σ := σ) hL hC x₀ ηg D t
      exact ih _ inferInstance
  have := h (List.range T) (ρ.prod (Measure.dirac 0)) inferInstance
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

end Model

/-! ### The example -/

section Example

variable {S : Type*} [Fintype S]

/-- The standard normal distribution on `ℝ` is `N(0, 1)`. -/
theorem sun_stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  have h2 : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  simp only [Real.norm_eq_abs, h2]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
    Complex.ofReal_one]
  ring

/-- Isotropic noise on `ℝ` is `N(0, s²)`. -/
theorem sun_iso_real (s : ℝ) : isoGaussian ℝ s = gaussianReal 0 (Real.toNNReal (s ^ 2)) := by
  rw [isoGaussian, sun_stdGaussian_real]
  simp only [smul_eq_mul]
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact (Real.toNNReal_of_nonneg (sq_nonneg s)).symm

/-- One more stage at the end of a pipeline. -/
theorem sun_runStages_append {Ω : Type*} [MeasurableSpace Ω] (κs : List (Kernel Ω Ω))
    (κ : Kernel Ω Ω) : ∀ μ : Measure Ω, runStages μ (κs ++ [κ]) = (runStages μ κs).bind κ := by
  induction κs with
  | nil => intro μ; rfl
  | cons a l ih => intro μ; exact ih _

variable {U Z Ξ : Type*} [MeasurableSpace Ξ]

/-- If the sum of the clipped updates is always `A`, the sum of the `T` aggregates is normal. -/
theorem sun_sum_law (ρ : Measure Ξ) [IsProbabilityMeasure ρ] {L : SunRule S U Z Ξ ℝ}
    (hL : SunMeas L) {C σ : ℝ} (hC : 0 ≤ C) (x₀ ηg : ℝ) (D : SunData S U Z) {A : ℝ}
    (hA : ∀ t ξ x, ∑ s, clip C (L D s t ξ x) = A) (T : ℕ) :
    IsProbabilityMeasure (runStages (ρ.prod (Measure.dirac 0))
        ((List.range T).map (sunRound L C σ x₀ ηg D))) ∧
    (runStages (ρ.prod (Measure.dirac 0)) ((List.range T).map (sunRound L C σ x₀ ηg D))).map
        (fun h : Ξ × (ℕ → ℝ) => ∑ i ∈ Finset.range T, h.2 i)
      = gaussianReal (T * A) (Real.toNNReal (T * (σ * C * Fintype.card S) ^ 2)) := by
  induction T with
  | zero =>
    refine ⟨by simp only [List.range_zero, List.map_nil, runStages_nil]; infer_instance, ?_⟩
    simp only [List.range_zero, List.map_nil, runStages_nil, Finset.range_zero, Finset.sum_empty]
    rw [Measure.map_const]; simp
  | succ t ih =>
    obtain ⟨hp, ih⟩ := ih
    rw [List.range_succ, List.map_append, List.map_singleton, sun_runStages_append]
    set μ := runStages (ρ.prod (Measure.dirac 0)) ((List.range t).map (sunRound L C σ x₀ ηg D))
    have := sun_round_markov (σ := σ) hL hC x₀ ηg D t
    refine ⟨inferInstance, ?_⟩
    set ν := Measure.pi fun _ : S => isoGaussian ℝ (σ * C * √(Fintype.card S)) with hν
    have hf := sun_round_meas hL hC x₀ ηg D t
    have h1 : μ.bind (sunRound L C σ x₀ ηg D t) = (μ.prod ν).map (fun p :
        (Ξ × (ℕ → ℝ)) × (S → ℝ) => ((p.1.1, Function.update p.1.2 t
          (∑ s, (((fun s => clip C (L D s t p.1.1 (sunModel S x₀ ηg t p.1.2))) : S → ℝ) + p.2) s))
            : Ξ × (ℕ → ℝ))) := by
      rw [sunRound, noisyStep, ← Measure.map_comp _ _ hf, ← Measure.compProd_eq_comp_prod,
        Measure.compProd_const]
    have hF : Measurable fun h : Ξ × (ℕ → ℝ) => ∑ i ∈ Finset.range t, h.2 i := by fun_prop
    have hG : Measurable fun z : S → ℝ => A + ∑ s, z s := by fun_prop
    have h2 : ν.map (fun z : S → ℝ => A + ∑ s, z s)
        = gaussianReal A (Real.toNNReal ((σ * C * Fintype.card S) ^ 2)) := by
      have e : (fun z : S → ℝ => A + ∑ s, z s) = (fun y => A + y) ∘ fun z => ∑ s, z s := rfl
      rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), hν, sun_noise_sum, sun_scale,
        sun_iso_real, gaussianReal_map_const_add, zero_add]
    rw [h1, Measure.map_map (by fun_prop) hf]
    have e : ((fun h : Ξ × (ℕ → ℝ) => ∑ i ∈ Finset.range (t + 1), h.2 i) ∘ fun p :
        (Ξ × (ℕ → ℝ)) × (S → ℝ) => ((p.1.1, Function.update p.1.2 t
          (∑ s, (((fun s => clip C (L D s t p.1.1 (sunModel S x₀ ηg t p.1.2))) : S → ℝ) + p.2) s))
            : Ξ × (ℕ → ℝ)))
        = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map
          (fun h : Ξ × (ℕ → ℝ) => ∑ i ∈ Finset.range t, h.2 i) (fun z : S → ℝ => A + ∑ s, z s) := by
      funext p
      simp only [Function.comp_apply, Finset.sum_range_succ, Function.update_self,
        Pi.add_apply, Finset.sum_add_distrib, hA]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
    rw [e, ← Measure.map_map (by fun_prop) (hF.prodMap hG), ← Measure.map_prod_map _ _ hF hG, ih, h2]
    change Measure.conv _ _ = _
    rw [gaussianReal_conv_gaussianReal, ← Real.toNNReal_add (by positivity) (by positivity)]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring

/-- If each clipped update is always `a`, the final model has the law `N(x₀ + ηg T a, T (ηg σ C)²)`. -/
theorem sun_final_law [Nonempty S] (ρ : Measure Ξ) [IsProbabilityMeasure ρ] {L : SunRule S U Z Ξ ℝ}
    (hL : SunMeas L) {C σ : ℝ} (hC : 0 ≤ C) (x₀ ηg : ℝ) (D : SunData S U Z) {a : ℝ}
    (ha : ∀ s t ξ x, clip C (L D s t ξ x) = a) (T : ℕ) :
    sunFinal ρ L C σ x₀ ηg T D
      = gaussianReal (x₀ + ηg * T * a) (Real.toNNReal (T * (ηg * σ * C) ^ 2)) := by
  have hn : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := (sun_sum_law (σ := σ) ρ hL hC x₀ ηg D (A := Fintype.card S * a)
    (fun t ξ x => by simp [ha]) T).2
  have e : sunModel S x₀ ηg T ∘ (Prod.snd : Ξ × (ℕ → ℝ) → ℕ → ℝ)
      = (fun y => x₀ + y) ∘ (fun y => ηg / Fintype.card S * y) ∘
        fun h : Ξ × (ℕ → ℝ) => ∑ i ∈ Finset.range T, h.2 i := by
    funext p; simp [sunModel]
  rw [sunFinal, sunTranscript, Measure.map_map (sun_measurable_model _ _ _) measurable_snd, e,
    ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop), h,
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · field_simp; ring
  · rw [← Real.toNNReal_of_nonneg, ← Real.toNNReal_mul (sq_nonneg _)]
    congr 1
    field_simp

/-- **Replacement**: arbitrary changes to the record lists of at most one registered user, in all silos. The new lists
can have other lengths. The concrete replacement example keeps the length of each list. -/
def SunReplace {S U Z : Type*} (D D' : SunData S U Z) : Prop :=
  ∃ u, ∀ s u', u' ≠ u → D' s u' = D s u'

/-- **Removal with a fixed public roster**: all records of one user `u` go away; `u` stays on the roster. -/
def SunRemove {S U Z : Type*} (D D' : SunData S U Z) : Prop :=
  ∃ u, (∀ s u', u' ≠ u → D' s u' = D s u') ∧ ∀ s, D' s u = []

/-- **Zero-out**: each record of one user `u` becomes the zero record; the numbers of records stay. The zero records
still count in `sunMeanGrad`. -/
def SunZeroOut {S U Z : Type*} [Zero Z] (D D' : SunData S U Z) : Prop :=
  ∃ u, (∀ s u', u' ≠ u → D' s u' = D s u') ∧ ∀ s, D' s u = (D s u).map fun _ => 0

/-- The gradient of the linear loss `F(x; z) = z x`. -/
def sunLin : ℝ → ℝ → ℝ := fun _ z => z

/-- The example: in each silo user `0` (protected) has the records `l`, and user `1` has one record `-1`. -/
def sunEx (S : Type*) (l : List ℝ) : SunData S (Fin 2) ℝ := fun _ u => if u = 0 then l else [-1]

/-- The three neighbours of the example dataset `l = [3]`. -/
theorem sun_ex_relations (S : Type*) : SunRemove (sunEx S [3]) (sunEx S []) ∧
    SunReplace (sunEx S [3]) (sunEx S [-1]) ∧ SunZeroOut (sunEx S [3]) (sunEx S [0]) :=
  ⟨⟨0, fun s u' h => by simp [sunEx, h], fun s => rfl⟩, ⟨0, fun s u' h => by simp [sunEx, h]⟩,
    ⟨0, fun s u' h => by simp [sunEx, h], fun s => by simp [sunEx]⟩⟩

omit [Fintype S] in
/-- The mean gradient of the example. -/
theorem sun_ex_grad (l : List ℝ) (s : S) (x : ℝ) :
    sunMeanGrad sunLin (sunEx S l) s x = ((l.length : ℝ) + 1)⁻¹ * (l.sum - 1) := by
  have h : l.map (sunLin x) = l := by
    have : sunLin x = id := rfl
    rw [this, List.map_id]
  simp [sunMeanGrad, sunEx, h, Fin.sum_univ_two, sub_eq_add_neg]
  exact Or.inl rfl

omit [Fintype S] in
/-- The unclipped update of the example after `Q` local steps. -/
theorem sun_ex_raw (η : ℝ) (Q : ℕ) (l : List ℝ) (s : S) (t : ℕ) (ξ : Unit) (x : ℝ) :
    sunGD sunLin η Q (sunEx S l) s t ξ x = Q * (η * (((l.length : ℝ) + 1)⁻¹ * (l.sum - 1))) := by
  have h : ∀ n : ℕ, (fun y => y - η • sunMeanGrad sunLin (sunEx S l) s y)^[n] x
      = x - n * (η * (((l.length : ℝ) + 1)⁻¹ * (l.sum - 1))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, sun_ex_grad]
      push_cast; simp only [smul_eq_mul]; ring
  rw [sunGD, h]; ring

/-- Clipping a large positive number. -/
theorem sun_clip_pos {C y : ℝ} (hC : 0 < C) (h : C ≤ y) : clip C y = C := by
  have hy : 0 < y := hC.trans_le h
  rw [clip, Real.norm_of_nonneg hy.le, min_eq_right ((div_le_one hy).2 h), smul_eq_mul,
    div_mul_cancel₀ _ hy.ne']

/-- Clipping a large negative number. -/
theorem sun_clip_neg {C y : ℝ} (hC : 0 < C) (h : y ≤ -C) : clip C y = -C := by
  have hy : 0 < -y := by linarith
  rw [clip, Real.norm_of_nonpos (by linarith), min_eq_right ((div_le_one hy).2 (by linarith)),
    smul_eq_mul]
  have : y ≠ 0 := by linarith
  field_simp

omit [Fintype S] in
/-- **The clipped updates of the example** (local learning rate `2 C`, `Q ≥ 1`): `C` for the original records, and `-C`
after removal (`[]`), replacement (`[-1]`) and zero-out (`[0]`), at each model `x`. -/
theorem sun_ex_clip {C : ℝ} (hC : 0 < C) {Q : ℕ} (hQ : 1 ≤ Q) (s : S) (t : ℕ) (ξ : Unit) (x : ℝ) :
    clip C (sunGD sunLin (2 * C) Q (sunEx S [3]) s t ξ x) = C ∧
    ∀ l ∈ ([[], [-1], [0]] : List (List ℝ)),
      clip C (sunGD sunLin (2 * C) Q (sunEx S l) s t ξ x) = -C := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hp : C ≤ Q * C := le_mul_of_one_le_left hC.le hQ'
  refine ⟨?_, fun l hl => ?_⟩
  · rw [sun_ex_raw]
    refine sun_clip_pos hC ?_
    norm_num
    nlinarith
  · rw [sun_ex_raw]
    refine sun_clip_neg hC ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> norm_num <;> nlinarith

omit [Fintype S] in
/-- The local training rule of the example is measurable. -/
theorem sun_lin_meas (η : ℝ) (Q : ℕ) :
    SunMeas (sunGD (S := S) (U := Fin 2) sunLin η Q) := by
  intro D s t
  have h : Measurable fun y : ℝ => y - η • sunMeanGrad sunLin D s y := by
    unfold sunMeanGrad sunLin; fun_prop
  exact measurable_snd.sub ((h.iterate Q).comp measurable_snd)

end Example

/-! ### The printed formula and the conversion -/

section Conversion

/-- **The printed epsilon** of ULDP-NAIVE:
`T α / (2 σ²) + log ((α - 1) / α) - (log δ + log α) / (α - 1)`. -/
noncomputable def sunPrintedEps (T : ℕ) (σ α δ : ℝ) : ℝ :=
  T * α / (2 * σ ^ 2) + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1)

/-- `x ≤ t + ((α - 1)^(α - 1) / α^α) t^(1 - α) x^α` for `x ≥ 0`, `t > 0`, `α > 1` (Bernoulli's inequality). -/
theorem sun_pointwise {α t x : ℝ} (hα : 1 < α) (ht : 0 < t) (hx : 0 ≤ x) :
    x ≤ t + (α - 1) ^ (α - 1) / α ^ α * t ^ (1 - α) * x ^ α := by
  have ha : 0 < α - 1 := by linarith
  have ha0 : 0 < α := by linarith
  set c : ℝ := t * (α / (α - 1)) with hc
  have hc0 : 0 < c := by positivity
  have hb := one_add_mul_self_le_rpow_one_add (s := x / c - 1) (by
    have : 0 ≤ x / c := by positivity
    linarith) hα.le
  rw [add_sub_cancel, Real.div_rpow hx hc0.le] at hb
  have hk : (α - 1) ^ (α - 1) / α ^ α * t ^ (1 - α) = t / (α - 1) / c ^ α := by
    rw [hc, Real.mul_rpow ht.le (by positivity), Real.div_rpow ha0.le ha.le,
      Real.rpow_sub ht, Real.rpow_one, Real.rpow_sub ha, Real.rpow_one]
    field_simp
  rw [hk]
  have h2 : t / (α - 1) * (1 + α * (x / c - 1)) ≤ t / (α - 1) * (x ^ α / c ^ α) := by gcongr
  have h3 : t / (α - 1) * (1 + α * (x / c - 1)) = x - t := by
    rw [hc]; field_simp; ring
  rw [h3] at h2
  have h4 : t / (α - 1) / c ^ α * x ^ α = t / (α - 1) * (x ^ α / c ^ α) := by ring
  rw [h4]; linarith

/-- The choice of the printed epsilon: the coefficient times the Gaussian moment is exactly `δ`. -/
theorem sun_coeff {T : ℕ} {σ α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) :
    (α - 1) ^ (α - 1) / α ^ α * Real.exp (sunPrintedEps T σ α δ) ^ (1 - α)
      * Real.exp (α * (α - 1) * (T / σ ^ 2) / 2) = δ := by
  have ha : 0 < α - 1 := by linarith
  have ha0 : 0 < α := by linarith
  rw [← Real.exp_mul, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha0, ← Real.exp_sub,
    ← Real.exp_add, ← Real.exp_add]
  conv_rhs => rw [← Real.exp_log hδ]
  congr 1
  rw [sunPrintedEps, Real.log_div ha.ne' ha0.ne']
  field_simp
  ring

/-- The printed formula is valid for a Gaussian pair with separation `μ`, `μ² = T / σ²`. -/
theorem sun_gauss_pair (T : ℕ) (σ : ℝ) {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) {μ : ℝ}
    (hμ : μ ^ 2 = T / σ ^ 2) :
    Indist (Curve.approx (sunPrintedEps T σ α δ) (ENNReal.ofReal δ))
      (gaussianReal 0 1) (gaussianReal (-μ) 1) := by
  intro A hA
  set ε := sunPrintedEps T σ α δ
  have hpdf : ∀ x, gaussianPDF (-μ) 1 x
      ≤ ENNReal.ofReal (Real.exp ε) * gaussianPDF 0 1 x + ENNReal.ofReal δ * gaussianPDF (-(α * μ)) 1 x := by
    intro x
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hδ.le,
      ← ENNReal.ofReal_add
        (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
        (mul_nonneg hδ.le (gaussianPDFReal_nonneg _ _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr : ∀ b : ℝ, gaussianPDFReal (-b) 1 x
        = Real.exp (-b * x - b ^ 2 / 2) * gaussianPDFReal 0 1 x := by
      intro b
      rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
      congr 2
      simp only [NNReal.coe_one]
      ring
    rw [hr, hr]
    have h1 := sun_pointwise hα (Real.exp_pos ε) (Real.exp_pos (-μ * x - μ ^ 2 / 2)).le
    have h2 : Real.exp (-μ * x - μ ^ 2 / 2) ^ α
        = Real.exp (α * (α - 1) * (T / σ ^ 2) / 2) * Real.exp (-(α * μ) * x - (α * μ) ^ 2 / 2) := by
      rw [← Real.exp_mul, ← Real.exp_add, ← hμ]; congr 1; ring
    rw [h2, ← mul_assoc, sun_coeff hα hδ] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 x)
    linarith
  rw [Curve.approx_apply, gaussianReal_apply _ one_ne_zero, gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in A, gaussianPDF (-μ) 1 x
      ≤ ∫⁻ x in A, (ENNReal.ofReal (Real.exp ε) * gaussianPDF 0 1 x
          + ENNReal.ofReal δ * gaussianPDF (-(α * μ)) 1 x) := lintegral_mono hpdf
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ x in A, gaussianPDF 0 1 x)
          + ENNReal.ofReal δ * gaussianReal (-(α * μ)) 1 A := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop), gaussianReal_apply _ one_ne_zero]
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_right' prob_le_one

/-- A bound `(ε, δ)` for the Gaussian pair with separation `μ` is a bound for each `μ`-GDP pair. There is no sign
condition on `ε`. -/
theorem sun_approx_of_pair {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {μ ε : ℝ} {δ : ℝ≥0∞} (h : Indist (Curve.gdp μ) P Q)
    (hG : Indist (Curve.approx ε δ) (gaussianReal 0 1) (gaussianReal (-μ) 1)) :
    Indist (Curve.approx ε δ) P Q := by
  intro A hA
  refine (h hA).trans ?_
  rcases eq_or_ne (P A) 0 with h0 | h0
  · rw [h0, Curve.gdp_apply_zero]; exact zero_le
  rcases (prob_le_one (μ := P) (s := A)).eq_or_lt with h1 | h1
  · rw [h1, Curve.gdp_apply_one]
    simpa using hG MeasurableSet.univ
  · obtain ⟨t, ht⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0) h1
    rw [← ht, Curve.gdp_stdNormalCDF]
    have h2 := hG (measurableSet_Iic (a := t))
    have h3 : gaussianReal (-μ) 1 (Set.Iic t) = Curve.stdNormalCDF (t + μ) := by
      have h : (gaussianReal 0 1).map (fun x => x + -μ) = gaussianReal (-μ) 1 := by
        rw [gaussianReal_map_add_const, zero_add]
      rw [← h, Measure.map_apply (measurable_add_const _) measurableSet_Iic, Curve.stdNormalCDF]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic]
      constructor <;> intro hx <;> linarith
    rwa [h3] at h2

/-- `N(m, v)` gives probability `1 / 2` to `[m, ∞)`. -/
theorem sun_half (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v (Set.Ici m) = ENNReal.ofReal (1 / 2) := by
  have hna := nullSingletonClass_gaussianReal (μ := m) (v := v) hv
  have h1 : gaussianReal m v (Set.Ici m) = gaussianReal m v (Set.Iic m) := by
    have h : (gaussianReal m v).map (fun x => 2 * m - x) = gaussianReal m v := by
      rw [gaussianReal_map_const_sub]; congr 1; ring
    conv_lhs => rw [← h, Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    constructor <;> intro hx <;> linarith
  have h2 := prob_add_prob_compl (μ := gaussianReal m v) (measurableSet_Iic (a := m))
  rw [Set.compl_Iic, measure_congr Ioi_ae_eq_Ici, h1, ← two_mul] at h2
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, h1, h2]

/-- The Chernoff bound at four standard deviations: `P(X ≥ c) ≤ exp (-8)`. -/
theorem sun_tail {m c : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hc : m + 4 * √v ≤ c) :
    gaussianReal m v (Set.Ici c) ≤ ENNReal.ofReal (Real.exp (-8)) := by
  have hv0 : (0 : ℝ) < v := by positivity
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv0
  have hsq := Real.sq_sqrt hv0.le
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal m v) (X := id) c
    (t := 4 / √(v : ℝ)) (by positivity) (by simpa using integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at h
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans (Real.exp_le_exp.2 ?_))
  have e : (v : ℝ) * (4 / √(v : ℝ)) ^ 2 / 2 = 8 := by
    rw [div_pow, hsq]; field_simp; norm_num
  have e2 : 4 / √(v : ℝ) * (m + 4 * √(v : ℝ)) = 4 / √(v : ℝ) * m + 16 := by
    field_simp; ring
  have h3 : 4 / √(v : ℝ) * (m + 4 * √(v : ℝ)) ≤ 4 / √(v : ℝ) * c := by gcongr
  rw [e]
  linarith

end Conversion

/-! ### The main results -/

section Main

variable {S : Type*} [Fintype S]

/-- The three neighbouring relations, for two registered users and real records. -/
def sunRelations (S : Type*) :
    Set (SunData S (Fin 2) ℝ → SunData S (Fin 2) ℝ → Prop) :=
  {SunReplace, SunRemove, SunZeroOut}

omit [Fintype S] in
/-- For each of the three relations the example dataset has a neighbour with the clipped updates `-C`. -/
theorem sun_ex_neighbour {Adj : SunData S (Fin 2) ℝ → SunData S (Fin 2) ℝ → Prop}
    (hAdj : Adj ∈ sunRelations S) :
    ∃ l ∈ ([[], [-1], [0]] : List (List ℝ)), Adj (sunEx S [3]) (sunEx S l) := by
  obtain ⟨h1, h2, h3⟩ := sun_ex_relations S
  simp only [sunRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hAdj
  rcases hAdj with rfl | rfl | rfl
  · exact ⟨[-1], by simp, h2⟩
  · exact ⟨[], by simp, h1⟩
  · exact ⟨[0], by simp, h3⟩

omit [Fintype S] in
/-- **The sensitivity of ONE clipped silo update is exactly `2 C`, and it is attained** (`IsGreatest`), for replacement,
removal and zero-out. The local training is `Q ≥ 1` gradient steps on the linear loss with learning rate `2 C`. -/
theorem sun_silo_sens_isGreatest {Adj : SunData S (Fin 2) ℝ → SunData S (Fin 2) ℝ → Prop}
    (hAdj : Adj ∈ sunRelations S) {C : ℝ} (hC : 0 < C) {Q : ℕ} (hQ : 1 ≤ Q) (s : S) (x : ℝ) :
    IsGreatest {r | ∃ D D', Adj D D' ∧ r = ‖clip C (sunGD sunLin (2 * C) Q D s 0 () x)
      - clip C (sunGD sunLin (2 * C) Q D' s 0 () x)‖} (2 * C) := by
  constructor
  · obtain ⟨l, hl, h⟩ := sun_ex_neighbour hAdj
    refine ⟨_, _, h, ?_⟩
    rw [(sun_ex_clip hC hQ s 0 () x).1, (sun_ex_clip hC hQ s 0 () x).2 l hl, sub_neg_eq_add,
      Real.norm_of_nonneg (by linarith)]
    ring
  · rintro r ⟨D, D', -, rfl⟩
    exact norm_clip_sub_clip_le_two hC.le _ _

/-- **The sensitivity of the sum of the clipped updates is exactly `2 C |S|`, and it is attained** (`IsGreatest`).
The proof of the printed theorem uses `C |S|`. -/
theorem sun_sum_sens_isGreatest {Adj : SunData S (Fin 2) ℝ → SunData S (Fin 2) ℝ → Prop}
    (hAdj : Adj ∈ sunRelations S) {C : ℝ} (hC : 0 < C) {Q : ℕ} (hQ : 1 ≤ Q) (x : ℝ) :
    IsGreatest {r | ∃ D D', Adj D D' ∧ r = ‖∑ s, clip C (sunGD sunLin (2 * C) Q D s 0 () x)
      - ∑ s, clip C (sunGD sunLin (2 * C) Q D' s 0 () x)‖} (2 * C * Fintype.card S) := by
  constructor
  · obtain ⟨l, hl, h⟩ := sun_ex_neighbour hAdj
    refine ⟨_, _, h, ?_⟩
    simp only [(sun_ex_clip hC hQ _ 0 () x).1, (sun_ex_clip hC hQ _ 0 () x).2 l hl,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Real.norm_of_nonneg (by nlinarith [(Nat.cast_nonneg (Fintype.card S) : (0 : ℝ) ≤ _)])]
    ring
  · rintro r ⟨D, D', -, rfl⟩
    exact sun_sum_le hC.le _ _

omit [Fintype S] in
/-- **Removal of the only user of a silo, for the rule `sunGD`.** If the silo has no records after the removal, its
`sunGD` update is zero, and the clipped update moves by at most `C`. So for `sunGD` another user in the silo is necessary
for the value `2 C`. A general measurable training rule can give a nonzero update to an empty silo. -/
theorem sun_only_user_removed {U Z E : Type*} [Fintype U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → Z → E) (η : ℝ) (Q : ℕ) {C : ℝ} (hC : 0 ≤ C) (D D' : SunData S U Z) (s : S)
    (h : ∀ u, D' s u = []) (x : E) :
    ‖clip C (sunGD g η Q D s 0 () x) - clip C (sunGD g η Q D' s 0 () x)‖ ≤ C := by
  have h0 : sunGD g η Q D' s 0 () x = 0 := by
    have : (fun y => y - η • sunMeanGrad g D' s y) = id := by
      funext y; simp [sunMeanGrad, h]
    rw [sunGD, this, Function.iterate_id, id, sub_self]
  rw [h0, clip_zero, sub_zero]
  exact norm_clip_le hC _

/-- **Upper bound for the final model**: `(2 √T / σ)`-GDP for each two datasets. -/
theorem sun_final_gdp {U Z Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty S]
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] {L : SunRule S U Z Ξ E} (hL : SunMeas L) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) (x₀ : E) (ηg : ℝ) (T : ℕ) (D D' : SunData S U Z) :
    Indist (Curve.gdp (2 * √T / σ)) (sunFinal ρ L C σ x₀ ηg T D) (sunFinal ρ L C σ x₀ ηg T D') :=
  (sun_transcript_gdp ρ hL hC hσ x₀ ηg T D D').map (sun_measurable_model _ _ _)

/-- **The laws of the final model in the example**: `N(x₀ + ηg T C, T (ηg σ C)²)` for the original records and
`N(x₀ - ηg T C, T (ηg σ C)²)` after removal, replacement and zero-out. -/
theorem sun_ex_final [Nonempty S] {C : ℝ} (hC : 0 < C) (σ : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) (x₀ ηg : ℝ)
    (T : ℕ) :
    sunFinal (Measure.dirac ()) (sunGD sunLin (2 * C) Q) C σ x₀ ηg T (sunEx S [3])
      = gaussianReal (x₀ + ηg * T * C) (Real.toNNReal (T * (ηg * σ * C) ^ 2)) ∧
    ∀ l ∈ ([[], [-1], [0]] : List (List ℝ)),
      sunFinal (Measure.dirac ()) (sunGD sunLin (2 * C) Q) C σ x₀ ηg T (sunEx S l)
        = gaussianReal (x₀ - ηg * T * C) (Real.toNNReal (T * (ηg * σ * C) ^ 2)) := by
  refine ⟨sun_final_law _ (sun_lin_meas _ _) hC.le _ _ _
    (fun s t ξ x => (sun_ex_clip hC hQ s t ξ x).1) T, fun l hl => ?_⟩
  rw [sun_final_law _ (sun_lin_meas _ _) hC.le _ _ _
    (fun s t ξ x => (sun_ex_clip hC hQ s t ξ x).2 l hl) T]
  congr 1
  ring

/-- **The smallest Gaussian-DP parameter of the final model of the linear example is `2 √T / σ`, and it is attained**
(`IsLeast`), for replacement, removal and zero-out. The training rule is fixed: `sunGD sunLin (2 * C) Q` with two users.
With `sun_final_gdp` this is the smallest parameter that is valid for all measurable training rules. The number `√T / σ`
belongs to the sensitivity `C |S|`. -/
theorem sun_final_isLeast [Nonempty S] {Adj : SunData S (Fin 2) ℝ → SunData S (Fin 2) ℝ → Prop}
    (hAdj : Adj ∈ sunRelations S) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) {Q : ℕ} (hQ : 1 ≤ Q)
    (x₀ : ℝ) {ηg : ℝ} (hη : ηg ≠ 0) {T : ℕ} (hT : 1 ≤ T) :
    IsLeast {μ | ∀ D D', Adj D D' → Indist (Curve.gdp μ)
        (sunFinal (Measure.dirac ()) (sunGD sunLin (2 * C) Q) C σ x₀ ηg T D)
        (sunFinal (Measure.dirac ()) (sunGD sunLin (2 * C) Q) C σ x₀ ηg T D')} (2 * √T / σ) := by
  constructor
  · intro D D' _
    exact sun_final_gdp _ (sun_lin_meas _ _) hC hσ x₀ ηg T D D'
  · intro μ hμ
    obtain ⟨l, hl, h⟩ := sun_ex_neighbour hAdj
    have h1 := hμ _ _ h
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have hη' : 0 < |ηg| := abs_pos.2 hη
    have hv : 0 < (T : ℝ) * (ηg * σ * C) ^ 2 := by positivity
    rw [(sun_ex_final hC σ hQ x₀ ηg T).1, (sun_ex_final hC σ hQ x₀ ηg T).2 l hl,
      gaussianReal_gdp_iff (Real.toNNReal_pos.2 hv).ne', Real.coe_toNNReal _ hv.le,
      Real.sqrt_mul hT0.le, Real.sqrt_sq_eq_abs] at h1
    refine le_trans (le_of_eq ?_) h1
    have e : x₀ - ηg * T * C - (x₀ + ηg * T * C) = -(2 * T * C * ηg) := by ring
    have hs := Real.sqrt_pos.2 hT0
    rw [e, abs_neg, abs_mul (2 * T * C) ηg, abs_mul (ηg * σ) C, abs_mul ηg σ, abs_of_pos hC,
      abs_of_pos hσ, abs_of_pos (by positivity : 0 < 2 * (T : ℝ) * C)]
    field_simp
    rw [Real.sq_sqrt hT0.le]

/-- **The smallest Gaussian-DP parameter of all released aggregates of the linear example is `2 √T / σ`, and it is
attained** (`IsLeast`), for replacement, removal and zero-out. The training rule is fixed, as in `sun_final_isLeast`. -/
theorem sun_transcript_isLeast [Nonempty S]
    {Adj : SunData S (Fin 2) ℝ → SunData S (Fin 2) ℝ → Prop}
    (hAdj : Adj ∈ sunRelations S) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) {Q : ℕ} (hQ : 1 ≤ Q)
    (x₀ : ℝ) {ηg : ℝ} (hη : ηg ≠ 0) {T : ℕ} (hT : 1 ≤ T) :
    IsLeast {μ | ∀ D D', Adj D D' → Indist (Curve.gdp μ)
        (sunTranscript (Measure.dirac ()) (sunGD sunLin (2 * C) Q) C σ x₀ ηg T D)
        (sunTranscript (Measure.dirac ()) (sunGD sunLin (2 * C) Q) C σ x₀ ηg T D')}
      (2 * √T / σ) := by
  constructor
  · intro D D' _
    exact sun_transcript_gdp _ (sun_lin_meas _ _) hC hσ x₀ ηg T D D'
  · intro μ hμ
    exact (sun_final_isLeast hAdj hC hσ hQ x₀ hη hT).2 fun D D' h =>
      (hμ D D' h).map (sun_measurable_model _ _ _)

/-! ### The printed guarantee fails for explicit parameters -/

/-- With `σ = √T / 2`, `α = 2` and `δ = 1 / 4` the printed epsilon is exactly `4`. -/
theorem sun_printed_eps_eq_four {T : ℕ} (hT : 1 ≤ T) : sunPrintedEps T (√T / 2) 2 (1 / 4) = 4 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h4 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
    rw [← Real.log_rpow (by norm_num)]; norm_num
  have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [sunPrintedEps, h4, div_pow, Real.sq_sqrt hT0.le]
  norm_num
  rw [h2]
  field_simp
  ring

/-- `1 / 4 < 1 / 2 - exp (-4)`. -/
theorem sun_quarter_lt : (1 : ℝ) / 4 < 1 / 2 - Real.exp (-4) := by
  have h : (4 : ℝ) < Real.exp 4 := by
    have := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num)
    linarith
  have h2 : Real.exp (-4) < 1 / 4 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) h
  linarith

/-- Two normal laws with distance four standard deviations: the event `[m₁, ∞)` has
`P - e⁴ Q ≥ 1 / 2 - e⁻⁴`. So the pair is not `(4, 1 / 4)`-close. -/
theorem sun_pair_fails {m₁ m₂ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (h : m₂ + 4 * √v ≤ m₁) :
    1 / 2 - Real.exp (-4) ≤ (gaussianReal m₁ v).real (Set.Ici m₁)
        - Real.exp 4 * (gaussianReal m₂ v).real (Set.Ici m₁) ∧
      ¬ Indist (Curve.approx 4 (ENNReal.ofReal (1 / 4))) (gaussianReal m₂ v) (gaussianReal m₁ v) := by
  have h1 : (gaussianReal m₁ v).real (Set.Ici m₁) = 1 / 2 := by
    rw [measureReal_def, sun_half _ hv, ENNReal.toReal_ofReal (by norm_num)]
  have h2 : (gaussianReal m₂ v).real (Set.Ici m₁) ≤ Real.exp (-8) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (sun_tail hv h)
  have h3 : Real.exp 4 * (gaussianReal m₂ v).real (Set.Ici m₁) ≤ Real.exp (-4) := by
    calc _ ≤ Real.exp 4 * Real.exp (-8) := by gcongr
      _ = Real.exp (-4) := by rw [← Real.exp_add]; norm_num
  have h4 : 1 / 2 - Real.exp (-4) ≤ (gaussianReal m₁ v).real (Set.Ici m₁)
        - Real.exp 4 * (gaussianReal m₂ v).real (Set.Ici m₁) := by rw [h1]; linarith
  refine ⟨h4, fun hI => ?_⟩
  have h5 := hI (measurableSet_Ici (a := m₁))
  rw [Curve.approx_apply, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  linarith [sun_quarter_lt]

/-- **The inequality as printed fails for these parameters**: two silos, `T = 1`, `C = 1`, `σ = 1 / 2`, `α = 2`,
`δ = 1 / 4`, one local step with learning rate `2`, global learning rate `1`, start at `0`, REPLACEMENT of the record
`3` of user `0` by `-1` in each silo.

1. The two datasets are neighbours for replacement.
2. The two final laws are `N(1, 1 / 4)` and `N(-1, 1 / 4)`.
3. The printed epsilon is `4`.
4. The event `[1, ∞)` has `P(A) - e⁴ Q(A) ≥ 1 / 2 - e⁻⁴ > 1 / 4`.
5. So the printed `(ε, δ)` guarantee is not true for this pair. -/
theorem sun_printed_fails_concrete :
    let M := sunFinal (S := Fin 2) (Measure.dirac ()) (sunGD sunLin 2 1) 1 (1 / 2) 0 1 1
    let P := M (sunEx (Fin 2) [3])
    let P' := M (sunEx (Fin 2) [-1])
    SunReplace (sunEx (Fin 2) [3]) (sunEx (Fin 2) [-1]) ∧
    P = gaussianReal 1 (1 / 4) ∧ P' = gaussianReal (-1) (1 / 4) ∧
    sunPrintedEps 1 (1 / 2) 2 (1 / 4) = 4 ∧
    1 / 2 - Real.exp (-4) ≤ P.real (Set.Ici 1) - Real.exp 4 * P'.real (Set.Ici 1) ∧
    (1 : ℝ) / 4 < 1 / 2 - Real.exp (-4) ∧
    ¬ Indist (Curve.approx (sunPrintedEps 1 (1 / 2) 2 (1 / 4)) (ENNReal.ofReal (1 / 4))) P' P := by
  intro M P P'
  have hv : Real.toNNReal (((1 : ℕ) : ℝ) * (1 * (1 / 2) * 1) ^ 2) = 1 / 4 := by
    rw [← Real.toNNReal_coe (r := 1 / 4)]; congr 1; push_cast; norm_num
  have h := sun_ex_final (S := Fin 2) one_pos (1 / 2) le_rfl 0 1 1
  rw [hv, mul_one] at h
  have hP : P = gaussianReal 1 (1 / 4) := by
    have := h.1; norm_num at this; simpa [P, M] using this
  have hP' : P' = gaussianReal (-1) (1 / 4) := by
    have := h.2 [-1] (by simp); norm_num at this; simpa [P', M] using this
  have he : sunPrintedEps 1 (1 / 2) 2 (1 / 4) = 4 := by
    simpa using sun_printed_eps_eq_four le_rfl
  have hs : √((1 / 4 : ℝ≥0) : ℝ) = 1 / 2 := by
    rw [show ((1 / 4 : ℝ≥0) : ℝ) = (1 / 2) ^ 2 by push_cast; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hf := sun_pair_fails (m₁ := 1) (m₂ := -1) (v := 1 / 4) (by norm_num)
    (by rw [hs]; norm_num)
  refine ⟨(sun_ex_relations _).2.1, hP, hP', he, ?_, sun_quarter_lt, ?_⟩
  · rw [hP, hP']; exact hf.1
  · rw [he, hP, hP']; exact hf.2

/-- **The same failure for each number of rounds, each number of silos, and all three relations.** Take `σ = √T / 2`,
`α = 2`, `δ = 1 / 4`, any `C > 0`, any `Q ≥ 1`, any global learning rate `ηg > 0`. Then the final models of a
neighbouring pair are not close with the printed epsilon (which is `4`) and `δ = 1 / 4`. -/
theorem sun_printed_fails [Nonempty S] {Adj : SunData S (Fin 2) ℝ → SunData S (Fin 2) ℝ → Prop}
    (hAdj : Adj ∈ sunRelations S) {C : ℝ} (hC : 0 < C) {Q : ℕ} (hQ : 1 ≤ Q)
    (x₀ : ℝ) {ηg : ℝ} (hη : 0 < ηg) {T : ℕ} (hT : 1 ≤ T) :
    ∃ D D', Adj D D' ∧
      ¬ Indist (Curve.approx (sunPrintedEps T (√T / 2) 2 (1 / 4)) (ENNReal.ofReal (1 / 4)))
        (sunFinal (Measure.dirac ()) (sunGD sunLin (2 * C) Q) C (√T / 2) x₀ ηg T D')
        (sunFinal (Measure.dirac ()) (sunGD sunLin (2 * C) Q) C (√T / 2) x₀ ηg T D) := by
  obtain ⟨l, hl, h⟩ := sun_ex_neighbour hAdj
  refine ⟨_, _, h, ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hs := Real.sqrt_pos.2 hT0
  have hv : 0 < (T : ℝ) * (ηg * (√T / 2) * C) ^ 2 := by positivity
  rw [sun_printed_eps_eq_four hT, (sun_ex_final hC _ hQ x₀ ηg T).1,
    (sun_ex_final hC _ hQ x₀ ηg T).2 l hl]
  refine (sun_pair_fails (Real.toNNReal_pos.2 hv).ne' (le_of_eq ?_)).2
  rw [Real.coe_toNNReal _ hv.le, Real.sqrt_mul hT0.le, Real.sqrt_sq (by positivity)]
  have := Real.mul_self_sqrt hT0.le
  linear_combination (2 * ηg * C) * this

/-! ### The repair -/

/-- The printed formula with `σ / 2` in place of `σ`: the first term is `2 T α / σ²`. -/
theorem sun_repaired_eps (T : ℕ) (σ α δ : ℝ) : sunPrintedEps T (σ / 2) α δ
    = 2 * T * α / σ ^ 2 + Real.log ((α - 1) / α) - (Real.log δ + Real.log α) / (α - 1) := by
  rw [sunPrintedEps]
  congr 2
  rcases eq_or_ne σ 0 with rfl | h
  · simp
  · field_simp

/-- **The repair.** The printed formula with `σ / 2` in place of `σ` is a valid `(ε, δ)` guarantee for all released
aggregates of `T` rounds, for each measurable local training rule, each two datasets, each `α > 1` and each `δ > 0`. The
final model is a function of the aggregates, so the same inequality holds for it. There is no sign condition on epsilon. -/
theorem sun_repair {U Z Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty S]
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] {L : SunRule S U Z Ξ E} (hL : SunMeas L) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) (x₀ : E) (ηg : ℝ) (T : ℕ) {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (D D' : SunData S U Z) :
    Indist (Curve.approx (sunPrintedEps T (σ / 2) α δ) (ENNReal.ofReal δ))
      (sunTranscript ρ L C σ x₀ ηg T D) (sunTranscript ρ L C σ x₀ ηg T D') := by
  have := sun_transcript_prob (σ := σ) ρ hL hC.le x₀ ηg T D
  refine sun_approx_of_pair (sun_transcript_gdp ρ hL hC hσ x₀ ηg T D D')
    (sun_gauss_pair T (σ / 2) hα hδ ?_)
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

end Main

end DPLean
