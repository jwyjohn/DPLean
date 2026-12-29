import DPLean.OneDirection.Probit
import DPLean.Core.GaussianProfile
import DPLean.Core.Noise
import Mathlib.Probability.Moments.Variance

/-!
# Noisy maximum scores for data curation: the release of the values

**The printed statement.** arXiv 2603.00811v1, Appendix D.1.1, equations (31) and (32) ("DP noisy max"). There is a public pool of `m`
images and a private set of targets. The score of a pool image `x` is `max_t (cos(x, t) + noise)`. The noise is Gaussian with the standard
deviation `σ = (2/ε) √(2 log(1.25/δ))`. The printed claim is `(ε, δ)`-DP if one target is added or removed. One of the three observers
of the paper sees all `m` scores (Section 3.1). The other two see the selection mask or the trained model. The paper does not say if the
claim is for one score or for all `m` scores, and it has no composition argument for the pool. This file reads it as a guarantee for the
*joint release of all `m` scores* with one privacy budget.

**The result.** The set of possible targets is infinite. The guarantee as printed fails for these parameters and this reading:
`m = 12,800,000` pool images, `1000` against `1001` targets, `δ = 10⁻⁵`, each `ε` in `(0, 2]`, the printed `σ`, and fresh noise for each pair
(image, target) (`not_dp_cosine_thousand_printed`). More noise does not help for this release: for each pool, each encoder and *each* noise
scale `σ > 0` the release is not `(ε, 1/10)`-DP for any `ε ≤ 2` (`not_dp_cosine_thousand`), and it is not
`(ε, 3/10)`-DP for any `ε ≤ 1` (`not_dp_cosine_thousand_eps_one`). For `100` against `101` targets it is not `(2, 9/10)`-DP (`not_dp_cosine`,
`not_dp_cosine_printed`). A failure of DP means that there is a pair of target sets for which the inequality fails, not that it fails for
each pair. The theorem for `1000` targets does not say that *one* score breaks the printed guarantee.

**Which numbers are in the paper.** The paper reports a pool of 12.8 million images (Section 4), `δ = 10⁻⁵` and the values
`0.1, 0.5, 1, 2, 5, 10` of `ε` (Appendix D.1.3; Tables 4 and 5 also have `100` and `1000`). Figure 8 (attack success against `ε`) has a target
set of the size `1000`. Its caption does not say if the noise is the noisy maximum or the noisy mean, and it does not say how many targets
one run uses. So we do not say that one experiment of the paper has all numbers of the theorem. The set with `1001` targets is a part of the
proof. The number `100` is a target size in Section 4.3, before the paper adds noise. We did not find an experiment with the noisy maximum and
`100` targets.

**The data sets of the proof.** The guarantee is a statement about all target sets, so one special choice is sufficient. In the target sets
of the theorems above all targets have almost the same similarity to each pool image. `not_indist_thousand` is for two given sets: there the
old targets have exactly the same similarity to each pool image, and the added target has at least this similarity. Different records with
the same embedding are an example. Equal similarities are not the worst case. Numerical (not in Lean): for `1000` against `1001` targets,
`m = 12,800,000`, `ε = 2` and the printed `σ`,
`δ` is approximately `0.82` for exactly equal similarities. It is more than `0.99` if the old targets have the similarity `-1` and the added
target has the similarity `1`, for all pool images. For one
target against two targets, no such property is necessary (`quarter_exp_le_delta`). For more targets, `allTargets_le_of_indist` and
`allTargets_cosine` give a bound for *each* target set and *each* added target; it depends on `σ`. Numerical (not in Lean): for `100`
against `101` targets, `12,800,000` pool images and the printed `σ`, this bound with the best `u` is `0.49` for `ε = 2` and
`0.93` for `ε = 1`. So there the
printed guarantee fails for all target sets (numerical, not in Lean). For `1000` targets and the printed `σ`, the bound is empty for each
`ε` of the paper (numerical, not in Lean).

**The cause.** One more target makes the maximum larger, also if the added target has the same similarity as the other targets. If all
similarities to `x` are exactly `s`, then `P(score ≤ s + σ u) = Φ(u)^n` for `n` targets. The number `n` is in the law, and `σ` and `s` are only a
change of scale and location. So more noise does not help. The scores of the pool images are independent, and the small effect of one
score adds up.

## The two readings of the noise

The text of the paper adds noise to each similarity, for each pool image. The index of the noise in equation (31) shows only the target. The
paper does not say if the noise values of different pool images are independent. This file has both readings.

* Reading A, `freshScores`: a fresh noise value for each pair `(x, t)`.
* Reading B, `sharedScores`: one noise value for each target `t`, the same for all pool images.

## The results for fresh noise

* `freshScores_real_Iic`: the law `Φ(u)^n` of one score. `iIndepFun_freshScores`: the scores are independent.
* `quarter_exp_le_delta`: one target against two targets. If the release is `(ε, δ)`-DP, then `δ ≥ e^(-ε)/4`, for each `ε ≥ 0`, each
  `σ > 0`, each nonempty pool, each similarity function and each set with at least two possible targets. `not_dp_one_two`: so `δ = 10⁻⁵` is
  not valid for any `ε` in `[0, 10]`.
* `oneScoreBound_le_delta`: `n` targets against `n + 1` targets, `δ ≥ (1/(n+1)) (n/((n+1) e^ε))^n`.
* `chernoffBound_le_delta`: `n` targets against `n + 1` targets, `δ ≥ 1 - (a e^(1-a))^m - e^ε (b e^(1-b))^m` with `b = (n+1) a/n`, for each
  `a` with `n/(n+1) < a < 1`. This is the bound for `1000` targets (`one_tenth_lt_chernoffBound`, `three_tenths_lt_chernoffBound`).
* `poolBound_le_delta`: `n` targets against `n + 1` targets, `δ ≥ 1 - (1 + e^ε) e² (n+1)²/m`. This is a simpler bound. For `1000` targets
  and `m = 12,800,000` it is empty (`poolBound_thousand_nonpos`).
* `not_dp_cosine_thousand`, `not_dp_cosine_thousand_eps_one`, `not_dp_cosine_thousand_printed`: `m = 12,800,000`, `1000` against `1001`
  targets.
* `not_dp_cosine`: `m = 12,800,000`, `100` against `101` targets: not `(2, 9/10)`-DP for any `σ > 0`. `not_dp_cosine_printed`: the printed
  `σ` and `δ = 10⁻⁵`. `not_dp_cosine_two_targets`: one target against two targets, the same pool size: not `(ε, 9/10)`-DP for any `ε ≤ 10`.
* `allTargets_le_of_indist`: any target set with `n` targets and any added target, similarities in a window of the width `w`:
  `δ ≥ 1 - (1 + e^ε)/(m g²)` with `g = Φ(u)^n (1 - Φ(u + w/σ))`, for each real `u`. This bound depends on `σ`. `allTargets_cosine`: `w = 2`.

The DP theorems with `n` and `n + 1` targets are for each pool and each bounded similarity function (so for each encoder). They assume that the
set of possible targets is infinite, for example the unit sphere of a space of dimension at least two (`infinite_sphere`). Then a set of
`n + 1` targets with almost equal similarities exists (`exists_close_targets`), and a limit gives the bound. The theorems
`oneScoreBound_le_of_indist`, `poolBound_le_of_indist`, `chernoffBound_le_of_indist`, `not_indist_thousand` and `not_indist_of_alike` are for two
given target sets and do not need this assumption. `quarter_exp_le_delta` needs only two possible targets. In the theorems for two given sets, all old targets have the similarity `s_x` to `x`, and the added target has a similarity
of at least `s_x` (in `not_indist_of_alike` it is equal to `s_x`).

## The results for shared noise

* `shared_replace_one`: the target set has *exactly one* target, this target is replaced, and the pool contains two images. If the two targets
  have different similarity differences between the two images, then no `δ < 1` is valid, for each `ε` and each `σ`. The file has no such
  theorem for larger target sets.
* `shared_delta_lower`: one target is added to `n` targets that have the same difference. If the added target has a different difference and
  is at least as similar to the two images as the old targets, then `δ ≥ 1/(n+1)`, for each `ε` and each `σ`. If we put `n = 100`
  into this bound, it is `1/101`.
* `shared_cosine`: two orthonormal pool images give an example of the two theorems with cosine similarities: `δ ≥ 1` if the only target is
  replaced, and `δ ≥ 1/2` if a second target is added.

## The proof

*One score.* The event is "the score is at most `s + σ u`". Its probabilities are `p^n` and `p^(n+1)` with `p = Φ(u)`. The largest value of
`p^n - e^ε p^(n+1)` is at `p = n/((n+1) e^ε)` (`pow_sub_le_oneScoreBound`). The normal CDF takes each value in `(0, 1)`.

*The pool, Chernoff bound.* Let `L_x = -log Φ((y_x - s_x)/σ)` for the score `y_x`. If all `n` similarities are `s_x`, then `Φ((y_x - s_x)/σ)^n` has
the uniform law (`map_Phi_pow_oneScore`), so `E[e^(t L_x)] = n/(n - t)` for `t < n` (`mgf_logScore`). The event is "the sum of all `L_x` is larger
than `a m/n`". Markov's inequality for `e^(t ∑ L_x)` gives the two terms of the bound (`chernoff_gap`). If the similarities of `S` are at most `s_x + σ κ`, the error
is at most `κ^r` for each image, with `r = n (1/a - 1)`. It goes to zero with `κ`.

*The pool, Chebyshev bound.* Take `Φ(u) = n/(n+1)` and count the pool images with a score of at most `s_x + σ u`. The two means differ by at least
`m p^n/(n+1)`. The variances are at most `m/4`. The event is "the count is at least the middle of the means". Chebyshev's inequality and
`(1 + 1/n)^n ≤ e` give the bound.

*Each target set.* Let `M_x` be the largest similarity of `S` to `x`. The event for one image is "the score is at most `M_x + σ u`". Its
probability is at least `Φ(u)^n` for `S`, and the added target multiplies it by a factor of at most `Φ(u + w/σ)`. Chebyshev's inequality
gives the bound.

*Shared noise.* If all targets have the same difference `d` between the similarities to `x` and `x'`, then the difference of the two scores is
`d`, without noise. An added target with a different difference that has the largest noise value and the largest similarities wins both scores.
Its noise value is the largest one with probability at least `1/(n+1)` (`argmax_prob`).

## What stays valid

* `oneScore_dp`: *one* score is a function of `n` noisy similarities. If the number `n ≥ 1` of targets is public, one target is replaced, the
  similarities are in `[-1, 1]` and `σ > 0`, then one released score is `(ε, δ(ε; 2/σ))`-DP for each `ε ≥ 0`. Here `δ(ε; μ)` is the profile
  `deltaGauss` of a Gaussian shift. For the score it is an upper bound. The theorem does not say that the printed `σ` makes this value at
  most the printed `δ`. Numerical (not in Lean): for `δ = 10⁻⁵`, `ε = 10` and the printed `σ` the value is `2.3 · 10⁻⁵`.
* The file does not refute a claim about the selection mask only (the paper has an observer that sees only the mask).
* The file does not treat the variant of the paper with a noisy mean (DP mean).

## Modelling choices

| Choice | Status |
|---|---|
| Score `max_t (cos(x,t) + noise)` | matches equation (31) (`noisyMax`, `cosSim`) |
| Fresh or shared noise | NOT SETTLED by the paper; both readings are here |
| One target is added or removed | the adjacency in the words of the paper (`AddRemoveTarget n`: `n` and `n + 1` targets, `n ≥ 1`) |
| The two directions | `AddRemoveTarget` is symmetric (`AddRemoveTarget.symm`). Let `S'` be `S` with one more target. The lower bounds for fresh noise use `P_S(A) ≤ e^ε P_S'(A) + δ`. The lower bound for shared noise uses `P_S'(A) ≤ e^ε P_S(A) + δ`. "The direction from `P` to `Q`" means `Q(A) ≤ e^ε P(A) + δ`, as in `Indist` |
| The size of the target sets | fixed `n ≥ 1`; a guarantee for all sizes gives this one (`dp_of_dp_all_sizes`). The maximum of an empty set has no value |
| Output: all `m` scores, with one privacy budget | our reading of the claim. The paper has an observer of all scores (Section 3.1). It does not say "for each score", and it does not mention composition |
| Target sets | finite sets of different targets. Two different targets can have equal or almost equal embeddings |
| The set of possible targets is infinite | assumption of the theorems for all encoders, not of the theorems for two given sets. A target is a record, so two targets can be copies of one image. The paper has no condition for the added target |
| The encoder | any function into a real inner product space; it is public |
| The noise scale | any `σ > 0`; `printedSigma` is equation (32) |
| Replace one target | not the adjacency of the paper; used for the short example with shared noise and for the valid part |

## Limits

The bounds for `δ` are lower bounds. The file does not prove that they are the exact values. Numerical (not in Lean): for exactly equal
similarities of all targets, also of the added one, `12,800,000` pool images and `1000` against `1001` targets, the smallest `δ` for this pair
is approximately `0.88` for `ε = 1`, `0.82` for `ε = 2`, `0.54` for `ε = 5` and `0.11` for `ε = 10`. The two directions give the same rounded
values, and the values do not depend on `σ > 0`. They are not the values for all target sets. For `1000` against `1001` targets and
`ε = 5` or `ε = 10` the file has no numerical theorem for each encoder with fresh noise: the Chernoff bound is empty for each `a` (numerical,
not in Lean). The general step `pool_gap_sub` can still give a useful bound for a special similarity pattern. The bound `poolBound` uses
Chebyshev's inequality. It is empty if `(1 + e^ε) e² (n+1)² ≥ m` (`poolBound_nonpos`). The file does not treat the vector of all scores for
a public number of targets with fresh noise. It does not say which similarity pattern is the worst one.

## Earlier work

We did not find an earlier statement of these counterexamples for this mechanism, and we did not find a comment or an erratum. The pages of
OpenReview were not read. PARTLY KNOWN: the release of the *value* of a noisy maximum is different from the release of its *index*, and a
guarantee for the index is not a guarantee for the value. For Laplace noise and a fixed list of queries this is in arXiv 1805.10277
(Section 5.1, Algorithm 7) and in arXiv 2008.07485v2 (CheckDP, Appendix D.1). Here one more target also changes the number of the noisy
candidates. `oneScore_dp` follows easily from the known profile of the Gaussian mechanism (arXiv 1805.06530). The module
`DPLean/Selection/GaussianWinnerSup.lean` treats the release of the index for noisy counts, with different adjacency relations. It has
attained maxima in some cases and least upper bounds in other cases.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DPLean.NoisyMaxScores

variable {X T : Type*}

/-! ### The mechanisms -/

/-- The maximum over the targets `t ∈ S` of the noisy similarity `c t + z t`. Here `c t` is the similarity of the target `t` to one pool
image, and `z t` is the noise. For the empty set the value is `0`. The lower bounds for `δ` are for nonempty target sets. -/
noncomputable def noisyMax (S : Finset T) (c : T → ℝ) (z : S → ℝ) : ℝ := ⨆ t : S, (c t + z t)

/-- The law of the score of one pool image: `max_t (c t + N(0, σ²))`, with independent noise values. -/
noncomputable def oneScore (σ : ℝ≥0) (c : T → ℝ) (S : Finset T) : Measure ℝ :=
  (Measure.pi fun _ : S => gaussianReal 0 (σ ^ 2)).map (noisyMax S c)

/-- The release of all scores, reading A: a fresh noise value for each pair (pool image `x`, target `t`). `sim x t` is the similarity.
This is equation (31) of arXiv 2603.00811v1 with the noise that the text describes. -/
noncomputable def freshScores [Fintype X] (σ : ℝ≥0) (sim : X → T → ℝ) (S : Finset T) : Measure (X → ℝ) :=
  (Measure.pi fun _ : X => Measure.pi fun _ : S => gaussianReal 0 (σ ^ 2)).map
    fun z x => noisyMax S (sim x) (z x)

/-- The release of all scores, reading B: one noise value for each target `t`, the same for all pool images. This is equation (31) of
arXiv 2603.00811v1 with the index of the noise as printed. -/
noncomputable def sharedScores (σ : ℝ≥0) (sim : X → T → ℝ) (S : Finset T) : Measure (X → ℝ) :=
  (Measure.pi fun _ : S => gaussianReal 0 (σ ^ 2)).map fun z x => noisyMax S (sim x) z

/-- `S` has `n` targets, and `S'` is `S` with one more target. -/
def AddTarget (n : ℕ) (S S' : Finset T) : Prop := S.card = n ∧ ∃ t, ∃ h : t ∉ S, S' = Finset.cons t S h

/-- One target is added or removed. The smaller set has `n` targets. -/
def AddRemoveTarget (n : ℕ) (S S' : Finset T) : Prop := AddTarget n S S' ∨ AddTarget n S' S

/-- One target is replaced. The two sets have `n` targets: a common part and one more target in each set. These two targets can be equal. -/
def ReplaceTarget (n : ℕ) (S S' : Finset T) : Prop :=
  S.card = n ∧ ∃ R a b, ∃ (ha : a ∉ R) (hb : b ∉ R), S = Finset.cons a R ha ∧ S' = Finset.cons b R hb

/-- The printed noise scale, equation (32) of arXiv 2603.00811v1: `(2/ε) √(2 log(1.25/δ))`. -/
noncomputable def printedSigma (ε δ : ℝ) : ℝ≥0 := Real.toNNReal (2 / ε * √(2 * Real.log (1.25 / δ)))

/-- The lower bound for one score, `n` against `n + 1` targets: the largest value of `p^n - e^ε p^(n+1)` for `p ≥ 0`
(`pow_sub_le_oneScoreBound`). -/
noncomputable def oneScoreBound (n : ℕ) (ε : ℝ) : ℝ := 1 / (n + 1) * (n / ((n + 1) * Real.exp ε)) ^ n

/-- The lower bound for `m` scores, `n` against `n + 1` targets. -/
noncomputable def poolBound (m n : ℕ) (ε : ℝ) : ℝ := 1 - (1 + Real.exp ε) * Real.exp 2 * (n + 1) ^ 2 / m

/-! ### The law of the scores -/

/-- The noisy maximum is a measurable function of the noise. -/
@[fun_prop]
theorem measurable_noisyMax (S : Finset T) (c : T → ℝ) : Measurable (noisyMax S c) := by
  unfold noisyMax
  exact Measurable.iSup fun t => (measurable_pi_apply t).const_add _

/-- This law is a probability measure. -/
instance (σ : ℝ≥0) (c : T → ℝ) (S : Finset T) : IsProbabilityMeasure (oneScore σ c S) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_noisyMax S c).aemeasurable).2 inferInstance

/-- The maximum is at most `a` if and only if each noisy similarity is at most `a`. -/
theorem noisyMax_le_iff {S : Finset T} (hS : S.Nonempty) (c : T → ℝ) (z : S → ℝ) (a : ℝ) :
    noisyMax S c z ≤ a ↔ ∀ t : S, c t + z t ≤ a := by
  have := hS.to_subtype
  exact ciSup_le_iff (Set.finite_range _).bddAbove

/-- If `c - c' = d` for all targets, then the difference of the two maxima is `d`, for each value of the noise. -/
theorem noisyMax_shift {S : Finset T} (hS : S.Nonempty) {c c' : T → ℝ} {d : ℝ} (h : ∀ t ∈ S, c t - c' t = d) (z : S → ℝ) :
    noisyMax S c z - noisyMax S c' z = d := by
  have := hS.to_subtype
  have e : noisyMax S c z = noisyMax S c' z + d := by
    unfold noisyMax
    rw [ciSup_add (Set.finite_range _).bddAbove]
    exact iSup_congr fun t => by linarith [h t t.2]
  linarith

private theorem gaussian_Iic {σ : ℝ≥0} (hσ : 0 < σ) (u : ℝ) :
    gaussianReal 0 (σ ^ 2) (Iic (σ * u)) = ENNReal.ofReal (Phi u) := by
  have h : (gaussianReal 0 1).map (fun x => (σ : ℝ) * x) = gaussianReal 0 (σ ^ 2) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iic, Phi, ofReal_measureReal]
  congr 1
  ext x
  have : (0 : ℝ) < σ := hσ
  simp only [mem_preimage, mem_Iic]
  exact mul_le_mul_iff_right₀ this

/-- The distribution function of one score is a product over the targets. -/
theorem oneScore_Iic_eq (σ : ℝ≥0) (c : T → ℝ) {S : Finset T} (hS : S.Nonempty) (a : ℝ) :
    oneScore σ c S (Iic a) = ∏ t : S, gaussianReal 0 (σ ^ 2) (Iic (a - c t)) := by
  have e : noisyMax S c ⁻¹' Iic a = Set.univ.pi fun t : S => Iic (a - c t) := by
    ext z
    simp only [mem_preimage, mem_Iic, noisyMax_le_iff hS, Set.mem_univ_pi, le_sub_iff_add_le']
  rw [oneScore, Measure.map_apply (measurable_noisyMax S c) measurableSet_Iic, e, Measure.pi_pi]

/-- If all similarities are at most `s`, then `P(score ≤ s + σ u) ≥ Φ(u)^n`. -/
theorem le_oneScore_Iic {σ : ℝ≥0} (hσ : 0 < σ) {c : T → ℝ} {S : Finset T} (hS : S.Nonempty) {s : ℝ}
    (hc : ∀ t ∈ S, c t ≤ s) (u : ℝ) : Phi u ^ S.card ≤ (oneScore σ c S).real (Iic (s + σ * u)) := by
  have h : ENNReal.ofReal (Phi u) ^ S.card ≤ oneScore σ c S (Iic (s + σ * u)) := by
    rw [oneScore_Iic_eq σ c hS, ← Fintype.card_coe S, ← Finset.card_univ]
    refine Finset.pow_card_le_prod _ _ _ fun t _ => ?_
    rw [← gaussian_Iic hσ]
    exact measure_mono (Iic_subset_Iic.2 (by linarith [hc t t.2]))
  have h2 := ENNReal.toReal_mono (by finiteness) h
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Phi_pos u).le] at h2

/-- If all similarities are at least `s`, then `P(score ≤ s + σ u) ≤ Φ(u)^n`. -/
theorem oneScore_Iic_le {σ : ℝ≥0} (hσ : 0 < σ) {c : T → ℝ} {S : Finset T} (hS : S.Nonempty) {s : ℝ}
    (hc : ∀ t ∈ S, s ≤ c t) (u : ℝ) : (oneScore σ c S).real (Iic (s + σ * u)) ≤ Phi u ^ S.card := by
  have h : oneScore σ c S (Iic (s + σ * u)) ≤ ENNReal.ofReal (Phi u) ^ S.card := by
    rw [oneScore_Iic_eq σ c hS, ← Fintype.card_coe S, ← Finset.card_univ]
    refine Finset.prod_le_pow_card _ _ _ fun t _ => ?_
    rw [← gaussian_Iic hσ]
    exact measure_mono (Iic_subset_Iic.2 (by linarith [hc t t.2]))
  have h2 := ENNReal.toReal_mono (by finiteness) h
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Phi_pos u).le] at h2

/-- **The law of one score.** If all `n` similarities are `s`, then `P(score ≤ s + σ u) = Φ(u)^n`. -/
theorem oneScore_Iic {σ : ℝ≥0} (hσ : 0 < σ) {c : T → ℝ} {S : Finset T} (hS : S.Nonempty) {s : ℝ}
    (hc : ∀ t ∈ S, c t = s) (u : ℝ) :
    (oneScore σ c S).real (Iic (s + σ * u)) = Phi u ^ S.card :=
  le_antisymm (oneScore_Iic_le hσ hS (fun t ht => (hc t ht).ge) u)
    (le_oneScore_Iic hσ hS (fun t ht => (hc t ht).le) u)

section Fresh

variable [Fintype X]

/-- The release is the product of the laws of the single scores. So the scores of different pool images are independent. -/
theorem freshScores_eq_pi (σ : ℝ≥0) (sim : X → T → ℝ) (S : Finset T) :
    freshScores σ sim S = Measure.pi fun x => oneScore σ (sim x) S :=
  Measure.pi_map_pi fun x => (measurable_noisyMax S (sim x)).aemeasurable

/-- This law is a probability measure. -/
instance (σ : ℝ≥0) (sim : X → T → ℝ) (S : Finset T) : IsProbabilityMeasure (freshScores σ sim S) := by
  rw [freshScores_eq_pi]; infer_instance

/-- The scores of the pool images are independent random variables. -/
theorem iIndepFun_freshScores (σ : ℝ≥0) (sim : X → T → ℝ) (S : Finset T) :
    iIndepFun (fun (x : X) (y : X → ℝ) => y x) (freshScores σ sim S) := by
  rw [freshScores_eq_pi]
  exact iIndepFun_pi (X := fun _ => id) fun x => aemeasurable_id

/-- The law of one coordinate of the release is `oneScore`. -/
theorem freshScores_eval (σ : ℝ≥0) (sim : X → T → ℝ) (S : Finset T) (x : X) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (freshScores σ sim S).real {y | y x ∈ A} = (oneScore σ (sim x) S).real A := by
  rw [freshScores_eq_pi]
  exact (measurePreserving_eval (fun x => oneScore σ (sim x) S) x).measureReal_preimage hA.nullMeasurableSet

/-- The law of one score in the release. All `n` targets have the similarity `s` to `x`. Then the score is at most `s + σ u` with
probability `Φ(u)^n`. -/
theorem freshScores_real_Iic {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {S : Finset T} (hS : S.Nonempty) {x : X} {s : ℝ}
    (hs : ∀ t ∈ S, sim x t = s) (u : ℝ) : (freshScores σ sim S).real {y | y x ≤ s + σ * u} = Phi u ^ S.card :=
  (freshScores_eval σ sim S x measurableSet_Iic).trans (oneScore_Iic hσ hS hs u)

end Fresh

/-! ### Lower bounds for `δ` from one event -/

/-- If the pair is `(ε, δ)`-close, then `Q(A) - e^ε P(A) ≤ δ` for each event `A`. -/
theorem gap_le_delta {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {ε δ : ℝ} (hδ : 0 ≤ δ) (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) P Q) {A : Set Ω} (hA : MeasurableSet A) :
    Q.real A - Real.exp ε * P.real A ≤ δ := by
  have h2 := ENNReal.toReal_mono (by finiteness) (indist_approx_iff.1 h A hA)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hδ] at h2
  change Q.real A ≤ Real.exp ε * P.real A + δ at h2
  linarith

/-- The relation "one target is added or removed" is symmetric. -/
theorem AddRemoveTarget.symm {n : ℕ} {S S' : Finset T} (h : AddRemoveTarget n S S') : AddRemoveTarget n S' S := Or.symm h

/-- A guarantee for target sets of all sizes gives the guarantee for each size `n ≥ 1`. So the lower bounds for a fixed `n` are also lower bounds
for a guarantee for all sizes. -/
theorem dp_of_dp_all_sizes {Ω : Type*} [MeasurableSpace Ω] {c : Curve} {M : Finset T → Measure Ω}
    (h : DP (fun S S' => ∃ n, 1 ≤ n ∧ AddRemoveTarget n S S') c M) {n : ℕ} (hn : 1 ≤ n) : DP (AddRemoveTarget n) c M :=
  h.mono_adj fun _ _ h' => ⟨n, hn, h'⟩

/-- The larger set has `n + 1` targets. -/
theorem AddTarget.card {n : ℕ} {S S' : Finset T} (h : AddTarget n S S') : S'.card = n + 1 := by
  obtain ⟨h1, t, ht, rfl⟩ := h
  rw [Finset.card_cons, h1]

/-- One target against two targets: the bound is `e^(-ε)/4`. -/
theorem oneScoreBound_one (ε : ℝ) : oneScoreBound 1 ε = Real.exp (-ε) / 4 := by
  rw [oneScoreBound, Real.exp_neg]
  have := Real.exp_pos ε
  field_simp
  norm_num

private theorem exists_Phi_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ∃ u, Phi u = p := ⟨probit p, Phi_probit h0 h1⟩

/-- `oneScoreBound n ε` is the value of `p^n - e^ε p^(n+1)` at a value `p = Φ(u)` of the normal CDF. -/
private theorem optimal_p {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ u, Phi u ^ n - Real.exp ε * Phi u ^ (n + 1) = oneScoreBound n ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 1 ≤ Real.exp ε := Real.one_le_exp hε
  obtain ⟨u, hu⟩ := exists_Phi_eq (p := n / ((n + 1) * Real.exp ε)) (by positivity)
    (by rw [div_lt_one (by positivity)]; nlinarith)
  refine ⟨u, ?_⟩
  rw [oneScoreBound, ← hu, pow_succ]
  have : Real.exp ε * Phi u = n / (n + 1) := by rw [hu]; field_simp
  calc _ = Phi u ^ n * (1 - Real.exp ε * Phi u) := by ring
    _ = _ := by rw [this]; field_simp; ring

/-- `oneScoreBound n ε` is the largest value of `p^n - e^ε p^(n+1)` for `p ≥ 0`. -/
theorem pow_sub_le_oneScoreBound {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    p ^ n - Real.exp ε * p ^ (n + 1) ≤ oneScoreBound n ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_pos ε
  rcases hp.eq_or_lt with rfl | hp
  · rw [zero_pow (by omega), zero_pow (by omega), oneScoreBound]
    simp only [mul_zero, sub_zero]
    positivity
  set q : ℝ := n / ((n + 1) * Real.exp ε) with hq
  have hq0 : 0 < q := by positivity
  -- Bernoulli's inequality for `q / p`
  have hb := one_add_mul_sub_le_pow (a := q / p) (by have : 0 < q / p := by positivity
                                                     linarith) (n + 1)
  have hb2 := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ p ^ (n + 1))
  rw [← mul_pow, div_mul_cancel₀ _ hp.ne'] at hb2
  have e1 : (1 + ((n + 1 : ℕ) : ℝ) * (q / p - 1)) * p ^ (n + 1) = (n + 1) * q * p ^ n - n * p ^ (n + 1) := by
    push_cast
    field_simp
    ring
  have e2 : (n : ℝ) = (n + 1) * q * Real.exp ε := by rw [hq]; field_simp
  rw [e1] at hb2
  have e3 : (n + 1) * q * (p ^ n - Real.exp ε * p ^ (n + 1)) ≤ (n + 1) * q * oneScoreBound n ε := by
    have e4 : (n + 1) * q * oneScoreBound n ε = q ^ (n + 1) := by
      rw [oneScoreBound, ← hq, pow_succ]; field_simp
    have e5 : (n + 1) * q * (p ^ n - Real.exp ε * p ^ (n + 1)) = (n + 1) * q * p ^ n - n * p ^ (n + 1) := by
      calc _ = (n + 1) * q * p ^ n - ((n + 1) * q * Real.exp ε) * p ^ (n + 1) := by ring
        _ = _ := by rw [← e2]
    rw [e4, e5]
    exact hb2
  exact le_of_mul_le_mul_left e3 (by positivity)

private theorem exp_ten_lt : Real.exp 10 < 25000 := by
  have e : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc _ < (2.7182818286 : ℝ) ^ 10 := by gcongr; exact Real.exp_one_lt_d9
    _ < _ := by norm_num

private theorem exp_two_lt : Real.exp 2 < 7.3891 := by
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc _ < (2.7182818286 : ℝ) ^ 2 := by gcongr; exact Real.exp_one_lt_d9
    _ < _ := by norm_num

section OneScore

variable [Fintype X]

/-- **One score, two given target sets.** `S` has `n ≥ 1` targets and `S'` has one more. For one pool image `x`, the targets of `S` have a
similarity of at most `s`, and the targets of `S'` have a similarity of at least `s`. If the laws of the release satisfy
`P_S(A) ≤ e^ε P_S'(A) + δ` for each event `A`, then `δ ≥ (1/(n+1)) (n/((n+1) e^ε))^n`. The noise scale is not in the bound.
`S` is a part of `S'`, so the targets of `S` have exactly the similarity `s`. -/
theorem oneScoreBound_le_of_indist {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {n : ℕ} (hn : 1 ≤ n) {S S' : Finset T}
    (hS : AddTarget n S S') {x : X} {s : ℝ} (h1 : ∀ t ∈ S, sim x t ≤ s) (h2 : ∀ t ∈ S', s ≤ sim x t) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim S') (freshScores σ sim S)) :
    oneScoreBound n ε ≤ δ := by
  obtain ⟨u, hu⟩ := optimal_p hn hε
  have hc := hS.card
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS.1]; omega)
  have hne' : S'.Nonempty := Finset.card_pos.1 (by omega)
  have hg := gap_le_delta hδ h (A := {y | y x ∈ Iic (s + σ * u)}) (measurableSet_Iic.preimage (measurable_pi_apply x))
  rw [freshScores_eval _ _ _ _ measurableSet_Iic, freshScores_eval _ _ _ _ measurableSet_Iic] at hg
  have a1 := le_oneScore_Iic hσ hne h1 u
  have a2 := oneScore_Iic_le hσ hne' h2 u
  rw [hS.1] at a1
  rw [hc] at a2
  have := mul_le_mul_of_nonneg_left a2 (Real.exp_pos ε).le
  linarith

/-- **One target against two targets.** For each nonempty pool, each similarity function, each `σ > 0` and each `ε ≥ 0`: if the release is
`(ε, δ)`-DP, then `δ ≥ e^(-ε)/4`. There is no assumption about the similarities. -/
theorem quarter_exp_le_delta [Nonempty X] [Nontrivial T] {σ : ℝ≥0} (hσ : 0 < σ) (sim : X → T → ℝ) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (h : DP (AddRemoveTarget 1) (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim)) :
    Real.exp (-ε) / 4 ≤ δ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have key : ∀ a b : T, a ≠ b → sim x a ≤ sim x b → Real.exp (-ε) / 4 ≤ δ := by
    intro a b hab hle
    have hA : AddTarget 1 {a} (Finset.cons b {a} (by simpa using hab.symm)) := ⟨by simp, b, _, rfl⟩
    rw [← oneScoreBound_one]
    refine oneScoreBound_le_of_indist hσ le_rfl hA (x := x) (s := sim x a) ?_ ?_ hε hδ (h (Or.inr hA))
    · simp
    · simp [hle]
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  rcases le_total (sim x a) (sim x b) with h1 | h1
  · exact key a b hab h1
  · exact key b a hab.symm h1

/-- One target against two targets: the printed `δ = 10⁻⁵` is not valid for any `ε` in `[0, 10]` and any noise scale. This is for each
nonempty pool and each similarity function. -/
theorem not_dp_one_two [Nonempty X] [Nontrivial T] {σ : ℝ≥0} (hσ : 0 < σ) (sim : X → T → ℝ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 10) :
    ¬ DP (AddRemoveTarget 1) (Curve.approx ε (ENNReal.ofReal (1 / 100000))) (freshScores σ sim) := by
  intro h
  have h2 := quarter_exp_le_delta hσ sim h0 (by norm_num) h
  have h3 : Real.exp (-10) ≤ Real.exp (-ε) := Real.exp_le_exp.2 (by linarith)
  have h5 : 1 / 25000 < Real.exp (-10) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos _) exp_ten_lt
  linarith

end OneScore

/-! ### The pool bound: Chebyshev's inequality for the number of small scores -/

section Pool

variable [Fintype X]

/-- The number of pool images `x` with a score of at most `θ x`. -/
noncomputable def smallCount (θ : X → ℝ) (y : X → ℝ) : ℝ := ∑ x, (Iic (θ x)).indicator (fun _ => (1 : ℝ)) (y x)

private theorem measurable_smallCount (θ : X → ℝ) : Measurable (smallCount θ) := by
  unfold smallCount
  exact Finset.measurable_sum _ fun x _ => (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply x)

/-- Chebyshev's inequality for independent scores: the variance of the number of small scores is at most `m/4`. -/
theorem smallCount_chebyshev (ν : X → Measure ℝ) [∀ x, IsProbabilityMeasure (ν x)] (θ : X → ℝ) {h : ℝ} (hh : 0 < h) :
    (Measure.pi ν).real {y | h ≤ |smallCount θ y - ∑ x, (ν x).real (Iic (θ x))|} ≤ Fintype.card X / (4 * h ^ 2) := by
  set f : X → ℝ → ℝ := fun x => (Iic (θ x)).indicator (fun _ => (1 : ℝ)) with hf
  have hfm : ∀ x, Measurable (f x) := fun x => measurable_const.indicator measurableSet_Iic
  have hfb : ∀ x v, f x v ∈ Icc (0 : ℝ) 1 := fun x v => by
    simp only [hf, indicator_apply]; split_ifs <;> simp
  have hL : ∀ x, MemLp (f x) 2 (ν x) := fun x =>
    memLp_of_bounded (ae_of_all _ (hfb x)) (hfm x).aestronglyMeasurable 2
  have hL' : ∀ x, MemLp (fun y : X → ℝ => f x (y x)) 2 (Measure.pi ν) := fun x =>
    (hL x).comp_measurePreserving (measurePreserving_eval ν x)
  have hv : Var[∑ x, fun y : X → ℝ => f x (y x); Measure.pi ν] ≤ Fintype.card X / 4 := by
    rw [variance_sum_pi hL]
    calc _ ≤ ∑ _x : X, (1 / 4 : ℝ) := Finset.sum_le_sum fun x _ => by
          have := variance_le_sq_of_bounded (ae_of_all (ν x) (hfb x)) (hfm x).aemeasurable
          norm_num at this ⊢
          exact this
      _ = _ := by simp; ring
  have hm : ∫ y, (∑ x, fun y : X → ℝ => f x (y x)) y ∂(Measure.pi ν) = ∑ x, (ν x).real (Iic (θ x)) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hL' i).integrable (by norm_num)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← integral_map (φ := fun y : X → ℝ => y x) (measurable_pi_apply x).aemeasurable
      (hfm x).aestronglyMeasurable, (measurePreserving_eval ν x).map_eq, integral_indicator_const _ measurableSet_Iic]
    simp
  have h1 := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => hL' i) hh
  rw [hm] at h1
  have h2 := ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) h1
  have e : {y : X → ℝ | h ≤ |smallCount θ y - ∑ x, (ν x).real (Iic (θ x))|} =
      {y | h ≤ |(∑ x, fun y : X → ℝ => f x (y x)) y - ∑ x, (ν x).real (Iic (θ x))|} := by
    ext y; simp [smallCount, hf]
  rw [e]
  refine h2.trans ?_
  calc _ ≤ (Fintype.card X / 4 : ℝ) / h ^ 2 := by gcongr
    _ = _ := by ring

/-- **The Chebyshev step, a gap for each image.** For each pool image, the probability of a small score for
`S` is larger than the probability for `S'` by at least `g > 0`. If `P_S(A) ≤ e^ε P_S'(A) + δ` for each event `A`, then `δ ≥ 1 - (1 + e^ε)/(m g²)`. -/
theorem pool_gap_sub [Nonempty X] {σ : ℝ≥0} (sim : X → T → ℝ) (S S' : Finset T) (θ : X → ℝ) {g : ℝ} (hg0 : 0 < g)
    (h1 : ∀ x, g ≤ (oneScore σ (sim x) S).real (Iic (θ x)) - (oneScore σ (sim x) S').real (Iic (θ x))) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim S') (freshScores σ sim S)) :
    1 - (1 + Real.exp ε) * (1 / (Fintype.card X * g ^ 2)) ≤ δ := by
  set m : ℝ := (Fintype.card X : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast Fintype.card_pos
  set a : ℝ := ∑ x, (oneScore σ (sim x) S).real (Iic (θ x)) with ha
  set b : ℝ := ∑ x, (oneScore σ (sim x) S').real (Iic (θ x)) with hb
  have hab : m * g ≤ a - b := by
    rw [ha, hb, ← Finset.sum_sub_distrib]
    calc m * g = ∑ _x : X, g := by simp [hm]
      _ ≤ _ := Finset.sum_le_sum fun x _ => h1 x
  set r : ℝ := m * g / 2 with hr
  have hr0 : 0 < r := by positivity
  set c : ℝ := (a + b) / 2 with hc
  have hB : m / (4 * r ^ 2) = 1 / (m * g ^ 2) := by rw [hr]; field_simp; ring
  have hE : MeasurableSet {y : X → ℝ | c ≤ smallCount θ y} := measurable_smallCount θ measurableSet_Ici
  have hg := gap_le_delta hδ h hE
  have b1 : (freshScores σ sim S).real {y | c ≤ smallCount θ y}ᶜ ≤ 1 / (m * g ^ 2) := by
    rw [← hB, freshScores_eq_pi]
    refine (measureReal_mono ?_).trans (smallCount_chebyshev (fun x => oneScore σ (sim x) S) θ hr0)
    intro y hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hy ⊢
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    rw [← ha, hr]; rw [hc] at hy; linarith
  have b2 : (freshScores σ sim S').real {y | c ≤ smallCount θ y} ≤ 1 / (m * g ^ 2) := by
    rw [← hB, freshScores_eq_pi]
    refine (measureReal_mono ?_).trans (smallCount_chebyshev (fun x => oneScore σ (sim x) S') θ hr0)
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    refine le_trans ?_ (le_abs_self _)
    rw [← hb, hr]; rw [hc] at hy; linarith
  rw [probReal_compl_eq_one_sub hE] at b1
  have := mul_le_mul_of_nonneg_left b2 (Real.exp_pos ε).le
  linarith

/-- **The Chebyshev step, the same gap for all images.** For each pool image, a score is small with probability at least `q` for `S` and at most
`q' < q` for `S'`. If the release is `(ε, δ)`-close, then `δ ≥ 1 - (1 + e^ε)/(m (q - q')²)`. -/
theorem pool_gap [Nonempty X] {σ : ℝ≥0} (sim : X → T → ℝ) (S S' : Finset T) (θ : X → ℝ) {q q' : ℝ} (hq : q' < q)
    (h1 : ∀ x, q ≤ (oneScore σ (sim x) S).real (Iic (θ x)))
    (h2 : ∀ x, (oneScore σ (sim x) S').real (Iic (θ x)) ≤ q') {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim S') (freshScores σ sim S)) :
    1 - (1 + Real.exp ε) * (1 / (Fintype.card X * (q - q') ^ 2)) ≤ δ :=
  pool_gap_sub sim S S' θ (sub_pos.2 hq) (fun x => by linarith [h1 x, h2 x]) hδ h

/-- The pool bound uses Chebyshev's inequality. It is empty if `m ≤ (1 + e^ε) e² (n+1)²`. -/
theorem poolBound_nonpos {m n : ℕ} {ε : ℝ} (hm : 0 < m) (h : (m : ℝ) ≤ (1 + Real.exp ε) * Real.exp 2 * (n + 1) ^ 2) :
    poolBound m n ε ≤ 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [poolBound, sub_nonpos, le_div_iff₀ hm', one_mul]
  exact h

/-- The elementary estimate for `p = n/(n+1)`: `(1 + 1/n)^n ≤ e` gives `poolBound` from the Chebyshev step. -/
theorem poolBound_le {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (ε : ℝ) :
    poolBound m n ε ≤ 1 - (1 + Real.exp ε) *
      (1 / (m * (((n : ℝ) / (n + 1)) ^ n - ((n : ℝ) / (n + 1)) ^ (n + 1)) ^ 2)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set p : ℝ := (n : ℝ) / (n + 1) with hp
  have hp0 : 0 < p := by positivity
  have h1 : p ^ n - p ^ (n + 1) = p ^ n / (n + 1) := by
    rw [pow_succ]
    have : 1 - p = 1 / (n + 1) := by rw [hp]; field_simp; ring
    calc _ = p ^ n * (1 - p) := by ring
      _ = _ := by rw [this]; ring
  have h2 : (p ^ n)⁻¹ ≤ Real.exp 1 := by
    have : p⁻¹ = 1 / n + 1 := by rw [hp]; field_simp; ring
    rw [← inv_pow, this]
    calc _ ≤ Real.exp (1 / n) ^ n := by gcongr; exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h3 : 1 / (m * (p ^ n / (n + 1)) ^ 2) ≤ Real.exp 2 * (n + 1) ^ 2 / m := by
    have e1 : 1 / (m * (p ^ n / (n + 1)) ^ 2) = ((p ^ n)⁻¹) ^ 2 * (n + 1) ^ 2 / m := by field_simp
    have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e1, e2]
    gcongr
  rw [h1, poolBound]
  have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + Real.exp ε)
  calc _ = 1 - (1 + Real.exp ε) * (Real.exp 2 * (n + 1) ^ 2 / m) := by ring
    _ ≤ _ := by linarith

/-- **The pool, two given target sets.** `S` has `n ≥ 1` targets and `S'` has one more. For each pool image `x`, the targets of `S` have a
similarity of at most `s x`, and the targets of `S'` have a similarity of at least `s x`. If the laws of the `m` scores satisfy
`P_S(A) ≤ e^ε P_S'(A) + δ` for each event `A`, then `δ ≥ 1 - (1 + e^ε) e² (n+1)²/m`. The noise scale is not in the bound. `S` is a part of `S'`, so the targets
of `S` have exactly the similarity `s x`. -/
theorem poolBound_le_of_indist [Nonempty X] {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {S S' : Finset T} (hS : AddTarget n S S') {s : X → ℝ} (h1 : ∀ x, ∀ t ∈ S, sim x t ≤ s x)
    (h2 : ∀ x, ∀ t ∈ S', s x ≤ sim x t) {ε δ : ℝ}
    (hδ : 0 ≤ δ) (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim S') (freshScores σ sim S)) :
    poolBound (Fintype.card X) n ε ≤ δ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨u, hu⟩ := exists_Phi_eq (p := (n : ℝ) / (n + 1)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have hc := hS.card
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS.1]; omega)
  have hne' : S'.Nonempty := Finset.card_pos.1 (by omega)
  refine (poolBound_le Fintype.card_pos hn ε).trans ?_
  refine pool_gap sim S S' (fun x => s x + σ * u) ?_ (fun x => ?_) (fun x => ?_) hδ h
  · exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by rw [div_lt_one (by positivity)]; linarith) (Nat.lt_succ_self n)
  · rw [← hu, ← hS.1]; exact le_oneScore_Iic hσ hne (h1 x) u
  · rw [← hu, ← hc]; exact oneScore_Iic_le hσ hne' (h2 x) u

/-! ### Each pair of target sets -/

/-- **Each target set and each added target.** `S` is any set of `n ≥ 1` targets and `S'` has any additional target. For all possible targets (not only those of `S'`), two similarities to the
same pool image differ by at most `w`. If the laws of the `m` scores satisfy `P_S(A) ≤ e^ε P_S'(A) + δ` for each event `A`, then for each real `u`,
`δ ≥ 1 - (1 + e^ε)/(m g²)` with `g = Φ(u)^n (1 - Φ(u + w/σ))`. This bound depends on the noise scale. -/
theorem allTargets_le_of_indist [Nonempty X] {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {w : ℝ}
    (hw : ∀ x t t', sim x t - sim x t' ≤ w) {n : ℕ} (hn : 1 ≤ n) {S S' : Finset T} (hS : AddTarget n S S') (u : ℝ)
    {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim S') (freshScores σ sim S)) :
    1 - (1 + Real.exp ε) * (1 / (Fintype.card X * (Phi u ^ n * (1 - Phi (u + w / σ))) ^ 2)) ≤ δ := by
  obtain ⟨hcard, b, hb, rfl⟩ := hS
  have hσ' : (0 : ℝ) < σ := hσ
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  refine pool_gap_sub sim S _ (fun x => S.sup' hne (sim x) + σ * u) ?_ (fun x => ?_) hδ h
  · have := Phi_lt_one (u + w / σ)
    have := Phi_pos u
    have : 0 < 1 - Phi (u + w / σ) := by linarith
    positivity
  · set M := S.sup' hne (sim x) with hM
    have a1 : Phi u ^ n ≤ (oneScore σ (sim x) S).real (Iic (M + σ * u)) := by
      rw [← hcard]; exact le_oneScore_Iic hσ hne (fun t ht => Finset.le_sup' (sim x) ht) u
    obtain ⟨t0, ht0, ht0'⟩ := Finset.exists_mem_eq_sup' hne (sim x)
    have a2 : (oneScore σ (sim x) (Finset.cons b S hb)).real (Iic (M + σ * u)) ≤
        Phi (u + w / σ) * (oneScore σ (sim x) S).real (Iic (M + σ * u)) := by
      have e : oneScore σ (sim x) (Finset.cons b S hb) (Iic (M + σ * u)) =
          gaussianReal 0 (σ ^ 2) (Iic (M + σ * u - sim x b)) * oneScore σ (sim x) S (Iic (M + σ * u)) := by
        rw [oneScore_Iic_eq σ _ (Finset.cons_nonempty hb), oneScore_Iic_eq σ _ hne,
          Finset.prod_coe_sort (Finset.cons b S hb) (fun i => gaussianReal 0 (σ ^ 2) (Iic (M + σ * u - sim x i))),
          Finset.prod_cons, Finset.prod_coe_sort S (fun i => gaussianReal 0 (σ ^ 2) (Iic (M + σ * u - sim x i)))]
      have e2 : gaussianReal 0 (σ ^ 2) (Iic (M + σ * u - sim x b)) ≤ ENNReal.ofReal (Phi (u + w / σ)) := by
        rw [← gaussian_Iic hσ]
        refine measure_mono (Iic_subset_Iic.2 ?_)
        have := hw x t0 b
        rw [hM, ht0']
        have : (σ : ℝ) * (u + w / σ) = σ * u + w := by field_simp
        linarith
      rw [Measure.real, e, ENNReal.toReal_mul]
      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      have := ENNReal.toReal_mono (by finiteness) e2
      rwa [ENNReal.toReal_ofReal (Phi_pos _).le] at this
    have h1 := Phi_lt_one (u + w / σ)
    have := mul_le_mul_of_nonneg_right a1 (by linarith : 0 ≤ 1 - Phi (u + w / σ))
    nlinarith

/-! ### Each pool and each bounded similarity function -/

/-- **Almost equal targets exist.** The pool is finite, the similarities are bounded, and the set of possible targets is infinite. Then for each
`τ > 0` and each `n` there are `n + 1` different targets whose similarities to each pool image differ by at most `τ` (pigeonhole). -/
theorem exists_close_targets [Infinite T] {sim : X → T → ℝ} {B : ℝ} (hB : ∀ x t, |sim x t| ≤ B) {τ : ℝ} (hτ : 0 < τ)
    (n : ℕ) : ∃ S S' : Finset T, AddTarget n S S' ∧ ∃ s : X → ℝ, ∀ x, ∀ t ∈ S', s x ≤ sim x t ∧ sim x t ≤ s x + τ := by
  classical
  have hmem : ∀ x t, ⌊sim x t / τ⌋ ∈ Finset.Icc ⌊-B / τ⌋ ⌊B / τ⌋ := fun x t => by
    have := abs_le.1 (hB x t)
    rw [Finset.mem_Icc]
    exact ⟨Int.floor_mono (by gcongr; exact this.1), Int.floor_mono (by gcongr; exact this.2)⟩
  let F : T → X → Finset.Icc ⌊-B / τ⌋ ⌊B / τ⌋ := fun t x => ⟨_, hmem x t⟩
  obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber F
  obtain ⟨S', hS', hc⟩ := (Set.infinite_coe_iff.1 hk).exists_subset_card_eq (n + 1)
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < S'.card)
  refine ⟨S'.erase t, S', ⟨by rw [Finset.card_erase_of_mem ht, hc]; rfl, t, by simp, ?_⟩, fun x => (k x : ℤ) * τ, ?_⟩
  · rw [Finset.cons_eq_insert, Finset.insert_erase ht]
  · intro x v hv
    have h1 : ⌊sim x v / τ⌋ = (k x : ℤ) := congrArg Subtype.val (congrFun (hS' hv : F v = k) x)
    beta_reduce
    rw [← h1]
    have h2 := Int.floor_le (sim x v / τ)
    have h3 := Int.lt_floor_add_one (sim x v / τ)
    rw [le_div_iff₀ hτ] at h2
    rw [div_lt_iff₀ hτ] at h3
    exact ⟨h2, by linarith⟩

open Filter Topology in
private theorem tendsto_shift (u : ℝ) (n : ℕ) : Tendsto (fun κ => Phi (u - κ) ^ n) (𝓝[>] 0) (𝓝 (Phi u ^ n)) := by
  have h : Continuous fun κ => Phi (u - κ) ^ n := (continuous_Phi.comp (by fun_prop)).pow n
  have := h.tendsto 0
  rw [sub_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **`n` against `n + 1` targets, one score.** For each nonempty pool, each bounded similarity function on an infinite set of possible targets,
each `σ > 0` and each `ε ≥ 0`: if the release is `(ε, δ)`-DP, then `δ ≥ (1/(n+1)) (n/((n+1) e^ε))^n`. -/
theorem oneScoreBound_le_delta [Nonempty X] [Infinite T] {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {B : ℝ}
    (hB : ∀ x t, |sim x t| ≤ B) {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : DP (AddRemoveTarget n) (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim)) : oneScoreBound n ε ≤ δ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hσ' : (0 : ℝ) < σ := hσ
  obtain ⟨u, hu⟩ := optimal_p hn hε
  rw [← hu]
  refine le_of_tendsto ((tendsto_shift u n).sub_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  obtain ⟨S, S', hS, s, hs⟩ := exists_close_targets hB (mul_pos hσ' hκ) n
  have hc := hS.card
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS.1]; omega)
  have hne' : S'.Nonempty := Finset.card_pos.1 (by omega)
  have hsub : S ⊆ S' := by obtain ⟨-, t, ht, rfl⟩ := hS; exact Finset.subset_cons ht
  have hg := gap_le_delta hδ (h (Or.inr hS)) (A := {y | y x ∈ Iic (s x + σ * u)})
    (measurableSet_Iic.preimage (measurable_pi_apply x))
  rw [freshScores_eval _ _ _ _ measurableSet_Iic, freshScores_eval _ _ _ _ measurableSet_Iic] at hg
  have a1 := le_oneScore_Iic hσ hne (fun t ht => (hs x t (hsub ht)).2) (u - κ)
  have a2 := oneScore_Iic_le hσ hne' (fun t ht => (hs x t ht).1) u
  rw [hS.1, show s x + σ * κ + σ * (u - κ) = s x + σ * u by ring] at a1
  rw [hc] at a2
  have := mul_le_mul_of_nonneg_left a2 (Real.exp_pos ε).le
  linarith

open Filter Topology in
/-- **The pool bound.** For each pool of `m ≥ 1` images, each bounded similarity function on an infinite set of possible targets, each `n ≥ 1`,
each `σ > 0` and each `ε`: if the release of the `m` scores is `(ε, δ)`-DP for `n` against `n + 1` targets, then
`δ ≥ 1 - (1 + e^ε) e² (n+1)²/m`. -/
theorem poolBound_le_delta [Nonempty X] [Infinite T] {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {B : ℝ}
    (hB : ∀ x t, |sim x t| ≤ B) {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : DP (AddRemoveTarget n) (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim)) :
    poolBound (Fintype.card X) n ε ≤ δ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ' : (0 : ℝ) < σ := hσ
  obtain ⟨u, hu⟩ := exists_Phi_eq (p := (n : ℝ) / (n + 1)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  refine (poolBound_le Fintype.card_pos hn ε).trans ?_
  rw [← hu]
  have hlt : Phi u ^ (n + 1) < Phi u ^ n := pow_lt_pow_right_of_lt_one₀ (Phi_pos u) (Phi_lt_one u) (Nat.lt_succ_self n)
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hT : Tendsto (fun κ => 1 - (1 + Real.exp ε) *
      (1 / (Fintype.card X * (Phi (u - κ) ^ n - Phi u ^ (n + 1)) ^ 2))) (𝓝[>] 0)
      (𝓝 (1 - (1 + Real.exp ε) * (1 / (Fintype.card X * (Phi u ^ n - Phi u ^ (n + 1)) ^ 2)))) := by
    refine tendsto_const_nhds.sub (Tendsto.const_mul _ (tendsto_const_nhds.div (Tendsto.const_mul _ ?_) ?_))
    · exact ((tendsto_shift u n).sub_const _).pow 2
    · have := sub_pos.2 hlt
      positivity
  refine le_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin, (tendsto_shift u n).eventually_const_lt hlt] with κ hκ hq
  obtain ⟨S, S', hS, s, hs⟩ := exists_close_targets hB (mul_pos hσ' hκ) n
  have hc := hS.card
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS.1]; omega)
  have hne' : S'.Nonempty := Finset.card_pos.1 (by omega)
  have hsub : S ⊆ S' := by obtain ⟨-, t, ht, rfl⟩ := hS; exact Finset.subset_cons ht
  refine pool_gap sim S S' (fun x => s x + σ * u) hq (fun x => ?_) (fun x => ?_) hδ (h (Or.inr hS))
  · have a1 := le_oneScore_Iic hσ hne (fun t ht => (hs x t (hsub ht)).2) (u - κ)
    rwa [hS.1, show s x + σ * κ + σ * (u - κ) = s x + σ * u by ring] at a1
  · rw [← hc]; exact oneScore_Iic_le hσ hne' (fun t ht => (hs x t ht).1) u

end Pool

/-! ### The Chernoff bound for the sum of the logarithmic scores -/

section Chernoff

/-- The Chernoff lower bound for `m` scores, `n` against `n + 1` targets: `1 - (a e^(1-a))^m - e^ε (b e^(1-b))^m` with `b = (n+1) a/n`. The number
`a` is free in `(n/(n+1), 1)`. -/
noncomputable def chernoffBound (m n : ℕ) (a ε : ℝ) : ℝ :=
  1 - (a * Real.exp (1 - a)) ^ m - Real.exp ε * ((n + 1) / n * a * Real.exp (1 - (n + 1) / n * a)) ^ m

/-- The logarithmic score `-log Φ((y - s)/σ)`. It is large if the score `y` is small. -/
noncomputable def logScore (σ : ℝ≥0) (s y : ℝ) : ℝ := -Real.log (Phi ((y - s) / σ))

private theorem measurable_logScore (σ : ℝ≥0) (s : ℝ) : Measurable (logScore σ s) := by
  unfold logScore
  exact (Real.measurable_log.comp (continuous_Phi.measurable.comp (by fun_prop))).neg

private theorem exp_mul_logScore (σ : ℝ≥0) (s y t : ℝ) :
    Real.exp (t * logScore σ s y) = Phi ((y - s) / σ) ^ (-t) := by
  rw [Real.rpow_def_of_pos (Phi_pos _), logScore]
  congr 1
  ring

/-- **The uniform law.** If all `n ≥ 1` similarities are `s`, then `Φ((score - s)/σ)^n` has the uniform law on `(0, 1]`. -/
theorem map_Phi_pow_oneScore {σ : ℝ≥0} (hσ : 0 < σ) {c : T → ℝ} {S : Finset T} (hS : S.Nonempty) {s : ℝ}
    (hc : ∀ t ∈ S, c t = s) :
    (oneScore σ c S).map (fun y => Phi ((y - s) / σ) ^ S.card) = volume.restrict (Ioc (0 : ℝ) 1) := by
  have hσ' : (0 : ℝ) < σ := hσ
  have hcard : S.card ≠ 0 := (Finset.card_pos.2 hS).ne'
  have hm : Measurable fun y : ℝ => Phi ((y - s) / σ) ^ S.card :=
    (continuous_Phi.measurable.comp (by fun_prop)).pow_const _
  have := (Measure.isProbabilityMeasure_map_iff (μ := oneScore σ c S) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun w => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt w 0 with h0 | h0
  · have e1 : (fun y : ℝ => Phi ((y - s) / σ) ^ S.card) ⁻¹' Iic w = ∅ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact h0.trans_lt (pow_pos (Phi_pos _) _)
    have e2 : Iic w ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      linarith
    rw [e1, e2, measure_empty, measure_empty]
  rcases lt_or_ge w 1 with h1 | h1
  · obtain ⟨u, hu⟩ := exists_Phi_eq (p := w ^ ((S.card : ℝ)⁻¹)) (by positivity)
      (Real.rpow_lt_one h0.le h1 (by positivity))
    have hu' : Phi u ^ S.card = w := by rw [hu, Real.rpow_inv_natCast_pow h0.le hcard]
    have e1 : (fun y : ℝ => Phi ((y - s) / σ) ^ S.card) ⁻¹' Iic w = Iic (s + σ * u) := by
      ext y
      simp only [mem_preimage, mem_Iic]
      rw [← hu', pow_le_pow_iff_left₀ (Phi_pos _).le (Phi_pos _).le hcard, Phi_strictMono.le_iff_le,
        div_le_iff₀ hσ']
      constructor <;> intro h <;> linarith
    have e2 : Iic w ∩ Ioc (0 : ℝ) 1 = Ioc 0 w := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h2, h3, -⟩; exact ⟨h3, h2⟩
      · rintro ⟨h2, h3⟩; exact ⟨h3, h2, h3.trans h1.le⟩
    rw [e1, e2, Real.volume_Ioc, sub_zero, ← hu', ← oneScore_Iic hσ hS hc u, ofReal_measureReal]
  · have e1 : (fun y : ℝ => Phi ((y - s) / σ) ^ S.card) ⁻¹' Iic w = univ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le).trans h1
    have e2 : Iic w ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
      rintro ⟨-, h3⟩
      exact h3.trans h1
    rw [e1, e2, measure_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- **The moment generating function of one logarithmic score.** If all `n` similarities are `s`, then it is `n/(n - t)` for `t < n`. This is the
formula of the exponential law with the rate `n` (the exponential law itself is not in Lean here). -/
theorem mgf_logScore {σ : ℝ≥0} (hσ : 0 < σ) {c : T → ℝ} {S : Finset T} (hS : S.Nonempty) {s : ℝ}
    (hc : ∀ t ∈ S, c t = s) {t : ℝ} (ht : t < S.card) :
    Integrable (fun y => Real.exp (t * logScore σ s y)) (oneScore σ c S) ∧
      mgf (logScore σ s) (oneScore σ c S) t = S.card / (S.card - t) := by
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hS
  have hm : Measurable fun y : ℝ => Phi ((y - s) / σ) ^ S.card :=
    (continuous_Phi.measurable.comp (by fun_prop)).pow_const _
  have hr : -1 < -t / S.card := by rw [lt_div_iff₀ hcard]; linarith
  have e : (fun y => Real.exp (t * logScore σ s y)) =
      (fun w : ℝ => w ^ (-t / S.card)) ∘ fun y : ℝ => Phi ((y - s) / σ) ^ S.card := by
    ext y
    rw [exp_mul_logScore, Function.comp, ← Real.rpow_natCast, ← Real.rpow_mul (Phi_pos _).le]
    congr 1
    field_simp
  have hg : Measurable fun w : ℝ => w ^ (-t / S.card) := by fun_prop
  constructor
  · rw [e, ← integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable, map_Phi_pow_oneScore hσ hS hc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hr)
  · rw [mgf, e]
    change ∫ y, (fun w : ℝ => w ^ (-t / S.card)) (Phi ((y - s) / σ) ^ S.card) ∂(oneScore σ c S) = _
    rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, map_Phi_pow_oneScore hσ hS hc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hr), Real.one_rpow,
      Real.zero_rpow (by linarith)]
    rw [show -t / S.card + 1 = (S.card - t) / S.card by field_simp; ring, sub_zero, one_div_div]

private theorem noisyMax_mono {S : Finset T} (hS : S.Nonempty) {c c' : T → ℝ} (h : ∀ t ∈ S, c t ≤ c' t) (z : S → ℝ) :
    noisyMax S c z ≤ noisyMax S c' z :=
  (noisyMax_le_iff hS c z _).2 fun t => (add_le_add_left (h t t.2) _).trans
    (le_ciSup (f := fun t : S => c' t + z t) (Set.finite_range _).bddAbove t)

/-- The scores with the larger similarities: the moment generating function of the logarithmic score is at most `n/(n - t)` for `0 ≤ t < n`. -/
private theorem mgf_logScore_le {σ : ℝ≥0} (hσ : 0 < σ) {c : T → ℝ} {S : Finset T} (hS : S.Nonempty) {s : ℝ}
    (hc : ∀ t ∈ S, s ≤ c t) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < S.card) :
    Integrable (fun y => Real.exp (t * logScore σ s y)) (oneScore σ c S) ∧
      mgf (logScore σ s) (oneScore σ c S) t ≤ S.card / (S.card - t) := by
  have hσ' : (0 : ℝ) < σ := hσ
  have hexp : Measurable fun y => Real.exp (t * logScore σ s y) := ((measurable_logScore σ s).const_mul t).exp
  obtain ⟨hI, hM⟩ := mgf_logScore hσ (c := fun _ => s) hS (fun _ _ => rfl) ht
  have hI' := (integrable_map_measure hexp.aestronglyMeasurable (measurable_noisyMax S fun _ => s).aemeasurable).1 hI
  have hle : ∀ z : S → ℝ, Real.exp (t * logScore σ s (noisyMax S c z)) ≤ Real.exp (t * logScore σ s (noisyMax S (fun _ => s) z)) := by
    intro z
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (Phi_pos _) ?_)) ht0)
    refine Phi_strictMono.monotone ?_
    gcongr
    exact noisyMax_mono hS hc z
  have hI2 : Integrable (fun z => Real.exp (t * logScore σ s (noisyMax S c z))) (Measure.pi fun _ : S => gaussianReal 0 (σ ^ 2)) :=
    hI'.mono' (hexp.comp (measurable_noisyMax S c)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle z)
  refine ⟨(integrable_map_measure hexp.aestronglyMeasurable (measurable_noisyMax S c).aemeasurable).2 hI2, ?_⟩
  rw [← hM, oneScore, oneScore, mgf_map (measurable_noisyMax S c).aemeasurable hexp.aestronglyMeasurable,
    mgf_map (measurable_noisyMax S _).aemeasurable hexp.aestronglyMeasurable]
  exact integral_mono hI2 hI' hle

/-- The normal CDF has the Lipschitz constant one. -/
private theorem Phi_add_le (v : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) : Phi (v + κ) ≤ Phi v + κ := by
  have h1 : ∀ v, phi v ≤ 1 := fun v => by
    rw [phi_eq]
    have h2 : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three]))
    have h3 : Real.exp (-v ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg v])
    exact (mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one).trans (mul_one 1).le
  have h := image_sub_le_mul_sub_of_deriv_le (f := Phi) (C := 1) (fun v => (hasDerivAt_Phi v).differentiableAt)
    (fun v => by rw [(hasDerivAt_Phi v).deriv]; exact h1 v) (le_add_of_nonneg_right hκ : v ≤ v + κ)
  linarith

/-- The similarities are at most `s + σ κ`: the moment generating function of the logarithmic score at `-r` is at most `n/(n + r) + κ^r`. -/
private theorem mgf_logScore_neg_le {σ : ℝ≥0} (hσ : 0 < σ) {c : T → ℝ} {S : Finset T} (hS : S.Nonempty) {s κ : ℝ} (hκ : 0 ≤ κ)
    (hc : ∀ t ∈ S, c t ≤ s + σ * κ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Integrable (fun y => Real.exp (-r * logScore σ s y)) (oneScore σ c S) ∧
      mgf (logScore σ s) (oneScore σ c S) (-r) ≤ S.card / (S.card + r) + κ ^ r := by
  have hσ' : (0 : ℝ) < σ := hσ
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hS
  have hexp : Measurable fun y => Real.exp (-r * logScore σ s y) := ((measurable_logScore σ s).const_mul (-r)).exp
  obtain ⟨hI, hM⟩ := mgf_logScore hσ (c := fun _ => s) hS (fun _ _ => rfl) (t := -r) (by linarith)
  have hI' := (integrable_map_measure hexp.aestronglyMeasurable (measurable_noisyMax S fun _ => s).aemeasurable).1 hI
  have hle : ∀ z : S → ℝ, Real.exp (-r * logScore σ s (noisyMax S c z)) ≤
      Real.exp (-r * logScore σ s (noisyMax S (fun _ => s) z)) + κ ^ r := by
    intro z
    rw [exp_mul_logScore, exp_mul_logScore, neg_neg]
    refine le_trans ?_ (Real.rpow_add_le_add_rpow (Phi_pos _).le hκ hr0 hr1)
    refine Real.rpow_le_rpow (Phi_pos _).le (le_trans ?_ (Phi_add_le _ hκ)) hr0
    refine Phi_strictMono.monotone ?_
    have h1 : noisyMax S c z ≤ noisyMax S (fun _ => s) z + σ * κ := by
      have h2 := noisyMax_shift hS (c := fun _ => s + σ * κ) (c' := fun _ => s) (d := σ * κ) (fun _ _ => by ring) z
      have h3 := noisyMax_mono hS hc z
      linarith
    rw [show (noisyMax S (fun _ => s) z - s) / σ + κ = (noisyMax S (fun _ => s) z + σ * κ - s) / σ by field_simp; ring]
    gcongr
  have hI3 := hI'.add (integrable_const (κ ^ r))
  have hI2 : Integrable (fun z => Real.exp (-r * logScore σ s (noisyMax S c z))) (Measure.pi fun _ : S => gaussianReal 0 (σ ^ 2)) :=
    hI3.mono' (hexp.comp (measurable_noisyMax S c)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle z)
  refine ⟨(integrable_map_measure hexp.aestronglyMeasurable (measurable_noisyMax S c).aemeasurable).2 hI2, ?_⟩
  have h4 := integral_mono hI2 hI3 hle
  rw [sub_neg_eq_add] at hM
  rw [← hM, oneScore, oneScore, mgf_map (measurable_noisyMax S c).aemeasurable hexp.aestronglyMeasurable,
    mgf_map (measurable_noisyMax S _).aemeasurable hexp.aestronglyMeasurable]
  refine h4.trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add hI' (integrable_const _)]
  simp [mgf]

variable [Fintype X]

/-- The sum of the logarithmic scores of the pool images. -/
noncomputable def logScoreSum (σ : ℝ≥0) (s y : X → ℝ) : ℝ := ∑ x, logScore σ (s x) (y x)

private theorem measurable_logScoreSum (σ : ℝ≥0) (s : X → ℝ) : Measurable (logScoreSum σ s) := by
  unfold logScoreSum
  exact Finset.measurable_sum _ fun x _ => (measurable_logScore σ (s x)).comp (measurable_pi_apply x)

/-- The scores are independent. So the moment generating function of the sum is a product. -/
private theorem mgf_logScoreSum_le {σ : ℝ≥0} {sim : X → T → ℝ} {S : Finset T} {s : X → ℝ} {t A : ℝ}
    (h : ∀ x, Integrable (fun y => Real.exp (t * logScore σ (s x) y)) (oneScore σ (sim x) S) ∧
      mgf (logScore σ (s x)) (oneScore σ (sim x) S) t ≤ A) :
    Integrable (fun y => Real.exp (t * logScoreSum σ s y)) (freshScores σ sim S) ∧
      mgf (logScoreSum σ s) (freshScores σ sim S) t ≤ A ^ Fintype.card X := by
  rw [freshScores_eq_pi]
  have hm : ∀ x, Measurable fun y : X → ℝ => logScore σ (s x) (y x) := fun x =>
    (measurable_logScore σ (s x)).comp (measurable_pi_apply x)
  have hind : iIndepFun (fun (x : X) (y : X → ℝ) => logScore σ (s x) (y x)) (Measure.pi fun x => oneScore σ (sim x) S) :=
    iIndepFun_pi fun x => (measurable_logScore σ (s x)).aemeasurable
  have e : logScoreSum σ s = ∑ x, fun y : X → ℝ => logScore σ (s x) (y x) := by ext y; simp [logScoreSum]
  have hp := fun x => measurePreserving_eval (fun x => oneScore σ (sim x) S) x
  have hexp : ∀ x, Measurable fun y => Real.exp (t * logScore σ (s x) y) := fun x =>
    ((measurable_logScore σ (s x)).const_mul t).exp
  constructor
  · rw [e]
    refine hind.integrable_exp_mul_sum hm fun x _ => ?_
    exact (hp x).integrable_comp_of_integrable (h x).1
  · rw [e, hind.mgf_sum hm, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun x _ => mgf_nonneg) fun x _ => ?_
    have e2 : mgf (fun y : X → ℝ => logScore σ (s x) (y x)) (Measure.pi fun x => oneScore σ (sim x) S) t =
        mgf (logScore σ (s x)) (oneScore σ (sim x) S) t := by
      conv_rhs => rw [← (hp x).map_eq]
      rw [mgf_map (hp x).measurable.aemeasurable (hexp x).aestronglyMeasurable]
      rfl
    rw [e2]
    exact (h x).2

/-- **The Chernoff step.** `S` has `n ≥ 1` targets with similarities of at most `s x + σ κ`, and `S'` has one more target and similarities of at least
`s x`. Take `n/(n+1) < a < 1`, `b = (n+1) a/n` and `r = n (1/a - 1)`. If `P_S(A) ≤ e^ε P_S'(A) + δ` for each event `A`, then
`δ ≥ 1 - ((a + κ^r) e^(1-a))^m - e^ε (b e^(1-b))^m`. For `κ = 0` this is `chernoffBound`. -/
theorem chernoff_gap {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {n : ℕ} (hn : 1 ≤ n) {S S' : Finset T} (hS : AddTarget n S S')
    {s : X → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h1 : ∀ x, ∀ t ∈ S, sim x t ≤ s x + σ * κ) (h2 : ∀ x, ∀ t ∈ S', s x ≤ sim x t) {a : ℝ}
    (ha0 : (n : ℝ) / (n + 1) < a) (ha1 : a < 1) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim S') (freshScores σ sim S)) :
    1 - ((a + κ ^ (n * (1 / a - 1))) * Real.exp (1 - a)) ^ Fintype.card X -
      Real.exp ε * ((n + 1) / n * a * Real.exp (1 - (n + 1) / n * a)) ^ Fintype.card X ≤ δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := lt_trans (by positivity) ha0
  have hc := hS.card
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS.1]; omega)
  have hne' : S'.Nonempty := Finset.card_pos.1 (by omega)
  set m : ℕ := Fintype.card X with hm
  set b : ℝ := (n + 1) / n * a with hb
  have hb1 : 1 < b := by
    rw [div_lt_iff₀ (by positivity)] at ha0
    rw [hb, div_mul_eq_mul_div, lt_div_iff₀ hn']
    linarith
  set r : ℝ := n * (1 / a - 1) with hr
  have hr0 : 0 ≤ r := mul_nonneg hn'.le (by rw [sub_nonneg, le_div_iff₀ ha]; linarith)
  have hr1 : r ≤ 1 := by
    rw [div_lt_iff₀ (by positivity)] at ha0
    have : r = (n - n * a) / a := by rw [hr]; field_simp
    rw [this, div_le_one ha]
    linarith
  set q : ℝ := (n + 1) * (1 - 1 / b) with hq
  have hb0 : 0 < b := by linarith
  have hq0 : 0 ≤ q := mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one hb0]; exact hb1.le)
  have hq1 : q < n + 1 := by
    have : 0 < 1 / b := by positivity
    rw [hq]; nlinarith
  set θ : ℝ := m * a / n with hθ
  -- the lower tail for `S`
  have g1 := mgf_logScoreSum_le (s := s) (A := a + κ ^ r) fun x => by
    have g := mgf_logScore_neg_le hσ hne hκ (h1 x) hr0 hr1
    rw [hS.1] at g
    refine ⟨g.1, g.2.trans (le_of_eq ?_)⟩
    congr 1
    rw [hr]; field_simp; ring
  -- the upper tail for `S'`
  have g2 := mgf_logScoreSum_le (s := s) (A := b) fun x => by
    have g := mgf_logScore_le hσ hne' (h2 x) hq0 (by rw [hc]; push_cast; exact hq1)
    rw [hc] at g
    refine ⟨g.1, g.2.trans (le_of_eq ?_)⟩
    push_cast
    rw [hq]; field_simp; ring
  have t1 := measure_le_le_exp_mul_mgf θ (by linarith : -r ≤ 0) g1.1
  have t2 := measure_ge_le_exp_mul_mgf θ hq0 g2.1
  have b1 : (freshScores σ sim S).real {y | logScoreSum σ s y ≤ θ} ≤ ((a + κ ^ r) * Real.exp (1 - a)) ^ m := by
    refine (t1.trans (mul_le_mul_of_nonneg_left g1.2 (Real.exp_pos _).le)).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
    congr 2
    rw [hθ, hr]; field_simp
  have b2 : (freshScores σ sim S').real {y | θ ≤ logScoreSum σ s y} ≤ (b * Real.exp (1 - b)) ^ m := by
    refine (t2.trans (mul_le_mul_of_nonneg_left g2.2 (Real.exp_pos _).le)).trans (le_of_eq ?_)
    rw [mul_pow b, ← Real.exp_nat_mul, mul_comm]
    congr 2
    rw [hθ, hq, hb]; field_simp; ring
  have hE : MeasurableSet {y : X → ℝ | logScoreSum σ s y ≤ θ} := measurable_logScoreSum σ s measurableSet_Iic
  have hg := gap_le_delta hδ h hE.compl
  rw [probReal_compl_eq_one_sub hE] at hg
  have b3 : (freshScores σ sim S').real {y | logScoreSum σ s y ≤ θ}ᶜ ≤ (b * Real.exp (1 - b)) ^ m := by
    refine (measureReal_mono fun y hy => ?_).trans b2
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hy ⊢
    exact hy.le
  have := mul_le_mul_of_nonneg_left b3 (Real.exp_pos ε).le
  linarith

/-- **The Chernoff bound, two given target sets.** All targets of `S` have the similarity `s x` to the pool image `x`, and the added target has a
similarity of at least `s x`. Different records with the same embedding are an example. For each `a` with `n/(n+1) < a < 1`: if the laws of the
`m` scores satisfy `P_S(A) ≤ e^ε P_S'(A) + δ` for each event `A`, then `δ ≥ 1 - (a e^(1-a))^m - e^ε (b e^(1-b))^m` with `b = (n+1) a/n`. -/
theorem chernoffBound_le_of_indist {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {n : ℕ} (hn : 1 ≤ n) {S S' : Finset T}
    (hS : AddTarget n S S') {s : X → ℝ} (h1 : ∀ x, ∀ t ∈ S, sim x t = s x) (h2 : ∀ x, ∀ t ∈ S', s x ≤ sim x t) {a : ℝ}
    (ha0 : (n : ℝ) / (n + 1) < a) (ha1 : a < 1) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim S') (freshScores σ sim S)) :
    chernoffBound (Fintype.card X) n a ε ≤ δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := lt_trans (by positivity) ha0
  have g := chernoff_gap hσ hn hS le_rfl (fun x t ht => by rw [h1 x t ht]; simp) h2 ha0 ha1 hδ h
  have hr : (n : ℝ) * (1 / a - 1) ≠ 0 := (mul_pos hn' (by rw [sub_pos, lt_div_iff₀ ha]; linarith)).ne'
  rwa [Real.zero_rpow hr, add_zero] at g

open Filter Topology in
/-- **The Chernoff bound for each encoder.** For each pool of `m` images, each bounded similarity function on an infinite set of possible
targets, each `n ≥ 1`, each `σ > 0`, each `ε` and each `a` with `n/(n+1) < a < 1`: if the release of the `m` scores is `(ε, δ)`-DP for `n` against
`n + 1` targets, then `δ ≥ 1 - (a e^(1-a))^m - e^ε (b e^(1-b))^m` with `b = (n+1) a/n`. -/
theorem chernoffBound_le_delta [Infinite T] {σ : ℝ≥0} (hσ : 0 < σ) {sim : X → T → ℝ} {B : ℝ}
    (hB : ∀ x t, |sim x t| ≤ B) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha0 : (n : ℝ) / (n + 1) < a) (ha1 : a < 1) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : DP (AddRemoveTarget n) (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ sim)) :
    chernoffBound (Fintype.card X) n a ε ≤ δ := by
  have hσ' : (0 : ℝ) < σ := hσ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := lt_trans (by positivity) ha0
  have hr : 0 < (n : ℝ) * (1 / a - 1) := mul_pos hn' (by rw [sub_pos, lt_div_iff₀ ha]; linarith)
  have hT : Tendsto (fun κ : ℝ => 1 - ((a + κ ^ (n * (1 / a - 1))) * Real.exp (1 - a)) ^ Fintype.card X -
      Real.exp ε * ((n + 1) / n * a * Real.exp (1 - (n + 1) / n * a)) ^ Fintype.card X) (𝓝[>] 0)
      (𝓝 (chernoffBound (Fintype.card X) n a ε)) := by
    have hc : Continuous fun κ : ℝ => 1 - ((a + κ ^ (n * (1 / a - 1))) * Real.exp (1 - a)) ^ Fintype.card X -
        Real.exp ε * ((n + 1) / n * a * Real.exp (1 - (n + 1) / n * a)) ^ Fintype.card X := by
      have := Real.continuous_rpow_const hr.le
      fun_prop
    have h0 := hc.tendsto 0
    rw [Real.zero_rpow hr.ne', add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  obtain ⟨S, S', hS, s, hs⟩ := exists_close_targets hB (mul_pos hσ' hκ) n
  have hsub : S ⊆ S' := by obtain ⟨-, t, ht, rfl⟩ := hS; exact Finset.subset_cons ht
  exact chernoff_gap hσ hn hS (le_of_lt hκ) (fun x t ht => (hs x t (hsub ht)).2) (fun x t ht => (hs x t ht).1) ha0 ha1 hδ
    (h (Or.inr hS))

end Chernoff

/-! ### The numbers of the paper -/

/-- The printed noise scale is positive. -/
theorem printedSigma_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (h1 : δ ≤ 1) : 0 < printedSigma ε δ := by
  rw [printedSigma, Real.toNNReal_pos]
  have : 0 < Real.log (1.25 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  positivity

/-- `m = 12,800,000`, `100` against `101` targets, `ε = 2`: the bound is larger than `9/10`. -/
theorem nine_tenths_lt_poolBound : 9 / 10 < poolBound 12800000 100 2 := by
  have h2 := exp_two_lt
  have h3 : (1 + Real.exp 2) * Real.exp 2 < 8.3891 * 7.3891 := by
    have := Real.exp_pos 2
    gcongr
    linarith
  rw [poolBound]
  push_cast
  norm_num at h3 ⊢
  linarith

/-- `m = 12,800,000`, `1000` against `1001` targets: the Chebyshev bound `poolBound` is empty for each `ε ≥ 0`. -/
theorem poolBound_thousand_nonpos {ε : ℝ} (hε : 0 ≤ ε) : poolBound 12800000 1000 ε ≤ 0 := by
  refine poolBound_nonpos (by norm_num) ?_
  have h1 : 2 ≤ 1 + Real.exp ε := by linarith [Real.one_le_exp hε]
  have h2 : (7.38 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (7.38 : ℝ) ≤ 2.7182818283 ^ 2 := by norm_num
      _ ≤ _ := by gcongr; exact Real.exp_one_gt_d9.le
  have h3 : (2 : ℝ) * 7.38 ≤ (1 + Real.exp ε) * Real.exp 2 := by gcongr
  push_cast
  norm_num at h3 ⊢
  linarith

/-- `m = 12,800,000`, one target against two targets, `ε ≤ 10`: the bound is larger than `9/10`. -/
theorem nine_tenths_lt_poolBound_one {ε : ℝ} (hε : ε ≤ 10) : 9 / 10 < poolBound 12800000 1 ε := by
  have h1 : Real.exp ε < 25000 := (Real.exp_le_exp.2 hε).trans_lt exp_ten_lt
  have h3 : (1 + Real.exp ε) * Real.exp 2 < 25001 * 7.3891 := by
    have := Real.exp_pos 2
    have := Real.exp_pos ε
    have := exp_two_lt
    gcongr
    linarith
  rw [poolBound]
  push_cast
  norm_num at h3 ⊢
  linarith

/-- The estimate `log(1 - x) ≤ -x - x²/2 + |x|³/(1 - |x|)` in the form for the Chernoff bound. -/
private theorem pow_mul_exp_le {x : ℝ} (hx : |x| < 1) (m : ℕ) :
    ((1 - x) * Real.exp (1 - (1 - x))) ^ m ≤ Real.exp (-(m * (x ^ 2 / 2 - |x| ^ 3 / (1 - |x|)))) := by
  have h1 : 0 < 1 - x := by linarith [(abs_lt.1 hx).2]
  have h2 := (abs_le.1 (Real.abs_log_sub_add_sum_range_le hx 2)).2
  norm_num [Finset.sum_range_succ] at h2
  have h3 : (1 - x) * Real.exp (1 - (1 - x)) = Real.exp (Real.log (1 - x) + x) := by
    rw [Real.exp_add, Real.exp_log h1, sub_sub_cancel]
  rw [h3, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)

private theorem exp_neg_le {c q : ℝ} (hc : 0 ≤ c) (hq : 0 < q) (h : 1 ≤ q * ∑ i ∈ Finset.range 6, c ^ i / (i.factorial : ℝ)) :
    Real.exp (-c) ≤ q := by
  have h1 := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hc 6) hq.le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos c)]
  exact h.trans h1

/-- The Chernoff bound for `a = 1 - x` and `b = 1 + z`, from two estimates of the exponents. -/
private theorem lt_chernoffBound {m n : ℕ} {x z ε c d p q v : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) (hz0 : 0 ≤ z) (hz : z < 1)
    (hb : ((n : ℝ) + 1) / n * (1 - x) = 1 + z) (hc : c ≤ m * (x ^ 2 / 2 - x ^ 3 / (1 - x)))
    (hd : d + ε ≤ m * (z ^ 2 / 2 - z ^ 3 / (1 - z))) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hp0 : 0 < p) (hq0 : 0 < q)
    (hp : 1 ≤ p * ∑ i ∈ Finset.range 6, c ^ i / (i.factorial : ℝ)) (hq : 1 ≤ q * ∑ i ∈ Finset.range 6, d ^ i / (i.factorial : ℝ))
    (hv : v < 1 - p - q) : v < chernoffBound m n (1 - x) ε := by
  have h1 := pow_mul_exp_le (x := x) (by rwa [abs_of_nonneg hx0]) m
  have h2 := pow_mul_exp_le (x := -z) (by rwa [abs_neg, abs_of_nonneg hz0]) m
  rw [abs_of_nonneg hx0] at h1
  rw [abs_neg, abs_of_nonneg hz0, neg_sq, sub_neg_eq_add] at h2
  have h3 := (h1.trans (Real.exp_le_exp.2 (neg_le_neg hc))).trans (exp_neg_le hc0 hp0 hp)
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
  rw [← Real.exp_add] at h4
  have h5 := (h4.trans (Real.exp_le_exp.2 (by linarith : _ ≤ -d))).trans (exp_neg_le hd0 hq0 hq)
  rw [chernoffBound, hb]
  linarith

/-- `m = 12,800,000`, `1000` against `1001` targets, `ε = 2`: the Chernoff bound with `a = 0.99974` is larger than `1/10`. -/
theorem one_tenth_lt_chernoffBound : 1 / 10 < chernoffBound 12800000 1000 (1 - 26 / 100000) 2 := by
  refine lt_chernoffBound (z := 73974 / 100000000) (c := 43 / 100) (d := 149 / 100) (p := 66 / 100) (q := 23 / 100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `m = 12,800,000`, `1000` against `1001` targets, `ε = 1`: the Chernoff bound with `a = 0.99965` is larger than `3/10`. -/
theorem three_tenths_lt_chernoffBound : 3 / 10 < chernoffBound 12800000 1000 (1 - 35 / 100000) 1 := by
  refine lt_chernoffBound (z := 64965 / 100000000) (c := 78 / 100) (d := 169 / 100) (p := 47 / 100) (q := 20 / 100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [Finset.sum_range_succ, Nat.factorial]

/-! ### One noise value for each target -/

private theorem measurable_sharedOut (sim : X → T → ℝ) (S : Finset T) :
    Measurable fun (z : S → ℝ) (x : X) => noisyMax S (sim x) z :=
  Measurable.of_eval fun x => measurable_noisyMax S (sim x)

/-- This law is a probability measure. -/
instance (σ : ℝ≥0) (sim : X → T → ℝ) (S : Finset T) : IsProbabilityMeasure (sharedScores σ sim S) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_sharedOut sim S).aemeasurable).2 inferInstance

/-- A target with the largest similarity and the largest noise value gives the maximum. -/
theorem noisyMax_eq_of_argmax {S : Finset T} (b : S) {c : T → ℝ} {z : S → ℝ} (hc : ∀ t ∈ S, c t ≤ c b) (hz : ∀ t, z t ≤ z b) :
    noisyMax S c z = c b + z b :=
  le_antisymm ((noisyMax_le_iff (S := S) ⟨b, b.2⟩ c z _).2 fun t => add_le_add (hc t t.2) (hz t))
    (le_ciSup (f := fun t : S => c t + z t) (Set.finite_range _).bddAbove b)

/-- Each coordinate of a vector of i.i.d. values is a largest one with probability at least `1/k`. -/
theorem argmax_prob {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ι) :
    1 / (Fintype.card ι : ℝ) ≤ (Measure.pi fun _ : ι => μ).real {z | ∀ j, z j ≤ z i} := by
  classical
  have hne : Nonempty ι := ⟨i⟩
  set W : ι → Set (ι → ℝ) := fun j => {z | ∀ k, z k ≤ z j} with hW
  have hm : ∀ j, MeasurableSet (W j) := fun j => by
    simp only [hW, ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j)
  have heq : ∀ j, (Measure.pi fun _ : ι => μ).real (W j) = (Measure.pi fun _ : ι => μ).real (W i) := fun j => by
    have hp := measurePreserving_piCongrLeft (α := fun _ : ι => ℝ) (fun _ : ι => μ) (Equiv.swap i j)
    rw [← hp.measureReal_preimage (hm i).nullMeasurableSet]
    congr 1
    ext z
    simp only [hW, mem_preimage, mem_ofPred_eq, MeasurableEquiv.coe_piCongrLeft]
    constructor
    · intro h k
      obtain ⟨k, rfl⟩ := (Equiv.swap i j).surjective k
      have e : i = Equiv.swap i j j := by simp
      rw [Equiv.piCongrLeft_apply_apply]
      nth_rw 2 [e]
      rw [Equiv.piCongrLeft_apply_apply]
      exact h k
    · intro h k
      have := h (Equiv.swap i j k)
      have e : i = Equiv.swap i j j := by simp
      rw [Equiv.piCongrLeft_apply_apply] at this
      nth_rw 2 [e] at this
      rwa [Equiv.piCongrLeft_apply_apply] at this
  have hU : (⋃ j, W j) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨j, hj⟩ := Finite.exists_max z
    exact mem_iUnion.2 ⟨j, hj⟩
  have h1 : (1 : ℝ) ≤ ∑ j, (Measure.pi fun _ : ι => μ).real (W j) := by
    rw [← probReal_univ (μ := Measure.pi fun _ : ι => μ), ← hU]
    exact measureReal_iUnion_fintype_le _
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  linarith

/-- **Shared noise, one more target.** The pool contains `x` and `x'`. The `n ≥ 1` targets of `S` have the same difference `d` of the similarities
to `x` and `x'`. The target `b` has a different difference, and it is at least as similar to `x` and to `x'` as the targets of `S`. Let `S'` be
`S` with `b`. If `P_S'(A) ≤ e^ε P_S(A) + δ` for each event `A`, then `δ ≥ 1/(n+1)`, for each `ε` and each `σ`. -/
theorem shared_delta_lower {σ : ℝ≥0} {sim : X → T → ℝ} {n : ℕ} (hn : 1 ≤ n) {S : Finset T} (hS : S.card = n) {b : T}
    (hb : b ∉ S) {x x' : X} {d : ℝ} (hd : ∀ t ∈ S, sim x t - sim x' t = d) (hbd : sim x b - sim x' b ≠ d)
    (h1 : ∀ t ∈ S, sim x t ≤ sim x b) (h2 : ∀ t ∈ S, sim x' t ≤ sim x' b) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (sharedScores σ sim S) (sharedScores σ sim (Finset.cons b S hb))) :
    1 / ((n : ℝ) + 1) ≤ δ := by
  have hE : MeasurableSet {y : X → ℝ | y x - y x' = d}ᶜ :=
    (measurableSet_eq_fun ((measurable_pi_apply x).sub (measurable_pi_apply x')) measurable_const).compl
  have hg := gap_le_delta hδ h hE
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have e0 : (sharedScores σ sim S).real {y : X → ℝ | y x - y x' = d}ᶜ = 0 := by
    rw [sharedScores, map_measureReal_apply (measurable_sharedOut sim S) hE]
    convert measureReal_empty
    ext z
    simp [noisyMax_shift hne hd z]
  have e1 : 1 / ((n : ℝ) + 1) ≤ (sharedScores σ sim (Finset.cons b S hb)).real {y : X → ℝ | y x - y x' = d}ᶜ := by
    rw [sharedScores, map_measureReal_apply (measurable_sharedOut sim _) hE]
    have ha := argmax_prob (gaussianReal 0 (σ ^ 2)) (⟨b, Finset.mem_cons_self b S⟩ : Finset.cons b S hb)
    rw [Fintype.card_coe, Finset.card_cons, hS] at ha
    push_cast at ha
    refine ha.trans (measureReal_mono fun z hz => ?_)
    have c1 : ∀ t ∈ Finset.cons b S hb, sim x t ≤ sim x b := by simpa using h1
    have c2 : ∀ t ∈ Finset.cons b S hb, sim x' t ≤ sim x' b := by simpa using h2
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq]
    rw [noisyMax_eq_of_argmax ⟨b, Finset.mem_cons_self b S⟩ c1 hz, noisyMax_eq_of_argmax ⟨b, Finset.mem_cons_self b S⟩ c2 hz]
    intro hcon
    exact hbd (by linarith)
  rw [e0] at hg
  linarith

/-- **Shared noise, the only target is replaced.** The pool contains `x` and `x'`, and the targets `a` and `b` have different differences of the
similarities to `x` and `x'`. If the release is `(ε, δ)`-DP for sets with one target, then `δ ≥ 1`, for each `ε` and each `σ`. -/
theorem shared_replace_one {σ : ℝ≥0} {sim : X → T → ℝ} {x x' : X} {a b : T}
    (hab : sim x a - sim x' a ≠ sim x b - sim x' b) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : DP (ReplaceTarget 1) (Curve.approx ε (ENNReal.ofReal δ)) (sharedScores σ sim)) : 1 ≤ δ := by
  have hA : ReplaceTarget 1 ({a} : Finset T) {b} := ⟨by simp, ∅, a, b, by simp, by simp, by simp, by simp⟩
  have hE : ∀ d, MeasurableSet {y : X → ℝ | y x - y x' = d} := fun d =>
    measurableSet_eq_fun ((measurable_pi_apply x).sub (measurable_pi_apply x')) measurable_const
  have hg := gap_le_delta hδ (h hA) (hE (sim x b - sim x' b))
  have key : ∀ c d, (sharedScores σ sim {c}).real {y : X → ℝ | y x - y x' = d} = if sim x c - sim x' c = d then 1 else 0 := by
    intro c d
    rw [sharedScores, map_measureReal_apply (measurable_sharedOut sim _) (hE d)]
    have e : ∀ z, noisyMax {c} (sim x) z - noisyMax {c} (sim x') z = sim x c - sim x' c := fun z =>
      noisyMax_shift (Finset.singleton_nonempty c) (by simp) z
    split_ifs with hcd
    · convert probReal_univ
      · ext z; simp [e, hcd]
      · infer_instance
    · convert measureReal_empty
      ext z; simp [e, hcd]
  rw [key, key, ite_eq_left rfl, ite_eq_right hab] at hg
  linarith

/-! ### Cosine similarities -/

section Cosine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cosine similarity `⟨v, w⟩ / (‖v‖ ‖w‖)`. If one vector is zero, the value is `0`. -/
noncomputable def cosSim (v w : E) : ℝ := inner ℝ v w / (‖v‖ * ‖w‖)

/-- A cosine similarity is in `[-1, 1]`. -/
theorem abs_cosSim_le (v w : E) : |cosSim v w| ≤ 1 := abs_real_inner_div_norm_mul_norm_le_one v w

/-- The similarities of the pool images to the targets: `pool x` is the embedding of the pool image `x`, and `enc t` is the embedding of the
target `t`. -/
noncomputable def cosTable (pool : X → E) (enc : T → E) (x : X) (t : T) : ℝ := cosSim (pool x) (enc t)

/-- The unit sphere of a space of dimension at least two is infinite. So it is a possible set of targets for the theorems below. -/
theorem infinite_sphere (h : 1 < Module.rank ℝ E) : Infinite (Metric.sphere (0 : E) 1) := by
  have : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    exact zero_lt_one.trans h
  refine Set.infinite_coe_iff.2 ((isPreconnected_sphere h 0 1).infinite_of_nontrivial ?_)
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  refine ⟨v, by simpa using hv, -v, by simpa using hv, fun h0 => ?_⟩
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [h0]; simp
  have h3 : v = 0 := by simpa using h2
  simp [h3] at hv

/-- **An example for shared noise.** The pool has two images with orthonormal embeddings `e` and `f`. The targets are vectors, and the similarity
is the cosine. For one target against two targets, `δ ≥ 1/2`. For one replaced target, `δ ≥ 1`. This is for each `ε` and each `σ`. -/
theorem shared_cosine {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) (σ : ℝ≥0) {ε δ : ℝ} (hδ : 0 ≤ δ) :
    (DP (AddRemoveTarget 1) (Curve.approx ε (ENNReal.ofReal δ)) (sharedScores σ (cosTable ![e, f] (id : E → E))) → 1 / 2 ≤ δ) ∧
    (DP (ReplaceTarget 1) (Curve.approx ε (ENNReal.ofReal δ)) (sharedScores σ (cosTable ![e, f] (id : E → E))) → 1 ≤ δ) := by
  have hfe : inner ℝ f e = 0 := by rw [real_inner_comm]; exact hef
  set a : E := -(e + f) with ha
  have a0 : cosTable ![e, f] (id : E → E) 0 a = -1 / ‖a‖ := by
    simp [cosTable, cosSim, he, ha, inner_add_right, hef]
  have a1 : cosTable ![e, f] (id : E → E) 1 a = -1 / ‖a‖ := by
    simp [cosTable, cosSim, hf, ha, inner_add_right, hfe]
  have b0 : cosTable ![e, f] (id : E → E) 0 e = 1 := by simp [cosTable, cosSim, he]
  have b1 : cosTable ![e, f] (id : E → E) 1 e = 0 := by simp [cosTable, cosSim, hfe]
  have hneg : -1 / ‖a‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg _)
  have hea : e ≠ a := fun h => by
    rw [← h] at a1 a0
    rw [b0] at a0
    linarith
  constructor
  · intro h
    have hA : AddTarget 1 {a} (Finset.cons e {a} (by simpa using hea)) := ⟨by simp, e, _, rfl⟩
    have := shared_delta_lower (x := 0) (x' := 1) (d := 0) le_rfl (Finset.card_singleton a) (by simpa using hea)
      (by simp [a0, a1]) (by simp [b0, b1]) (by simp only [Finset.mem_singleton, forall_eq, a0, b0]; linarith)
      (by simp only [Finset.mem_singleton, forall_eq, a1, b1]; linarith) hδ (h (Or.inl hA))
    norm_num at this ⊢
    exact this
  · intro h
    exact shared_replace_one (x := 0) (x' := 1) (a := a) (b := e) (by rw [a0, a1, b0, b1]; norm_num) hδ h

/-- **1000 against 1001 targets.** `12,800,000` pool images, a fresh noise value for each pair. For each pool, each encoder `enc` on an
infinite set of possible targets, each noise scale `σ > 0` and each `ε ≤ 2`, the release of the scores is not `(ε, 1/10)`-DP. -/
theorem not_dp_cosine_thousand [Infinite T] (pool : Fin 12800000 → E) (enc : T → E) {σ : ℝ≥0} (hσ : 0 < σ) {ε : ℝ} (hε : ε ≤ 2) :
    ¬ DP (AddRemoveTarget 1000) (Curve.approx ε (ENNReal.ofReal (1 / 10))) (freshScores σ (cosTable pool enc)) := by
  intro h
  have := chernoffBound_le_delta hσ (fun x t => abs_cosSim_le (pool x) (enc t)) (by norm_num) (a := 1 - 26 / 100000) (by norm_num)
    (by norm_num) (by norm_num) (h.mono (Curve.approx_mono hε le_rfl))
  rw [Fintype.card_fin] at this
  exact absurd this (not_le.2 one_tenth_lt_chernoffBound)

/-- The same numbers for `ε ≤ 1`: the release of the scores is not `(ε, 3/10)`-DP, for each noise scale `σ > 0`. -/
theorem not_dp_cosine_thousand_eps_one [Infinite T] (pool : Fin 12800000 → E) (enc : T → E) {σ : ℝ≥0} (hσ : 0 < σ) {ε : ℝ} (hε : ε ≤ 1) :
    ¬ DP (AddRemoveTarget 1000) (Curve.approx ε (ENNReal.ofReal (3 / 10))) (freshScores σ (cosTable pool enc)) := by
  intro h
  have := chernoffBound_le_delta hσ (fun x t => abs_cosSim_le (pool x) (enc t)) (by norm_num) (a := 1 - 35 / 100000) (by norm_num)
    (by norm_num) (by norm_num) (h.mono (Curve.approx_mono hε le_rfl))
  rw [Fintype.card_fin] at this
  exact absurd this (not_le.2 three_tenths_lt_chernoffBound)

/-- **The printed guarantee fails** for `12,800,000` pool images, `1000` against `1001` targets, `δ = 10⁻⁵`, each `ε` in `(0, 2]` and the
printed noise scale. -/
theorem not_dp_cosine_thousand_printed [Infinite T] (pool : Fin 12800000 → E) (enc : T → E) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ 2) :
    ¬ DP (AddRemoveTarget 1000) (Curve.approx ε (ENNReal.ofReal (1 / 100000)))
      (freshScores (printedSigma ε (1 / 100000)) (cosTable pool enc)) := fun h =>
  not_dp_cosine_thousand pool enc (printedSigma_pos h0 (by norm_num) (by norm_num)) hε
    (h.mono (Curve.approx_mono le_rfl (ENNReal.ofReal_le_ofReal (by norm_num))))

/-- **Two given sets with `1000` and `1001` targets.** All old targets have the similarity `s x` to the pool image `x`, and the added target has a
similarity of at least `s x`. Different records with the same embedding are an example. There is no assumption about the set of possible targets. For each `σ > 0`, the
two laws of the scores are not `(2, 1/10)`-close and not `(1, 3/10)`-close. -/
theorem not_indist_thousand {sim : Fin 12800000 → T → ℝ} {σ : ℝ≥0} (hσ : 0 < σ) {S S' : Finset T} (hS : AddTarget 1000 S S')
    {s : Fin 12800000 → ℝ} (h1 : ∀ x, ∀ t ∈ S, sim x t = s x) (h2 : ∀ x, ∀ t ∈ S', s x ≤ sim x t) :
    ¬ Indist (Curve.approx 2 (ENNReal.ofReal (1 / 10))) (freshScores σ sim S') (freshScores σ sim S) ∧
    ¬ Indist (Curve.approx 1 (ENNReal.ofReal (3 / 10))) (freshScores σ sim S') (freshScores σ sim S) := by
  constructor <;> intro h
  · have := chernoffBound_le_of_indist hσ (by norm_num) hS h1 h2 (a := 1 - 26 / 100000) (by norm_num) (by norm_num) (by norm_num) h
    rw [Fintype.card_fin] at this
    exact absurd this (not_le.2 one_tenth_lt_chernoffBound)
  · have := chernoffBound_le_of_indist hσ (by norm_num) hS h1 h2 (a := 1 - 35 / 100000) (by norm_num) (by norm_num) (by norm_num) h
    rw [Fintype.card_fin] at this
    exact absurd this (not_le.2 three_tenths_lt_chernoffBound)

/-- **Each target set, cosine similarities.** `S` is any set of `n ≥ 1` targets and `S'` has any additional target. Then for each real `u`,
`δ ≥ 1 - (1 + e^ε)/(m g²)` with `g = Φ(u)^n (1 - Φ(u + 2/σ))`. -/
theorem allTargets_cosine [Fintype X] [Nonempty X] (pool : X → E) (enc : T → E) {σ : ℝ≥0} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n)
    {S S' : Finset T} (hS : AddTarget n S S') (u : ℝ) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (freshScores σ (cosTable pool enc) S') (freshScores σ (cosTable pool enc) S)) :
    1 - (1 + Real.exp ε) * (1 / (Fintype.card X * (Phi u ^ n * (1 - Phi (u + 2 / σ))) ^ 2)) ≤ δ :=
  allTargets_le_of_indist hσ (fun x t t' => by
    have h1 := abs_le.1 (abs_cosSim_le (pool x) (enc t))
    have h2 := abs_le.1 (abs_cosSim_le (pool x) (enc t'))
    simp only [cosTable]
    linarith [h1.2, h2.1]) hn hS u hδ h

/-- **100 against 101 targets.** `12,800,000` pool images, `100` against `101` targets, a fresh noise value for each pair. For each pool, each
encoder `enc` on an infinite set of possible targets and each noise scale `σ > 0`, the release of the scores is not `(2, 9/10)`-DP. -/
theorem not_dp_cosine [Infinite T] (pool : Fin 12800000 → E) (enc : T → E) {σ : ℝ≥0} (hσ : 0 < σ) :
    ¬ DP (AddRemoveTarget 100) (Curve.approx 2 (ENNReal.ofReal (9 / 10))) (freshScores σ (cosTable pool enc)) := by
  intro h
  have := poolBound_le_delta hσ (fun x t => abs_cosSim_le (pool x) (enc t)) (by norm_num) (by norm_num) h
  rw [Fintype.card_fin] at this
  exact absurd this (not_le.2 nine_tenths_lt_poolBound)

/-- The printed guarantee fails for `12,800,000` pool images, `100` against `101` targets, `ε = 2`, `δ = 10⁻⁵`, and the printed noise
scale. -/
theorem not_dp_cosine_printed [Infinite T] (pool : Fin 12800000 → E) (enc : T → E) :
    ¬ DP (AddRemoveTarget 100) (Curve.approx 2 (ENNReal.ofReal (1 / 100000)))
      (freshScores (printedSigma 2 (1 / 100000)) (cosTable pool enc)) := fun h =>
  not_dp_cosine pool enc (printedSigma_pos (by norm_num) (by norm_num) (by norm_num))
    (h.mono (Curve.approx_mono le_rfl (ENNReal.ofReal_le_ofReal (by norm_num))))

/-- One target against two targets, `12,800,000` pool images: not `(ε, 9/10)`-DP for any `ε ≤ 10` and any noise scale `σ > 0`. -/
theorem not_dp_cosine_two_targets [Infinite T] (pool : Fin 12800000 → E) (enc : T → E) {σ : ℝ≥0} (hσ : 0 < σ) {ε : ℝ} (hε : ε ≤ 10) :
    ¬ DP (AddRemoveTarget 1) (Curve.approx ε (ENNReal.ofReal (9 / 10))) (freshScores σ (cosTable pool enc)) := by
  intro h
  have := poolBound_le_delta hσ (fun x t => abs_cosSim_le (pool x) (enc t)) le_rfl (by norm_num) h
  rw [Fintype.card_fin] at this
  exact absurd this (not_le.2 (nine_tenths_lt_poolBound_one hε))

/-- The same numbers for two given sets with `100` and `101` targets. All targets have the similarity `s x` to the pool image `x`. There is no
assumption about the set of possible targets. -/
theorem not_indist_of_alike {sim : Fin 12800000 → T → ℝ} {σ : ℝ≥0} (hσ : 0 < σ) {S S' : Finset T} (hS : AddTarget 100 S S')
    {s : Fin 12800000 → ℝ} (hs : ∀ x, ∀ t ∈ S', sim x t = s x) :
    ¬ Indist (Curve.approx 2 (ENNReal.ofReal (9 / 10))) (freshScores σ sim S') (freshScores σ sim S) := by
  intro h
  have hsub : S ⊆ S' := by obtain ⟨-, t, ht, rfl⟩ := hS; exact Finset.subset_cons ht
  have := poolBound_le_of_indist hσ (by norm_num) hS (fun x t ht => (hs x t (hsub ht)).le) (fun x t ht => (hs x t ht).ge)
    (by norm_num) h
  rw [Fintype.card_fin] at this
  exact absurd this (not_le.2 nine_tenths_lt_poolBound)

/-! ### What stays valid: one score, public number of targets -/

/-- An independent second output with the same law keeps an `(ε, δ)` guarantee. -/
private theorem approx_prod_common {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P Q : Measure Ω} [SFinite P] [SFinite Q]
    {ε : ℝ} {δ : ℝ≥0∞} (h : Indist (Curve.approx ε δ) P Q) (ν : Measure Ω') [IsProbabilityMeasure ν] :
    Indist (Curve.approx ε δ) (P.prod ν) (Q.prod ν) := by
  intro A hA
  rw [Curve.approx_apply, Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp ε) * P ((fun x => (x, y)) ⁻¹' A) + δ) ∂ν :=
        lintegral_mono fun y => h (measurable_prodMk_right hA)
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp

private theorem gaussian_shift_Iic (v : ℝ≥0) (m a : ℝ) : gaussianReal m v (Iic a) = gaussianReal 0 v (Iic (a - m)) := by
  have h : (gaussianReal 0 v).map (fun z => z + m) = gaussianReal m v := by rw [gaussianReal_map_add_const, zero_add]
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext z
  simp [le_sub_iff_add_le]

/-- One score is the maximum of one noisy similarity and the score for the other targets, and the two are independent. -/
theorem oneScore_cons (σ : ℝ≥0) (c : T → ℝ) {R : Finset T} (hR : R.Nonempty) {a : T} (ha : a ∉ R) :
    oneScore σ c (Finset.cons a R ha) = ((gaussianReal (c a) (σ ^ 2)).prod (oneScore σ c R)).map fun p => max p.1 p.2 := by
  have hm : Measurable fun p : ℝ × ℝ => max p.1 p.2 := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := (gaussianReal (c a) (σ ^ 2)).prod (oneScore σ c R)) hm.aemeasurable).2
    inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have e : (fun p : ℝ × ℝ => max p.1 p.2) ⁻¹' Iic t = Iic t ×ˢ Iic t := by
    ext p; simp only [mem_preimage, mem_Iic, max_le_iff, mem_prod]
  rw [oneScore_Iic_eq σ c (Finset.cons_nonempty ha), Measure.map_apply hm measurableSet_Iic, e, Measure.prod_prod,
    oneScore_Iic_eq σ c hR, gaussian_shift_Iic,
    Finset.prod_coe_sort (Finset.cons a R ha) (fun i => gaussianReal 0 (σ ^ 2) (Iic (t - c i))), Finset.prod_cons,
    Finset.prod_coe_sort R (fun i => gaussianReal 0 (σ ^ 2) (Iic (t - c i)))]

/-- The score for one target is a Gaussian value. -/
theorem oneScore_singleton (σ : ℝ≥0) (c : T → ℝ) (a : T) : oneScore σ c {a} = gaussianReal (c a) (σ ^ 2) := by
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [oneScore_Iic_eq σ c (Finset.singleton_nonempty a), gaussian_shift_Iic,
    Finset.prod_coe_sort {a} (fun i => gaussianReal 0 (σ ^ 2) (Iic (t - c i))), Finset.prod_singleton]

/-- **What stays valid.** One score, `n` targets, one target is replaced, similarities in `[-1, 1]`. For each `ε ≥ 0` the score is
`(ε, δ(ε; 2/σ))`-DP, where `δ(ε; μ)` is the Gaussian profile `deltaGauss`. -/
theorem oneScore_dp {σ : ℝ≥0} (hσ : 0 < σ) {c : T → ℝ} (hc : ∀ t, |c t| ≤ 1) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    DP (ReplaceTarget n) (Curve.approx ε (deltaGauss ε (2 / σ))) fun S => oneScore σ c S := by
  have hσ' : (0 : ℝ) < σ := hσ
  have key : ∀ a b, Indist (Curve.approx ε (deltaGauss ε (2 / σ))) (gaussianReal (c a) (σ ^ 2)) (gaussianReal (c b) (σ ^ 2)) := by
    intro a b
    have h1 := ((gaussianReal_isGDPNoise σ hσ.ne').shift (c b - c a)).map (f := fun z => z + c a) (by fun_prop)
    simp only [gaussianReal_map_add_const, zero_add, sub_add_cancel] at h1
    refine Indist.approx_of_gdp (by positivity) hε (h1.mono (Curve.gdp_mono ?_))
    rw [Real.norm_eq_abs]
    gcongr
    have ha := abs_le.1 (hc a)
    have hb := abs_le.1 (hc b)
    exact abs_le.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  rintro S S' ⟨-, R, a, b, ha, hb, rfl, rfl⟩
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simpa [oneScore_singleton] using key a b
  · simp only [close_measure_iff, oneScore_cons σ c hR]
    exact (approx_prod_common (key a b) _).map (by fun_prop)

end Cosine

end DPLean.NoisyMaxScores
