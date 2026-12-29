import DPLean.Noise.ClassicalGaussianRange
import DPLean.OneDirection.SampledStep

/-!
# Early stopping with a private score, when only the stopping time is published

## The setting

A training run checks a private validation score at most `T` times. At each check it adds fresh Gaussian noise `N(0, σ²)` to the score, and it
stops if the noisy score is not below a threshold. ONLY the stopping time is published (one of the `T` checks, or "never"). The noisy scores
stay hidden. For a rule that stops when the noisy score is at most a threshold, change the sign of the scores and of the thresholds; the two
directions below then change places. One validation patient changes each score by a value in `[0, Δ]`, in the same direction at each check. Put `s = Δ/σ`, and let `Φ` be
the standard normal distribution function.

## The results

* `stopLaw_test_le`, `stopProb_sub_le_oneBitGain` (each number `T` of checks, each factor `g ≥ 0`): let `p_t ≤ q_t` be the probabilities of a stop
  at check `t` in two runs, given that the run did not stop before. For each event `A` about the stopping time, `P(A) - g Q(A)` is at most the larger of `0` and
  `max_J (∏_{t ∈ J} (1 - p_t) - g ∏_{t ∈ J} (1 - q_t))`, with the maximum over the sets `J` of checks. The set form is for events, and
  `stopLaw_test_le` is for randomised tests.
* `phi_mul_lt_Phi_sq`, `prod_Phi_shift_le`: the analytic fact, and its consequence: one common normalized threshold is enough to
  attain the worst value over all thresholds and all adjacent scores.
* `stopTime_late_le` (`T ≥ 1`, `σ > 0`, `Δ ≥ 0`, `ε ≥ 0`): if the scores of `P` are the smaller ones, then
  `P(A) - e^ε Q(A) ≤ sup_a (Φ(a + s)^T - e^ε Φ(a)^T) = lateProfile T s ε`.
* `stopTime_early_le` (each `T`, `σ > 0`, `Δ ≥ 0`, `ε ≥ 0`): if the scores of `P` are the larger ones, then
  `P(A) - e^ε Q(A) ≤ sup_a (1 - Φ(a)^T - e^ε (1 - Φ(a + s)^T)) = earlyProfile T s ε`.
* `isGreatest_late`, `isGreatest_early` (`T ≥ 1`, `σ > 0`, `Δ > 0`, `ε ≥ 0`): both values are attained. So they are the exact worst case over all
  thresholds, all adjacent scores and all events. All scores `0` against all scores `Δ`, one constant threshold and the event "never" (or its
  complement) attain them (`constant_never_gap`, `constant_stop_gap`).
* `stopTime_dp_iff` (same hypotheses): the stopping time has the `(ε, δ)` guarantee for all thresholds and all adjacent scores if and only if
  `δ` is at least the larger of the two values.
* `sum_rule_gap` (`T ≥ 1`, `σ > 0`): an example of a rule that uses the hidden noisy scores again. It has the gain of one check with the shift `√T s`.

## The hypotheses in plain words

1. Only the stopping time is published. The noisy scores are not published, also not the score at the stop.
2. The noise is fresh and independent at each check.
3. No hidden noisy score is used again. The threshold of check `t` is the same in the two runs. It can depend on `t`, on public data and on
   "not stopped before". The score of check `t` can also depend on the validation patients, and one patient moves it by at most `Δ`. Scores and
   thresholds do not depend on earlier noisy scores. The model at check `t` must not depend on the validation patient. The theorem gives no
   guarantee for the training patients. A patience rule, a moving average or a learning rate that reacts to the noisy score is outside the
   theorem. The rule of `sum_rule_gap` shows the effect: for `s = 1`, `ε = 0`, `T = 3` it has the gain 0.614 with the best `a`, and the formula gives 0.501 (numerical).
4. All scores move in the same direction. With mixed signs the formula fails. Numerical (not in Lean), for `T = 3`, `σ = Δ = 1`,
   `ε = 0`: the thresholds `(0.735, 0.249, 0.249)`, the scores `(-0.5, 0.5, 0.5)` against `(0.5, -0.5, -0.5)` and the event "stop at check 2
   or 3" give 0.5097, and the formula gives 0.5011.

| Object | Model in this file |
| --- | --- |
| scores, thresholds | fixed real numbers `v t`, `c t` for `t : Fin T` |
| noise | the product law `scoreLaw σ v` of `N(v t, σ²)` |
| stopping time | `stopTime c x`: the smallest `t` with `c t ≤ x t`, or `none` |
| one patient | `ScoreAdj Δ u v`: `u t ≤ v t ≤ u t + Δ` for each `t` |
| randomness of the training | not modelled; the theorem applies to each fixed value of it, if it does not depend on the patient or on the noise, and if `ScoreAdj` holds for each value |

## What it means

`Φ(a)^T` is the probability that `T` independent standard normal variables are all below `a`. So the worst cost of `T` checks, over all
thresholds and all adjacent scores, is the worst cost of a threshold test on the maximum of `T` normal variables against the same maximum shifted by `s`. This is never higher than the cost of the composition of `T`
Gaussian mechanisms, and it is much lower for large `T`. Numerical, not in Lean: the noise `σ/Δ` for `(1, 1e-5)` is 11.3 against 16.7 for `T = 20`, and 16.6 against 37.3 for `T = 100`.

This does not make Gaussian noise the best choice. AboveThreshold with Laplace noise (scale `2Δ` for the threshold and scale `2Δ` for each query, `ε = 1`,
scores that move in the same direction) is purely `ε`-DP for every `T` (known: arXiv 1603.01699v2, Theorem 4.9; arXiv 2305.01177v2, Lemma 3.1).
In one comparison the difference of its two noises has the standard deviation `4 Δ`. The values here, for `(1, 1e-5)`, are approximately
`3.731 Δ` for `T = 1` and `5.025 Δ` for `T = 2`. So AboveThreshold with Laplace noise is lower from `T = 2` on. For `T = 1` no threshold noise is necessary, and Laplace noise of scale `Δ` has the
standard deviation `1.4 Δ`. So Laplace noise is lower for every `T` at this privacy level (numerical, not in Lean). This
compares only the standard deviation of the noise in one comparison.

"One bit is enough" is a statement about the family of instances, not about each instance. The product over `J` is the probability of "never" in a
different run, which has only the checks of `J`. In one fixed instance another event can be better than "never". An example by hand, not in Lean:
`ε = 0`, two checks, and only the score of check 1 changes. Then the event "no stop at check 1" is better.

## The proof

*One bit.* Induction on `T`. After check 1 the factor `g` becomes `g (1 - q_1)/(1 - p_1)`. If the outcome "stop at check 1" does not help the test
(`p_1 ≤ g q_1`), then check 1 joins the set `J`. If it helps, the set `J` of the other checks is enough. The case `p_1 = 1` is separate.

*Equal thresholds.* Put `r = φ/Φ`. The inequality `r(a) (a + r(a)) < 1` says that a normal variable below `a` has a positive variance. It is proved here with
a derivative and the lower Mills inequality `mills_lt_Phi_neg`. So `x + r(x)` increases, and `r(x + s)/r(x)` does not increase. Then
`ln Φ(x + s) ≤ c + l ln Φ(x)` with equality at `x = a` and with `c, l ≥ 0`. The sum over `J` gives the bound with one threshold.

*The other direction* uses the complement of the event and the factor `e^{-ε}`.

## Limits

The file has the values as a maximum over one real number `a`, not in closed form. It does not treat the publication of the score at the stop, a score
that is a quotient with a private divisor, or scores that move in both directions. It does not treat a stop rule with two sides (stop if the
noisy score leaves an interval).

## Earlier work

We did not find the exact value in the literature; the search was thin. Related bounds: target charging (arXiv 2302.11044, arXiv 2612.17559; Appendix
B.3 of version v1 of the second paper has Gaussian noise and a score with a lower bound, and releases the noisy score after a positive test),
AboveThreshold with Gaussian noise on the threshold and on the queries (Zhu and Wang, NeurIPS 2020; arXiv 2402.06137), and private sequential
tests (arXiv 2508.06377). The statement about one bit is small, so an old source is possible.
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace DPLean.StopTime

/-! ### The law of the stopping time, and one bit -/

/-- The law of the stopping time of `T` checks. `p t` is the probability of a stop at check `t`, given that the run did not stop before.
The outcome `some t` is "stop at check `t`", the outcome `none` is "never". -/
noncomputable def stopLaw {T : ℕ} (p : Fin T → ℝ) : Option (Fin T) → ℝ
  | some t => p t * ∏ i ∈ Finset.Iio t, (1 - p i)
  | none => ∏ i, (1 - p i)

/-- The probability that the stopping time is in the event `A` (a finite set of outcomes). -/
noncomputable def stopProb {T : ℕ} (p : Fin T → ℝ) (A : Finset (Option (Fin T))) : ℝ := ∑ o ∈ A, stopLaw p o

private lemma prod_Iio_succ {T : ℕ} (f : Fin (T + 1) → ℝ) (t : Fin T) :
    ∏ i ∈ Finset.Iio t.succ, f i = f 0 * ∏ i ∈ Finset.Iio t, f i.succ := by
  have h : ∀ (n : ℕ) (g : Fin n → ℝ) (u : Fin n), ∏ i ∈ Finset.Iio u, g i = ∏ i, if i < u then g i else 1 := by
    intro n g u
    rw [← Finset.prod_filter]
    congr 1
    ext i; simp
  rw [h, h, Fin.prod_univ_succ]
  simp [Fin.succ_lt_succ_iff]

/-- One step of the recursion over the checks. -/
private lemma sum_stopLaw_succ {T : ℕ} (p : Fin (T + 1) → ℝ) (f : Option (Fin (T + 1)) → ℝ) :
    ∑ o, stopLaw p o * f o =
      p 0 * f (some 0) + (1 - p 0) * ∑ o, stopLaw (fun t => p t.succ) o * f (o.map Fin.succ) := by
  rw [Fintype.sum_option, Fin.sum_univ_succ, Fintype.sum_option, mul_add, Finset.mul_sum]
  have h0 : Finset.Iio (0 : Fin (T + 1)) = ∅ := by ext i; simp
  simp only [stopLaw, prod_Iio_succ, Fin.prod_univ_succ, Option.map_some, Option.map_none, h0, Finset.prod_empty, mul_one]
  have : ∀ x : Fin T, p x.succ * ((1 - p 0) * ∏ i ∈ Finset.Iio x, (1 - p i.succ)) * f (some x.succ) =
      (1 - p 0) * (p x.succ * (∏ i ∈ Finset.Iio x, (1 - p i.succ)) * f (some x.succ)) := fun x => by ring
  simp only [this]
  ring

/-- The probabilities of all outcomes have the sum one. -/
theorem sum_stopLaw {T : ℕ} (p : Fin T → ℝ) : ∑ o, stopLaw p o = 1 := by
  induction T with
  | zero => rw [Fintype.sum_option]; simp [stopLaw]
  | succ T ih =>
    have h := sum_stopLaw_succ p (fun _ => 1)
    simp only [mul_one, ih] at h
    rw [h]; ring

/-- Each outcome has a nonnegative probability. -/
theorem stopLaw_nonneg {T : ℕ} {p : Fin T → ℝ} (h0 : ∀ t, 0 ≤ p t) (h1 : ∀ t, p t ≤ 1) (o : Option (Fin T)) :
    0 ≤ stopLaw p o := by
  cases o with
  | none => exact Finset.prod_nonneg fun i _ => sub_nonneg.2 (h1 i)
  | some t => exact mul_nonneg (h0 t) (Finset.prod_nonneg fun i _ => sub_nonneg.2 (h1 i))

/-- **One bit is enough**, for each test `f` with values in `[0, 1]`. The run with the smaller stop probabilities `p` is compared with the run
with the larger ones `q`, for each number `T` of checks and each factor `g ≥ 0`. The gain of the test is at most zero, or at most the gain of the
event "never" in the pair of runs that keep only the checks of some set `J`. -/
theorem stopLaw_test_le {T : ℕ} {p q : Fin T → ℝ} (hp : ∀ t, 0 ≤ p t) (hpq : ∀ t, p t ≤ q t) (hq : ∀ t, q t ≤ 1)
    {g : ℝ} (hg : 0 ≤ g) {f : Option (Fin T) → ℝ} (hf0 : ∀ o, 0 ≤ f o) (hf1 : ∀ o, f o ≤ 1) :
    ∑ o, stopLaw p o * f o - g * ∑ o, stopLaw q o * f o ≤ 0 ∨
    ∃ J : Finset (Fin T), ∑ o, stopLaw p o * f o - g * ∑ o, stopLaw q o * f o ≤
      ∏ t ∈ J, (1 - p t) - g * ∏ t ∈ J, (1 - q t) := by
  induction T generalizing g with
  | zero =>
    simp only [Fintype.sum_option, stopLaw, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, add_zero, one_mul]
    rcases le_total g 1 with h | h
    · exact Or.inr ⟨∅, by simp; nlinarith [hf0 none, hf1 none]⟩
    · exact Or.inl (by nlinarith [hf0 none, hf1 none])
  | succ T ih =>
    rw [sum_stopLaw_succ p, sum_stopLaw_succ q]
    set P := ∑ o, stopLaw (fun t => p t.succ) o * f (o.map Fin.succ)
    set Q := ∑ o, stopLaw (fun t => q t.succ) o * f (o.map Fin.succ)
    have f0 := hf0 (some 0)
    have f1 := hf1 (some 0)
    set F := f (some 0)
    have a0 := hp 0
    have a1 := hpq 0
    have a2 := hq 0
    rcases eq_or_lt_of_le (a1.trans a2) with h1 | h1
    · -- the smaller stop probability is one
      have h2 : q 0 = 1 := le_antisymm a2 (h1 ▸ a1)
      rw [h1, h2]
      rcases le_total g 1 with h | h
      · exact Or.inr ⟨∅, by simp; nlinarith⟩
      · exact Or.inl (by nlinarith)
    have h1' : 0 < 1 - p 0 := sub_pos.2 h1
    set g' := g * (1 - q 0) / (1 - p 0) with hg'
    have hgg : (1 - p 0) * g' = g * (1 - q 0) := by rw [hg']; field_simp
    have hg0 : 0 ≤ g' := div_nonneg (mul_nonneg hg (sub_nonneg.2 a2)) h1'.le
    have hval : p 0 * F + (1 - p 0) * P - g * (q 0 * F + (1 - q 0) * Q) =
        (p 0 - g * q 0) * F + (1 - p 0) * (P - g' * Q) := by linear_combination Q * hgg
    rw [hval]
    have IH := ih (p := fun t => p t.succ) (q := fun t => q t.succ) (fun t => hp _) (fun t => hpq _) (fun t => hq _)
      hg0 (f := fun o => f (o.map Fin.succ)) (fun o => hf0 _) (fun o => hf1 _)
    -- the products over a shifted set of checks
    have hs : ∀ (r : Fin (T + 1) → ℝ) (J : Finset (Fin T)),
        ∏ t ∈ J.map (Fin.succEmb T), (1 - r t) = ∏ t ∈ J, (1 - r t.succ) := fun r J => by simp
    have hc : ∀ (r : Fin (T + 1) → ℝ) (J : Finset (Fin T)),
        ∏ t ∈ insert 0 (J.map (Fin.succEmb T)), (1 - r t) = (1 - r 0) * ∏ t ∈ J, (1 - r t.succ) := fun r J => by
      rw [Finset.prod_insert (by simp [Fin.succ_ne_zero]), hs]
    rcases le_or_gt (p 0) (g * q 0) with h2 | h2
    · -- the first check does not help the test
      have h3 : (p 0 - g * q 0) * F ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) f0
      rcases IH with h | ⟨J, h⟩
      · exact Or.inl (by nlinarith)
      · refine Or.inr ⟨insert 0 (J.map (Fin.succEmb T)), ?_⟩
        rw [hc p, hc q]
        have := mul_le_mul_of_nonneg_left h h1'.le
        linear_combination this + h3 - (∏ t ∈ J, (1 - q t.succ)) * hgg
    · have h3 : (p 0 - g * q 0) * F ≤ p 0 - g * q 0 := by nlinarith
      have hempty : P - g' * Q ≤ max 0 (1 - g') → (p 0 - g * q 0) * F + (1 - p 0) * (P - g' * Q) ≤ 1 - g := by
        intro h
        have h4 := mul_le_mul_of_nonneg_left h h1'.le
        rcases max_cases 0 (1 - g') with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h4
        · have hg1 : g < 1 := by
            by_contra hcon
            nlinarith
          nlinarith
        · nlinarith
      rcases IH with h | ⟨J, h⟩
      · exact Or.inr ⟨∅, by simpa using hempty (h.trans (le_max_left _ _))⟩
      · by_cases hJ : ∏ t ∈ J, (1 - p t.succ) - g' * ∏ t ∈ J, (1 - q t.succ) ≤ 1 - g'
        · exact Or.inr ⟨∅, by simpa using hempty ((h.trans hJ).trans (le_max_right _ _))⟩
        · refine Or.inr ⟨J.map (Fin.succEmb T), ?_⟩
          rw [hs p, hs q]
          have hQ1 : ∏ t ∈ J, (1 - q t.succ) ≤ 1 :=
            Finset.prod_le_one₀ (fun t _ => sub_nonneg.2 (hq _)) fun t _ => by linarith [hp t.succ, hpq t.succ]
          set P' := ∏ t ∈ J, (1 - p t.succ)
          set Q' := ∏ t ∈ J, (1 - q t.succ)
          push Not at hJ
          have h4 := mul_le_mul_of_nonneg_left h h1'.le
          -- `(1 - p) p (1 - P') ≤ (1 - p) g q (1 - Q')`
          have h5 : (1 - p 0) * (p 0 * (1 - P')) ≤ (1 - p 0) * (g * q 0 * (1 - Q')) := by
            have e1 : p 0 * ((1 - p 0) * (1 - P')) ≤ p 0 * ((1 - p 0) * (g' * (1 - Q'))) := by
              gcongr; linarith
            have e2 : 0 ≤ g * (1 - Q') * (q 0 - p 0) :=
              mul_nonneg (mul_nonneg hg (sub_nonneg.2 hQ1)) (sub_nonneg.2 a1)
            have e3 : p 0 * ((1 - p 0) * (g' * (1 - Q'))) = p 0 * (1 - Q') * (g * (1 - q 0)) := by
              rw [← hgg]; ring
            nlinarith
          have h6 := le_of_mul_le_mul_left h5 h1'
          have h7 : (1 - p 0) * (P' - g' * Q') = (1 - p 0) * P' - g * (1 - q 0) * Q' := by
            linear_combination (-Q') * hgg
          rw [h7] at h4
          linarith

/-- The largest gain of the event "never" over the sets `J` of checks: `max_J (∏_{t ∈ J} (1 - p_t) - g ∏_{t ∈ J} (1 - q_t))`. -/
noncomputable def oneBitGain {T : ℕ} (p q : Fin T → ℝ) (g : ℝ) : ℝ :=
  (Finset.univ : Finset (Finset (Fin T))).sup' ⟨∅, Finset.mem_univ _⟩ fun J => ∏ t ∈ J, (1 - p t) - g * ∏ t ∈ J, (1 - q t)

private lemma stopProb_eq_sum {T : ℕ} (p : Fin T → ℝ) (A : Finset (Option (Fin T))) :
    stopProb p A = ∑ o, stopLaw p o * (if o ∈ A then 1 else 0) := by
  simp [stopProb]

private lemma stopProb_cases {T : ℕ} {p q : Fin T → ℝ} (hp : ∀ t, 0 ≤ p t) (hpq : ∀ t, p t ≤ q t) (hq : ∀ t, q t ≤ 1)
    {g : ℝ} (hg : 0 ≤ g) (A : Finset (Option (Fin T))) :
    stopProb p A - g * stopProb q A ≤ 0 ∨
    ∃ J : Finset (Fin T), stopProb p A - g * stopProb q A ≤ ∏ t ∈ J, (1 - p t) - g * ∏ t ∈ J, (1 - q t) := by
  rw [stopProb_eq_sum, stopProb_eq_sum]
  exact stopLaw_test_le hp hpq hq hg (fun o => by split_ifs <;> norm_num) (fun o => by split_ifs <;> norm_num)

/-- **One bit is enough**, for events: `P(τ ∈ A) - g Q(τ ∈ A) ≤ max(0, max_J (∏_J (1 - p_t) - g ∏_J (1 - q_t)))`, for each number `T` of checks,
each `g ≥ 0` and all stop probabilities `0 ≤ p_t ≤ q_t ≤ 1`. -/
theorem stopProb_sub_le_oneBitGain {T : ℕ} {p q : Fin T → ℝ} (hp : ∀ t, 0 ≤ p t) (hpq : ∀ t, p t ≤ q t) (hq : ∀ t, q t ≤ 1)
    {g : ℝ} (hg : 0 ≤ g) (A : Finset (Option (Fin T))) :
    stopProb p A - g * stopProb q A ≤ max 0 (oneBitGain p q g) := by
  rcases stopProb_cases hp hpq hq hg A with h | ⟨J, h⟩
  · exact h.trans (le_max_left _ _)
  · exact (h.trans (Finset.le_sup' (fun J => ∏ t ∈ J, (1 - p t) - g * ∏ t ∈ J, (1 - q t)) (Finset.mem_univ J))).trans (le_max_right _ _)

/-! ### The analytic fact: equal thresholds are best -/

private lemma tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have h : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [h, ← mul_zero (√(2 * Real.pi))⁻¹]
  refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
  have h2 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  refine (tendsto_neg_atTop_atBot.comp (h2.atTop_div_const (r := 2) (by norm_num))).congr fun y => ?_
  simp [neg_div]

/-- `Φ² - a φ Φ - φ²`. -/
private noncomputable def varGap (a : ℝ) : ℝ := Phi a ^ 2 - a * phi a * Phi a - phi a ^ 2

private lemma varGap_strictMono : StrictMono varGap := by
  have hd : ∀ a, HasDerivAt varGap (phi a * ((1 + a ^ 2) * Phi a + a * phi a)) a := fun a => by
    refine ((((hasDerivAt_Phi a).pow 2).sub (((hasDerivAt_id a).mul (hasDerivAt_phi a)).mul (hasDerivAt_Phi a))).sub
      ((hasDerivAt_phi a).pow 2)).congr_deriv ?_
    simp only [id, Pi.mul_apply]
    push_cast
    ring
  refine strictMono_of_deriv_pos fun a => ?_
  rw [(hd a).deriv]
  refine mul_pos (phi_pos a) ?_
  rcases le_or_gt 0 a with h | h
  · have := Phi_pos a; have := phi_pos a; positivity
  · have h1 := mills_lt_Phi_neg (neg_pos.2 h)
    rw [neg_neg, phi_neg, neg_sq, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h1
    linarith

/-- The Mills ratio inequality `r(a) (a + r(a)) < 1` for `r = φ/Φ`, without fractions. In other words, the variance `1 - a r(a) - r(a)²` of a
standard normal variable below `a` is positive. -/
theorem phi_mul_lt_Phi_sq (a : ℝ) : phi a * (a * Phi a + phi a) < Phi a ^ 2 := by
  have h0 : ∀ a, 0 ≤ varGap a := fun a => by
    have hlim : Tendsto (fun t => -(phi t) ^ 2) atTop (𝓝 0) := by simpa using (tendsto_phi_atTop.pow 2).neg
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (max 0 (-a))] with t ht
    have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
    have ht1 : -t ≤ a := by linarith [(le_max_right 0 (-a)).trans_lt ht]
    refine le_trans ?_ (varGap_strictMono.monotone ht1)
    rw [varGap, phi_neg]
    have := mul_pos (mul_pos ht0 (phi_pos t)) (Phi_pos (-t))
    nlinarith [sq_nonneg (Phi (-t))]
  have h1 := (h0 (a - 1)).trans_lt (varGap_strictMono (by linarith : a - 1 < a))
  rw [varGap] at h1
  nlinarith

private lemma hasDerivAt_logPhi (x : ℝ) : HasDerivAt (fun x => Real.log (Phi x)) (phi x / Phi x) x :=
  (hasDerivAt_Phi x).log (Phi_pos x).ne'

private lemma hasDerivAt_ratio (x : ℝ) :
    HasDerivAt (fun x => phi x / Phi x) (-(phi x * (x * Phi x + phi x)) / Phi x ^ 2) x := by
  refine ((hasDerivAt_phi x).div (hasDerivAt_Phi x) (Phi_pos x).ne').congr_deriv ?_
  congr 1; ring

/-- `x + φ(x)/Φ(x)` is strictly increasing. This is minus the derivative of `ln (φ/Φ)`. -/
theorem strictMono_add_ratio : StrictMono fun x : ℝ => x + phi x / Phi x := by
  refine strictMono_of_deriv_pos fun x => ?_
  have hd : HasDerivAt (fun x : ℝ => x + phi x / Phi x) (1 + -(phi x * (x * Phi x + phi x)) / Phi x ^ 2) x :=
    (hasDerivAt_id x).add (hasDerivAt_ratio x)
  rw [hd.deriv, neg_div, ← sub_eq_add_neg, sub_pos,
    div_lt_one (pow_pos (Phi_pos x) 2)]
  exact phi_mul_lt_Phi_sq x

private lemma ratio_pos (x : ℝ) : 0 < phi x / Phi x := div_pos (phi_pos x) (Phi_pos x)

/-- With `r = φ/Φ`, the quotient `r(x + s) / r(x)` does not increase in `x`, for `s ≥ 0`. -/
theorem antitone_ratio_shift {s : ℝ} (hs : 0 ≤ s) :
    Antitone fun x : ℝ => (phi (x + s) / Phi (x + s)) / (phi x / Phi x) := by
  have hl : ∀ x, HasDerivAt (fun x => Real.log (phi x / Phi x)) (-(x + phi x / Phi x)) x := fun x => by
    refine ((hasDerivAt_ratio x).log (ratio_pos x).ne').congr_deriv ?_
    have := phi_pos x; have := Phi_pos x
    field_simp
  have hd : ∀ x, HasDerivAt (fun x => Real.log (phi (x + s) / Phi (x + s)) - Real.log (phi x / Phi x))
      (-(x + s + phi (x + s) / Phi (x + s)) - -(x + phi x / Phi x)) x := fun x =>
    ((hl (x + s)).comp_add_const x s).sub (hl x)
  have ha : Antitone fun x => Real.log (phi (x + s) / Phi (x + s)) - Real.log (phi x / Phi x) := by
    refine antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv]
    have := strictMono_add_ratio.monotone (by linarith : x ≤ x + s)
    linarith
  intro x y hxy
  have h := ha hxy
  simp only at h ⊢
  rw [← Real.log_div (ratio_pos _).ne' (ratio_pos _).ne', ← Real.log_div (ratio_pos _).ne' (ratio_pos _).ne'] at h
  exact (Real.log_le_log_iff (div_pos (ratio_pos _) (ratio_pos _)) (div_pos (ratio_pos _) (ratio_pos _))).1 h

/-- `ln Φ(x + s)` is below a line in `ln Φ(x)`, with equality at `x = a`. The slope and the constant are nonnegative. -/
private lemma log_Phi_shift_le {s : ℝ} (hs : 0 ≤ s) (a : ℝ) : ∃ l c : ℝ, 0 ≤ l ∧ 0 ≤ c ∧
    Real.log (Phi (a + s)) = c + l * Real.log (Phi a) ∧ ∀ x, Real.log (Phi (x + s)) ≤ c + l * Real.log (Phi x) := by
  set l := (phi (a + s) / Phi (a + s)) / (phi a / Phi a) with hl
  set h : ℝ → ℝ := fun x => Real.log (Phi (x + s)) - l * Real.log (Phi x) with hh
  have hd : ∀ x, HasDerivAt h (phi (x + s) / Phi (x + s) - l * (phi x / Phi x)) x := fun x =>
    ((hasDerivAt_logPhi (x + s)).comp_add_const x s).sub ((hasDerivAt_logPhi x).const_mul l)
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hmax : ∀ x, h x ≤ h a := fun x => by
    rcases le_total x a with hx | hx
    · refine monotoneOn_of_deriv_nonneg (convex_Iic a) hc.continuousOn (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_) hx self_mem_Iic hx
      rw [interior_Iic] at hy
      rw [(hd y).deriv, sub_nonneg, ← le_div_iff₀ (ratio_pos y)]
      exact antitone_ratio_shift hs (le_of_lt hy)
    · refine antitoneOn_of_deriv_nonpos (convex_Ici a) hc.continuousOn (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_) self_mem_Ici hx hx
      rw [interior_Ici] at hy
      rw [(hd y).deriv, sub_nonpos, ← div_le_iff₀ (ratio_pos y)]
      exact antitone_ratio_shift hs (le_of_lt hy)
  have hlim : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => Real.log (Phi x)) atTop (𝓝 0) := by
      simpa using tendsto_Phi_atTop.log one_ne_zero
    simpa using (h1.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).sub (h1.const_mul l)
  refine ⟨l, h a, (div_pos (ratio_pos _) (ratio_pos _)).le, le_of_tendsto hlim (Eventually.of_forall hmax), ?_, fun x => ?_⟩
  · simp only [hh]; ring
  · have := hmax x
    simp only [hh] at this ⊢
    linarith

/-- **Equal thresholds are best.** For a nonempty set `J` of at most `T` checks there is one threshold `b` for `T` checks with the same probability
of "never" in the one run and a probability of "never" that is not smaller in the shifted run. -/
theorem prod_Phi_shift_le {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {T : ℕ} (hT : J.card ≤ T) {s : ℝ} (hs : 0 ≤ s) (a : ι → ℝ) :
    ∃ b : ℝ, ∏ t ∈ J, Phi (a t) = Phi b ^ T ∧ ∏ t ∈ J, Phi (a t + s) ≤ Phi (b + s) ^ T := by
  classical
  have hT0 : T ≠ 0 := by have := hJ.card_pos; omega
  set P := ∏ t ∈ J, Phi (a t) with hP
  have hP0 : 0 < P := Finset.prod_pos fun t _ => Phi_pos _
  have hP1 : P < 1 := by
    obtain ⟨j, hj⟩ := hJ
    rw [hP, ← Finset.mul_prod_erase J _ hj]
    have h1 : ∏ t ∈ J.erase j, Phi (a t) ≤ 1 := Finset.prod_le_one₀ (fun t _ => (Phi_pos _).le) fun t _ => (Phi_lt_one _).le
    exact (mul_le_of_le_one_right (Phi_pos _).le h1).trans_lt (Phi_lt_one _)
  have hr0 : 0 < P ^ ((T : ℝ)⁻¹) := Real.rpow_pos_of_pos hP0 _
  have hr1 : P ^ ((T : ℝ)⁻¹) < 1 := Real.rpow_lt_one hP0.le hP1 (by positivity)
  refine ⟨probit (P ^ ((T : ℝ)⁻¹)), ?_, ?_⟩
  · rw [Phi_probit hr0 hr1, Real.rpow_inv_natCast_pow hP0.le hT0]
  set b := probit (P ^ ((T : ℝ)⁻¹)) with hb
  have hbT : Phi b ^ T = P := by rw [hb, Phi_probit hr0 hr1, Real.rpow_inv_natCast_pow hP0.le hT0]
  obtain ⟨l, c, hl, hc, he, hle⟩ := log_Phi_shift_le hs b
  have hlog : ∑ t ∈ J, Real.log (Phi (a t)) = T * Real.log (Phi b) := by
    rw [← Real.log_pow, hbT, hP, Real.log_prod fun t _ => (Phi_pos _).ne']
  refine (Real.log_le_log_iff (Finset.prod_pos fun t _ => Phi_pos _) (pow_pos (Phi_pos _) _)).1 ?_
  rw [Real.log_prod fun t _ => (Phi_pos _).ne', Real.log_pow, he]
  calc ∑ t ∈ J, Real.log (Phi (a t + s)) ≤ ∑ t ∈ J, (c + l * Real.log (Phi (a t))) := Finset.sum_le_sum fun t _ => hle _
    _ = J.card * c + l * (T * Real.log (Phi b)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hlog]
    _ ≤ T * c + l * (T * Real.log (Phi b)) := by gcongr
    _ = _ := by ring

/-! ### The two profiles -/

/-- The gain of the event "never" for `T` checks with the same threshold `a`: `Φ(a + s)^T - e^ε Φ(a)^T`. The first run is the one that stops
less often. -/
noncomputable def lateGap (T : ℕ) (s ε a : ℝ) : ℝ := Phi (a + s) ^ T - Real.exp ε * Phi a ^ T

/-- The gain of the event "stop at some check" for `T` checks with the same threshold `a`: `1 - Φ(a)^T - e^ε (1 - Φ(a + s)^T)`. The first run is the
one that stops more often. -/
noncomputable def earlyGap (T : ℕ) (s ε a : ℝ) : ℝ := 1 - Phi a ^ T - Real.exp ε * (1 - Phi (a + s) ^ T)

/-- The supremum of `lateGap` over the threshold. It is attained for `T ≥ 1`, `s > 0`, `ε ≥ 0` (`exists_lateGap_eq`). -/
noncomputable def lateProfile (T : ℕ) (s ε : ℝ) : ℝ := ⨆ a, lateGap T s ε a

/-- The supremum of `earlyGap` over the threshold. It is attained for `T ≥ 1`, `s > 0`, `ε ≥ 0` (`exists_earlyGap_eq`). -/
noncomputable def earlyProfile (T : ℕ) (s ε : ℝ) : ℝ := ⨆ a, earlyGap T s ε a

private lemma pow_Phi_mem (T : ℕ) (x : ℝ) : 0 ≤ Phi x ^ T ∧ Phi x ^ T ≤ 1 :=
  ⟨pow_nonneg (Phi_pos x).le T, pow_le_one₀ (Phi_pos x).le (Phi_lt_one x).le⟩

private lemma bddAbove_lateGap (T : ℕ) (s ε : ℝ) : BddAbove (range (lateGap T s ε)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  have h1 := pow_Phi_mem T (a + s)
  have := mul_nonneg (Real.exp_pos ε).le (pow_Phi_mem T a).1
  simp only [lateGap]; linarith

private lemma bddAbove_earlyGap (T : ℕ) (s ε : ℝ) : BddAbove (range (earlyGap T s ε)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  have h1 := pow_Phi_mem T a
  have := mul_nonneg (Real.exp_pos ε).le (sub_nonneg.2 (pow_Phi_mem T (a + s)).2)
  simp only [earlyGap]; linarith

/-- Each threshold gives at most the supremum. -/
theorem lateGap_le (T : ℕ) (s ε a : ℝ) : lateGap T s ε a ≤ lateProfile T s ε := le_ciSup (bddAbove_lateGap T s ε) a

/-- Each threshold gives at most the supremum. -/
theorem earlyGap_le (T : ℕ) (s ε a : ℝ) : earlyGap T s ε a ≤ earlyProfile T s ε := le_ciSup (bddAbove_earlyGap T s ε) a

private lemma tendsto_pow_atBot {T : ℕ} (hT : T ≠ 0) (s : ℝ) : Tendsto (fun a => Phi (a + s) ^ T) atBot (𝓝 0) := by
  simpa [zero_pow hT, Function.comp_def] using (tendsto_Phi_atBot.comp (tendsto_atBot_add_const_right atBot s tendsto_id)).pow T

private lemma tendsto_pow_atTop (T : ℕ) (s : ℝ) : Tendsto (fun a => Phi (a + s) ^ T) atTop (𝓝 1) := by
  simpa [Function.comp_def] using (tendsto_Phi_atTop.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).pow T

private lemma lateGap_atBot {T : ℕ} (hT : T ≠ 0) (s ε : ℝ) : Tendsto (lateGap T s ε) atBot (𝓝 0) := by
  unfold lateGap; simpa using (tendsto_pow_atBot hT s).sub ((tendsto_pow_atBot hT 0).const_mul (Real.exp ε))

private lemma lateGap_atTop (T : ℕ) (s ε : ℝ) : Tendsto (lateGap T s ε) atTop (𝓝 (1 - Real.exp ε)) := by
  unfold lateGap; simpa using (tendsto_pow_atTop T s).sub ((tendsto_pow_atTop T 0).const_mul (Real.exp ε))

private lemma earlyGap_atBot {T : ℕ} (hT : T ≠ 0) (s ε : ℝ) : Tendsto (earlyGap T s ε) atBot (𝓝 (1 - Real.exp ε)) := by
  unfold earlyGap; simpa using ((tendsto_pow_atBot hT 0).const_sub 1).sub (((tendsto_pow_atBot hT s).const_sub 1).const_mul (Real.exp ε))

private lemma earlyGap_atTop (T : ℕ) (s ε : ℝ) : Tendsto (earlyGap T s ε) atTop (𝓝 0) := by
  unfold earlyGap; simpa using ((tendsto_pow_atTop T 0).const_sub 1).sub (((tendsto_pow_atTop T s).const_sub 1).const_mul (Real.exp ε))

/-- The profile is nonnegative for `T ≥ 1`. -/
theorem lateProfile_nonneg {T : ℕ} (hT : T ≠ 0) (s ε : ℝ) : 0 ≤ lateProfile T s ε :=
  le_of_tendsto (lateGap_atBot hT s ε) (Eventually.of_forall (lateGap_le T s ε))

/-- The profile is nonnegative. -/
theorem earlyProfile_nonneg (T : ℕ) (s ε : ℝ) : 0 ≤ earlyProfile T s ε :=
  le_of_tendsto (earlyGap_atTop T s ε) (Eventually.of_forall (earlyGap_le T s ε))

/-- In the lower tail a shift multiplies the distribution function by any factor. -/
private lemma exists_mul_Phi_le {s K : ℝ} (hs : 0 < s) (hK : 0 < K) : ∃ x, K * Phi x ≤ Phi (x + s) := by
  refine ⟨-((Real.log K + s ^ 2 / 2) / s), ?_⟩
  set z := (Real.log K + s ^ 2 / 2) / s with hz
  have h := gaussCall_nonneg s (Real.exp (s * z - s ^ 2 / 2))
  rw [gaussCall_eq hs] at h
  have e1 : -(s * z - s ^ 2 / 2) / s + s / 2 = -z + s := by field_simp; ring
  have e2 : -(s * z - s ^ 2 / 2) / s - s / 2 = -z := by field_simp; ring
  have e3 : s * z - s ^ 2 / 2 = Real.log K := by rw [hz]; field_simp; ring
  rw [e1, e2, e3, Real.exp_log hK] at h
  linarith

private lemma exists_max {F : ℝ → ℝ} (hF : Continuous F) {l m x : ℝ} (hl : Tendsto F atBot (𝓝 l)) (hm : Tendsto F atTop (𝓝 m))
    (h1 : l < F x) (h2 : m < F x) : ∃ a, ∀ y, F y ≤ F a := by
  refine hF.exists_forall_ge' x ?_
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  exact ⟨(hl.eventually_lt_const h1).mono fun _ => le_of_lt, (hm.eventually_lt_const h2).mono fun _ => le_of_lt⟩

/-- The supremum `lateProfile` is attained at a finite threshold, and it is positive. -/
theorem exists_lateGap_eq {T : ℕ} (hT : T ≠ 0) {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) :
    ∃ a, 0 < lateGap T s ε a ∧ lateGap T s ε a = lateProfile T s ε := by
  have hg : 1 ≤ Real.exp ε := Real.one_le_exp hε
  obtain ⟨x, hx⟩ := exists_mul_Phi_le hs (by positivity : 0 < Real.exp ε + 1)
  have hpos : 0 < lateGap T s ε x := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity) (Phi_pos x).le) hx T
    rw [mul_pow] at h1
    have h2 : Real.exp ε + 1 ≤ (Real.exp ε + 1) ^ T := le_self_pow₀ (by linarith) hT
    have h3 := pow_pos (Phi_pos x) T
    have h4 := mul_le_mul_of_nonneg_right h2 h3.le
    simp only [lateGap]; linarith
  have hc : Continuous (lateGap T s ε) := by
    have := continuous_Phi
    unfold lateGap; fun_prop
  obtain ⟨a, ha⟩ := exists_max hc (lateGap_atBot hT s ε) (lateGap_atTop T s ε) hpos (by linarith)
  exact ⟨a, hpos.trans_le (ha x), le_antisymm (lateGap_le T s ε a) (ciSup_le ha)⟩

/-- The supremum `earlyProfile` is attained at a finite threshold, and it is positive. -/
theorem exists_earlyGap_eq {T : ℕ} (hT : T ≠ 0) {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) :
    ∃ a, 0 < earlyGap T s ε a ∧ earlyGap T s ε a = earlyProfile T s ε := by
  have hg : 1 ≤ Real.exp ε := Real.one_le_exp hε
  obtain ⟨x, hx⟩ := exists_mul_Phi_le hs (by positivity : 0 < Real.exp ε * T + 1)
  have hpos : 0 < earlyGap T s ε (-(x + s)) := by
    have e : -(x + s) + s = -x := by ring
    have h1 : Phi (-(x + s)) ^ T ≤ Phi (-(x + s)) := pow_le_of_le_one (Phi_pos _).le (Phi_lt_one _).le hT
    have h2 : 1 - T * Phi x ≤ Phi (-x) ^ T := by
      have := one_add_mul_le_pow (a := -Phi x) (by linarith [Phi_lt_one x]) T
      rw [Phi_neg, sub_eq_add_neg 1 (Phi x)]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
    rw [Phi_neg] at h1
    simp only [earlyGap, e, Phi_neg (x + s)]
    nlinarith [Phi_pos x]
  have hc : Continuous (earlyGap T s ε) := by
    have := continuous_Phi
    unfold earlyGap; fun_prop
  obtain ⟨a, ha⟩ := exists_max hc (earlyGap_atBot hT s ε) (earlyGap_atTop T s ε) (by linarith) hpos
  exact ⟨a, hpos.trans_le (ha _), le_antisymm (earlyGap_le T s ε a) (ciSup_le ha)⟩

/-! ### The bound for Gaussian noise, with the stop probabilities -/

private lemma prod_shift_le {T : ℕ} {s : ℝ} (hs : 0 ≤ s) {a d : Fin T → ℝ} (hds : ∀ t, d t ≤ s) {J : Finset (Fin T)} (hJ : J.Nonempty) :
    ∃ b, ∏ t ∈ J, Phi (a t) = Phi b ^ T ∧ ∏ t ∈ J, Phi (a t + d t) ≤ Phi (b + s) ^ T := by
  obtain ⟨b, h1, h2⟩ := prod_Phi_shift_le hJ (T := T) (by simpa using Finset.card_le_univ J) hs a
  refine ⟨b, h1, le_trans (Finset.prod_le_prod₀ (fun t _ => (Phi_pos _).le) fun t _ => ?_) h2⟩
  exact Phi_strictMono.monotone (by linarith [hds t])

/-- **The upper bound, the run that stops less often against the other run.** `a_t` is the scaled threshold at check `t` in the second run. In the
first run it is larger by `d_t ∈ [0, s]`. For `T ≥ 1` checks, each event has a gain of at most `lateProfile T s ε`. -/
theorem stopProb_late_le {T : ℕ} (hT : T ≠ 0) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (a d : Fin T → ℝ) (hd : ∀ t, 0 ≤ d t) (hds : ∀ t, d t ≤ s)
    (A : Finset (Option (Fin T))) :
    stopProb (fun t => 1 - Phi (a t + d t)) A - Real.exp ε * stopProb (fun t => 1 - Phi (a t)) A ≤ lateProfile T s ε := by
  have hg := Real.one_le_exp hε
  have h0 := lateProfile_nonneg hT s ε
  rcases stopProb_cases (p := fun t => 1 - Phi (a t + d t)) (q := fun t => 1 - Phi (a t)) (fun t => by linarith [Phi_lt_one (a t + d t)])
    (fun t => sub_le_sub_left (Phi_strictMono.monotone (by linarith [hd t])) 1) (fun t => by linarith [Phi_pos (a t)])
    (Real.exp_pos ε).le A with h | ⟨J, h⟩
  · exact h.trans h0
  simp only [sub_sub_cancel] at h
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp only [Finset.prod_empty] at h
    linarith
  · obtain ⟨b, h1, h2⟩ := prod_shift_le (a := a) hs hds hJ
    have h3 := lateGap_le T s ε b
    rw [lateGap] at h3
    rw [h1] at h
    linarith

/-- **The upper bound, the run that stops more often against the other run**, for each number `T` of checks. -/
theorem stopProb_early_le {T : ℕ} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (a d : Fin T → ℝ) (hd : ∀ t, 0 ≤ d t) (hds : ∀ t, d t ≤ s)
    (A : Finset (Option (Fin T))) :
    stopProb (fun t => 1 - Phi (a t)) A - Real.exp ε * stopProb (fun t => 1 - Phi (a t + d t)) A ≤ earlyProfile T s ε := by
  have hg := Real.one_le_exp hε
  have hg0 := Real.exp_pos ε
  have h0 := earlyProfile_nonneg T s ε
  have hc : ∀ r : Fin T → ℝ, stopProb r A = 1 - stopProb r Aᶜ := fun r => by
    rw [← sum_stopLaw r, stopProb, stopProb, ← Finset.sum_add_sum_compl A]; ring
  rw [hc, hc]
  set P := stopProb (fun t => 1 - Phi (a t + d t)) Aᶜ
  set Q := stopProb (fun t => 1 - Phi (a t)) Aᶜ
  -- the factor `e^{-ε} ≤ 1` for the complement
  have hinv : ∀ x y : ℝ, P - (Real.exp ε)⁻¹ * Q ≤ x - (Real.exp ε)⁻¹ * y → Real.exp ε * P - Q ≤ Real.exp ε * x - y := fun x y h => by
    have := mul_le_mul_of_nonneg_left h hg0.le
    rwa [mul_sub, mul_sub, mul_inv_cancel_left₀ hg0.ne', mul_inv_cancel_left₀ hg0.ne'] at this
  rcases stopProb_cases (p := fun t => 1 - Phi (a t + d t)) (q := fun t => 1 - Phi (a t)) (fun t => by linarith [Phi_lt_one (a t + d t)])
    (fun t => sub_le_sub_left (Phi_strictMono.monotone (by linarith [hd t])) 1) (fun t => by linarith [Phi_pos (a t)])
    (inv_pos.2 hg0).le Aᶜ with h | ⟨J, h⟩
  · have := hinv 0 0 (by simpa using h)
    linarith
  simp only [sub_sub_cancel] at h
  have h' := hinv _ _ h
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp only [Finset.prod_empty] at h'
    linarith
  · obtain ⟨b, h1, h2⟩ := prod_shift_le (a := a) hs hds hJ
    have h3 := earlyGap_le T s ε b
    rw [earlyGap] at h3
    rw [h1] at h'
    have h4 := mul_le_mul_of_nonneg_left h2 hg0.le
    linarith

/-! ### The mechanism: independent Gaussian noise at each check -/

/-- The stopping time for the thresholds `c` and the noisy scores `x`: the smallest check `t` with `c t ≤ x t`, or `none` if there is no such
check. -/
noncomputable def stopTime {T : ℕ} (c x : Fin T → ℝ) : Option (Fin T) :=
  if h : (Finset.univ.filter fun t => c t ≤ x t).Nonempty then some (Finset.min' _ h) else none

/-- The outcome is "never" exactly if each noisy score is below its threshold. -/
theorem stopTime_eq_none_iff {T : ℕ} (c x : Fin T → ℝ) : stopTime c x = none ↔ ∀ i, x i < c i := by
  simp [stopTime, Finset.filter_nonempty_iff]

/-- The outcome is `t` exactly if check `t` is the earliest check at which the noisy score is not below the threshold. -/
theorem stopTime_eq_some_iff {T : ℕ} (c x : Fin T → ℝ) (t : Fin T) : stopTime c x = some t ↔ c t ≤ x t ∧ ∀ i < t, x i < c i := by
  unfold stopTime
  split_ifs with h
  · rw [Option.some_inj, Finset.min'_eq_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => forall_congr' fun i => by rw [← not_lt, ← not_lt, not_imp_not]
  · simp only [false_iff, not_and]
    exact fun ht _ => h ⟨t, by simpa using ht⟩

/-- The law of the `T` noisy scores: the score `v t` plus independent `N(0, σ²)` noise at each check. -/
noncomputable def scoreLaw {T : ℕ} (σ : ℝ≥0) (v : Fin T → ℝ) : Measure (Fin T → ℝ) := Measure.pi fun t => gaussianReal (v t) (σ ^ 2)

instance {T : ℕ} (σ : ℝ≥0) (v : Fin T → ℝ) : IsProbabilityMeasure (scoreLaw σ v) := by unfold scoreLaw; infer_instance

private lemma gauss_Ici {σ : ℝ≥0} (hσ : σ ≠ 0) (m c : ℝ) : (gaussianReal m (σ ^ 2)).real (Ici c) = 1 - Phi ((c - m) / σ) := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  have h := gaussianReal_Ici_eq_stdNormalCDF hσ m (-(c / σ))
  have e1 : -((σ : ℝ) * -(c / σ)) = c := by field_simp
  have e2 : -(c / (σ : ℝ)) + m / σ = -((c - m) / σ) := by ring
  rw [e1, e2] at h
  rw [measureReal_def, h, ← ofReal_Phi, ENNReal.toReal_ofReal (Phi_pos _).le, Phi_neg]

private lemma gauss_Iio {σ : ℝ≥0} (hσ : σ ≠ 0) (m c : ℝ) : (gaussianReal m (σ ^ 2)).real (Iio c) = Phi ((c - m) / σ) := by
  rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici, gauss_Ici hσ]; ring

private lemma scoreLaw_box {T : ℕ} (σ : ℝ≥0) (v : Fin T → ℝ) (B : Fin T → Set ℝ) :
    (scoreLaw σ v).real (Set.univ.pi B) = ∏ i, (gaussianReal (v i) (σ ^ 2)).real (B i) := by
  rw [scoreLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma preimage_none {T : ℕ} (c : Fin T → ℝ) : stopTime c ⁻¹' {none} = Set.univ.pi fun i => Iio (c i) := by
  ext x; simp [stopTime_eq_none_iff]

private lemma preimage_some {T : ℕ} (c : Fin T → ℝ) (t : Fin T) :
    stopTime c ⁻¹' {some t} = Set.univ.pi fun i => if i < t then Iio (c i) else if i = t then Ici (c i) else Set.univ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, stopTime_eq_some_iff, Set.mem_univ_pi]
  constructor
  · rintro ⟨h1, h2⟩ i
    split_ifs with h h'
    · exact h2 i h
    · exact h' ▸ h1
    · trivial
  · intro h
    refine ⟨by simpa using h t, fun i hi => by simpa [hi] using h i⟩

private lemma measurableSet_fibre {T : ℕ} (c : Fin T → ℝ) (o : Option (Fin T)) : MeasurableSet (stopTime c ⁻¹' {o}) := by
  cases o with
  | none => rw [preimage_none]; exact MeasurableSet.univ_pi fun i => measurableSet_Iio
  | some t =>
    rw [preimage_some]
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    exacts [measurableSet_Iio, measurableSet_Ici, MeasurableSet.univ]

/-- The law of the stopping time of the mechanism is `stopLaw`, with the stop probabilities `1 - Φ((c_t - v_t)/σ)`. -/
theorem scoreLaw_stopTime {T : ℕ} {σ : ℝ≥0} (hσ : σ ≠ 0) (c v : Fin T → ℝ) (A : Finset (Option (Fin T))) :
    (scoreLaw σ v).real (stopTime c ⁻¹' A) = stopProb (fun t => 1 - Phi ((c t - v t) / σ)) A := by
  rw [← sum_measureReal_preimage_singleton A fun o _ => measurableSet_fibre c o, stopProb]
  refine Finset.sum_congr rfl fun o _ => ?_
  cases o with
  | none =>
    rw [preimage_none, scoreLaw_box, stopLaw]
    exact Finset.prod_congr rfl fun i _ => by rw [gauss_Iio hσ, sub_sub_cancel]
  | some t =>
    rw [preimage_some, scoreLaw_box, stopLaw]
    have h : ∀ i, (gaussianReal (v i) (σ ^ 2)).real (if i < t then Iio (c i) else if i = t then Ici (c i) else Set.univ) =
        (if i < t then 1 - (1 - Phi ((c i - v i) / σ)) else 1) * (if i = t then 1 - Phi ((c i - v i) / σ) else 1) := fun i => by
      split_ifs with h1 h2 h2
      · exact absurd h2 h1.ne
      · rw [gauss_Iio hσ]; ring
      · rw [gauss_Ici hσ]; ring
      · simp
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ t, ← Finset.prod_filter, mul_comm]
    simp only [Finset.mem_univ, ite_true]
    congr 2
    ext i; simp

/-- Two lists of scores of the same `T` checks: one patient lowers each score by a value in `[0, Δ]`, in the same direction at each check. -/
def ScoreAdj {T : ℕ} (Δ : ℝ) (u v : Fin T → ℝ) : Prop := ∀ t, u t ≤ v t ∧ v t ≤ u t + Δ

/-- **The guarantee, the smaller scores against the larger scores**, for `T ≥ 1` checks, all thresholds and each event about the stopping time. -/
theorem stopTime_late_le {T : ℕ} (hT : T ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) {u v : Fin T → ℝ}
    (h : ScoreAdj Δ u v) (c : Fin T → ℝ) (A : Finset (Option (Fin T))) :
    (scoreLaw σ u).real (stopTime c ⁻¹' A) - Real.exp ε * (scoreLaw σ v).real (stopTime c ⁻¹' A) ≤ lateProfile T (Δ / σ) ε := by
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast pos_iff_ne_zero.2 hσ
  rw [scoreLaw_stopTime hσ, scoreLaw_stopTime hσ]
  have h1 := stopProb_late_le hT (div_nonneg hΔ hσ'.le) hε (fun t => (c t - v t) / σ) (fun t => (v t - u t) / σ)
    (fun t => div_nonneg (sub_nonneg.2 (h t).1) hσ'.le) (fun t => by gcongr; linarith [(h t).2]) A
  simpa only [← add_div, sub_add_sub_cancel] using h1

/-- **The guarantee, the larger scores against the smaller scores**, for each number `T` of checks, all thresholds and each event about the stopping time. -/
theorem stopTime_early_le {T : ℕ} {σ : ℝ≥0} (hσ : σ ≠ 0) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) {u v : Fin T → ℝ}
    (h : ScoreAdj Δ u v) (c : Fin T → ℝ) (A : Finset (Option (Fin T))) :
    (scoreLaw σ v).real (stopTime c ⁻¹' A) - Real.exp ε * (scoreLaw σ u).real (stopTime c ⁻¹' A) ≤ earlyProfile T (Δ / σ) ε := by
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast pos_iff_ne_zero.2 hσ
  rw [scoreLaw_stopTime hσ, scoreLaw_stopTime hσ]
  have h1 := stopProb_early_le (div_nonneg hΔ hσ'.le) hε (fun t => (c t - v t) / σ) (fun t => (v t - u t) / σ)
    (fun t => div_nonneg (sub_nonneg.2 (h t).1) hσ'.le) (fun t => by gcongr; linarith [(h t).2]) A
  simpa only [← add_div, sub_add_sub_cancel] using h1

/-! ### The bounds are attained -/

/-- With all scores equal to `w` and the constant threshold `b`, the probability of "never" is a power of the normal distribution
function. -/
private lemma scoreLaw_never {T : ℕ} {σ : ℝ≥0} (hσ : σ ≠ 0) (b w : ℝ) :
    (scoreLaw σ fun _ : Fin T => w).real (stopTime (fun _ => b) ⁻¹' (({none} : Finset (Option (Fin T))) : Set (Option (Fin T)))) =
      Phi ((b - w) / σ) ^ T := by
  rw [scoreLaw_stopTime hσ, stopProb, Finset.sum_singleton, stopLaw]
  simp

private lemma scoreLaw_compl {T : ℕ} {σ : ℝ≥0} (hσ : σ ≠ 0) (c v : Fin T → ℝ) (A : Finset (Option (Fin T))) :
    (scoreLaw σ v).real (stopTime c ⁻¹' (Aᶜ : Finset (Option (Fin T)))) = 1 - (scoreLaw σ v).real (stopTime c ⁻¹' A) := by
  have h := sum_stopLaw fun t => 1 - Phi ((c t - v t) / σ)
  rw [← Finset.sum_add_sum_compl A] at h
  rw [scoreLaw_stopTime hσ, scoreLaw_stopTime hσ, stopProb, stopProb]
  linarith

/-- All scores `0` against all scores `Δ`, with the constant threshold `Δ + σ a`: the event "never" has the gain `Φ(a + Δ/σ)^T - e^ε Φ(a)^T`. -/
theorem constant_never_gap {T : ℕ} {σ : ℝ≥0} (hσ : σ ≠ 0) (Δ ε a : ℝ) :
    (scoreLaw σ fun _ : Fin T => (0 : ℝ)).real (stopTime (fun _ => Δ + σ * a) ⁻¹' (({none} : Finset (Option (Fin T))) : Set (Option (Fin T)))) -
      Real.exp ε * (scoreLaw σ fun _ : Fin T => Δ).real
        (stopTime (fun _ => Δ + σ * a) ⁻¹' (({none} : Finset (Option (Fin T))) : Set (Option (Fin T)))) = lateGap T (Δ / σ) ε a := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  have e1 : (Δ + σ * a - Δ) / σ = a := by field_simp; ring
  have e2 : (Δ + σ * a - 0) / σ = a + Δ / σ := by field_simp; ring
  rw [scoreLaw_never hσ, scoreLaw_never hσ, lateGap, e1, e2]

/-- The same scores and the same threshold: the event "stop at some check" has the gain `1 - Φ(a)^T - e^ε (1 - Φ(a + Δ/σ)^T)` in the other
direction. -/
theorem constant_stop_gap {T : ℕ} {σ : ℝ≥0} (hσ : σ ≠ 0) (Δ ε a : ℝ) :
    (scoreLaw σ fun _ : Fin T => Δ).real
        (stopTime (fun _ => Δ + σ * a) ⁻¹' (({none}ᶜ : Finset (Option (Fin T))) : Set (Option (Fin T)))) -
      Real.exp ε * (scoreLaw σ fun _ : Fin T => (0 : ℝ)).real
        (stopTime (fun _ => Δ + σ * a) ⁻¹' (({none}ᶜ : Finset (Option (Fin T))) : Set (Option (Fin T)))) = earlyGap T (Δ / σ) ε a := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  have e1 : (Δ + σ * a - Δ) / σ = a := by field_simp; ring
  have e2 : (Δ + σ * a - 0) / σ = a + Δ / σ := by field_simp; ring
  rw [scoreLaw_compl hσ, scoreLaw_compl hσ, scoreLaw_never hσ, scoreLaw_never hσ, earlyGap, e1, e2]

private lemma const_adj {T : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) : ScoreAdj Δ (fun _ : Fin T => (0 : ℝ)) fun _ => Δ := fun _ => ⟨hΔ, by simp⟩

/-- **The exact value, the smaller scores against the larger scores.** For `T ≥ 1` checks, `σ > 0`, `Δ > 0` and `ε ≥ 0`, the largest gain over all
thresholds, all adjacent scores and all events is `max_a (Φ(a + Δ/σ)^T - e^ε Φ(a)^T)`. -/
theorem isGreatest_late {T : ℕ} (hT : T ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ (c u v : Fin T → ℝ) (A : Finset (Option (Fin T))), ScoreAdj Δ u v ∧
      x = (scoreLaw σ u).real (stopTime c ⁻¹' A) - Real.exp ε * (scoreLaw σ v).real (stopTime c ⁻¹' A)} (lateProfile T (Δ / σ) ε) := by
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast pos_iff_ne_zero.2 hσ
  constructor
  · obtain ⟨a, -, ha⟩ := exists_lateGap_eq hT (div_pos hΔ hσ') hε
    exact ⟨fun _ => Δ + σ * a, _, _, {none}, const_adj hΔ.le, by rw [constant_never_gap hσ, ha]⟩
  · rintro x ⟨c, u, v, A, h, rfl⟩
    exact stopTime_late_le hT hσ hΔ.le hε h c A

/-- **The exact value, the larger scores against the smaller scores.** For `T ≥ 1` checks, `σ > 0`, `Δ > 0` and `ε ≥ 0`, the largest gain over all
thresholds, all adjacent scores and all events is `max_a (1 - Φ(a)^T - e^ε (1 - Φ(a + Δ/σ)^T))`. -/
theorem isGreatest_early {T : ℕ} (hT : T ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ (c u v : Fin T → ℝ) (A : Finset (Option (Fin T))), ScoreAdj Δ u v ∧
      x = (scoreLaw σ v).real (stopTime c ⁻¹' A) - Real.exp ε * (scoreLaw σ u).real (stopTime c ⁻¹' A)} (earlyProfile T (Δ / σ) ε) := by
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast pos_iff_ne_zero.2 hσ
  constructor
  · obtain ⟨a, -, ha⟩ := exists_earlyGap_eq hT (div_pos hΔ hσ') hε
    exact ⟨fun _ => Δ + σ * a, _, _, {none}ᶜ, const_adj hΔ.le, by rw [constant_stop_gap hσ, ha]⟩
  · rintro x ⟨c, u, v, A, h, rfl⟩
    exact stopTime_early_le hσ hΔ.le hε h c A

/-- **The `(ε, δ)` guarantee and its converse**, for `T ≥ 1` checks. The stopping time has the `(ε, δ)` guarantee for all thresholds and all adjacent
scores, in both directions, if and only if `δ` is at least the larger of the two profiles. -/
theorem stopTime_dp_iff {T : ℕ} (hT : T ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    (∀ (c u v : Fin T → ℝ) (A : Finset (Option (Fin T))), ScoreAdj Δ u v →
      (scoreLaw σ u).real (stopTime c ⁻¹' A) ≤ Real.exp ε * (scoreLaw σ v).real (stopTime c ⁻¹' A) + δ ∧
      (scoreLaw σ v).real (stopTime c ⁻¹' A) ≤ Real.exp ε * (scoreLaw σ u).real (stopTime c ⁻¹' A) + δ) ↔
    max (lateProfile T (Δ / σ) ε) (earlyProfile T (Δ / σ) ε) ≤ δ := by
  constructor
  · intro H
    obtain ⟨c, u, v, A, h, e⟩ := (isGreatest_late hT hσ hΔ hε).1
    obtain ⟨c', u', v', A', h', e'⟩ := (isGreatest_early hT hσ hΔ hε).1
    refine max_le ?_ ?_
    · rw [e]; linarith [(H c u v A h).1]
    · rw [e']; linarith [(H c' u' v' A' h').2]
  · intro H c u v A h
    have h1 := (stopTime_late_le hT hσ hΔ.le hε h c A).trans ((le_max_left _ _).trans H)
    have h2 := (stopTime_early_le hσ hΔ.le hε h c A).trans ((le_max_right _ _).trans H)
    constructor <;> linarith

/-! ### A rule that uses the hidden noisy scores again -/

private lemma map_sum_scoreLaw {T : ℕ} (σ : ℝ≥0) (v : Fin T → ℝ) :
    (scoreLaw σ v).map (fun x => ∑ t, x t) = gaussianReal (∑ t, v t) (T * σ ^ 2) := by
  have : IsProbabilityMeasure ((scoreLaw σ v).map (fun x => ∑ t, x t)) := 
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun z => ?_)
  rw [scoreLaw, charFun_map_sum_pi_eq_prod]
  simp only [charFun_gaussianReal, Finset.prod_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  ring

/-- **An example of a rule outside the theorem.** The rule never stops before the last check, and there it stops if the sum of all `T` noisy scores
is not below `b`. So it uses the hidden noisy scores again. For all scores `0` against all scores `Δ` and `b = T Δ + √T σ a`, the event "never" has
the gain of ONE check with the shift `√T Δ/σ` in the place of `Δ/σ`. -/
theorem sum_rule_gap {T : ℕ} (hT : T ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) (Δ ε a : ℝ) :
    (scoreLaw σ fun _ : Fin T => (0 : ℝ)).real {x | ∑ t, x t < T * Δ + √T * σ * a} -
      Real.exp ε * (scoreLaw σ fun _ : Fin T => Δ).real {x | ∑ t, x t < T * Δ + √T * σ * a} = lateGap 1 (√T * (Δ / σ)) ε a := by
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast pos_iff_ne_zero.2 hσ
  have hT' : (0 : ℝ) < √T := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hT)
  have hsq : (T : ℝ) = √T * √T := (Real.mul_self_sqrt (Nat.cast_nonneg T)).symm
  have hv : (T : ℝ≥0) * σ ^ 2 = (NNReal.sqrt T * σ) ^ 2 := by rw [mul_pow, NNReal.sq_sqrt]
  have hne : NNReal.sqrt T * σ ≠ 0 := mul_ne_zero (by simpa using hT) hσ
  have key : ∀ w b : ℝ, (scoreLaw σ fun _ : Fin T => w).real {x | ∑ t, x t < b} = Phi ((b - T * w) / (√T * σ)) := fun w b => by
    have h1 : {x : Fin T → ℝ | ∑ t, x t < b} = (fun x => ∑ t, x t) ⁻¹' Iio b := rfl
    rw [h1, ← map_measureReal_apply (by fun_prop) measurableSet_Iio, map_sum_scoreLaw, hv, gauss_Iio hne]
    simp
  rw [key, key, lateGap, pow_one, pow_one]
  congr 2
  · rw [mul_zero, sub_zero, div_eq_iff (by positivity)]
    field_simp
    linear_combination Δ * hsq
  · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)]

end DPLean.StopTime
