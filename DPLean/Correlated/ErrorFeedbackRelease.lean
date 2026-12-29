import DPLean.Core.Sensitivity
import DPLean.OneDirection.RandomShift

/-!
# Error feedback for clipped private SGD: a stored gradient that is released late

**Read this first.** This file examines Theorem 3.7 of arXiv 2311.14632v2 (17 April 2024; the algorithm DiceSGD, Algorithm 2). The
theorem gives a noise condition for private SGD with clipping and error feedback:
`σ₁² ≥ 32 T G̃ log(1/δ)/(N² ε²)` with `G̃ = C₁² + 2 min {C², G'²}` and `G' = max {0, G + σ - C₁}` (the theorem refers to
Theorem 3.6 for `G'`; the formula is in Appendix A), for `0 < C₁ ≤ C₂ ≤ C/B` and `B/N ≤ 1/5`. Here `G` bounds the average gradient, `σ` bounds the variation of the per-sample gradients, `N` is the number of
records, `B` the batch size and `T` the number of steps. **The inequality as printed fails for these parameters and this reading** (batches of the
fixed size `B`, one record replaced, all models released): `N = 42000`,
`B = 1000`, `T = 420`, `ε = 8`, `δ = 8 · 10⁻⁶`, `C₁ = C₂ = 1`, `C = B C₂`, and the raw excess `h = 10` of one record. The values of `N`, `B`, `T`, `ε` and `δ` are those of the
GPT-2 experiments of the paper, but the losses and the step sizes are constructed, and not those of a language model. The result depends on three points.
(1) *The observer* sees all models `x⁰, …, x^T`. The file says nothing about the release of the last model alone. (2) *The batches*
are uniform sets of the fixed size `B`, and one record is replaced. The proof in the paper uses a different reading: each record enters
independently, and one record is added. This file has no theorem for that reading. (3) *The raw gradients* are larger than the clip threshold. Here they are at most `12 C₁`
(`storeData_grad_mem`).

What this file does not touch: the convergence theorem of the paper (Theorem 3.6). If all raw gradients have norm at most `C₁`,
then the error state is `0` in all steps and the algorithm is clipped SGD without error feedback (`errorState_eq_zero`). This is not a
privacy guarantee: clipped SGD needs its own account for the sampling and the parameters (see the limits below). The
example of this file gives no violation at these parameters for the values `h ≤ 1/4` that we computed (numerical, for the mixture of the last
step against `N(0, σ₁²)`: `δ(8) = 1.7 · 10⁻⁸` for `h = 1/4`, and less for `h = 0.2`, `0.15`, `0.1` and `0.05`). This is a limit of the example, and not a
guarantee. A two-sided variant does give a violation for `h = 1/4` (numerical, not in Lean). Put `d = h/999`. Before the last two steps the ordinary raw
gradient is `2 + d`, and the special record has `2 - h` in one data set and `2 + h` in the other. In the last two steps all raw gradients are `1`. With
`G = 2 + d + h/N` and `σ = h + d`, the observer of the last noisy update compares two mixtures over the hidden count `K ~ Bin(418, B/N)`, with means that
differ from a common value by `(h - d) K/B` and `-(h + d) K/B`. This gives `δ(8) = 5.7 · 10⁻⁴`.

## The setting

Algorithm 2 has a model `x` and an error state `e`, with `e⁰ = 0`. In step `t` it draws a batch and computes
`v^t = (1/B) Σ clip (g_i, C₁) + clip (e^t, C₂)`. Then `x^{t+1} = x^t - η^t (v^t + w^t)` with `w^t ~ N(0, σ₁²)`, and
`e^{t+1} = e^t + (1/B) Σ g_i - v^t` (`efStep`, `efRun`). The last line uses the raw gradients `g_i`. The definitions are for each
normed space. The released law `release` is for dimension one.

The example (`storeData`): all records have the loss with the gradient `2` for `x ≥ 0`, `1` for `-3 ≤ x ≤ -1`, `0` for `x ≤ -4`, and
linear between these parts. In the second data set one record has the gradient `2 + h` for `x ≥ 0` and `1 + h` for `-3 ≤ x ≤ -1`. The
start is `x⁰ = 1/2`. The step size is `1` in step `T - 3` and `1/(100 T)` in all other steps.

## The results

* `visibleAt_schedule`: store and release, for a given schedule of raw gradients. For `T ≥ 3`, `B ≥ 1`, `h ≥ 0` and all batches of size
  `B`, the visible parts `v^t` of the two worlds are equal for `t < T - 1`. For `t = T - 1` they differ by `min (k h/B, 1)`, with `k` the
  number of participations of the special record in the steps `0, …, T - 2`.
* `visibleAt_fixedLoss`, `goodPath_of_noise`: the same for the fixed losses of the example, if the two paths are good. For `T ≥ 4` a
  path is good if all noises before the last step have an absolute value of at most `3/10`.
* `hockeyStick_release_ge`: for all `T ≥ 4`, `0 < B ≤ N`, `h ≥ 0` and each noise variance, a lower bound for the divergence of the released
  transcripts, from the mixture `Σ_k P(K = k) N(min (k h/B, 1), σ₁²)` with `K ~ Bin(T - 1, B/N)`.
* `gpt2_mixture_ge`: for the parameters above, `h = 10` and the printed noise, this mixture has `H₈ ≥ 11/100` from `N(0, σ₁²)`.
* `gpt2_release_ge`, `gpt2_not_private`: the same bound for the released transcripts of Algorithm 2. So there is
  no `δ' < 11/100` for which they are `(8, δ')`-close. The bound is for one direction, (special, ordinary). The two data sets differ in one record, and the
  losses are fixed.
* `lossBounds_storeData`: the example satisfies the hypotheses with `G = 2 + h/N` and `σ = h`. The gradients are also Lipschitz
  continuous and the losses are bounded below.
* `not_printedGuarantee`: `PrintedGuarantee 32` is false. This is the printed statement in dimension one, in the reading of this file.
* `eventually_hockeyStick_ge`, `eventually_not_private`, `not_printedGuarantee_const`: **in this reading, no absolute constant in the place of
  `32` repairs the condition.** For each constant `c > 0`, each `ε > 0` and each `δ ∈ (0, 1)`, take `B = T`, `N = 5 T` and `h = 1`. Then the
  divergence of the transcripts is above each `r < 1` for all large `T`. Here `ε` is fixed, so the reason is not a large `ε`.
* `visiblePart_storeData_sub_le`, `norm_visiblePart_sub_le_two`: the control. From the same model, the same error state and the same batch, one step has a shift of at most `1/B` in
  the example, and at most `2 C₁/B` in general.

Numerical values (not in Lean) at the parameters above, with the printed noise for each `h`, for the mixture of the last step against `N(0, σ₁²)`
(this comparison leaves out the small probability of a path that is not good):
`δ(8) = 2.6 · 10⁻³` for `h = 1/2`, `0.109` for `h = 1` (raw gradients at most `3 C₁`), and `0.685` for `h = 10`. For comparison,
`420` independent Gaussian releases with a fixed shift of `1/B` in each step and the noise for `h = 10` give `δ(8) = 2.2 · 10⁻¹²`, without a gain from
the sampling.

## The proof

*Store.* In the steps `1 ≤ t ≤ T - 3` the raw gradient of an ordinary record is `2`, the clipped mean is `1`, and the error state is
at least `1`. So `v^t = 1 + 1 = 2`, and the part of the ordinary records in the error state stays `1`. Each participation of the special record adds `h/B` to the
error state. The clipped error state is `1` in both worlds, so the visible part does not show this. *Release.* In step `T - 2` the
raw gradient of an ordinary record is `1`, and the error state loses `1`. So it is `0` in one world and `k h/B` in the other, and
the last step shows `min (k h/B, 1)`.

*The test.* The event is: the path is good, and the last noisy update is at least `1 + a`. In the world without the special record its
probability is at most `P(w ≥ a)`. In the other world it is at least the probability of the mixture times `P(|w| ≤ 3/10)^{T-1}`. For the
numbers, `a = 8/100`, and Cantelli's inequality gives `P(K ≥ 8) ≥ 0.476`.

*Where the printed argument needs more* (a reading of the printed proof, not in Lean). The proof does sum over the steps, with a factor of decay for
the older ones. The factor comes from step (c) in the proof of Lemma A.6 (Appendix A.3.1): it uses the clip factor of one error state for the difference of
two error states. The part that stays in the state is `e - clip (e, C₂)`, and this map can keep the whole difference. Example: `C₂ = 1`, and the states `2`
and `3` keep `1` and `2`. So the decay in the inequalities (21) and (22) needs a further argument.

*Conditions that only the printed proof has* (a reading, not in Lean). The proof also uses a lemma on the subsampled Gaussian mechanism
(Lemma A.10) with conditions on the noise and on the Rényi order. For the clipped gradients it asks for `σ₁ > 8 C₁/B`. The same condition
for the error term is `σ₁ > 8 G'/B`. The theorem does not state these conditions. The GPT-2 example with `h = 10` satisfies the first one,
but not the second one (`σ₁ = 0.018`, `8 G'/B = 0.088`). The lemma cites Theorem 11 of arXiv 1908.10530v1. The conditions on the order as printed in the
lemma are not those of the source: the source uses the noise divided by the sensitivity, and `ln (1 + 1/(p (α - 1)))` in the place of `1 + 1/(p (α - 1))`.
With the conditions of the source, the family of `eventually_not_private` satisfies the limits on the noise and on the order for large `T` and each
fixed order above `1`, because `σ₁ B` grows as `√T`. With `σ₁` itself in the printed limits, the family does not satisfy them for large `T`, because `σ₁` goes
to `0`. This is only about these limits: the sampling and the neighbours of the family stay those of this file. Example: for `T = B = 2000`, `N = 10000`,
`ε = 2`, `δ = 10⁻⁵` and `h = 1` the values are `σ₁ = 0.129` and `8 G'/B = 0.008`, and the mixture of the last step against `N(0, σ₁²)` gives
`δ(2) = 0.16` (numerical; the probability of a path that is not good is below `0.0005`).

## Modelling choices

| Choice | Relation to the paper |
|---|---|
| Batches: independent uniform sets of `B` records | The text of the paper (a random minibatch of size `B`). The proof in the paper lets each record enter independently with the rate `B/N`. |
| Neighbours: one record is replaced | A reading of the definition in the paper (the sets differ in one sample). The proof in the paper adds one record. |
| The observer sees `x⁰, …, x^T`, and not `e^t` or `v^t` | The proof in the paper bounds the full sequence of the models. |
| Dimension one, `C₁ = C₂ = 1`, `C = B C₂` | Our choice, PERMITTED. The GPT-2 experiments also use `C₁ = C₂ = 1` (Figure 4 writes `C = C₁ = C₂ = 1`; here `C` is the constant of Theorem 3.7, with `C₂ ≤ C/B`). The noise is the same for each `C ≥ B C₂`, because the minimum is `G'²`. Theorem 3.6 asks for `C₂ ≥ 3 C₁ + σ/B`, but Theorem 3.7 does not. (Numerical, for the mixture of the last step: `C₂ = 3.01`, `C = 3010`, ordinary gradients `4.01` and then `1`, `h = 10`, and the step size `1/2` in step `T - 3` give `δ(8) = 0.54`.) |
| The step size `1` in step `T - 3`, and small step sizes in the other steps | PERMITTED. The theorem has no condition on the step sizes. |
| Fixed losses with a raw excess `h` of one record | PERMITTED. The bounds `G` and `σ` must be finite, but the paper lets them be arbitrarily large. |
| `σ`: the variance of a uniformly drawn per-sample gradient is at most `σ²/N` | The assumption of the paper. It implies a distance of at most `σ` from the average gradient (`LossBounds.dev_le`). The paper uses this form. |
| The noise variance is equal to the printed lower limit | PERMITTED by the condition |
| `PrintedGuarantee` asks for smooth losses with a lower bound and for positive step sizes | MORE than the privacy theorem asks for. So its failure is the stronger statement. |

## Limits

* With independent participation (Poisson batches) the size of the batch is random, and this hides a part of the stored sum. The examples that we computed for
  the addition of one record have raw gradients of about `100 C₁` at the parameters above (numerical, not in Lean). We do not know the smallest size that
  gives a violation.
* The file has no statement for the last model alone. (Numerical, not in Lean: if the last step size is `100`, which the theorem permits,
  then the last model alone gives `δ(8) = 0.685` for the same schedule of the means.) The file has no statement about normalisation in the place of clipping.
* The printed theorem has no upper limit on `ε`. It is known that a formula of this type also needs conditions on the parameters without
  error feedback (not in Lean). This is a separate point. Example (numerical, not in Lean; batches of a fixed size, one record replaced): `T = 1`, `N = 42000`,
  `B = 1000`, `C₁ = C₂ = 1`, `C = 1000`, `ε = 8`, `δ = 8 · 10⁻⁶`, `G = 1/N`, `σ = 1`. All raw gradients are at most `1`. At the start one record has the gradient `0`
  in one data set and `1` in the other, and all other records have `0`. The printed noise is `σ₁ = 5.8 · 10⁻⁵`, the shift is `1/B`, and `δ(8) = 0.0238`.
* Appendix C.4 of the paper prints another noise value, `σ₁ = √(96 T log(1/δ)) C/(N ε)`, for an automatic version with `C₁ = C₂ = C`. The
  paper does not say which value its experiments use. This file is about Theorem 3.7 only.
* This file says nothing about the noise value in the public code of the method, and nothing about a trained model.
* The constant `11/100` is not sharp (numerical value above).

## Earlier work: NOT FOUND

We did not find an earlier report of this failure (fixed losses, batches of a fixed size, one record replaced, all models released). The search was not complete. It covered: the arXiv listing for DiceSGD and for error feedback with
clipping and privacy; the pages of arXiv 2502.13482, 2502.11682, 2305.18929, 2404.10995, 2511.08841, 2601.15061 and 2610.32175; the
issues of the public code (titles); and a page about the paper on the site Pith. The search did not cover the OpenReview page of the paper
(it has a bot check, so it was not read), its ICLR version and Google Scholar.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.ErrorFeedback

/-! ### Algorithm 2 -/

section Algorithm

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The state of Algorithm 2** before a step: the model `x` and the error state `e`. -/
structure EFState (E : Type*) where
  /-- The model. It is released at each step. -/
  x : E
  /-- The error state. It is not released. -/
  e : E

/-- **The visible part** `v = (1/B) Σ_{i ∈ b} clip (g_i(x), C₁) + clip (e, C₂)`: the update of Algorithm 2 before the
noise. Here `b` is the batch and `g i` is the gradient of record `i`. -/
noncomputable def visiblePart (B : ℕ) (C₁ C₂ : ℝ) (g : ι → E → E) (b : Finset ι) (s : EFState E) : E :=
  (1 / B : ℝ) • ∑ i ∈ b, clip C₁ (g i s.x) + clip C₂ s.e

/-- **One step of Algorithm 2** with the step size `η` and the noise `w`: `x ← x - η (v + w)` and
`e ← e + (1/B) Σ_{i ∈ b} g_i(x) - v`. The second line uses the raw gradients. -/
noncomputable def efStep (B : ℕ) (C₁ C₂ : ℝ) (g : ι → E → E) (b : Finset ι) (η : ℝ) (w : E) (s : EFState E) :
    EFState E where
  x := s.x - η • (visiblePart B C₁ C₂ g b s + w)
  e := s.e + (1 / B : ℝ) • ∑ i ∈ b, g i s.x - visiblePart B C₁ C₂ g b s

/-- **The run of Algorithm 2** from the model `x₀` and the error state `0`. The gradients `g t i` can depend on the step
`t`. For a data set of fixed losses they do not depend on `t`. -/
noncomputable def efRun (B : ℕ) (C₁ C₂ : ℝ) (g : ℕ → ι → E → E) (η : ℕ → ℝ) (x₀ : E) (b : ℕ → Finset ι)
    (w : ℕ → E) : ℕ → EFState E
  | 0 => ⟨x₀, 0⟩
  | t + 1 => efStep B C₁ C₂ (g t) (b t) (η t) (w t) (efRun B C₁ C₂ g η x₀ b w t)

/-- The visible part `v^t` of step `t` in the run. -/
noncomputable def visibleAt (B : ℕ) (C₁ C₂ : ℝ) (g : ℕ → ι → E → E) (η : ℕ → ℝ) (x₀ : E) (b : ℕ → Finset ι)
    (w : ℕ → E) (t : ℕ) : E :=
  visiblePart B C₁ C₂ (g t) (b t) (efRun B C₁ C₂ g η x₀ b w t)

end Algorithm

/-! ### Store and release -/

/-- In one dimension, clipping a number `≥ 0` is the minimum with the threshold. -/
theorem clip_real_of_nonneg {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) : clip C x = min x C := by
  unfold clip
  rcases hx.eq_or_lt with rfl | h
  · simp [hC]
  rw [Real.norm_of_nonneg hx, smul_eq_mul]
  rcases le_total x C with h1 | h1
  · rw [min_eq_left ((one_le_div h).2 h1), min_eq_left h1, one_mul]
  · rw [min_eq_right ((div_le_one h).2 h1), min_eq_right h1, div_mul_cancel₀ _ h.ne']

variable {ι : Type*} [DecidableEq ι]

/-- The number of the steps `0, …, t - 1` with the special record `i₀` in the batch. -/
def participations (i₀ : ι) (b : ℕ → Finset ι) (t : ℕ) : ℕ := ((Finset.range t).filter fun s => i₀ ∈ b s).card

/-- One more step. -/
theorem participations_succ (i₀ : ι) (b : ℕ → Finset ι) (t : ℕ) :
    participations i₀ b (t + 1) = participations i₀ b t + if i₀ ∈ b t then 1 else 0 := by
  unfold participations
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- The raw gradient of an ordinary record: `2` in the steps `t ≤ T - 3`, and `1` in the last two steps. -/
def level (T t : ℕ) : ℝ := if t + 3 ≤ T then 2 else 1

theorem one_le_level (T t : ℕ) : 1 ≤ level T t := by unfold level; split_ifs <;> norm_num

/-- The sum of the raw gradients in a batch of size `B`. -/
theorem sum_raw (i₀ : ι) (a h : ℝ) (s : Finset ι) :
    ∑ i ∈ s, (a + if i = i₀ then h else 0) = s.card * a + if i₀ ∈ s then h else 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']

omit [DecidableEq ι] in
/-- The value of the visible part if all raw gradients in the batch are at least `1`. -/
theorem visiblePart_of_ge {B : ℕ} (hB : 0 < B) {g : ι → ℝ → ℝ} {b : Finset ι} (hb : b.card = B) {s : EFState ℝ}
    (hg : ∀ i, 1 ≤ g i s.x) (he : 0 ≤ s.e) : visiblePart B 1 1 g b s = 1 + min s.e 1 := by
  have hB' : (B : ℝ) ≠ 0 := by positivity
  have h1 : ∀ i ∈ b, clip 1 (g i s.x) = 1 := fun i _ => by
    rw [clip_real_of_nonneg zero_le_one (zero_le_one.trans (hg i)), min_eq_right (hg i)]
  rw [visiblePart, Finset.sum_congr rfl h1, clip_real_of_nonneg zero_le_one he, Finset.sum_const, hb]
  simp [hB']

/-- **The error state.** Assume that before step `t ≤ T - 1` the raw gradients along the path were `level T s`, with
`h` more for the special record. Then `e^0 = 0`, `e^t = 1 + k h/B` for `1 ≤ t ≤ T - 2`, and `e^{T-1} = k h/B`, with `k`
the number of participations before step `t`. -/
theorem errorState_eq {T B : ℕ} (hB : 0 < B) {h : ℝ} (hh : 0 ≤ h) (i₀ : ι) {g : ℕ → ι → ℝ → ℝ} {η : ℕ → ℝ} {x₀ : ℝ}
    {b : ℕ → Finset ι} {w : ℕ → ℝ} (hb : ∀ t < T, (b t).card = B) {t : ℕ} (ht : t < T) (hT : 3 ≤ T)
    (hg : ∀ s < t, ∀ i, g s i (efRun B 1 1 g η x₀ b w s).x = level T s + if i = i₀ then h else 0) :
    (efRun B 1 1 g η x₀ b w t).e =
      (if t = 0 ∨ t + 1 = T then 0 else 1) + participations i₀ b t * h / B := by
  induction t with
  | zero => simp [efRun, participations]
  | succ t ih =>
    have ih := ih (by omega) fun s hs => hg s (by omega)
    have hgt := hg t (by omega)
    have hB' : (B : ℝ) ≠ 0 := by positivity
    have hk : 0 ≤ participations i₀ b t * h / B := by positivity
    have he : 0 ≤ (efRun B 1 1 g η x₀ b w t).e := by
      rw [ih]; split_ifs <;> linarith
    have hv := visiblePart_of_ge hB (hb t (by omega)) (g := g t) (s := efRun B 1 1 g η x₀ b w t)
      (fun i => by rw [hgt i]; have := one_le_level T t; split_ifs <;> linarith) he
    have e1 : (efRun B 1 1 g η x₀ b w (t + 1)).e = (efRun B 1 1 g η x₀ b w t).e
        + (1 / B : ℝ) * (B * level T t + if i₀ ∈ b t then h else 0) - (1 + min (efRun B 1 1 g η x₀ b w t).e 1) := by
      rw [efRun, efStep, hv, Finset.sum_congr rfl fun i _ => hgt i, sum_raw, hb t (by omega)]
      simp only [smul_eq_mul]
    have e2 : (1 / B : ℝ) * (B * level T t + if i₀ ∈ b t then h else 0)
        = level T t + (if i₀ ∈ b t then 1 else 0) * h / B := by
      split_ifs
      · field_simp
      · field_simp; ring
    rw [e1, e2, participations_succ, ih, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have l1 : ¬(t + 1 = 0 ∨ t + 1 + 1 = T) ↔ t + 3 ≤ T := by omega
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · have h3 : 0 + 3 ≤ T := by omega
      rw [level, ite_eq_left h3, ite_eq_right (l1.2 h3)]
      simp [participations]
      ring
    · have l2 : ¬(t = 0 ∨ t + 1 = T) := by omega
      rw [ite_eq_right l2, min_eq_right (by linarith)]
      by_cases h3 : t + 3 ≤ T
      · rw [level, ite_eq_left h3, ite_eq_right (l1.2 h3)]; ring
      · rw [level, ite_eq_right h3, ite_eq_left (not_not.1 (mt l1.1 h3))]; ring

/-- The shift of the last visible part after `k` participations: `min (k h/B, 1)`. -/
noncomputable def lastShift (B : ℕ) (h : ℝ) (k : ℕ) : ℝ := min (k * h / B) 1

/-- **The visible parts along a path with the prescribed raw gradients.** They are `v^0 = 1`, `v^t = 2` for
`1 ≤ t ≤ T - 2`, and `v^{T-1} = 1 + min (k h/B, 1)`. Only the last one depends on the special record. -/
theorem visibleAt_eq {T B : ℕ} (hB : 0 < B) {h : ℝ} (hh : 0 ≤ h) (i₀ : ι) {g : ℕ → ι → ℝ → ℝ} {η : ℕ → ℝ} {x₀ : ℝ}
    {b : ℕ → Finset ι} {w : ℕ → ℝ} (hb : ∀ t < T, (b t).card = B) {t : ℕ} (ht : t < T) (hT : 3 ≤ T)
    (hg : ∀ s ≤ t, ∀ i, g s i (efRun B 1 1 g η x₀ b w s).x = level T s + if i = i₀ then h else 0) :
    visibleAt B 1 1 g η x₀ b w t =
      if t + 1 = T then 1 + lastShift B h (participations i₀ b t) else if t = 0 then 1 else 2 := by
  have e := errorState_eq hB hh i₀ hb ht hT fun s hs => hg s hs.le
  have hk : 0 ≤ participations i₀ b t * h / B := by positivity
  have he : 0 ≤ (efRun B 1 1 g η x₀ b w t).e := by rw [e]; split_ifs <;> linarith
  rw [visibleAt, visiblePart_of_ge hB (hb t ht) (fun i => by
    rw [hg t le_rfl i]; have := one_le_level T t; split_ifs <;> linarith) he, e, lastShift]
  by_cases h1 : t + 1 = T
  · rw [ite_eq_left (Or.inr h1), ite_eq_left h1, zero_add]
  · rw [ite_eq_right h1]
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · simp [participations]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), min_eq_right (by linarith)]; norm_num

/-- The gradients of the schedule: each record has the raw gradient `level T t` in step `t`, and the special record has
`h` more. They do not depend on the model. -/
def scheduleGrad (T : ℕ) (h : ℝ) (i₀ : ι) (t : ℕ) (i : ι) (_ : ℝ) : ℝ := level T t + if i = i₀ then h else 0

/-- **Store and release, for the schedule of raw gradients.** Run Algorithm 2 with `C₁ = C₂ = 1` in two worlds: with the
raw excess `h` of the special record, and without it. Take the same batches of size `B`, and any step sizes, start
models and noises (they can be different in the two worlds). Then all visible parts before the last step are equal, and
the last ones differ by `min (k h/B, 1)`, with `k` the number of participations in the steps `0, …, T - 2`. -/
theorem visibleAt_schedule {T B : ℕ} (hT : 3 ≤ T) (hB : 0 < B) {h : ℝ} (hh : 0 ≤ h) (i₀ : ι) {b : ℕ → Finset ι}
    (hb : ∀ t < T, (b t).card = B) (η η' : ℕ → ℝ) (x₀ x₀' : ℝ) (w w' : ℕ → ℝ) :
    (∀ t, t + 1 < T → visibleAt B 1 1 (scheduleGrad T h i₀) η x₀ b w t
        = visibleAt B 1 1 (scheduleGrad T 0 i₀) η' x₀' b w' t) ∧
      visibleAt B 1 1 (scheduleGrad T h i₀) η x₀ b w (T - 1)
        - visibleAt B 1 1 (scheduleGrad T 0 i₀) η' x₀' b w' (T - 1)
        = min (participations i₀ b (T - 1) * h / B) 1 := by
  constructor
  · intro t ht
    have h1 : ¬ t + 1 = T := by omega
    rw [visibleAt_eq hB hh i₀ hb (by omega) hT fun _ _ _ => rfl,
      visibleAt_eq hB le_rfl i₀ hb (by omega) hT fun _ _ _ => rfl, ite_eq_right h1, ite_eq_right h1]
  · rw [visibleAt_eq hB hh i₀ hb (by omega) hT fun _ _ _ => rfl,
      visibleAt_eq hB le_rfl i₀ hb (by omega) hT fun _ _ _ => rfl, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp [lastShift]

/-! ### Two data sets of fixed smooth losses -/

/-- `ramp x` is `0` for `x ≤ 0`, `x` for `0 ≤ x ≤ 1`, and `1` for `x ≥ 1`. -/
noncomputable def ramp (x : ℝ) : ℝ := max 0 (min x 1)

theorem continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

theorem ramp_le_one (x : ℝ) : ramp x ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := max_eq_left ((min_le_left _ _).trans h)

theorem ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by
  rw [ramp, min_eq_right h, max_eq_right zero_le_one]

/-- The gradient of a record with the raw excess `h`: it is `0` for `x ≤ -4`, `1 + h` for `-3 ≤ x ≤ -1`, and `2 + h` for
`x ≥ 0`. -/
noncomputable def recordGrad (h x : ℝ) : ℝ := (1 + h) * ramp (x + 4) + ramp (x + 1)

theorem continuous_recordGrad (h : ℝ) : Continuous (recordGrad h) := by
  unfold recordGrad
  exact (continuous_const.mul (continuous_ramp.comp (by fun_prop))).add (continuous_ramp.comp (by fun_prop))

/-- The loss of a record with the raw excess `h`: the integral of `recordGrad h` from `0`. -/
noncomputable def recordLoss (h x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, recordGrad h t

theorem hasDerivAt_recordLoss (h x : ℝ) : HasDerivAt (recordLoss h) (recordGrad h x) x :=
  ((continuous_recordGrad h).integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The gradient of `recordLoss h` is `recordGrad h`. -/
theorem deriv_recordLoss (h : ℝ) : deriv (recordLoss h) = recordGrad h :=
  funext fun x => (hasDerivAt_recordLoss h x).deriv

theorem recordGrad_of_nonneg (h : ℝ) {x : ℝ} (hx : 0 ≤ x) : recordGrad h x = 2 + h := by
  rw [recordGrad, ramp_of_one_le (by linarith), ramp_of_one_le (by linarith)]; ring

theorem recordGrad_of_mem (h : ℝ) {x : ℝ} (h1 : -3 ≤ x) (h2 : x ≤ -1) : recordGrad h x = 1 + h := by
  rw [recordGrad, ramp_of_one_le (by linarith), ramp_of_nonpos (by linarith)]; ring

/-- **The data set** with the special record `i₀`: all records have the loss `recordLoss 0`, but the record `i₀` has the
loss `recordLoss h`. For `h = 0` all records are equal. -/
noncomputable def storeData (h : ℝ) (i₀ i : ι) : ℝ → ℝ := recordLoss (if i = i₀ then h else 0)

/-- The per-sample gradients of a data set `D` of fixed losses. They do not depend on the step. -/
noncomputable def gradOf {ι : Type*} (D : ι → ℝ → ℝ) (_ : ℕ) (i : ι) : ℝ → ℝ := deriv (D i)

/-- The step sizes: `1` in step `T - 3`, and `1/(100 T)` in all other steps. -/
noncomputable def stepSize (T t : ℕ) : ℝ := if t + 3 = T then 1 else 1 / (100 * T)

/-- A path is good if `x^t ≥ 0` for `t ≤ T - 3`, and `x^{T-2}` and `x^{T-1}` are in `[-3, -1]`. -/
def GoodPath (T : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ t, t + 3 ≤ T → 0 ≤ x t) ∧ ∀ t, T < t + 3 → t < T → -3 ≤ x t ∧ x t ≤ -1

/-- At a point of a good path the raw gradients are those of the schedule. -/
theorem gradOf_storeData {T t : ℕ} (h : ℝ) (i₀ i : ι) {x : ℝ} (h1 : t + 3 ≤ T → 0 ≤ x)
    (h2 : T < t + 3 → -3 ≤ x ∧ x ≤ -1) :
    gradOf (storeData h i₀) t i x = level T t + if i = i₀ then h else 0 := by
  rw [gradOf, storeData, deriv_recordLoss, level]
  by_cases h3 : t + 3 ≤ T
  · rw [recordGrad_of_nonneg _ (h1 h3), ite_eq_left h3]
  · rw [recordGrad_of_mem _ (h2 (by omega)).1 (h2 (by omega)).2, ite_eq_right h3]

/-- The visible parts along a good path, for the fixed losses. -/
theorem visibleAt_storeData {T B : ℕ} (hT : 3 ≤ T) (hB : 0 < B) {h : ℝ} (hh : 0 ≤ h) (i₀ : ι) {η : ℕ → ℝ} {x₀ : ℝ}
    {b : ℕ → Finset ι} {w : ℕ → ℝ} (hb : ∀ t < T, (b t).card = B) {t : ℕ} (ht : t < T)
    (hx : ∀ s ≤ t, (s + 3 ≤ T → 0 ≤ (efRun B 1 1 (gradOf (storeData h i₀)) η x₀ b w s).x) ∧
      (T < s + 3 → -3 ≤ (efRun B 1 1 (gradOf (storeData h i₀)) η x₀ b w s).x ∧
        (efRun B 1 1 (gradOf (storeData h i₀)) η x₀ b w s).x ≤ -1)) :
    visibleAt B 1 1 (gradOf (storeData h i₀)) η x₀ b w t =
      if t + 1 = T then 1 + lastShift B h (participations i₀ b t) else if t = 0 then 1 else 2 :=
  visibleAt_eq hB hh i₀ hb ht hT fun s hs i => gradOf_storeData h i₀ i (hx s hs).1 (hx s hs).2

/-- **Store and release, for fixed losses.** Run Algorithm 2 with `C₁ = C₂ = 1` on the two data sets, with the same
batches of size `B`. If both paths are good, then all visible parts before the last step are equal, and the last ones
differ by `min (k h/B, 1)`, with `k` the number of participations of the special record in the steps `0, …, T - 2`. -/
theorem visibleAt_fixedLoss {T B : ℕ} (hT : 3 ≤ T) (hB : 0 < B) {h : ℝ} (hh : 0 ≤ h) (i₀ : ι) {b : ℕ → Finset ι}
    (hb : ∀ t < T, (b t).card = B) (η : ℕ → ℝ) (x₀ : ℝ) (w w' : ℕ → ℝ)
    (hx : GoodPath T fun t => (efRun B 1 1 (gradOf (storeData h i₀)) η x₀ b w t).x)
    (hx' : GoodPath T fun t => (efRun B 1 1 (gradOf (storeData 0 i₀)) η x₀ b w' t).x) :
    (∀ t, t + 1 < T → visibleAt B 1 1 (gradOf (storeData h i₀)) η x₀ b w t
        = visibleAt B 1 1 (gradOf (storeData 0 i₀)) η x₀ b w' t) ∧
      visibleAt B 1 1 (gradOf (storeData h i₀)) η x₀ b w (T - 1)
        - visibleAt B 1 1 (gradOf (storeData 0 i₀)) η x₀ b w' (T - 1)
        = min (participations i₀ b (T - 1) * h / B) 1 := by
  have e1 : ∀ {t}, t < T → _ := fun {t} ht => visibleAt_storeData hT hB hh i₀ (η := η) (x₀ := x₀) (w := w) hb ht
    fun s hs => ⟨hx.1 s, fun h' => hx.2 s h' (by omega)⟩
  have e2 : ∀ {t}, t < T → _ := fun {t} ht => visibleAt_storeData hT hB le_rfl i₀ (η := η) (x₀ := x₀) (w := w') hb ht
    fun s hs => ⟨hx'.1 s, fun h' => hx'.2 s h' (by omega)⟩
  constructor
  · intro t ht
    have h1 : ¬ t + 1 = T := by omega
    rw [e1 (by omega), e2 (by omega), ite_eq_right h1, ite_eq_right h1]
  · rw [e1 (by omega), e2 (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp [lastShift]

/-- **Small noises give a good path.** Start at `x⁰ = 1/2` with the step sizes `stepSize T`, and let `|w^t| ≤ 3/10` for
all `t ≤ T - 2`. Then the path is good, for each `h ≥ 0` and all batches of size `B`. -/
theorem goodPath_of_noise {T B : ℕ} (hT : 4 ≤ T) (hB : 0 < B) {h : ℝ} (hh : 0 ≤ h) (i₀ : ι) {b : ℕ → Finset ι}
    {w : ℕ → ℝ} (hb : ∀ t < T, (b t).card = B) (hw : ∀ t, t + 1 < T → |w t| ≤ 3 / 10) :
    GoodPath T fun t => (efRun B 1 1 (gradOf (storeData h i₀)) (stepSize T) (1 / 2) b w t).x := by
  set x : ℕ → ℝ := fun t => (efRun B 1 1 (gradOf (storeData h i₀)) (stepSize T) (1 / 2) b w t).x with hxdef
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  set u : ℝ := 1 / (100 * T) with hu
  have hu0 : 0 < u := by positivity
  have huT : u * T = 1 / 100 := by rw [hu]; field_simp
  have key : ∀ t, t < T → (t + 3 ≤ T → 1 / 2 - 3 * t * u ≤ x t ∧ x t ≤ 1 / 2) ∧
      (T < t + 3 → -2 - 3 * t * u ≤ x t ∧ x t ≤ -1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro ht
    rcases t with _ | t
    · refine ⟨fun _ => ?_, fun h' => absurd h' (by omega)⟩
      simp [hxdef, efRun]
    have hsmall : ∀ s : ℕ, s < T → 3 * (s : ℝ) * u ≤ 3 / 100 := fun s hs => by
      have : (s : ℝ) ≤ T := by exact_mod_cast hs.le
      nlinarith
    have hv := visibleAt_storeData (by omega) hB hh i₀ (η := stepSize T) (x₀ := 1 / 2) (w := w) hb
      (t := t) (by omega) fun s hs => by
        have h1 := ih s (by omega) (by omega)
        have h2 := hsmall s (by omega)
        exact ⟨fun h' => by have := (h1.1 h').1; simp only [hxdef] at this; linarith,
          fun h' => by have := h1.2 h'; simp only [hxdef] at this; exact ⟨by linarith, this.2⟩⟩
    have hstep : x (t + 1) = x t - stepSize T t *
        (visibleAt B 1 1 (gradOf (storeData h i₀)) (stepSize T) (1 / 2) b w t + w t) := by
      simp only [hxdef]; rw [efRun, efStep, smul_eq_mul]; rfl
    have hwt := abs_le.1 (hw t (by omega))
    have iht := ih t (by omega) (by omega)
    have hst := hsmall t (by omega)
    rw [hv, ite_eq_right (by omega)] at hstep
    push_cast
    by_cases h3 : t + 3 = T
    · -- the large step
      refine ⟨fun h' => absurd h' (by omega), fun _ => ?_⟩
      have h4 := iht.1 h3.le
      rw [stepSize, ite_eq_left h3, ite_eq_right (by omega)] at hstep
      rw [hstep]
      constructor <;> nlinarith
    · rw [stepSize, ite_eq_right h3, ← hu] at hstep
      have hv' : ∃ v : ℝ, x (t + 1) = x t - u * (v + w t) ∧ 1 ≤ v ∧ v ≤ 2 := by
        refine ⟨_, hstep, ?_, ?_⟩ <;> split_ifs <;> norm_num
      obtain ⟨v, hv1, hv2, hv3⟩ := hv'
      have h5 : 0 ≤ u * (v + w t) := mul_nonneg hu0.le (by linarith)
      have h6 : u * (v + w t) ≤ u * 3 := mul_le_mul_of_nonneg_left (by linarith) hu0.le
      rw [hv1]
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have h4 := iht.1 (by omega)
        constructor <;> linarith
      · have h4 := iht.2 (by omega)
        constructor <;> linarith
  have hsmall : ∀ s : ℕ, s < T → 3 * (s : ℝ) * u ≤ 3 / 100 := fun s hs => by
    have : (s : ℝ) ≤ T := by exact_mod_cast hs.le
    nlinarith
  refine ⟨fun t ht => ?_, fun t h1 h2 => ?_⟩
  · have := ((key t (by omega)).1 ht).1
    have := hsmall t (by omega)
    linarith
  · have h3 := (key t h2).2 h1
    have := hsmall t h2
    exact ⟨by linarith, h3.2⟩

/-! ### The batches and the number of participations -/

/-- A batch: a set of `B` of the `N` records. -/
def Batch (N B : ℕ) : Type := {s : Finset (Fin N) // s.card = B}

instance (N B : ℕ) : Fintype (Batch N B) := inferInstanceAs (Fintype {s : Finset (Fin N) // s.card = B})

instance (N B : ℕ) : MeasurableSpace (Batch N B) := ⊤

instance (N B : ℕ) : DiscreteMeasurableSpace (Batch N B) := ⟨fun _ => trivial⟩

/-- **The sampler**: a uniformly random set of `B` of the `N` records. -/
noncomputable def batchLaw (N B : ℕ) : Measure (Batch N B) := uniformOn Set.univ

theorem card_batch (N B : ℕ) : Fintype.card (Batch N B) = N.choose B := by
  change Fintype.card {s : Finset (Fin N) // s.card = B} = _
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem nonempty_batch {N B : ℕ} (h : B ≤ N) : Nonempty (Batch N B) := by
  rw [← Fintype.card_pos_iff, card_batch]; exact Nat.choose_pos h

theorem batchLaw_prob {N B : ℕ} (h : B ≤ N) : IsProbabilityMeasure (batchLaw N B) := by
  have := nonempty_batch h
  unfold batchLaw; infer_instance

/-- **The sampling rate**: a fixed record is in the batch with the probability `B/N`. -/
theorem batchLaw_mem {N B : ℕ} (hB : 0 < B) (h : B ≤ N) (i₀ : Fin N) :
    (batchLaw N B).real {b | i₀ ∈ b.1} = B / N := by
  classical
  have hN : 0 < N := by omega
  have hc : Fintype.card {b : Batch N B // i₀ ∈ b.1} = (N - 1).choose (B - 1) := by
    have h1 := Finset.card_filter_powersetCard_subset {i₀} (Finset.univ : Finset (Fin N)) B
      (Finset.subset_univ _) (by rw [Finset.card_singleton]; exact hB)
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h1
    rw [← h1, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun b => ⟨b.1.1, ?_⟩, fun s => ⟨⟨s.1, ?_⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · have h2 := b.1.2
      have h3 := b.2
      simp [h2, h3]
    · have := s.2
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at this
      exact this.1.2
    · have := s.2
      simp only [Finset.mem_filter, Finset.singleton_subset_iff] at this
      exact this.2
  have hch : (N : ℝ) * ((N - 1).choose (B - 1) : ℕ) = (N.choose B : ℕ) * B := by
    have := Nat.add_one_mul_choose_eq (N - 1) (B - 1)
    rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hB] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) < (N.choose B : ℕ) := by exact_mod_cast Nat.choose_pos h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [batchLaw, measureReal_def, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _), card_batch,
    ← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  rw [show Fintype.card ↑{b : Batch N B | i₀ ∈ b.1} = (N - 1).choose (B - 1) from hc, div_eq_div_iff hpos.ne' hN'.ne']
  linarith

/-- The sampling rate `B/N` as a point of the unit interval. -/
noncomputable def rate (N B : ℕ) (h : B ≤ N) : unitInterval :=
  ⟨B / N, by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

/-- **The number of successes in `n` independent draws is binomial.** -/
theorem map_card_filter_pi {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (p : unitInterval) (hp : μ.real A = p) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).map (fun b => (Finset.univ.filter fun t => b t ∈ A).card) = Bin(n, p) := by
  have hset : ∀ s : Finset (Fin n), {b : Fin n → α | (Finset.univ.filter fun t => b t ∈ A) = s}
      = Set.univ.pi fun t => if t ∈ s then A else Aᶜ := by
    intro s
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine forall_congr' fun t => ?_
    by_cases h : t ∈ s <;> simp [h]
  have hmset : ∀ s : Finset (Fin n), MeasurableSet {b : Fin n → α | (Finset.univ.filter fun t => b t ∈ A) = s} := by
    intro s
    rw [hset]
    refine MeasurableSet.univ_pi fun t => ?_
    split_ifs
    exacts [hA, hA.compl]
  classical
  have hunion : ∀ K : Set ℕ, (fun b : Fin n → α => (Finset.univ.filter fun t => b t ∈ A).card) ⁻¹' K
      = ⋃ s ∈ (Finset.univ.filter fun s : Finset (Fin n) => s.card ∈ K),
        {b : Fin n → α | (Finset.univ.filter fun t => b t ∈ A) = s} := by
    intro K; ext b; simp
  have hunion' : ∀ k : ℕ, (fun b : Fin n → α => (Finset.univ.filter fun t => b t ∈ A).card) ⁻¹' {k}
      = ⋃ s ∈ Finset.powersetCard k Finset.univ, {b : Fin n → α | (Finset.univ.filter fun t => b t ∈ A) = s} := by
    intro k; ext b; simp [Finset.mem_powersetCard]
  have hm : Measurable fun b : Fin n → α => (Finset.univ.filter fun t => b t ∈ A).card := by
    intro K _
    rw [hunion]
    exact Finset.measurableSet_biUnion _ fun s _ => hmset s
  refine Measure.ext_of_measureReal_singleton fun k => ?_
  rw [binomial_real_singleton, map_measureReal_apply hm (measurableSet_singleton k), hunion',
    measureReal_biUnion_finset (fun s _ s' _ hss => Set.disjoint_left.2 fun b h1 h2 => hss (h1.symm.trans h2))
      (fun s _ => hmset s)]
  have hval : ∀ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (Measure.pi fun _ : Fin n => μ).real {b | (Finset.univ.filter fun t => b t ∈ A) = s}
        = (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
    intro s hs
    have hs : s.card = k := (Finset.mem_powersetCard.1 hs).2
    rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have : ∀ t : Fin n, (μ (if t ∈ s then A else Aᶜ)).toReal = if t ∈ s then (p : ℝ) else 1 - p := by
      intro t
      split_ifs
      · exact hp
      · rw [← hp]; exact probReal_compl_eq_one_sub hA
    rw [Finset.prod_congr rfl fun t _ => this t, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [← hs]; congr 1; ext; simp
    · rw [← hs, ← Finset.compl_filter, Finset.card_compl, Fintype.card_fin]; congr 2; ext; simp
  rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-! ### The released transcript -/

/-- Extend the inputs of the steps `0, …, T - 1` to all steps. The value `d` after the end is not used. -/
def pad {α : Type*} (T : ℕ) (d : α) (f : Fin T → α) (t : ℕ) : α := if h : t < T then f ⟨t, h⟩ else d

theorem pad_of_lt {α : Type*} {T : ℕ} (d : α) (f : Fin T → α) {t : ℕ} (h : t < T) : pad T d f t = f ⟨t, h⟩ :=
  dite_eq_left h

/-- **The transcript** of Algorithm 2 for the data set `D`, the batches `b` and the noises `w`: all models
`x⁰, x¹, …, x^T`. The error states and the noise-free updates are not in it. -/
noncomputable def transcript (T : ℕ) {N : ℕ} (B : ℕ) (C₁ C₂ : ℝ) (η : ℕ → ℝ) (x₀ : ℝ) (D : Fin N → ℝ → ℝ)
    (b : Fin T → Batch N B) (w : Fin T → ℝ) : Fin (T + 1) → ℝ :=
  fun t => (efRun B C₁ C₂ (gradOf D) η x₀ (pad T ∅ fun s => (b s).1) (pad T 0 w) t).x

/-- **The released law**: the law of the transcript. The `T` batches are independent uniform sets of `B` records, and the
`T` noises are independent with the law `N(0, v)`. -/
noncomputable def release (T : ℕ) {N : ℕ} (B : ℕ) (C₁ C₂ : ℝ) (η : ℕ → ℝ) (x₀ : ℝ) (v : ℝ≥0) (D : Fin N → ℝ → ℝ) :
    Measure (Fin (T + 1) → ℝ) :=
  ((Measure.pi fun _ : Fin T => batchLaw N B).prod (Measure.pi fun _ : Fin T => gaussianReal 0 v)).map
    fun q => transcript T B C₁ C₂ η x₀ D q.1 q.2

theorem measurable_clip_real (C : ℝ) : Measurable fun x : ℝ => clip C x := by
  unfold clip
  simp only [smul_eq_mul]
  exact (measurable_const.min (measurable_const.div measurable_norm)).mul measurable_id

/-- The transcript is a measurable function of the batches and the noises. -/
theorem measurable_transcript (T : ℕ) {N : ℕ} (B : ℕ) (C₁ C₂ : ℝ) (η : ℕ → ℝ) (x₀ : ℝ) (D : Fin N → ℝ → ℝ) :
    Measurable fun q : (Fin T → Batch N B) × (Fin T → ℝ) => transcript T B C₁ C₂ η x₀ D q.1 q.2 := by
  refine measurable_from_prod_countable_right fun b => Measurable.of_eval fun t => ?_
  have key : ∀ t : ℕ, (Measurable fun w : Fin T → ℝ =>
        (efRun B C₁ C₂ (gradOf D) η x₀ (pad T ∅ fun s => (b s).1) (pad T 0 w) t).x) ∧
      Measurable fun w : Fin T → ℝ =>
        (efRun B C₁ C₂ (gradOf D) η x₀ (pad T ∅ fun s => (b s).1) (pad T 0 w) t).e := by
    intro t
    induction t with
    | zero => exact ⟨measurable_const, measurable_const⟩
    | succ t ih =>
      obtain ⟨hx, he⟩ := ih
      have hg : ∀ i, Measurable fun w : Fin T → ℝ => gradOf D t i
          (efRun B C₁ C₂ (gradOf D) η x₀ (pad T ∅ fun s => (b s).1) (pad T 0 w) t).x :=
        fun i => (measurable_deriv (D i)).comp hx
      have hc : ∀ i, Measurable fun w : Fin T → ℝ => clip C₁ (gradOf D t i
          (efRun B C₁ C₂ (gradOf D) η x₀ (pad T ∅ fun s => (b s).1) (pad T 0 w) t).x) :=
        fun i => (measurable_clip_real C₁).comp (hg i)
      have hce : Measurable fun w : Fin T → ℝ => clip C₂
          (efRun B C₁ C₂ (gradOf D) η x₀ (pad T ∅ fun s => (b s).1) (pad T 0 w) t).e :=
        (measurable_clip_real C₂).comp he
      have hw : Measurable fun w : Fin T → ℝ => pad T 0 w t := by
        unfold pad
        split_ifs
        exacts [measurable_pi_apply _, measurable_const]
      simp only [efRun, efStep, visiblePart, smul_eq_mul]
      constructor <;> fun_prop
  exact (key t).1

/-- The released law is a probability measure. -/
theorem release_prob (T : ℕ) {N B : ℕ} (hBN : B ≤ N) (C₁ C₂ : ℝ) (η : ℕ → ℝ) (x₀ : ℝ) (v : ℝ≥0)
    (D : Fin N → ℝ → ℝ) : IsProbabilityMeasure (release T B C₁ C₂ η x₀ v D) := by
  have := batchLaw_prob hBN
  unfold release
  infer_instance

/-- **The mixture of the last step**: `Σ_k P(K = k) N(min (k h/B, 1), v)` with `K ~ Bin(n, p)`. -/
noncomputable def shiftMixture (n : ℕ) (p : unitInterval) (B : ℕ) (h : ℝ) (v : ℝ≥0) : Measure ℝ :=
  ∑ k ∈ Finset.Iic n, ENNReal.ofReal ((n.choose k) * (p : ℝ) ^ k * (1 - p) ^ (n - k)) •
    gaussianReal (lastShift B h k) v

/-- An event of the mixture, as an integral over the binomial law. -/
theorem shiftMixture_apply (n : ℕ) (p : unitInterval) (B : ℕ) (h : ℝ) (v : ℝ≥0) (S : Set ℝ) :
    shiftMixture n p B h v S = ∫⁻ k, gaussianReal (lastShift B h k) v S ∂Bin(n, p) := by
  rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure, shiftMixture, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply]

/-- The participations in the steps `0, …, n - 1` of `n + 1` steps have the law `Bin(n, B/N)`. -/
theorem map_participations {N B : ℕ} (hB : 0 < B) (hBN : B ≤ N) (i₀ : Fin N) (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => batchLaw N B).map
      (fun b => participations i₀ (pad (n + 1) ∅ fun s => (b s).1) n) = Bin(n, rate N B hBN) := by
  classical
  have := batchLaw_prob hBN
  have e : (fun b : Fin (n + 1) → Batch N B => participations i₀ (pad (n + 1) ∅ fun s => (b s).1) n)
      = (fun b : Fin n → Batch N B => (Finset.univ.filter fun t => b t ∈ {b : Batch N B | i₀ ∈ b.1}).card) ∘
        Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Batch N B) (Fin.last n) := by
    funext b
    simp only [Function.comp, participations, Finset.card_filter, Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pad_of_lt _ _ (by omega)]
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rfl
  have hmp := measurePreserving_snd.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => batchLaw N B) (Fin.last n))
  rw [e, ← Measure.map_map .of_discrete hmp.measurable, hmp.map_eq]
  exact map_card_filter_pi (batchLaw N B) (A := {b : Batch N B | i₀ ∈ b.1}) .of_discrete (rate N B hBN)
    (batchLaw_mem hB hBN i₀) n


omit [DecidableEq ι] in
/-- The model after the last step. -/
theorem efRun_last {T B : ℕ} (hT : 0 < T) {g : ℕ → ι → ℝ → ℝ} {x₀ : ℝ} {b : ℕ → Finset ι} {w : ℕ → ℝ} :
    (efRun B 1 1 g (stepSize T) x₀ b w (T - 1)).x - (efRun B 1 1 g (stepSize T) x₀ b w T).x
      = 1 / (100 * T) * (visibleAt B 1 1 g (stepSize T) x₀ b w (T - 1) + w (T - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have h : ¬ n + 3 = n + 1 := by omega
  conv_lhs => rw [Nat.add_sub_cancel, efRun, efStep, stepSize, ite_eq_right h]
  rw [Nat.add_sub_cancel, smul_eq_mul]
  simp only [visibleAt]
  ring

/-- The event of the test: the path is good, and the last noisy update `(x^{T-1} - x^T)/η^{T-1}` is at least `1 + a`. -/
def testEvent (n : ℕ) (a : ℝ) : Set (Fin (n + 1 + 1) → ℝ) :=
  {y | (∀ t : Fin (n + 1 + 1), (t : ℕ) + 3 ≤ n + 1 → 0 ≤ y t) ∧
    (∀ t : Fin (n + 1 + 1), n + 1 < (t : ℕ) + 3 → (t : ℕ) < n + 1 → -3 ≤ y t ∧ y t ≤ -1) ∧
    1 / (100 * (n + 1 : ℕ)) * (1 + a) ≤ y ⟨n, by omega⟩ - y ⟨n + 1, by omega⟩}

theorem measurableSet_testEvent (n : ℕ) (a : ℝ) : MeasurableSet (testEvent n a) := by
  have e : testEvent n a = (⋂ t : Fin (n + 1 + 1), {y | (t : ℕ) + 3 ≤ n + 1 → 0 ≤ y t}) ∩
      ((⋂ t : Fin (n + 1 + 1), {y | n + 1 < (t : ℕ) + 3 → (t : ℕ) < n + 1 → -3 ≤ y t ∧ y t ≤ -1}) ∩
      {y | 1 / (100 * (n + 1 : ℕ)) * (1 + a) ≤ y ⟨n, by omega⟩ - y ⟨n + 1, by omega⟩}) := by
    ext y; simp [testEvent]
  rw [e]
  refine (MeasurableSet.iInter fun t => ?_).inter ((MeasurableSet.iInter fun t => ?_).inter ?_)
  · have ht : Measurable fun y : Fin (n + 1 + 1) → ℝ => y t := measurable_pi_apply t
    by_cases h : (t : ℕ) + 3 ≤ n + 1
    · simpa [h] using measurableSet_le measurable_const ht
    · simp [h]
  · have ht : Measurable fun y : Fin (n + 1 + 1) → ℝ => y t := measurable_pi_apply t
    by_cases h : n + 1 < (t : ℕ) + 3 ∧ (t : ℕ) < n + 1
    · have h' : {y : Fin (n + 1 + 1) → ℝ | n + 1 < (t : ℕ) + 3 → (t : ℕ) < n + 1 → -3 ≤ y t ∧ y t ≤ -1}
          = {y | -3 ≤ y t} ∩ {y | y t ≤ -1} := by ext y; simp [h.1, h.2]
      rw [h']
      exact (measurableSet_le measurable_const ht).inter (measurableSet_le ht measurable_const)
    · have : {y : Fin (n + 1 + 1) → ℝ | n + 1 < (t : ℕ) + 3 → (t : ℕ) < n + 1 → -3 ≤ y t ∧ y t ≤ -1} = Set.univ :=
        Set.eq_univ_of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ h
      rw [this]; exact .univ
  · exact measurableSet_le measurable_const (by fun_prop)

/-- Without the special record, the event is only possible if the last noise is at least `a`. -/
theorem release_ordinary_le {N B : ℕ} (hB : 0 < B) (hBN : B ≤ N) (i₀ : Fin N) {n : ℕ} (hn : 3 ≤ n) (v : ℝ≥0) (a : ℝ) :
    release (n + 1) B 1 1 (stepSize (n + 1)) (1 / 2) v (storeData 0 i₀) (testEvent n a)
      ≤ gaussianReal 0 v (Set.Ici a) := by
  have := batchLaw_prob hBN
  have hmp := (measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 v) (Fin.last n)).comp
    (measurePreserving_snd (μ := Measure.pi fun _ : Fin (n + 1) => batchLaw N B)
      (ν := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v))
  rw [release, Measure.map_apply (measurable_transcript _ _ _ _ _ _ _) (measurableSet_testEvent n a),
    ← hmp.measure_preimage measurableSet_Ici.nullMeasurableSet]
  refine measure_mono ?_
  rintro ⟨b, w⟩ ⟨h1, h2, h3⟩
  simp only [transcript] at h1 h2 h3
  have hb : ∀ t < n + 1, ((pad (n + 1) ∅ fun s => (b s).1) t).card = B := fun t ht => by
    rw [pad_of_lt _ _ ht]; exact (b ⟨t, ht⟩).2
  have hv := visibleAt_storeData (T := n + 1) (by omega) hB (le_refl (0 : ℝ)) i₀ (η := stepSize (n + 1)) (x₀ := 1 / 2)
    (w := pad (n + 1) 0 w) hb (t := n) (by omega) fun s hs =>
      ⟨h1 ⟨s, by omega⟩, fun h' => h2 ⟨s, by omega⟩ h' (by simp only; omega)⟩
  have hl := efRun_last (T := n + 1) (B := B) (by omega) (g := gradOf (storeData 0 i₀)) (x₀ := 1 / 2)
    (b := pad (n + 1) ∅ fun s => (b s).1) (w := pad (n + 1) 0 w)
  rw [Nat.add_sub_cancel, hv, ite_eq_left rfl, pad_of_lt _ _ (by omega : n < n + 1)] at hl
  rw [hl] at h3
  have hu : (0 : ℝ) < 1 / (100 * (n + 1 : ℕ)) := by positivity
  have h4 := le_of_mul_le_mul_left h3 hu
  have h5 : lastShift B 0 (participations i₀ (pad (n + 1) ∅ fun s => (b s).1) n) = 0 := by simp [lastShift]
  rw [h5] at h4
  change a ≤ w (Fin.last n)
  have : w (Fin.last n) = w ⟨n, by omega⟩ := rfl
  linarith

/-- With the special record, the event has at least the probability of the mixture, times the probability that the other
`T - 1` noises are at most `3/10`. -/
theorem release_special_ge {N B : ℕ} (hB : 0 < B) (hBN : B ≤ N) {h : ℝ} (hh : 0 ≤ h) (i₀ : Fin N) {n : ℕ} (hn : 3 ≤ n)
    (v : ℝ≥0) (a : ℝ) :
    gaussianReal 0 v (Set.Icc (-(3 / 10)) (3 / 10)) ^ n * shiftMixture n (rate N B hBN) B h v (Set.Ici a)
      ≤ release (n + 1) B 1 1 (stepSize (n + 1)) (1 / 2) v (storeData h i₀) (testEvent n a) := by
  have := batchLaw_prob hBN
  set K : (Fin (n + 1) → Batch N B) → ℕ := fun b => participations i₀ (pad (n + 1) ∅ fun s => (b s).1) n with hK
  set R : (Fin (n + 1) → Batch N B) → Set (Fin (n + 1) → ℝ) := fun b =>
    Set.univ.pi fun t : Fin (n + 1) => if (t : ℕ) = n then Set.Ici (a - lastShift B h (K b))
      else Set.Icc (-(3 / 10)) (3 / 10) with hR
  have hsub : ∀ b, R b ⊆ Prod.mk b ⁻¹' ((fun q : (Fin (n + 1) → Batch N B) × (Fin (n + 1) → ℝ) =>
      transcript (n + 1) B 1 1 (stepSize (n + 1)) (1 / 2) (storeData h i₀) q.1 q.2) ⁻¹' testEvent n a) := by
    intro b w hw
    have hb : ∀ t < n + 1, ((pad (n + 1) ∅ fun s => (b s).1) t).card = B := fun t ht => by
      rw [pad_of_lt _ _ ht]; exact (b ⟨t, ht⟩).2
    have hw1 : ∀ t, t + 1 < n + 1 → |pad (n + 1) 0 w t| ≤ 3 / 10 := fun t ht => by
      have h1 := hw ⟨t, by omega⟩ (Set.mem_univ _)
      simp only at h1
      rw [ite_eq_right (by omega)] at h1
      rw [pad_of_lt _ _ (by omega)]
      exact abs_le.2 h1
    have hw2 : a - lastShift B h (K b) ≤ w ⟨n, by omega⟩ := by
      have h1 := hw ⟨n, by omega⟩ (Set.mem_univ _)
      simpa using h1
    have hgood := goodPath_of_noise (T := n + 1) (by omega) hB hh i₀ hb hw1
    have hv := visibleAt_storeData (T := n + 1) (by omega) hB hh i₀ (η := stepSize (n + 1)) (x₀ := 1 / 2)
      (w := pad (n + 1) 0 w) hb (t := n) (by omega) fun s hs =>
        ⟨hgood.1 s, fun h' => hgood.2 s h' (by omega)⟩
    have hl := efRun_last (T := n + 1) (B := B) (by omega) (g := gradOf (storeData h i₀)) (x₀ := 1 / 2)
      (b := pad (n + 1) ∅ fun s => (b s).1) (w := pad (n + 1) 0 w)
    rw [Nat.add_sub_cancel, hv, ite_eq_left rfl, pad_of_lt _ _ (by omega : n < n + 1)] at hl
    refine ⟨fun t ht => hgood.1 t ht, fun t h1 h2 => hgood.2 t h1 h2, ?_⟩
    simp only [transcript]
    rw [hl]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [hK] at hw2
    linarith
  have hval : ∀ b, (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v) (R b)
      = gaussianReal 0 v (Set.Icc (-(3 / 10)) (3 / 10)) ^ n * gaussianReal (lastShift B h (K b)) v (Set.Ici a) := by
    intro b
    rw [hR, Measure.pi_pi, Fin.prod_univ_castSucc]
    have h1 : ∀ t : Fin n, gaussianReal 0 v (if (t.castSucc : ℕ) = n then Set.Ici (a - lastShift B h (K b))
        else Set.Icc (-(3 / 10)) (3 / 10)) = gaussianReal 0 v (Set.Icc (-(3 / 10)) (3 / 10)) := fun t => by
      rw [ite_eq_right (by simp only [Fin.val_castSucc]; omega)]
    rw [Finset.prod_congr rfl fun t _ => h1 t, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ite_eq_left (Fin.val_last n)]
    congr 1
    have h2 := gaussianReal_map_const_add (μ := 0) (v := v) (lastShift B h (K b))
    rw [zero_add] at h2
    rw [← h2, Measure.map_apply (measurable_const_add _) measurableSet_Ici]
    congr 1
    ext x
    simp
  have hE := measurable_transcript (n + 1) B 1 1 (stepSize (n + 1)) (1 / 2) (storeData h i₀)
    (measurableSet_testEvent n a)
  rw [release, Measure.map_apply (measurable_transcript _ _ _ _ _ _ _) (measurableSet_testEvent n a),
    Measure.prod_apply hE, shiftMixture_apply, ← map_participations hB hBN i₀ n,
    lintegral_map (f := fun k => gaussianReal (lastShift B h k) v (Set.Ici a)) .of_discrete .of_discrete,
    ← lintegral_const_mul _ .of_discrete]
  exact lintegral_mono fun b => (hval b).symm.le.trans (measure_mono (hsub b))

/-- **The divergence of the transcripts.** For all `T ≥ 4`, `0 < B ≤ N`, `h ≥ 0`, each noise variance `v`, each real `ε`
and each threshold `a`: the divergence of the two released laws is at least the gap of the mixture of the last step at the
event `[a, ∞)`, where the probability of the mixture has the factor `P(|w| ≤ 3/10)^(T-1)` for the good path. -/
theorem hockeyStick_release_ge {T N B : ℕ} (hT : 4 ≤ T) (hB : 0 < B) (hBN : B ≤ N) {h : ℝ} (hh : 0 ≤ h) (i₀ : Fin N)
    (v : ℝ≥0) (ε a : ℝ) :
    gaussianReal 0 v (Set.Icc (-(3 / 10)) (3 / 10)) ^ (T - 1)
        * shiftMixture (T - 1) (rate N B hBN) B h v (Set.Ici a)
        - ENNReal.ofReal (Real.exp ε) * gaussianReal 0 v (Set.Ici a)
      ≤ hockeyStick ε (release T B 1 1 (stepSize T) (1 / 2) v (storeData h i₀))
          (release T B 1 1 (stepSize T) (1 / 2) v (storeData 0 i₀)) := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine le_trans ?_ (le_iSup₂_of_le (testEvent n a) (measurableSet_testEvent n a) le_rfl)
  exact tsub_le_tsub (release_special_ge hB hBN hh i₀ (by omega) v a)
    (mul_le_mul_right (release_ordinary_le hB hBN i₀ (by omega) v a) _)

/-! ### Tails of the Gaussian and the binomial law -/

/-- Half of the mass of a centred Gaussian law is on `[0, ∞)`. -/
theorem gaussian_Ici_zero {v : ℝ≥0} (hv : v ≠ 0) : (gaussianReal 0 v).real (Set.Ici 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 : (gaussianReal 0 v).real (Set.Iic 0) = (gaussianReal 0 v).real (Set.Ici 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have h2 := probReal_compl_eq_one_sub (μ := gaussianReal 0 v) (measurableSet_Ici (a := (0 : ℝ)))
  rw [Set.compl_Ici, measureReal_congr Iio_ae_eq_Iic, h1] at h2
  linarith

/-- The mass of `[a, ∞)` for the mean `s`, as an event of the centred law. -/
theorem gaussian_Ici_shift (s : ℝ) (v : ℝ≥0) (a : ℝ) :
    (gaussianReal s v).real (Set.Ici a) = (gaussianReal 0 v).real (Set.Ici (a - s)) := by
  have h := gaussianReal_map_const_add (μ := 0) (v := v) s
  rw [zero_add] at h
  rw [← h, map_measureReal_apply (measurable_const_add _) measurableSet_Ici]
  congr 1; ext x; simp

/-- **The upper tail with the factor `1/2`**: `P(w ≥ a) ≤ exp(-a²/(2v))/2` for `w ~ N(0, v)` and `a ≥ 0`. -/
theorem gaussian_Ici_le {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real (Set.Ici a) ≤ Real.exp (-(a ^ 2 / (2 * v))) / 2 := by
  have h1 := gaussian_Ici_shift (-a) v 0
  rw [zero_sub, neg_neg] at h1
  have hv' : (0 : ℝ) < v := by positivity
  rw [← h1, measureReal_def, gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ measurableSet_Ici]
  have h2 : ∫⁻ x in Set.Ici 0, gaussianPDF (-a) v x
      ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * v)))) * gaussianReal 0 v (Set.Ici 0) := by
    rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ measurableSet_Ici,
      ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    refine setLIntegral_mono ((measurable_gaussianPDF _ _).const_mul _) fun x hx => ?_
    have hx : (0 : ℝ) ≤ x := hx
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have e : -(a ^ 2 / (2 * v)) + -(x - 0) ^ 2 / (2 * v) - -(x - -a) ^ 2 / (2 * v) = a * x / v := by field_simp; ring
    have : 0 ≤ a * x / v := by positivity
    linarith
  refine (ENNReal.toReal_mono (by finiteness) h2).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def, gaussian_Ici_zero hv]
  ring

/-- The probability of `|w| ≤ r` is at least `1 - exp(-r²/(2v))`. -/
theorem gaussian_Icc_ge {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    1 - Real.exp (-(r ^ 2 / (2 * v))) ≤ (gaussianReal 0 v).real (Set.Icc (-r) r) := by
  have h1 := gaussian_Ici_le hv hr
  have h2 : (gaussianReal 0 v).real (Set.Iic (-r)) = (gaussianReal 0 v).real (Set.Ici r) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have h3 : (Set.Icc (-r) r)ᶜ ⊆ Set.Iic (-r) ∪ Set.Ici r := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    exact hx.imp le_of_lt le_of_lt
  have h4 := (measureReal_mono (μ := gaussianReal 0 v) h3).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub measurableSet_Icc] at h4
  linarith

/-- **Cantelli's inequality** for the lower tail. -/
theorem cantelli_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | X ω ≤ μ[X] - a} ≤ Var[X; μ] / (Var[X; μ] + a ^ 2) := by
  set m := μ[X] with hm
  set V := Var[X; μ] with hV
  have hV0 : 0 ≤ V := variance_nonneg _ _
  set c := V / a with hc
  have hc0 : 0 ≤ c := by positivity
  have hi1 : Integrable X μ := hX.integrable (by norm_num)
  have hi2 : Integrable (fun ω => (X ω - m) ^ 2) μ := (hX.sub (memLp_const m)).integrable_sq
  have hint : ∫ ω, (X ω - m - c) ^ 2 ∂μ = V + c ^ 2 := by
    have e : (fun ω => (X ω - m - c) ^ 2) = fun ω => (X ω - m) ^ 2 - 2 * c * (X ω - m) + c ^ 2 := by
      funext ω; ring
    have hi3 : Integrable (fun ω => 2 * c * (X ω - m)) μ := (hi1.sub (integrable_const m)).const_mul _
    have hi5 : Integrable (fun ω => (X ω - m) ^ 2 - 2 * c * (X ω - m)) μ := hi2.sub hi3
    rw [e, integral_add hi5 (integrable_const _), integral_sub hi2 hi3, integral_const_mul,
      integral_sub hi1 (integrable_const m), ← variance_eq_integral hi1.aestronglyMeasurable.aemeasurable]
    simp [← hm, ← hV]
  have hi4 : Integrable (fun ω => (X ω - m - c) ^ 2) μ :=
    ((hX.sub (memLp_const m)).sub (memLp_const c)).integrable_sq
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => (X ω - m - c) ^ 2)
    (.of_forall fun ω => sq_nonneg _) hi4 ((a + c) ^ 2)
  rw [hint] at hmk
  have hsub : {ω | X ω ≤ m - a} ⊆ {ω | (a + c) ^ 2 ≤ (X ω - m - c) ^ 2} := by
    intro ω hω
    have hω : X ω ≤ m - a := hω
    change (a + c) ^ 2 ≤ (X ω - m - c) ^ 2
    nlinarith
  have hpos : 0 < a + c := by positivity
  have h5 : μ.real {ω | X ω ≤ m - a} * (a + c) ^ 2 ≤ V + c ^ 2 := by
    refine le_trans ?_ hmk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
  rw [← le_div_iff₀ (by positivity)] at h5
  refine h5.trans_eq ?_
  rw [hc]
  field_simp
  ring

/-- The mean of `Bin(n, p)`. -/
private theorem bin_mean (n : ℕ) (p : unitInterval) : ∫ k, (k : ℝ) ∂Bin(n, p) = n * p := by
  have h : HasLaw (fun k : ℕ => (k : ℝ)) Bin(ℝ, n, p) Bin(n, p) := ⟨by fun_prop, rfl⟩
  rw [integral_of_hasLaw_binomial h, mul_comm]

/-- The variance of `Bin(n, p)`. -/
private theorem bin_variance (n : ℕ) (p : unitInterval) : Var[fun k : ℕ => (k : ℝ); Bin(n, p)] = n * p * (1 - p) := by
  rw [variance_eq_integral (by fun_prop), bin_mean, integral_binomial]
  rcases Nat.eq_zero_or_pos n with rfl | hN
  · have h0 : Finset.Iic 0 = {0} := rfl
    simp [h0]
  have hN' : (n : ℝ) ≠ 0 := by positivity
  have h := bernstein.variance hN.ne' p
  have h2 : (n : ℝ) * p * (1 - p) = n ^ 2 * ((p : ℝ) * (1 - p) / n) := by field_simp
  rw [h2, ← h, ← Nat.range_succ_eq_Iic, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bernstein_apply, smul_eq_mul]
  simp only [bernstein.z]
  field_simp
  ring

/-- **A lower bound for `P(K ≥ m)`** with `K ~ Bin(n, p)` and `m < n p`. -/
theorem binomial_ge (n : ℕ) (p : unitInterval) {m : ℕ} {a : ℝ} (ha : 0 < a) (hm : (m : ℝ) ≤ n * p - a + 1) :
    1 - (n : ℝ) * p * (1 - p) / ((n : ℝ) * p * (1 - p) + a ^ 2) ≤ Bin(n, p).real {k | m ≤ k} := by
  have hL : MemLp (fun k : ℕ => (k : ℝ)) 2 Bin(n, p) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_binomial _)
  have h := cantelli_lower hL ha
  rw [bin_variance, bin_mean] at h
  have hsub : {k : ℕ | m ≤ k}ᶜ ⊆ {k : ℕ | (k : ℝ) ≤ n * p - a} := by
    intro k hk
    have hk : k + 1 ≤ m := by simpa using hk
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    change (k : ℝ) ≤ n * p - a
    linarith
  have h2 := measureReal_mono (μ := Bin(n, p)) hsub
  rw [probReal_compl_eq_one_sub .of_discrete] at h2
  linarith

/-- **An event of the mixture**: `P(K ≥ m)` times the probability of the event for the shift of `m` participations. -/
theorem shiftMixture_ge (n : ℕ) (p : unitInterval) (B : ℕ) {h : ℝ} (hh : 0 ≤ h) (v : ℝ≥0) (m : ℕ) (a : ℝ) :
    Bin(n, p).real {k | m ≤ k} * (gaussianReal 0 v).real (Set.Ici (a - lastShift B h m))
      ≤ (shiftMixture n p B h v).real (Set.Ici a) := by
  have h1 : ∀ k ∈ {k : ℕ | m ≤ k}, gaussianReal (lastShift B h m) v (Set.Ici a)
      ≤ gaussianReal (lastShift B h k) v (Set.Ici a) := by
    intro k hk
    have hk : (m : ℝ) ≤ k := by exact_mod_cast hk
    have hs : lastShift B h m ≤ lastShift B h k := by
      unfold lastShift
      gcongr
    have e : ∀ s : ℝ, gaussianReal s v (Set.Ici a) = gaussianReal 0 v (Set.Ici (a - s)) := fun s => by
      have := gaussian_Ici_shift s v a
      rwa [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)] at this
    rw [e, e]
    exact measure_mono (Set.Ici_subset_Ici.2 (by linarith))
  have h2 : gaussianReal (lastShift B h m) v (Set.Ici a) * Bin(n, p) {k | m ≤ k}
      ≤ shiftMixture n p B h v (Set.Ici a) := by
    rw [shiftMixture_apply, ← setLIntegral_const]
    exact (setLIntegral_mono' .of_discrete h1).trans (setLIntegral_le_lintegral _ _)
  have hfin : shiftMixture n p B h v (Set.Ici a) ≠ ⊤ := by
    rw [shiftMixture_apply]
    refine ((lintegral_mono fun k => prob_le_one).trans_lt ?_).ne
    simp
  have h3 := ENNReal.toReal_mono hfin h2
  rw [ENNReal.toReal_mul] at h3
  rw [← gaussian_Ici_shift, mul_comm]
  exact h3

/-- The lower bound of `hockeyStick_release_ge` with real numbers, for the event `K ≥ m` of the binomial law. -/
theorem hockeyStick_release_ge_real {T N B : ℕ} (hT : 4 ≤ T) (hB : 0 < B) (hBN : B ≤ N) {h : ℝ} (hh : 0 ≤ h)
    (i₀ : Fin N) (v : ℝ≥0) (ε a : ℝ) (m : ℕ) :
    ENNReal.ofReal ((gaussianReal 0 v).real (Set.Icc (-(3 / 10)) (3 / 10)) ^ (T - 1)
        * (Bin(T - 1, rate N B hBN).real {k | m ≤ k} * (gaussianReal 0 v).real (Set.Ici (a - lastShift B h m)))
        - Real.exp ε * (gaussianReal 0 v).real (Set.Ici a))
      ≤ hockeyStick ε (release T B 1 1 (stepSize T) (1 / 2) v (storeData h i₀))
          (release T B 1 1 (stepSize T) (1 / 2) v (storeData 0 i₀)) := by
  refine le_trans ?_ (hockeyStick_release_ge hT hB hBN hh i₀ v ε a)
  have hfin : shiftMixture (T - 1) (rate N B hBN) B h v (Set.Ici a) ≠ ⊤ := by
    rw [shiftMixture_apply]
    refine ((lintegral_mono fun k => prob_le_one).trans_lt ?_).ne
    simp
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
  refine tsub_le_tsub_right (mul_le_mul_right ?_ _) _
  exact ENNReal.ofReal_le_of_le_toReal (shiftMixture_ge (T - 1) (rate N B hBN) B hh v m a)

/-! ### The printed noise condition -/

/-- The printed `G' = max {0, G + σ - C₁}`: a bound on the raw residual of a clipped gradient. `G` bounds the average
gradient, and `σ` bounds the distance of a per-sample gradient from it. -/
noncomputable def rawResidual (G σ C₁ : ℝ) : ℝ := max 0 (G + σ - C₁)

/-- The printed `G̃ = C₁² + 2 min {C², G'²}`. -/
noncomputable def sensitivityTerm (C₁ C G σ : ℝ) : ℝ := C₁ ^ 2 + 2 * min (C ^ 2) (rawResidual G σ C₁ ^ 2)

/-- **The printed noise variance** `σ₁² = c T G̃ log(1/δ)/(N² ε²)`. The printed constant is `c = 32`. -/
noncomputable def printedVar (c : ℝ) (T N : ℕ) (C₁ C G σ ε δ : ℝ) : ℝ :=
  c * T * sensitivityTerm C₁ C G σ * Real.log (1 / δ) / (N ^ 2 * ε ^ 2)

/-! ### The numbers for the GPT-2 parameters -/

/-- The printed noise variance for `T = 420`, `N = 42000`, `B = 1000`, `C₁ = C₂ = 1`, `C = B C₂ = 1000`, `ε = 8`,
`δ = 1/125000` and the raw excess `h = 10`. Here `G = 2 + 10/42000` and `σ = 10`. -/
noncomputable def gpt2Var : ℝ≥0 := (printedVar 32 420 42000 1 1000 (2 + 10 / 42000) 10 8 (1 / 125000)).toNNReal

private theorem log_le : Real.log 125000 ≤ 11.7372 := by
  have e : (125000 : ℝ) = 2 ^ 17 * (125000 / 131072) := by norm_num
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125000 / 131072 by norm_num)
  have h2 := Real.log_two_lt_d9
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith

/-- The printed variance is positive and at most `3.396 · 10⁻⁴`. -/
theorem gpt2Var_bounds : 0 < (gpt2Var : ℝ) ∧ (gpt2Var : ℝ) ≤ 3.396e-4 := by
  have hlog : 0 < Real.log 125000 := Real.log_pos (by norm_num)
  have e : printedVar 32 420 42000 1 1000 (2 + 10 / 42000) 10 8 (1 / 125000)
      = 13440 * (1 + 2 * (11 + 1 / 4200) ^ 2) * Real.log 125000 / 112896000000 := by
    unfold printedVar sensitivityTerm rawResidual
    rw [max_eq_right (by norm_num), min_eq_right (by norm_num), one_div_one_div]
    norm_num
  have h1 := log_le
  have hpos : 0 < printedVar 32 420 42000 1 1000 (2 + 10 / 42000) 10 8 (1 / 125000) := by rw [e]; positivity
  rw [gpt2Var, Real.coe_toNNReal _ hpos.le]
  refine ⟨hpos, ?_⟩
  rw [e]
  norm_num at h1 ⊢
  linarith

private theorem gpt2Var_ne : gpt2Var ≠ 0 := fun h => by simpa [h] using gpt2Var_bounds.1

/-- The sampling rate of the GPT-2 parameters is `1/42`. -/
theorem gpt2_rate : (rate 42000 1000 (by norm_num) : ℝ) = 1 / 42 := by
  change ((1000 : ℕ) : ℝ) / ((42000 : ℕ) : ℝ) = 1 / 42
  norm_num

/-- `P(K ≥ 8) ≥ 0.476` for `K ~ Bin(419, 1/42)`. -/
theorem gpt2_count : 0.476 ≤ Bin(419, rate 42000 1000 (by norm_num)).real {k | 8 ≤ k} := by
  have h := binomial_ge 419 (rate 42000 1000 (by norm_num)) (m := 8) (a := 125 / 42) (by norm_num)
    (by rw [gpt2_rate]; norm_num)
  rw [gpt2_rate] at h
  refine le_trans ?_ h
  norm_num

/-- The false alarm: `e⁸ P(w ≥ 8/100) ≤ 0.123` for the printed variance. -/
theorem gpt2_false_alarm : Real.exp 8 * (gaussianReal 0 gpt2Var).real (Set.Ici (8 / 100)) ≤ 0.123 := by
  obtain ⟨h0, h1⟩ := gpt2Var_bounds
  have h2 := gaussian_Ici_le gpt2Var_ne (show (0 : ℝ) ≤ 8 / 100 by norm_num)
  have h3 : (9.42 : ℝ) ≤ (8 / 100) ^ 2 / (2 * gpt2Var) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h4 : Real.exp 8 * (Real.exp (-((8 / 100) ^ 2 / (2 * gpt2Var))) / 2) ≤ Real.exp (-1.42) / 2 := by
    rw [← mul_div_assoc, ← Real.exp_add]
    gcongr
    linarith
  have h5 : (4.09 : ℝ) ≤ Real.exp 1.42 := by
    have h6 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.42 by norm_num)
    have h7 := Real.exp_one_gt_d9
    rw [show (1.42 : ℝ) = 1 + 0.42 by norm_num, Real.exp_add]
    have : (2.7182818283 : ℝ) * 1.5082 ≤ Real.exp 1 * Real.exp 0.42 := by
      refine mul_le_mul h7.le (le_trans (by norm_num) h6) (by norm_num) (Real.exp_pos _).le
    linarith
  have h6 : Real.exp (-1.42) ≤ 0.246 := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) h5).trans ?_
    norm_num
  calc _ ≤ Real.exp 8 * (Real.exp (-((8 / 100) ^ 2 / (2 * gpt2Var))) / 2) := by gcongr
    _ ≤ Real.exp (-1.42) / 2 := h4
    _ ≤ _ := by linarith

/-- The other `419` noises are at most `3/10` with probability at least `0.99`. -/
theorem gpt2_good_path : 0.99 ≤ (gaussianReal 0 gpt2Var).real (Set.Icc (-(3 / 10)) (3 / 10)) ^ 419 := by
  obtain ⟨h0, h1⟩ := gpt2Var_bounds
  have h2 := gaussian_Icc_ge gpt2Var_ne (show (0 : ℝ) ≤ 3 / 10 by norm_num)
  have h3 : (132 : ℝ) ≤ (3 / 10) ^ 2 / (2 * gpt2Var) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h4 : Real.exp (-((3 / 10) ^ 2 / (2 * gpt2Var))) ≤ 1 / 100000 := by
    have h5 : (100000 : ℝ) ≤ Real.exp 132 := by
      have h6 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (100000 : ℝ) ≤ 2 ^ 132 := by norm_num
        _ ≤ Real.exp 1 ^ 132 := by gcongr
        _ = Real.exp 132 := by rw [← Real.exp_nat_mul]; norm_num
    calc _ ≤ Real.exp (-132) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 132)⁻¹ := Real.exp_neg _
      _ ≤ (100000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
      _ = _ := by norm_num
  have h5 : (99999 / 100000 : ℝ) ≤ (gaussianReal 0 gpt2Var).real (Set.Icc (-(3 / 10)) (3 / 10)) := by linarith
  calc (0.99 : ℝ) ≤ 1 + (419 : ℕ) * (-(1 / 100000)) := by norm_num
    _ ≤ (1 + -(1 / 100000)) ^ 419 := one_add_mul_le_pow (by norm_num) 419
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _

/-- The event of the mixture: with `k ≥ 8` participations the shift is at least `8/100`. -/
theorem gpt2_detection : 0.238 ≤ Bin(419, rate 42000 1000 (by norm_num)).real {k | 8 ≤ k}
    * (gaussianReal 0 gpt2Var).real (Set.Ici (8 / 100 - lastShift 1000 10 8)) := by
  have h1 : (8 / 100 - lastShift 1000 10 8 : ℝ) = 0 := by
    unfold lastShift
    rw [min_eq_left (by norm_num)]
    norm_num
  rw [h1, gaussian_Ici_zero gpt2Var_ne]
  linarith [gpt2_count]

/-- **The number for the last step.** Take the GPT-2 parameters `N = 42000`, `B = 1000`, `T = 420`, `C₁ = C₂ = 1`, `ε = 8`,
`δ = 1/125000`, the raw excess `h = 10`, and the printed noise variance. Then the mixture
`Σ_k P(K = k) N(min (k/100, 1), σ₁²)` with `K ~ Bin(419, 1/42)` has the divergence `H₈ ≥ 11/100` from `N(0, σ₁²)`. -/
theorem gpt2_mixture_ge : ENNReal.ofReal (11 / 100) ≤
    hockeyStick 8 (shiftMixture 419 (rate 42000 1000 (by norm_num)) 1000 10 gpt2Var) (gaussianReal 0 gpt2Var) := by
  refine le_trans ?_ (le_iSup₂_of_le (Set.Ici (8 / 100)) measurableSet_Ici le_rfl)
  have h1 := gpt2_detection.trans
    (shiftMixture_ge 419 (rate 42000 1000 (by norm_num)) 1000 (by norm_num : (0 : ℝ) ≤ 10) gpt2Var 8 (8 / 100))
  have h2 := gpt2_false_alarm
  rw [← ofReal_measureReal (μ := gaussianReal 0 gpt2Var), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_of_le_toReal (by change _ ≤ Measure.real _ _; linarith)

/-- **The divergence of the released transcripts** for the GPT-2 parameters and the printed noise variance: `H₈ ≥ 11/100`.
The two data sets differ in one record. The losses are fixed and smooth, and all raw gradients are at most `12`. -/
theorem gpt2_release_ge (i₀ : Fin 42000) : ENNReal.ofReal (11 / 100) ≤
    hockeyStick 8 (release 420 1000 1 1 (stepSize 420) (1 / 2) gpt2Var (storeData 10 i₀))
      (release 420 1000 1 1 (stepSize 420) (1 / 2) gpt2Var (storeData 0 i₀)) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hockeyStick_release_ge_real (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) i₀ gpt2Var 8 (8 / 100) 8)
  have h1 := gpt2_detection
  have h2 := gpt2_false_alarm
  have h3 := gpt2_good_path
  have h4 : (0.99 : ℝ) * 0.238 ≤ (gaussianReal 0 gpt2Var).real (Set.Icc (-(3 / 10)) (3 / 10)) ^ 419 *
      (Bin(419, rate 42000 1000 (by norm_num)).real {k | 8 ≤ k}
        * (gaussianReal 0 gpt2Var).real (Set.Ici (8 / 100 - lastShift 1000 10 8))) :=
    mul_le_mul h3 h1 (by norm_num) (by positivity)
  norm_num at h1 h2 h3 h4 ⊢
  linarith

/-- **The guarantee as printed fails for these parameters and this reading.** For each `δ' < 11/100`, the released transcripts of the two
data sets are not `(8, δ')`-close. The claimed value is `δ = 1/125000 = 8 · 10⁻⁶`. -/
theorem gpt2_not_private (i₀ : Fin 42000) {δ' : ℝ} (hδ : δ' < 11 / 100) :
    ¬ Indist (Curve.approx 8 (ENNReal.ofReal δ'))
      (release 420 1000 1 1 (stepSize 420) (1 / 2) gpt2Var (storeData 0 i₀))
      (release 420 1000 1 1 (stepSize 420) (1 / 2) gpt2Var (storeData 10 i₀)) := by
  intro h
  have h1 := (gpt2_release_ge i₀).trans (hockeyStick_le_iff.2 h)
  rw [ENNReal.ofReal_le_ofReal_iff'] at h1
  rcases h1 with h1 | h1 <;> linarith

/-! ### The hypotheses of the printed theorem -/

/-- The average gradient `∇f(x)` of a data set. -/
noncomputable def meanGrad {N : ℕ} (D : Fin N → ℝ → ℝ) (x : ℝ) : ℝ := (1 / N : ℝ) * ∑ i, deriv (D i) x

/-- **The hypotheses on the losses**, with the constants `G` and `σ` of the printed theorem. The fields `grad_le` and
`variance_le` are the two assumptions of the privacy theorem. The other fields are more than the privacy theorem asks
for: they are the smoothness and the lower bound of the convergence theorem. -/
structure LossBounds {N : ℕ} (D : Fin N → ℝ → ℝ) (G σ : ℝ) : Prop where
  /-- Each loss is differentiable. -/
  differentiable : ∀ i, Differentiable ℝ (D i)
  /-- The gradients are Lipschitz continuous, with one constant. -/
  lipschitz : ∃ L : ℝ≥0, ∀ i, LipschitzWith L (deriv (D i))
  /-- The losses are bounded below. -/
  below : ∃ m : ℝ, ∀ i x, m ≤ D i x
  /-- The average gradient is at most `G`. -/
  grad_le : ∀ x, |meanGrad D x| ≤ G
  /-- The variance of a uniformly drawn per-sample gradient is at most `σ²/N`. -/
  variance_le : ∀ x, (1 / N : ℝ) * ∑ i, (deriv (D i) x - meanGrad D x) ^ 2 ≤ σ ^ 2 / N

/-- The variance bound gives the bound `|g_i - ∇f| ≤ σ` for each record. -/
theorem LossBounds.dev_le {N : ℕ} {D : Fin N → ℝ → ℝ} {G σ : ℝ} (h : LossBounds D G σ) (hσ : 0 ≤ σ) (i : Fin N)
    (x : ℝ) : |deriv (D i) x - meanGrad D x| ≤ σ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have h1 := h.variance_le x
  rw [one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hN] at h1
  have h2 := Finset.single_le_sum (f := fun i => (deriv (D i) x - meanGrad D x) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (h2.trans h1) hσ

theorem lipschitz_ramp : LipschitzWith 1 ramp := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ramp, ramp]
  have h1 := abs_max_sub_max_le_abs (min x 1) (min y 1) 0
  have h2 := abs_min_sub_min_le_max x 1 y 1
  rw [max_comm 0, max_comm 0]
  simpa using h1.trans h2

theorem lipschitz_recordGrad {h H : ℝ≥0} (hh : h ≤ H) : LipschitzWith (2 + H) (recordGrad h) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := lipschitz_ramp.dist_le_mul (x + 4) (y + 4)
  have h2 := lipschitz_ramp.dist_le_mul (x + 1) (y + 1)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_right_eq_sub] at h1 h2
  have hh' : (h : ℝ) ≤ H := hh
  have h0 : (0 : ℝ) ≤ h := h.2
  have e : recordGrad h x - recordGrad h y
      = (1 + h) * (ramp (x + 4) - ramp (y + 4)) + (ramp (x + 1) - ramp (y + 1)) := by unfold recordGrad; ring
  rw [Real.dist_eq, Real.dist_eq, e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + h)]
  push_cast
  nlinarith [abs_nonneg (x - y), abs_nonneg (ramp (x + 4) - ramp (y + 4))]

theorem recordGrad_nonneg {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : 0 ≤ recordGrad h x :=
  add_nonneg (mul_nonneg (by linarith) (ramp_nonneg _)) (ramp_nonneg _)

/-- The loss of a record is bounded below by its value at `-4`. -/
theorem recordLoss_ge {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : recordLoss h (-4) ≤ recordLoss h x := by
  have hd : Differentiable ℝ (recordLoss h) := fun x => (hasDerivAt_recordLoss h x).differentiableAt
  have hm : Monotone (recordLoss h) := monotone_of_deriv_nonneg hd fun x => by
    rw [deriv_recordLoss]; exact recordGrad_nonneg hh x
  rcases le_total (-4) x with h1 | h1
  · exact hm h1
  · have hi : ∀ a b : ℝ, IntervalIntegrable (recordGrad h) volume a b := fun a b =>
      (continuous_recordGrad h).intervalIntegrable a b
    have h2 : ∫ t in (-4 : ℝ)..x, recordGrad h t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro t ht
      rw [Set.uIcc_of_ge h1] at ht
      simp only [recordGrad]
      rw [ramp_of_nonpos (by linarith [ht.2]), ramp_of_nonpos (by linarith [ht.2])]
      ring
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (-4)) (hi (-4) x)
    rw [h2, add_zero] at h3
    exact h3.le

/-- **The data sets of the example satisfy all hypotheses** with `G = 2 + h/N` and `σ = h`. The statement is for the
raw excess `h' ∈ [0, h]`, so it includes the data set without the special record (`h' = 0`). -/
theorem lossBounds_storeData {N : ℕ} {h h' : ℝ} (h0 : 0 ≤ h') (h1 : h' ≤ h) (i₀ : Fin N) :
    LossBounds (storeData h' i₀) (2 + h / N) h := by
  have hN : (0 : ℝ) < N := by exact_mod_cast i₀.pos
  have hh : 0 ≤ h := h0.trans h1
  have hx : ∀ i : Fin N, 0 ≤ (if i = i₀ then h' else 0) ∧ (if i = i₀ then h' else 0) ≤ h := fun i => by
    split_ifs
    exacts [⟨h0, h1⟩, ⟨le_rfl, hh⟩]
  have hd : ∀ i x, deriv (storeData h' i₀ i) x = recordGrad 0 x + if i = i₀ then h' * ramp (x + 4) else 0 := by
    intro i x
    rw [storeData, deriv_recordLoss, recordGrad, recordGrad]
    split_ifs <;> ring
  have hmean : ∀ x, meanGrad (storeData h' i₀) x = recordGrad 0 x + h' * ramp (x + 4) / N := by
    intro x
    rw [meanGrad, Finset.sum_congr rfl fun i _ => hd i x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ, ite_true]
    field_simp
  have hr0 : ∀ x, 0 ≤ h' * ramp (x + 4) := fun x => mul_nonneg h0 (ramp_nonneg _)
  have hr1 : ∀ x, h' * ramp (x + 4) ≤ h := fun x => by nlinarith [ramp_nonneg (x + 4), ramp_le_one (x + 4)]
  refine ⟨fun i x => (hasDerivAt_recordLoss _ x).differentiableAt, ⟨2 + ⟨h, hh⟩, fun i => ?_⟩,
    ⟨min (recordLoss h' (-4)) (recordLoss 0 (-4)), fun i x => ?_⟩, fun x => ?_, fun x => ?_⟩
  · rw [storeData, deriv_recordLoss]
    exact lipschitz_recordGrad (h := ⟨_, (hx i).1⟩) (hx i).2
  · rw [storeData]
    split_ifs
    · exact (min_le_left _ _).trans (recordLoss_ge h0 x)
    · exact (min_le_right _ _).trans (recordLoss_ge le_rfl x)
  · rw [hmean, abs_of_nonneg (add_nonneg (recordGrad_nonneg le_rfl x) (div_nonneg (hr0 x) hN.le))]
    refine add_le_add ?_ (div_le_div_of_nonneg_right (hr1 x) hN.le)
    unfold recordGrad
    linarith [ramp_le_one (x + 4), ramp_le_one (x + 1)]
  · set r := h' * ramp (x + 4) with hr
    have e : ∀ i, (deriv (storeData h' i₀ i) x - meanGrad (storeData h' i₀) x) ^ 2
        = (if i = i₀ then r ^ 2 - 2 * (r / N) * r else 0) + (r / N) ^ 2 := by
      intro i
      rw [hd, hmean]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ, ite_true]
    rw [one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have e2 : r ^ 2 - 2 * (r / N) * r + N * (r / N) ^ 2 = r ^ 2 - r ^ 2 / N := by field_simp; ring
    rw [e2]
    have h3 : 0 ≤ r ^ 2 / N := by positivity
    have h4 : r ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (hr0 x) (hr1 x) 2
    linarith

/-- All per-sample gradients of the example are between `0` and `2 + h`. -/
theorem storeData_grad_mem {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (i₀ i : Fin N) (x : ℝ) :
    0 ≤ deriv (storeData h i₀ i) x ∧ deriv (storeData h i₀ i) x ≤ 2 + h := by
  rw [storeData, deriv_recordLoss]
  have h1 : 0 ≤ (if i = i₀ then h else 0) ∧ (if i = i₀ then h else 0) ≤ h := by split_ifs <;> simp [hh]
  refine ⟨recordGrad_nonneg h1.1 x, ?_⟩
  unfold recordGrad
  nlinarith [ramp_le_one (x + 4), ramp_le_one (x + 1), ramp_nonneg (x + 4)]

/-- **Neighbours**: two data sets with the same number of records that differ in at most one record. -/
def Adjacent {N : ℕ} (D D' : Fin N → ℝ → ℝ) : Prop := ∃ i₀, ∀ i, i ≠ i₀ → D i = D' i

theorem adjacent_storeData {N : ℕ} (h h' : ℝ) (i₀ : Fin N) : Adjacent (storeData h i₀) (storeData h' i₀) :=
  ⟨i₀, fun i hi => by simp [storeData, hi]⟩

/-- **The printed privacy statement** in dimension one, with the constant `c` in the place of `32`, for batches of a fixed size, the replacement of one
record and the release of all models. For all parameters
with `0 < C₁ ≤ C₂ ≤ C/B` and `B/N ≤ 1/5`, all positive step sizes, all start models and all neighbours with the
constants `G` and `σ`: if the noise variance is at least the printed value, then the released transcripts are
`(ε, δ)`-close. (The printed theorem does not ask for positive step sizes, for smoothness or for the lower bound. So, in this
reading, this statement is weaker than the printed one, and its failure is a stronger result.) -/
def PrintedGuarantee (c : ℝ) : Prop :=
  ∀ (T N B : ℕ) (C₁ C₂ C G σ ε δ x₀ : ℝ) (η : ℕ → ℝ) (v : ℝ≥0) (D D' : Fin N → ℝ → ℝ),
    0 < T → 0 < B → (B : ℝ) / N ≤ 1 / 5 → 0 < C₁ → C₁ ≤ C₂ → C₂ ≤ C / B → 0 < ε → 0 < δ → δ < 1 → (∀ t, 0 < η t) →
    0 ≤ σ → LossBounds D G σ → LossBounds D' G σ → Adjacent D D' → printedVar c T N C₁ C G σ ε δ ≤ v →
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (release T B C₁ C₂ η x₀ v D) (release T B C₁ C₂ η x₀ v D')

theorem stepSize_pos {T : ℕ} (hT : 0 < T) (t : ℕ) : 0 < stepSize T t := by
  unfold stepSize
  split_ifs <;> positivity

/-- `PrintedGuarantee` fails with the printed constant `32`, at the GPT-2 parameters. -/
theorem not_printedGuarantee : ¬ PrintedGuarantee 32 := by
  intro H
  have i₀ : Fin 42000 := ⟨0, by norm_num⟩
  refine gpt2_not_private i₀ (δ' := 1 / 125000) (by norm_num) ?_
  have e : (2 + 10 / 42000 : ℝ) = 2 + 10 / (42000 : ℕ) := by norm_num
  refine H 420 42000 1000 1 1 1000 (2 + 10 / 42000) 10 8 (1 / 125000) (1 / 2) (stepSize 420) gpt2Var _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (stepSize_pos (by norm_num)) (by norm_num) ?_ ?_ (adjacent_storeData 0 10 i₀)
    (Real.le_coe_toNNReal _)
  · rw [e]; exact lossBounds_storeData le_rfl (by norm_num) i₀
  · rw [e]; exact lossBounds_storeData (by norm_num) le_rfl i₀

/-! ### No constant repairs the condition -/

section Growth

open Filter Topology

/-- The noise variance with the constant `c` for the parameters of the family: `T` steps, `B = T`, `N = 5 T`,
`C₁ = C₂ = 1`, `C = B`, and the raw excess `h = 1`, so `G = 2 + 1/N` and `σ = 1`. -/
noncomputable def familyVar (c ε δ : ℝ) (T : ℕ) : ℝ≥0 :=
  (printedVar c T (5 * T) 1 T (2 + 1 / (5 * T : ℕ)) 1 ε δ).toNNReal

/-- In the family the noise variance is at most `κ/T` with `κ = 19 c log(1/δ)/(25 ε²)`. So the quotient of a fixed shift
and the noise standard deviation grows at least as `√T`. (The proof of `eventually_hockeyStick_ge` uses a shift of at
least `1/10`.) -/
theorem familyVar_bounds {c ε δ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 0 < T) :
    0 < (familyVar c ε δ T : ℝ) ∧
      (familyVar c ε δ T : ℝ) ≤ 19 * c * Real.log (1 / δ) / (25 * ε ^ 2) / T := by
  have hL : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ).2 hδ1)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set S := sensitivityTerm 1 T (2 + 1 / (5 * T : ℕ)) 1 with hS
  have hx0 : (0 : ℝ) ≤ 1 / (5 * T : ℕ) := by positivity
  have hx1 : (1 : ℝ) / (5 * T : ℕ) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith
  have hS0 : 0 < S := by rw [hS, sensitivityTerm]; positivity
  have hS1 : S ≤ 19 := by
    rw [hS, sensitivityTerm, rawResidual, max_eq_right (by linarith)]
    have := min_le_right ((T : ℝ) ^ 2) ((2 + 1 / (5 * T : ℕ) + 1 - 1) ^ 2)
    nlinarith
  have e : printedVar c T (5 * T) 1 T (2 + 1 / (5 * T : ℕ)) 1 ε δ
      = S * c * Real.log (1 / δ) / (25 * ε ^ 2) / T := by
    rw [printedVar, ← hS]; push_cast; field_simp; ring
  have hpos : 0 < S * c * Real.log (1 / δ) / (25 * ε ^ 2) / T := by positivity
  rw [familyVar, Real.coe_toNNReal _ (by rw [e]; exact hpos.le), e]
  refine ⟨hpos, ?_⟩
  gcongr

/-- **The divergence goes to `1`.** For each constant `c > 0`, each `ε > 0` and each `δ ∈ (0, 1)`, take `T` steps, `B = T`,
`N = 5 T`, `C₁ = C₂ = 1`, `h = 1` and the noise variance of the printed formula with `c` in the place of `32`. Then for
each `r < 1` the released transcripts of the two data sets have a divergence of at least `r` for all large `T`. -/
theorem eventually_hockeyStick_ge {c ε δ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) {r : ℝ}
    (hr : r < 1) : ∀ᶠ T : ℕ in atTop, ∀ i₀ : Fin (5 * T), ENNReal.ofReal r ≤
      hockeyStick ε (release T T 1 1 (stepSize T) (1 / 2) (familyVar c ε δ T) (storeData 1 i₀))
        (release T T 1 1 (stepSize T) (1 / 2) (familyVar c ε δ T) (storeData 0 i₀)) := by
  have hL : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ).2 hδ1)
  set κ := 19 * c * Real.log (1 / δ) / (25 * ε ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set d := 1 / (800 * κ) with hd
  have hd0 : 0 < d := by positivity
  -- the three error terms
  have l1 : Tendsto (fun T : ℕ => Real.exp (-(d * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd0)
  have l2 : Tendsto (fun T : ℕ => (T : ℝ) * Real.exp (-(d * T))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hd0 : Tendsto (fun T : ℕ => d * (T : ℝ)) atTop atTop)
    have h2 := h.const_mul d⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun T => ?_
    simp only [Function.comp, pow_one]
    field_simp
  have l3 : Tendsto (fun T : ℕ => (400 : ℝ) / T) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 400
  have lim : Tendsto (fun T : ℕ => (1 - (T : ℝ) * Real.exp (-(d * T))) * ((1 - 400 / T) * (1 - Real.exp (-(d * T))))
      - Real.exp ε * Real.exp (-(d * T))) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub l2).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub l3).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub l1))
    simpa using h.sub (l1.const_mul (Real.exp ε))
  have small : ∀ᶠ T : ℕ in atTop, (T : ℝ) * Real.exp (-(d * T)) < 1 := l2.eventually_lt_const one_pos
  filter_upwards [lim.eventually_const_lt hr, small, eventually_ge_atTop 400] with T h1 h2 hT i₀
  have hT' : (400 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  obtain ⟨v0, v1⟩ := familyVar_bounds hc hε hδ hδ1 (show 0 < T by omega)
  rw [← hκ] at v1
  set v := familyVar c ε δ T with hv
  have hvne : v ≠ 0 := fun h => by simp [h] at v0
  -- each tail is at most `exp (-d T)`
  have tail : ∀ x : ℝ, 1 / 20 ≤ x → Real.exp (-(x ^ 2 / (2 * v))) ≤ Real.exp (-(d * T)) := by
    intro x hx
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [le_div_iff₀ (by positivity)]
    have h3 : d * T * (2 * v) ≤ d * T * (2 * (κ / T)) := by gcongr
    have h4 : d * T * (2 * (κ / T)) = 1 / 400 := by rw [hd]; field_simp; norm_num
    nlinarith
  set E := Real.exp (-(d * T)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by nlinarith
  refine le_trans (ENNReal.ofReal_le_ofReal (h1.le.trans ?_)) (hockeyStick_release_ge_real (by omega) (by omega)
    (by omega) zero_le_one i₀ v ε (1 / 20) (⌈(T : ℝ) / 10⌉₊))
  -- the path
  have g1 : 1 - (T : ℝ) * E ≤ (gaussianReal 0 v).real (Set.Icc (-(3 / 10)) (3 / 10)) ^ (T - 1) := by
    have h3 := gaussian_Icc_ge hvne (show (0 : ℝ) ≤ 3 / 10 by norm_num)
    have h4 := tail (3 / 10) (by norm_num)
    have h5 : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
    calc 1 - (T : ℝ) * E ≤ 1 + ((T - 1 : ℕ) : ℝ) * (-E) := by nlinarith
      _ ≤ (1 + -E) ^ (T - 1) := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
  -- the count
  have hq : ((rate (5 * T) T (by omega) : unitInterval) : ℝ) = 1 / 5 := by
    change (T : ℝ) / ((5 * T : ℕ) : ℝ) = 1 / 5
    push_cast; field_simp
  have hT1 : ((T - 1 : ℕ) : ℝ) = T - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have g2 : 1 - 400 / T ≤ Bin(T - 1, rate (5 * T) T (by omega)).real {k | ⌈(T : ℝ) / 10⌉₊ ≤ k} := by
    have h3 := binomial_ge (T - 1) (rate (5 * T) T (by omega)) (m := ⌈(T : ℝ) / 10⌉₊) (a := T / 10 - 1 / 5)
      (by linarith) (by
        have := (Nat.ceil_lt_add_one (show 0 ≤ (T : ℝ) / 10 by positivity)).le
        rw [hq, hT1]; linarith)
    refine le_trans ?_ h3
    rw [hq, hT1]
    refine sub_le_sub_left ?_ 1
    have h4 : (0 : ℝ) < T / 10 - 1 / 5 := by linarith
    have h6 : (0 : ℝ) ≤ ((T : ℝ) - 1) * (1 / 5) * (1 - 1 / 5) := by nlinarith
    rw [div_le_div_iff₀ (by positivity) hT0]
    nlinarith [mul_le_mul_of_nonneg_left hT' hT0.le]
  -- the last noise
  have hs : 1 / 10 ≤ lastShift T 1 ⌈(T : ℝ) / 10⌉₊ := by
    unfold lastShift
    refine le_min ?_ (by norm_num)
    rw [mul_one, le_div_iff₀ hT0]
    have := Nat.le_ceil ((T : ℝ) / 10)
    linarith
  have g3 : 1 - E ≤ (gaussianReal 0 v).real (Set.Ici (1 / 20 - lastShift T 1 ⌈(T : ℝ) / 10⌉₊)) := by
    have h3 := gaussian_Icc_ge hvne (show (0 : ℝ) ≤ 1 / 20 by norm_num)
    have h4 := tail (1 / 20) le_rfl
    refine le_trans (by linarith) (h3.trans (measureReal_mono ?_))
    intro x hx
    have := hx.1
    change _ ≤ x
    linarith
  have g4 : (gaussianReal 0 v).real (Set.Ici (1 / 20)) ≤ E := by
    have h3 := gaussian_Ici_le hvne (show (0 : ℝ) ≤ 1 / 20 by norm_num)
    have h4 := tail (1 / 20) le_rfl
    have := Real.exp_pos (-((1 / 20) ^ 2 / (2 * (v : ℝ))))
    linarith
  have h400 : (0 : ℝ) ≤ 1 - 400 / T := by
    rw [sub_nonneg, div_le_one hT0]; exact hT'
  refine sub_le_sub (mul_le_mul g1 (mul_le_mul g2 g3 (by linarith) measureReal_nonneg)
    (mul_nonneg h400 (by linarith)) (by positivity)) ?_
  exact mul_le_mul_of_nonneg_left g4 (Real.exp_pos _).le

/-- **The family is not private for any target.** For each `c > 0`, `ε > 0` and `δ, δ' ∈ (0, 1)` and for all large `T`: with
the noise variance of the printed formula for `(ε, δ)` and the constant `c`, the released transcripts of the two data
sets are not `(ε, δ')`-close. The case `δ' = δ` is the printed claim. -/
theorem eventually_not_private {c ε δ δ' : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (hδ0' : 0 < δ')
    (hδ' : δ' < 1) : ∀ᶠ T : ℕ in atTop, ∀ i₀ : Fin (5 * T), ¬ Indist (Curve.approx ε (ENNReal.ofReal δ'))
      (release T T 1 1 (stepSize T) (1 / 2) (familyVar c ε δ T) (storeData 0 i₀))
      (release T T 1 1 (stepSize T) (1 / 2) (familyVar c ε δ T) (storeData 1 i₀)) := by
  filter_upwards [eventually_hockeyStick_ge hc hε hδ hδ1 (show (δ' + 1) / 2 < 1 by linarith)] with T h1 i₀ h2
  have h3 := (h1 i₀).trans (hockeyStick_le_iff.2 h2)
  rw [ENNReal.ofReal_le_ofReal_iff hδ0'.le] at h3
  linarith

/-- **In this reading, no absolute constant repairs the printed condition.** For each `c > 0`, `PrintedGuarantee c` fails. -/
theorem not_printedGuarantee_const {c : ℝ} (hc : 0 < c) : ¬ PrintedGuarantee c := by
  intro H
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨T, h1, hT⟩ := ((eventually_not_private hc one_pos hhalf hhalf1 hhalf hhalf1).and
    (eventually_ge_atTop 1)).exists
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have i₀ : Fin (5 * T) := ⟨0, by omega⟩
  exact h1 i₀ (H T (5 * T) T 1 1 T (2 + 1 / (5 * T : ℕ)) 1 1 (1 / 2) (1 / 2) (stepSize T) (familyVar c 1 (1 / 2) T) _ _
    (by omega) (by omega) (by push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) one_pos le_rfl
    (by rw [div_self hT'.ne']) one_pos hhalf hhalf1 (stepSize_pos (by omega)) zero_le_one
    (lossBounds_storeData le_rfl zero_le_one i₀) (lossBounds_storeData zero_le_one le_rfl i₀)
    (adjacent_storeData 0 1 i₀) (Real.le_coe_toNNReal _))

end Growth

/-! ### Two controls: one step from the same state, and no raw residual -/

section Control

variable {κ E : Type*} [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- From the same state, the visible parts of two data sets that differ in the record `i₀` differ by the clipped
gradients of this record, divided by `B`. For the error state `0` this is one step of clipped SGD without error
feedback. -/
theorem norm_visiblePart_sub_le {B : ℕ} (C₁ C₂ : ℝ) {g g' : κ → E → E} {i₀ : κ} (hg : ∀ i, i ≠ i₀ → g i = g' i)
    (b : Finset κ) (s : EFState E) :
    ‖visiblePart B C₁ C₂ g b s - visiblePart B C₁ C₂ g' b s‖ ≤ ‖clip C₁ (g i₀ s.x) - clip C₁ (g' i₀ s.x)‖ / B := by
  have e : visiblePart B C₁ C₂ g b s - visiblePart B C₁ C₂ g' b s
      = (1 / B : ℝ) • ∑ i ∈ b, (clip C₁ (g i s.x) - clip C₁ (g' i s.x)) := by
    rw [visiblePart, visiblePart, Finset.sum_sub_distrib, smul_sub]; abel
  have e2 : ∑ i ∈ b, (clip C₁ (g i s.x) - clip C₁ (g' i s.x))
      = if i₀ ∈ b then clip C₁ (g i₀ s.x) - clip C₁ (g' i₀ s.x) else 0 := by
    rw [← Finset.sum_ite_eq' b i₀ fun i => clip C₁ (g i s.x) - clip C₁ (g' i s.x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [hg i h, sub_self]
  rw [e, e2, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg B)
  split_ifs
  · exact le_rfl
  · simp

/-- **Control.** From the same state, one step changes the visible part by at most `2 C₁/B`, for any raw gradients. -/
theorem norm_visiblePart_sub_le_two {B : ℕ} {C₁ : ℝ} (hC : 0 ≤ C₁) (C₂ : ℝ) {g g' : κ → E → E} {i₀ : κ}
    (hg : ∀ i, i ≠ i₀ → g i = g' i) (b : Finset κ) (s : EFState E) :
    ‖visiblePart B C₁ C₂ g b s - visiblePart B C₁ C₂ g' b s‖ ≤ 2 * C₁ / B :=
  (norm_visiblePart_sub_le C₁ C₂ hg b s).trans
    (div_le_div_of_nonneg_right (norm_clip_sub_clip_le_two hC _ _) (Nat.cast_nonneg B))

omit [DecidableEq κ] in
/-- **Without raw residual there is no error state.** If all raw gradients along the path have norm at most `C₁`, then in
each step the error state is `0`, and the visible part is the mean of the clipped gradients. So the steps are those of
clipped SGD without error feedback. The theorem says nothing about privacy. -/
theorem errorState_eq_zero {B : ℕ} {C₁ : ℝ} (C₂ : ℝ) {g : ℕ → κ → E → E} {η : ℕ → ℝ} {x₀ : E} {b : ℕ → Finset κ}
    {w : ℕ → E} (hg : ∀ t, ∀ i, ‖g t i (efRun B C₁ C₂ g η x₀ b w t).x‖ ≤ C₁) (t : ℕ) :
    (efRun B C₁ C₂ g η x₀ b w t).e = 0 ∧ visibleAt B C₁ C₂ g η x₀ b w t
      = (1 / B : ℝ) • ∑ i ∈ b t, clip C₁ (g t i (efRun B C₁ C₂ g η x₀ b w t).x) := by
  have h : ∀ t, (efRun B C₁ C₂ g η x₀ b w t).e = 0 := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [efRun, efStep]
      simp only [visiblePart]
      rw [ih, clip_zero, Finset.sum_congr rfl fun i _ => clip_of_norm_le (hg t i)]
      abel
  exact ⟨h t, by rw [visibleAt, visiblePart, h t, clip_zero, add_zero]⟩

end Control

/-- **Control for the example.** From the same state, for example with the error state `0`, one step of the two data sets
has a shift of at most `1/B`. The stored shift of the last step is `min (k h/B, 1)`. -/
theorem visiblePart_storeData_sub_le {N B : ℕ} {h : ℝ} (hh : 0 ≤ h) (i₀ : Fin N) (t : ℕ) (b : Finset (Fin N))
    (s : EFState ℝ) : |visiblePart B 1 1 (gradOf (storeData h i₀) t) b s
      - visiblePart B 1 1 (gradOf (storeData 0 i₀) t) b s| ≤ 1 / B := by
  have h1 := norm_visiblePart_sub_le (B := B) 1 1 (g := gradOf (storeData h i₀) t) (g' := gradOf (storeData 0 i₀) t)
    (i₀ := i₀) (fun i hi => by simp [gradOf, storeData, hi]) b s
  refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg B))
  have e1 := (storeData_grad_mem hh i₀ i₀ s.x).1
  have e2 := (storeData_grad_mem le_rfl i₀ i₀ s.x).1
  rw [gradOf, gradOf, clip_real_of_nonneg zero_le_one e1, clip_real_of_nonneg zero_le_one e2, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [min_le_right (deriv (storeData h i₀ i₀) s.x) 1, le_min e1 zero_le_one,
    min_le_right (deriv (storeData 0 i₀ i₀) s.x) 1, le_min e2 zero_le_one]

end DPLean.ErrorFeedback
