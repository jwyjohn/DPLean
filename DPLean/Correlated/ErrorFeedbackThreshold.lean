import DPLean.Correlated.ErrorFeedbackRelease
import DPLean.Allocation.BudgetMixture
import DPLean.Sampling.TwoLevelMultiStep
import DPLean.Core.GaussianProfile

/-!
# Error feedback with two clip radii: the threshold `H = C₂`

## The setting

Algorithm 2 of arXiv 2311.14632v2 (DiceSGD, 17 April 2024) is private SGD with clipping and error feedback. The error state starts at `e⁰ = 0`. Step `t` has the batch `b_t`, the
divisor `B` and the raw gradients `g_i`:

* `v^t = (1/B) ∑_{i ∈ b_t} clip (g_i, C₁) + clip (e^t, C₂)`. The output is `v^t + N(0, σ² I)`.
* `e^{t+1} = e^t + (1/B) ∑_{i ∈ b_t} g_i - v^t`. The state is not released.

In this file `state` is `e^t` and `value` is `v^t`, as functions of the released history (`efRun_eq` is the link to the steps of the algorithm). `H` is a bound for the norm of the raw
residual `g - clip (g, C₁)`. This norm is `max (‖g‖ - C₁) 0` (`BudgetMix.norm_sub_clip`). So `H ≤ C₂` for all records means that all raw gradients have a norm of at most `C₁ + C₂`.
Two data sets differ in one record `i₀`, which is exchanged (`EqOff`).

**The threshold.** If `H ≤ C₂` for all records and each batch has `B` records, nothing is stored for more than one step. The state is the mean residual of the step before. A bound
for the whole transcript of DP-SGD with the clip norm `C₁ + H` is then a bound for the algorithm (for `C₁, H > 0`), if it holds for the exchange of one record, the same law of the batches, the same divisor `B`, the same
noise and number of steps, all gradients that depend measurably on the history, and vectors in the doubled dimension (`mixedRun_le_of_dpsgd`). If `H > C₂ > 0`, there are gradients for which the state stores a shift in each
participation of one record, up to `C₂`, and releases the sum in one later step. The outputs before this step do not show it. Both sides are in Lean.

## The results

*Below the threshold.* Each dimension, each number `T` of steps, all raw residuals of all records at most `H`, and `#b_t H ≤ B C₂` for each batch. For batches of `B` records the
last condition is `H ≤ C₂`.

* `state_eq_batchMean_residual`, `state_eq_of_card`: `e^{t+1} = (1/B) ∑_{i ∈ b_t} (g_i - clip (g_i, C₁))`, for each history.
* `replace_shift_le_below`: for fixed batches with `k` participations of `i₀` and one common history, the vector of all differences of the released values has a norm of at most `2 (C₁ + H) √k / B`.
  `shift_le_below` is the general form, with separate bounds for the change of the clipped gradient and of the residual. It does not count the residual of the last step.
* `run_close_below`: for fixed batches, the divergence of the two transcripts is at most that of `N(2 (C₁ + H) √k / B, σ²)` and `N(0, σ²)`, in both orders and for each real `ε`. The curve is
  `pairDelta`. For a positive distance it is the Gaussian profile `deltaGauss` at the distance divided by `σ` (`pairDelta_eq_deltaGauss`). At the distance `0` it is `max (1 - exp ε) 0`; for `ε < 0` the formula of
  `deltaGauss` does not give this value at `0`.
* `mixedRun_close_below`, `uniformRun_close_below`: the same with random batches. For independent uniform batches of `B` of `N ≥ B ≥ 1` records,
  `δ(ε) ≤ ∑_k P(K = k) δ_{2 (C₁ + H) √k / (B σ)}(ε)` with `K ~ Bin(T, B/N)`. Here `δ_R(ε)` is the divergence of `N(R, 1)` and `N(0, 1)`, also for `R = 0`.
* `run_eq_dpsgd`, `mixedRun_le_of_dpsgd`: the transcript is a function of a run of DP-SGD in `E × E` and of public noise. The DP-SGD run has the same batches, the same `σ`, the same `T`, and one vector of
  norm at most `C₁ + H` for each record (`norm_blockGrad_le`). So a number `δ` that bounds the divergence, at one `ε` and in one order, of all pairs of such DP-SGD runs that differ in the record `i₀`
  is a bound for the algorithm at this `ε` and in this order. The law of the batches is any law on a countable set, and it is the same in both runs. A bound for the last model alone is
  not sufficient. A bound for one fixed dimension is sufficient only if it covers vectors in the doubled dimension. This keeps the gain from the sampling. Here
  `C₁ > 0` and `H > 0`.

*Above the threshold.* Dimension one, gradients that depend on the step and not on the history, `C₁ ≥ 0`, `C₂ ≥ 0`, `H > C₂`. The run has `n + M + 2` steps: `n ≥ 1` fill steps, `M` store steps, one drain
step and one release step. `k` is the number of participations of `i₀` in the `M` store steps. The batches have `B ≥ 1` records.

* `silent_identity`, `exists_silent_store`: **all** released values before the last step are equal in the two data sets. The last ones differ by `min (k H / B) C₂`. For each `H > C₂` and
  each `M` there is such an example with all residuals at most `H`. It needs `n (H - C₂) ≥ M C₂` (`silentGrad_residual_le`).
* `opposite_identity`: a larger shift for each participation (for `C₂ > 0`), with a fill phase that does not depend on `M`: `n (H - C₂) ≥ H` (`oppositeGrad_residual_le`). If `k (H + C₂) ≤ B H`, the released parts of the two states are equal before the last step, and the last
  released values differ by `min (k (H + C₂) / B) C₂`. Here the clipped gradient of `i₀` has the opposite sign in the store phase. So the released values of these steps differ by `2 C₁ / B` in
  each participation, and by nothing else.
* `silent_last_law`, `opposite_last_law`: with uniform batches of `B` of `N` records the last output has the law `∑_k P(K = k) N(± min (k s / B) C₂, σ²)` with `K ~ Bin(M, B/N)` in one data set and `N(0, σ²)` in
  the other. The number `s` is `H` for the silent store, and `H + C₂` for the opposite store. The opposite store needs `M (H + C₂) ≤ B H` here.
* `silent_hockeyStick_ge`, `opposite_hockeyStick_ge`: the divergence of the transcripts is at least that of these two laws, in both orders.
* `silent_noise_ge`, `opposite_noise_ge`: if the transcripts of the example are `(ε, δ)`-close in the order (special, ordinary), then
  `σ ≥ (2/5) min (M s / (2 N)) C₂ √(log (ε / (8 δ))) / ε`. The conditions are `0 < ε ≤ 1`, `0 < δ ≤ (ε/8) exp (-6.25)` and `M B / N ≥ 16/ε`, and for the opposite store also `H > C₂` and
  `M (H + C₂) ≤ B H`. (These conditions do not hold for the parameters of the numerical remarks below. Those remarks use the exact divergence of the two laws.) The constant is not sharp.

Take `C₂ > 0`. The stored shift for one participation does not go to `0` if `H` goes down to `C₂`. Only the number of the fill steps grows. At `H = C₂` the shift of the whole transcript is at most of the order `√k`. For each
`H > C₂` there are sufficiently long runs in which the shift of the last output grows as `k` (up to `C₂`). For a fixed number `T` of steps these examples need `n + M + 2 ≤ T`. So they do not exist if `H` is too near to `C₂`. The file
states no jump of the smallest valid noise, and no jump for a fixed `T`.

*For each size of the raw gradients.* Each dimension, each `T`.

* `replace_shift_le_any`, `uniformRun_close_any`: `i₀` has raw residuals of at most `H` in both data sets, and there is no condition on the other records. For independent uniform batches of `B` of `N` records,
  `δ(ε) ≤ ∑_k P(K = k) δ_{R_k}(ε)` with `K ~ Bin(T, B/N)` and `R_k = (2 C₁ √k + 2 H k) / (B σ)`, in both orders and for each real `ε`. The residual part grows with `k`, and not with `√k`.
  `shift_le_any` is the general form for fixed batches. It does not count the residual of the last step.

## The proof

*Below.* If `‖e^t‖ ≤ C₂`, then `clip (e^t, C₂) = e^t`, and the update removes `e^t`. The new state is a mean residual, and its norm is at most `#b_t H / B ≤ C₂`. The change of `v^t` is a change of the clipped
gradient in step `t` plus a change of the residual of step `t - 1`. The triangle inequality for whole transcripts gives `2 C₁ √k / B + 2 H √k / B`. `BudgetMix.adaptive_budget_mixture_le` with one
scenario gives the curve, and the average over the batches is `hockeyStick_bind_le_lintegral`.

*DP-SGD.* Split the noise of step `t` in two independent parts with the variances `σ² C₁/(C₁+H)` and `σ² H/(C₁+H)`. Put the clipped gradients of step `t` with the first part of the noise of step `t`, and the residuals of step
`t` with the second part of the noise of step `t + 1`. After scaling, this block is one step of DP-SGD in `E × E`. The second part of the noise of step `0` has no block. It is the public noise. The proof is an induction
on the pair (outputs, pending second part).

*Above.* The gradients are given by their residuals: `C₁ + r` for `r ≥ 0` and `r - C₁` for `r < 0` (`withResidual`). The residuals and the states of the ordinary data set are:

| Phase | silent: ordinary / special residual | state at the end | opposite: ordinary / special residual | state at the end |
|---|---|---|---|---|
| fill, `n` steps | `C₂ + M C₂/n`, both | `C₂ + M C₂` | `C₂ + H/n`, both | `C₂ + H` |
| store, `M` steps | `0` / `H` | `C₂` | `C₂` / `-H` | `C₂ + H` |
| drain, one step | `0`, both | `0` | `-H`, both | `0` |
| release, one step | raw gradient `0` | – | raw gradient `0` | – |

In the special data set the state has the extra term `k H / B` or `-k (H + C₂) / B`. Before the steps `1, …, n + M` both states are at least `C₂` (for the opposite store if `k (H + C₂) ≤ B H`), so the released part
is `C₂` in both data sets. Before step `0` both states are `0`.

*Each size.* The energy lemma `BudgetMix.errorFeedback_energy` for the two states, with an input difference of at most `2 H / B` in each participation.

## The printed theorem: readings, and what stays valid

Theorem 3.7 of the paper (version 2) gives the noise condition `σ₁² ≥ 32 T G̃ log(1/δ)/(N² ε²)` with `G̃ = C₁² + 2 min {C², G'²}` and `G' = max {0, G + σ - C₁}`, for `0 < C₁ ≤ C₂ ≤ C/B` and `B/N ≤ 1/5`. Here `G` bounds the
average gradient, and `σ` is the constant of the variance assumption. The paper says that these bounds can be arbitrarily large. The text describes a minibatch and data sets that differ in one sample. The proof uses
independent sampling with the rate `B/N` and one added record. No theorem of this file evaluates the printed condition. The numerical remarks below do.

* A conditional statement for independent participation with one public rate `p = B/N ≤ 1/5` in both runs, the divisor `B`, and one added or removed record (its absence is a zero gradient). Take `C₁ > 0`, all residuals at most `H`
  with `0 < H ≤ C₂`, and `|b_t| H ≤ B C₂` for each batch that can occur. This last condition is strong for Poisson batches. Let `ε ≤ 2.3 log(1/δ)`, and let the noise multiplier `σ₁ B/(C₁ + H)` satisfy the conditions of Theorem 11 of
  arXiv 1908.10530v1 at the order `1 + √8 log(1/δ)/ε`. (Lemma A.10 of the paper cites this theorem, but prints other conditions.) Then the printed form with `H` in the place of `G'` gives `(ε, δ)`.
  This is a paper argument (the transfer from DP-SGD and Rényi composition) and not in Lean.
* The inequality of Theorem 3.7 (version 2) as printed fails for the parameters and the losses of `DPLean.Correlated.ErrorFeedbackRelease` and this reading: batches of a fixed size, one record exchanged, all models released. That
  file has the theorem, for fixed losses with raw gradients above `C₁ + C₂`. This file adds no such theorem. The examples here use gradients that depend on the step. So they are examples for Algorithm 2, and not instances of the setting of the theorem, which has
  one fixed loss for each record.
* For the Poisson reading this file claims no failure, and outside of the conditions above it claims no guarantee of the printed form. `BudgetMix.errorFeedback_account_outside` is a valid account for that reading.
* The convergence theorem of the paper is not touched.

With Poisson batches the condition is `|b_t| H ≤ B C₂`, and a large random batch can break it. A repair for all batch laws (not a separate theorem here): clip the raw gradients to `C₁ + H`, and do not clip the error state, and account as DP-SGD with the clip norm `C₁ + H`
(with an account as in `mixedRun_le_of_dpsgd`). This is the case `C₂ ≥ N H / B`, in which the condition always holds. After the repair the method has the clipping bias of the radius `C₁ + H` (not in Lean).

## A rule for a practitioner

Clip each raw gradient to `C₁ + C₂` before the error feedback (`C₁, C₂ > 0`). If each batch has at most `B` records and the sum is divided by the fixed number `B`, account as DP-SGD with the clip norm `C₁ + C₂`, the same
law of the batches and the exchange of one record. (An accountant for Poisson batches and one added record is not an accountant for this case.) If the size of a batch can be larger than `B`, for example with Poisson
batches, clip each raw gradient to a radius `C₁ + H`, do not clip the error state, and account as DP-SGD with the clip norm `C₁ + H` and this law of the batches. Without the first clip, `uniformRun_close_any` is an account
only if a public bound `H` for the raw residuals of each possible record is known. In each case the account of DP-SGD must cover
what `mixedRun_le_of_dpsgd` asks for: the whole transcript, gradients that depend on the history, and the doubled dimension. If a raw gradient norm can be above `C₁ + C₂`, the transfer does not apply, and the examples show that the ordinary
accountant of DP-SGD is not valid in general.

*Numerical remarks (not in Lean; batches of a fixed size, one record exchanged).* Take `N = 42000`, `B = 1000`, `C₁ = C₂ = 1`, `C = B C₂`, `T = 420` and `δ = 8 · 10⁻⁶`. For `ε = 8` and `H = 10`, the opposite store (`n = 2`,
`M = 416`, the divergence of the two laws in `opposite_hockeyStick_ge`) needs at least `0.0847`. A variant of it with the residuals `-H` and `H` of the exchanged record in the store phase needs at least `0.1229` (last
output only, in the order `-H` against `H`). The account `uniformRun_close_any` is valid from `0.2002`. The printed formula gives `0.0168` if `H` is in the place of `G'`. The bounds `G = 11` and `σ = 13`
hold for both examples. They give `G' = max {0, G + σ - C₁} = 23` and the noise `0.0385`. The larger choice `σ = 22` gives `G' = 32` and `0.0535`. (The gradients depend on the step, so this only puts numbers in the formula.) For `ε = 1` and `H = 1.1` (`n = 11`, `M = 407`), take the noise at which the composition of `T` steps of DP-SGD with batches of a fixed
size, the clip norm `C₁ + H` and one exchanged record reaches `δ` (for constant gradients in dimension one: `0.0086` and `0.0078` for the two orders of the pair with the ordinary
gradient `-2.1` and the exchanged record `-2.1` or `2.1`). At these two noises the last output of the opposite store has `δ(1)` of `0.58` and `0.63`.

## Modelling choices

| Choice | In this file |
|---|---|
| Observer | Sees all `T` noisy outputs. The models `x^t` are functions of them if the start and the step sizes are public. If all step sizes are not `0`, the outputs are also functions of the models |
| Error state and batches | Not released |
| Adjacency | One record is exchanged. The number of records and the divisor `B` are the same in both runs |
| Batches | Any sequence, any law on a countable set, or independent uniform sets of `B` of the `N` records, as each theorem says |
| Gradients | Measurable functions of the released history in the upper bounds. Functions of the step in the examples |

## Limits

The examples show that `H ≤ C₂` cannot be dropped in the identity of the state and in the bounds with `√k`. They do not give the smallest valid noise. The file has no theorem for the last model alone, and no failure for one fixed loss (see `DPLean.Correlated.ErrorFeedbackRelease` for
that). It has no short noise formula from the account `uniformRun_close_any`.

## Earlier work

* FOLLOWS EASILY from the recursion of the error state in Appendix A of arXiv 2311.14632v2: the identity for the state below the threshold (`state_eq_batchMean_residual`).
* FOLLOWS EASILY from `DPLean.Allocation.BudgetMixture`: `uniformRun_close_any`.
* NOT FOUND: the transfer from DP-SGD in the doubled dimension, and the two constructions above the threshold. The search was not complete.
* Later work: arXiv 2601.15061 describes this error feedback (Section 3.3) and uses a related method with more than one error state (Section 4.1). arXiv 2404.10995 studies a related algorithm with two clip operators and an
  error state.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

namespace FeedbackThreshold

open BudgetMix ErrorFeedback

/-! ### The run for a given sequence of batches -/

section Defs

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sum of the vectors `G t i h` over the batch `b t`, divided by `B`. Here `h` is the released history before step `t`. -/
noncomputable def batchMean (B : ℕ) (b : ℕ → Finset ι) (G : ∀ t : ℕ, ι → (Fin t → E) → E) (t : ℕ) (h : Fin t → E) : E :=
  (1 / B : ℝ) • ∑ i ∈ b t, G t i h

/-- The clipped gradients `clip (g_i, C₁)`. -/
noncomputable def clipped (C₁ : ℝ) (G : ∀ t : ℕ, ι → (Fin t → E) → E) (t : ℕ) (i : ι) (h : Fin t → E) : E := clip C₁ (G t i h)

/-- The raw residuals `g_i - clip (g_i, C₁)`. -/
noncomputable def residual (C₁ : ℝ) (G : ∀ t : ℕ, ι → (Fin t → E) → E) (t : ℕ) (i : ι) (h : Fin t → E) : E :=
  G t i h - clip C₁ (G t i h)

/-- The two families of gradients differ only in the record `i₀`. -/
def EqOff (i₀ : ι) (G G' : ∀ t : ℕ, ι → (Fin t → E) → E) : Prop := ∀ t i, i ≠ i₀ → G t i = G' t i

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem EqOff.symm {i₀ : ι} {G G' : ∀ t : ℕ, ι → (Fin t → E) → E} (h : EqOff i₀ G G') : EqOff i₀ G' G :=
  fun t i hi => (h t i hi).symm

theorem batchMean_residual (B : ℕ) (C₁ : ℝ) (b : ℕ → Finset ι) (G : ∀ t : ℕ, ι → (Fin t → E) → E) (t : ℕ) (h : Fin t → E) :
    batchMean B b (residual C₁ G) t h = batchMean B b G t h - batchMean B b (clipped C₁ G) t h := by
  simp only [batchMean, residual, clipped, Finset.sum_sub_distrib, smul_sub]

/-- The difference of two batch means contains only the record `i₀`. -/
theorem batchMean_sub [DecidableEq ι] {B : ℕ} {b : ℕ → Finset ι} {i₀ : ι} {G G' : ∀ t : ℕ, ι → (Fin t → E) → E}
    (hG : EqOff i₀ G G') (t : ℕ) (h : Fin t → E) :
    batchMean B b G t h - batchMean B b G' t h = if i₀ ∈ b t then (1 / B : ℝ) • (G t i₀ h - G' t i₀ h) else 0 := by
  have e : ∑ i ∈ b t, (G t i h - G' t i h) = if i₀ ∈ b t then G t i₀ h - G' t i₀ h else 0 := by
    rw [← Finset.sum_ite_eq' (b t) i₀ fun i => G t i h - G' t i h]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [hG t i hi, sub_self]
  rw [batchMean, batchMean, ← smul_sub, ← Finset.sum_sub_distrib, e]
  split_ifs <;> simp

theorem EqOff.clipped {i₀ : ι} {G G' : ∀ t : ℕ, ι → (Fin t → E) → E} (h : EqOff i₀ G G') (C₁ : ℝ) :
    EqOff i₀ (clipped C₁ G) (clipped C₁ G') := fun t i hi => by
  funext y; simp only [FeedbackThreshold.clipped, h t i hi]

theorem EqOff.residual {i₀ : ι} {G G' : ∀ t : ℕ, ι → (Fin t → E) → E} (h : EqOff i₀ G G') (C₁ : ℝ) :
    EqOff i₀ (residual C₁ G) (residual C₁ G') := fun t i hi => by
  funext y; simp only [FeedbackThreshold.residual, h t i hi]

end Defs

section Run

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The error state** `e^t` of Algorithm 2 for the batches `b` and the raw gradients `G`, as a function of the released history. -/
noncomputable def state (B : ℕ) (C₁ C₂ : ℝ) (b : ℕ → Finset ι) (G : ∀ t : ℕ, ι → (Fin t → E) → E) : ∀ t : ℕ, (Fin t → E) → E :=
  errorState C₂ (batchMean B b G) (batchMean B b (clipped C₁ G))

/-- **The released value without noise** `v^t = (1/B) ∑ clip (g_i, C₁) + clip (e^t, C₂)`. -/
noncomputable def value (B : ℕ) (C₁ C₂ : ℝ) (b : ℕ → Finset ι) (G : ∀ t : ℕ, ι → (Fin t → E) → E) : ∀ t : ℕ, (Fin t → E) → E :=
  releasedMean C₂ (batchMean B b G) (batchMean B b (clipped C₁ G))

variable {B : ℕ} {C₁ C₂ : ℝ} {b : ℕ → Finset ι} {G G' : ∀ t : ℕ, ι → (Fin t → E) → E}

theorem value_eq (t : ℕ) (h : Fin t → E) :
    value B C₁ C₂ b G t h = batchMean B b (clipped C₁ G) t h + clip C₂ (state B C₁ C₂ b G t h) := rfl

/-- The recursion of the state: release `clip (e, C₂)`, keep the rest, add the mean raw residual. -/
theorem state_succ (t : ℕ) (h : Fin (t + 1) → E) :
    state B C₁ C₂ b G (t + 1) h
      = state B C₁ C₂ b G t (fun i => h i.castSucc) - clip C₂ (state B C₁ C₂ b G t fun i => h i.castSucc)
        + batchMean B b (residual C₁ G) t fun i => h i.castSucc := by
  rw [batchMean_residual]
  simp only [state, errorState]
  abel

theorem state_succ_path (y : ℕ → E) (t : ℕ) :
    state B C₁ C₂ b G (t + 1) (fun i => y i) = state B C₁ C₂ b G t (fun i => y i) - clip C₂ (state B C₁ C₂ b G t fun i => y i)
      + batchMean B b (residual C₁ G) t fun i => y i := by
  rw [state_succ]; simp only [Fin.val_castSucc]

/-- The mean residual of a batch has a norm of at most `C₂` if `#b_t H ≤ B C₂`. -/
theorem norm_batchMean_residual_le (hB : 0 < B) {H : ℝ} (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H)
    (hb : ∀ t, (#(b t) : ℝ) * H ≤ B * C₂) (t : ℕ) (h : Fin t → E) : ‖batchMean B b (residual C₁ G) t h‖ ≤ C₂ := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [batchMean, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hB']
  refine (norm_sum_le_of_le _ fun i _ => hH t i h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact hb t

/-- If `#b_t H ≤ B C₂` for each batch, the error state never leaves the ball of radius `C₂`. -/
theorem norm_state_le (hB : 0 < B) (hC₂ : 0 ≤ C₂) {H : ℝ} (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H)
    (hb : ∀ t, (#(b t) : ℝ) * H ≤ B * C₂) (t : ℕ) (h : Fin t → E) : ‖state B C₁ C₂ b G t h‖ ≤ C₂ := by
  induction t with
  | zero => simpa [state, errorState] using hC₂
  | succ t ih =>
    rw [state_succ, clip_of_norm_le (ih _), sub_self, zero_add]
    exact norm_batchMean_residual_le hB hH hb t _

/-- **Below the threshold nothing is stored.** All raw residuals have a norm of at most `H`, and `#b_t H ≤ B C₂` for each batch. Then for each
history the error state after step `t` is the mean raw residual of step `t`. Nothing of an earlier step is in it. -/
theorem state_eq_batchMean_residual (hB : 0 < B) (hC₂ : 0 ≤ C₂) {H : ℝ} (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H)
    (hb : ∀ t, (#(b t) : ℝ) * H ≤ B * C₂) (t : ℕ) (h : Fin (t + 1) → E) :
    state B C₁ C₂ b G (t + 1) h = batchMean B b (residual C₁ G) t fun i => h i.castSucc := by
  rw [state_succ, clip_of_norm_le (norm_state_le hB hC₂ hH hb t _), sub_self, zero_add]

/-- **Batches of `B` records and residuals of at most `H ≤ C₂`**: `e^{t+1} = (1/B) ∑_{i ∈ b_t} (g_{t,i} - clip (g_{t,i}, C₁))`. -/
theorem state_eq_of_card (hB : 0 < B) {H : ℝ} (hHC : H ≤ C₂) (hC₂ : 0 ≤ C₂) (hH : ∀ t i h, ‖G t i h - clip C₁ (G t i h)‖ ≤ H)
    (hb : ∀ t, #(b t) = B) (t : ℕ) (h : Fin (t + 1) → E) :
    state B C₁ C₂ b G (t + 1) h
      = (1 / B : ℝ) • ∑ i ∈ b t, (G t i (fun j => h j.castSucc) - clip C₁ (G t i fun j => h j.castSucc)) :=
  state_eq_batchMean_residual hB hC₂ hH (fun t => by rw [hb]; gcongr) t h

/-! ### The norm of the whole shift -/

omit [InnerProductSpace ℝ E] in
/-- The triangle inequality for the norms of whole transcripts. -/
private lemma sum_norm_add_sq_le (s : Finset ℕ) (u v : ℕ → E) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : ∑ t ∈ s, ‖u t‖ ^ 2 ≤ U ^ 2) (hv : ∑ t ∈ s, ‖v t‖ ^ 2 ≤ V ^ 2) : ∑ t ∈ s, ‖u t + v t‖ ^ 2 ≤ (U + V) ^ 2 := by
  have h1 : (∑ t ∈ s, ‖u t‖ * ‖v t‖) ^ 2 ≤ (U * V) ^ 2 :=
    calc _ ≤ (∑ t ∈ s, ‖u t‖ ^ 2) * ∑ t ∈ s, ‖v t‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ U ^ 2 * V ^ 2 := mul_le_mul hu hv (sum_nonneg fun t _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h2 : ∑ t ∈ s, ‖u t‖ * ‖v t‖ ≤ U * V := le_of_sq_le_sq h1 (mul_nonneg hU hV)
  calc ∑ t ∈ s, ‖u t + v t‖ ^ 2 ≤ ∑ t ∈ s, (‖u t‖ ^ 2 + 2 * (‖u t‖ * ‖v t‖) + ‖v t‖ ^ 2) := by
        refine sum_le_sum fun t _ => ?_
        have h3 := norm_add_le (u t) (v t)
        nlinarith [norm_nonneg (u t + v t), norm_nonneg (u t), norm_nonneg (v t)]
    _ = ∑ t ∈ s, ‖u t‖ ^ 2 + 2 * ∑ t ∈ s, ‖u t‖ * ‖v t‖ + ∑ t ∈ s, ‖v t‖ ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum]
    _ ≤ (U + V) ^ 2 := by nlinarith

variable [DecidableEq ι] {i₀ : ι}

/-- A vector that is present only in the participation steps. -/
private lemma sum_ite_sq_le (hB : 0 < B) (u : ℕ → E) {D : ℝ} (hu : ∀ t, ‖u t‖ ≤ D) (n : ℕ) :
    ∑ t ∈ range n, ‖if i₀ ∈ b t then (1 / B : ℝ) • u t else 0‖ ^ 2 ≤ (D * √(ErrorFeedback.participations i₀ b n) / B) ^ 2 := by
  calc _ ≤ ∑ t ∈ range n, if i₀ ∈ b t then (D / B) ^ 2 else 0 := by
        refine sum_le_sum fun t _ => ?_
        split_ifs
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
          gcongr
          exact hu t
        · simp
    _ = _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ErrorFeedback.participations]
        ring

/-- The difference of the released values, if the released parts of the states have the bound `A`. -/
private lemma shift_le_of_state (hB : 0 < B) (hG : EqOff i₀ G G') {D₁ : ℝ}
    (hD₁ : ∀ t h, ‖clip C₁ (G t i₀ h) - clip C₁ (G' t i₀ h)‖ ≤ D₁) (T : ℕ) (y : ℕ → E) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∑ t ∈ range T, ‖clip C₂ (state B C₁ C₂ b G t fun i => y i) - clip C₂ (state B C₁ C₂ b G' t fun i => y i)‖ ^ 2 ≤ A ^ 2) :
    ∑ t ∈ range T, ‖value B C₁ C₂ b G t (fun i => y i) - value B C₁ C₂ b G' t fun i => y i‖ ^ 2
      ≤ (D₁ * √(ErrorFeedback.participations i₀ b T) / B + A) ^ 2 := by
  have hD0 : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ 0 fun i => y i)
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (sum_norm_add_sq_le (range T) _ _ (by positivity) hA0
    (sum_ite_sq_le (i₀ := i₀) (b := b) hB (fun t => clip C₁ (G t i₀ fun i => y i) - clip C₁ (G' t i₀ fun i => y i))
      (fun t => hD₁ t _) T) hA)
  have h := batchMean_sub (B := B) (b := b) (hG.clipped C₁) t fun i => y i
  simp only [clipped] at h
  rw [← h, value_eq, value_eq]
  congr 2
  abel

omit [DecidableEq ι] in
/-- The state before the first step is `0`. -/
private lemma state_zero (h : Fin 0 → E) : state B C₁ C₂ b G 0 h = 0 := rfl

/-- **The shift below the threshold.** The two families of gradients differ in the record `i₀`. All raw residuals have a norm of at most `H`, and
`#b_t H ≤ B C₂`. The clipped gradients of `i₀` differ by at most `D₁`, and its residuals by at most `D₂`. Take one history `y` for both families. Then the vector of all differences of
the released values in `T` steps has a norm of at most `(D₁ √k + D₂ √k') / B`. Here `k` is the number of participations of `i₀`, and `k'` is
this number without the last step. -/
theorem shift_le_below (hB : 0 < B) (hC₂ : 0 ≤ C₂) {H D₁ D₂ : ℝ} (hG : EqOff i₀ G G') (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H)
    (hH' : ∀ t i h, ‖residual C₁ G' t i h‖ ≤ H) (hb : ∀ t, (#(b t) : ℝ) * H ≤ B * C₂)
    (hD₁ : ∀ t h, ‖clip C₁ (G t i₀ h) - clip C₁ (G' t i₀ h)‖ ≤ D₁)
    (hD₂ : ∀ t h, ‖residual C₁ G t i₀ h - residual C₁ G' t i₀ h‖ ≤ D₂) (T : ℕ) (y : ℕ → E) :
    ∑ t ∈ range T, ‖value B C₁ C₂ b G t (fun i => y i) - value B C₁ C₂ b G' t fun i => y i‖ ^ 2
      ≤ (D₁ * √(ErrorFeedback.participations i₀ b T) / B + D₂ * √(ErrorFeedback.participations i₀ b (T - 1)) / B) ^ 2 := by
  have hD10 : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ 0 fun i => y i)
  have hD0 : 0 ≤ D₂ := (norm_nonneg _).trans (hD₂ 0 fun i => y i)
  rcases T with _ | n
  · simp only [range_zero, sum_empty]; positivity
  rw [Nat.add_sub_cancel]
  refine shift_le_of_state hB hG hD₁ (n + 1) y (by positivity) ?_
  rw [sum_range_succ', state_zero, state_zero, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
  refine le_trans (sum_le_sum fun t _ => ?_) (sum_ite_sq_le (i₀ := i₀) (b := b) hB
    (fun t => residual C₁ G t i₀ (fun i => y i) - residual C₁ G' t i₀ fun i => y i) (fun t => hD₂ t _) n)
  rw [← batchMean_sub (hG.residual C₁) t fun i => y i]
  have e1 := state_eq_batchMean_residual hB hC₂ hH hb t fun i => y i
  have e2 := state_eq_batchMean_residual hB hC₂ hH' hb t fun i => y i
  simp only [Fin.val_castSucc] at e1 e2
  rw [← e1, ← e2]
  gcongr
  exact norm_clip_sub_clip_le hC₂ _ _

/-- **The shift for each size of the raw gradients.** There is no condition on the residuals of the other records or on the size of a batch. For one common history `y`, the norm is at most
`(D₁ √k + D₂ k') / B`: the residual part grows with `k'`, and not with `√k'`. -/
theorem shift_le_any (hB : 0 < B) (hC₂ : 0 ≤ C₂) {D₁ D₂ : ℝ} (hG : EqOff i₀ G G')
    (hD₁ : ∀ t h, ‖clip C₁ (G t i₀ h) - clip C₁ (G' t i₀ h)‖ ≤ D₁)
    (hD₂ : ∀ t h, ‖residual C₁ G t i₀ h - residual C₁ G' t i₀ h‖ ≤ D₂) (T : ℕ) (y : ℕ → E) :
    ∑ t ∈ range T, ‖value B C₁ C₂ b G t (fun i => y i) - value B C₁ C₂ b G' t fun i => y i‖ ^ 2
      ≤ (D₁ * √(ErrorFeedback.participations i₀ b T) / B + D₂ * ErrorFeedback.participations i₀ b (T - 1) / B) ^ 2 := by
  have hD10 : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ 0 fun i => y i)
  have hD0 : 0 ≤ D₂ := (norm_nonneg _).trans (hD₂ 0 fun i => y i)
  rcases T with _ | n
  · simp only [range_zero, sum_empty]; positivity
  rw [Nat.add_sub_cancel]
  refine shift_le_of_state hB hG hD₁ (n + 1) y (by positivity) ?_
  have h := errorFeedback_energy (convex_closedBall (0 : E) C₂) (isMetricProjection_clip hC₂)
    (e := fun t => state B C₁ C₂ b G' t fun i => y i) (e' := fun t => state B C₁ C₂ b G t fun i => y i)
    (b := fun t => if i₀ ∈ b t then D₂ / B else 0) rfl n (fun t _ => state_succ_path y t) (fun t _ => state_succ_path y t)
    fun t _ => by
      rw [batchMean_sub (hG.residual C₁)]
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
        gcongr
        exact hD₂ t _
      · simp
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  rw [sum_range_succ]
  have e : D₂ * ErrorFeedback.participations i₀ b n / B = (#{t ∈ range n | i₀ ∈ b t} : ℝ) * (D₂ / B) := by rw [ErrorFeedback.participations]; ring
  rw [e]
  refine le_trans ?_ h
  gcongr
  exact norm_clip_sub_clip_le hC₂ _ _

end Run

/-! ### The comparison pair -/

section Pair

/-- **The comparison curve** `δ_{R/σ}(ε)`: the hockey-stick divergence between `N(R, σ²)` and `N(0, σ²)`. -/
noncomputable def pairDelta (σ : ℝ≥0) (R ε : ℝ) : ℝ≥0∞ := hockeyStick ε (gaussianReal R (σ ^ 2)) (gaussianReal 0 (σ ^ 2))

/-- The other order of the pair has the same curve. -/
theorem pairDelta_symm (σ : ℝ≥0) (R ε : ℝ) :
    hockeyStick ε (gaussianReal 0 (σ ^ 2)) (gaussianReal R (σ ^ 2)) = pairDelta σ R ε := by
  have h := hockeyStick_map_equiv ε (gaussianReal R (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) (MeasurableEquiv.subLeft R)
  have e : ∀ m : ℝ, (gaussianReal m (σ ^ 2)).map (MeasurableEquiv.subLeft R) = gaussianReal (R - m) (σ ^ 2) := fun m =>
    gaussianReal_map_const_sub R
  rw [e, e, sub_self, sub_zero] at h
  rw [pairDelta, ← h]

/-- For `R > 0` and `σ > 0` the curve of the pair is the Gaussian privacy profile `deltaGauss` at `R/σ`. The condition `R > 0` is needed: the formula of `deltaGauss` divides by the distance. -/
theorem pairDelta_eq_deltaGauss {σ : ℝ≥0} (hσ : σ ≠ 0) {R : ℝ} (hR : 0 < R) (ε : ℝ) : pairDelta σ R ε = deltaGauss ε (R / σ) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have hpos : (0 : ℝ) < σ := lt_of_le_of_ne σ.coe_nonneg hσ'.symm
  have h1 : hockeyStick ε (gaussianReal (-(R / σ)) 1) (gaussianReal 0 1) = deltaGauss ε (R / σ) :=
    eq_of_forall_ge_iff fun δ => by rw [hockeyStick_le_iff, deltaGauss_exact (div_pos hR hpos)]
  have h2 := hockeyStick_map_equiv ε (gaussianReal (-(R / σ)) 1) (gaussianReal 0 1) (MeasurableEquiv.mulLeft₀ (-(σ : ℝ)) (neg_ne_zero.2 hσ'))
  have e : ∀ m : ℝ, (gaussianReal m 1).map (MeasurableEquiv.mulLeft₀ (-(σ : ℝ)) (neg_ne_zero.2 hσ')) = gaussianReal (-σ * m) (σ ^ 2) := by
    intro m
    change (gaussianReal m 1).map (-(σ : ℝ) * ·) = _
    rw [gaussianReal_map_const_mul]
    congr 1
    ext; simp
  rw [e, e, mul_zero, neg_mul_neg, mul_div_cancel₀ _ hσ'] at h2
  rw [pairDelta, h2, h1]

/-- The curve does not decrease if the distance `R` becomes larger. -/
theorem pairDelta_mono {σ : ℝ≥0} (hσ : σ ≠ 0) {R R' : ℝ} (hR : 0 ≤ R) (h : R ≤ R') (ε : ℝ) : pairDelta σ R ε ≤ pairDelta σ R' ε := by
  simpa [pairDelta] using (budgetPair_mono (J := Unit) (p := fun _ => 1) (fun _ => zero_le_one) hσ (R := fun _ => R) (R' := fun _ => R')
    (fun _ => hR) (fun _ => h) ε).1

end Pair

/-! ### The laws of the runs -/

section Laws

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {B : ℕ} {C₁ C₂ : ℝ} {G G' : ∀ t : ℕ, ι → (Fin t → E) → E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_clipped [NormedSpace ℝ E] [SecondCountableTopology E] (C₁ : ℝ) (hG : ∀ t i, Measurable (G t i)) (t : ℕ) (i : ι) :
    Measurable (clipped C₁ G t i) := by
  have h : Measurable (clip C₁ : E → E) := by
    unfold clip
    exact (measurable_const.min (measurable_const.div measurable_norm)).smul measurable_id
  exact h.comp (hG t i)

theorem measurable_batchMean (B : ℕ) (b : ℕ → Finset ι) (hG : ∀ t i, Measurable (G t i)) (t : ℕ) : Measurable (batchMean B b G t) :=
  (Finset.measurable_fun_sum _ fun i _ => hG t i).const_smul _

/-- **The transcript of `T` steps** of Algorithm 2 for the batches `b`: the output of step `t` is `v^t + N(0, σ² I)`. -/
noncomputable def run (σ : ℝ≥0) (B : ℕ) (C₁ C₂ : ℝ) (b : ℕ → Finset ι) (hG : ∀ t i, Measurable (G t i)) (T : ℕ) : Measure (Fin T → E) :=
  errorFeedbackRun σ C₂ (measurable_batchMean B b hG) (measurable_batchMean B b (measurable_clipped C₁ hG)) T

instance (σ : ℝ≥0) (B : ℕ) (C₁ C₂ : ℝ) (b : ℕ → Finset ι) (hG : ∀ t i, Measurable (G t i)) (T : ℕ) :
    IsProbabilityMeasure (run σ B C₁ C₂ b hG T) := isProbabilityMeasure_meanRun _ _ _ _

/-- A bound for the norm of the whole shift gives a bound for the two divergences, for a fixed sequence of batches. -/
theorem run_close {σ : ℝ≥0} (hσ : σ ≠ 0) (b : ℕ → Finset ι) (hG : ∀ t i, Measurable (G t i)) (hG' : ∀ t i, Measurable (G' t i)) (T : ℕ)
    {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ y : ℕ → E, ∑ t ∈ range T, ‖value B C₁ C₂ b G t (fun i => y i) - value B C₁ C₂ b G' t fun i => y i‖ ^ 2 ≤ R ^ 2) (ε : ℝ) :
    hockeyStick ε (run σ B C₁ C₂ b hG T) (run σ B C₁ C₂ b hG' T) ≤ pairDelta σ R ε ∧
    hockeyStick ε (run σ B C₁ C₂ b hG' T) (run σ B C₁ C₂ b hG T) ≤ pairDelta σ R ε := by
  have hm := measurable_releasedMean C₂ (measurable_batchMean B b hG) (measurable_batchMean B b (measurable_clipped C₁ hG))
  have hm' := measurable_releasedMean C₂ (measurable_batchMean B b hG') (measurable_batchMean B b (measurable_clipped C₁ hG'))
  have h1 := adaptive_budget_mixture_le (J := Unit) (p := fun _ => 1) (fun _ => zero_le_one) hσ hm'
    (m := fun _ t y => value B C₁ C₂ b G t y - value B C₁ C₂ b G' t y) (fun _ t => (hm t).sub (hm' t)) T (R := fun _ => R)
    (fun _ => hR) (fun _ y => h y) ε
  simp only [univ_unique, sum_singleton, ENNReal.ofReal_one, one_smul] at h1
  rw [pairDelta_symm] at h1
  have e : ∀ (t : ℕ) (y : Fin t → E), releasedMean C₂ (batchMean B b G') (batchMean B b (clipped C₁ G')) t y
      + (value B C₁ C₂ b G t y - value B C₁ C₂ b G' t y) = releasedMean C₂ (batchMean B b G) (batchMean B b (clipped C₁ G)) t y :=
    fun t y => add_sub_cancel _ _
  simp only [e] at h1
  exact h1

/-- **The transcript with random batches.** The hidden coin `c` has the law `π`, and the batches are `b c`. -/
noncomputable def mixedRun {C : Type*} [MeasurableSpace C] (π : Measure C) (b : C → ℕ → Finset ι) (σ : ℝ≥0) (B : ℕ) (C₁ C₂ : ℝ)
    (hG : ∀ t i, Measurable (G t i)) (T : ℕ) : Measure (Fin T → E) := π.bind fun c => run σ B C₁ C₂ (b c) hG T

/-- The same with random batches: the average of the curves for the fixed batches. -/
theorem mixedRun_close {C : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] (π : Measure C)
    (b : C → ℕ → Finset ι) {σ : ℝ≥0} (hσ : σ ≠ 0) (hG : ∀ t i, Measurable (G t i)) (hG' : ∀ t i, Measurable (G' t i)) (T : ℕ)
    {R : C → ℝ} (hR : ∀ c, 0 ≤ R c)
    (h : ∀ c (y : ℕ → E),
      ∑ t ∈ range T, ‖value B C₁ C₂ (b c) G t (fun i => y i) - value B C₁ C₂ (b c) G' t fun i => y i‖ ^ 2 ≤ R c ^ 2) (ε : ℝ) :
    hockeyStick ε (mixedRun π b σ B C₁ C₂ hG T) (mixedRun π b σ B C₁ C₂ hG' T) ≤ ∫⁻ c, pairDelta σ (R c) ε ∂π ∧
    hockeyStick ε (mixedRun π b σ B C₁ C₂ hG' T) (mixedRun π b σ B C₁ C₂ hG T) ≤ ∫⁻ c, pairDelta σ (R c) ε ∂π :=
  ⟨(hockeyStick_bind_le_lintegral π _ _ ε).trans (lintegral_mono fun c => (run_close hσ (b c) hG hG' T (hR c) (h c) ε).1),
    (hockeyStick_bind_le_lintegral π _ _ ε).trans (lintegral_mono fun c => (run_close hσ (b c) hG hG' T (hR c) (h c) ε).2)⟩

end Laws

/-! ### Batches of a fixed size -/

section Uniform

/-- The batches of the steps `0, …, T - 1` as a sequence. After the end the batch is empty (this value is not used). -/
def batchSeq {N B : ℕ} (T : ℕ) (c : Fin T → Batch N B) : ℕ → Finset (Fin N) := pad T ∅ fun s => (c s).1

/-- **The transcript with independent uniform batches of `B` of the `N` records.** -/
noncomputable def uniformRun {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {G : ∀ t : ℕ, Fin N → (Fin t → E) → E} (σ : ℝ≥0) (B : ℕ) (C₁ C₂ : ℝ)
    (hG : ∀ t i, Measurable (G t i)) (T : ℕ) : Measure (Fin T → E) :=
  mixedRun (Measure.pi fun _ : Fin T => batchLaw N B) (batchSeq T) σ B C₁ C₂ hG T

theorem card_batchSeq_le {N B : ℕ} (T : ℕ) (c : Fin T → Batch N B) (t : ℕ) : #(batchSeq T c t) ≤ B := by
  unfold batchSeq pad
  split_ifs
  · exact (c _).2.le
  · simp

/-- The participations of the record `i₀` in the `M` steps `n, …, n + M - 1` have the law `Bin(M, B/N)`. -/
theorem map_window {N B : ℕ} (hB : 0 < B) (hBN : B ≤ N) (i₀ : Fin N) {n M T : ℕ} (h : n + M ≤ T) :
    (Measure.pi fun _ : Fin T => batchLaw N B).map
      (fun c => ErrorFeedback.participations i₀ (fun s => batchSeq T c (n + s)) M) = Bin(M, rate N B hBN) := by
  classical
  have := batchLaw_prob hBN
  let f : Fin M → Fin T := fun s => ⟨n + s, by omega⟩
  have hf : f.Injective := fun s s' hs => by
    have := congrArg Fin.val hs
    simp only [f] at this
    exact Fin.ext (by omega)
  have hi : iIndepFun (fun (s : Fin T) (c : Fin T → Batch N B) => c s) (Measure.pi fun _ : Fin T => batchLaw N B) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun s => (measurable_pi_apply _).aemeasurable).1 (hi.precomp hf)
  have h2 : ∀ s, (Measure.pi fun _ : Fin T => batchLaw N B).map (fun c => c (f s)) = batchLaw N B := fun s =>
    (measurePreserving_eval (fun _ : Fin T => batchLaw N B) (f s)).map_eq
  simp only [h2] at h1
  have e : (fun c : Fin T → Batch N B => ErrorFeedback.participations i₀ (fun s => batchSeq T c (n + s)) M)
      = (fun c : Fin M → Batch N B => (Finset.univ.filter fun t => c t ∈ {b : Batch N B | i₀ ∈ b.1}).card) ∘ fun c s => c (f s) := by
    funext c
    simp only [Function.comp, ErrorFeedback.participations, Finset.card_filter, Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [batchSeq, pad_of_lt _ _ (by omega)]
    rfl
  rw [e, ← Measure.map_map .of_discrete .of_discrete, h1]
  exact map_card_filter_pi (batchLaw N B) (A := {b : Batch N B | i₀ ∈ b.1}) .of_discrete (rate N B hBN)
    (batchLaw_mem hB hBN i₀) M

/-- The probability `P(K = k)` for `K ~ Bin(n, B/N)`. -/
noncomputable def binWeight (n B N k : ℕ) : ℝ := n.choose k * (B / N : ℝ) ^ k * (1 - B / N) ^ (n - k)

/-- An average over the number of participations as a finite sum. -/
theorem lintegral_window {N B : ℕ} (hB : 0 < B) (hBN : B ≤ N) (i₀ : Fin N) {n M T : ℕ} (h : n + M ≤ T) (f : ℕ → ℝ≥0∞) :
    ∫⁻ c, f (ErrorFeedback.participations i₀ (fun s => batchSeq T c (n + s)) M) ∂(Measure.pi fun _ : Fin T => batchLaw N B)
      = ∑ k ∈ range (M + 1), ENNReal.ofReal (binWeight M B N k) * f k := by
  rw [← lintegral_map (μ := Measure.pi fun _ : Fin T => batchLaw N B) (f := f) .of_discrete
    (g := fun c => ErrorFeedback.participations i₀ (fun s => batchSeq T c (n + s)) M) .of_discrete,
    map_window hB hBN i₀ h, binomial_eq_sum_dirac, lintegral_finsetSum_measure, Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

end Uniform

section Accounts

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {B : ℕ} {C₁ C₂ : ℝ} {ι : Type*} [DecidableEq ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
/-- The bounds for the exchange of one record: the clipped gradients differ by at most `2 C₁`, the residuals by at most `2 H`. -/
private lemma replace_bounds {G G' : ∀ t : ℕ, ι → (Fin t → E) → E} {i₀ : ι} (hC₁ : 0 ≤ C₁) {H : ℝ}
    (hH : ∀ t h, ‖residual C₁ G t i₀ h‖ ≤ H) (hH' : ∀ t h, ‖residual C₁ G' t i₀ h‖ ≤ H) :
    (∀ t h, ‖clip C₁ (G t i₀ h) - clip C₁ (G' t i₀ h)‖ ≤ 2 * C₁) ∧
      ∀ t h, ‖residual C₁ G t i₀ h - residual C₁ G' t i₀ h‖ ≤ 2 * H :=
  ⟨fun _ _ => norm_clip_sub_clip_le_two hC₁ _ _,
    fun t h => (norm_sub_le _ _).trans (by linarith [hH t h, hH' t h])⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The norm of the whole shift below the threshold**, for the exchange of one record: at most `2 (C₁ + H) √k / B`. -/
theorem replace_shift_le_below {G G' : ∀ t : ℕ, ι → (Fin t → E) → E} {i₀ : ι} {b : ℕ → Finset ι} (hB : 0 < B) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) {H : ℝ} (hG : EqOff i₀ G G')
    (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (hH' : ∀ t i h, ‖residual C₁ G' t i h‖ ≤ H) (hb : ∀ t, (#(b t) : ℝ) * H ≤ B * C₂)
    (T : ℕ) (y : ℕ → E) :
    ∑ t ∈ range T, ‖value B C₁ C₂ b G t (fun i => y i) - value B C₁ C₂ b G' t fun i => y i‖ ^ 2
      ≤ (2 * (C₁ + H) * √(ErrorFeedback.participations i₀ b T) / B) ^ 2 := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 i₀ fun i => y i)
  have h1 := replace_bounds hC₁ (fun t => hH t i₀) fun t => hH' t i₀
  refine (shift_le_below hB hC₂ hG hH hH' hb h1.1 h1.2 T y).trans ?_
  have h2 : ErrorFeedback.participations i₀ b (T - 1) ≤ ErrorFeedback.participations i₀ b T := by
    unfold ErrorFeedback.participations; gcongr; omega
  have h3 : 2 * (C₁ + H) * √(ErrorFeedback.participations i₀ b T) / B
      = 2 * C₁ * √(ErrorFeedback.participations i₀ b T) / B + 2 * H * √(ErrorFeedback.participations i₀ b T) / B := by ring
  rw [h3]
  gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The norm of the whole shift for each size of the raw gradients**, for the exchange of one record. -/
theorem replace_shift_le_any {G G' : ∀ t : ℕ, ι → (Fin t → E) → E} {i₀ : ι} {b : ℕ → Finset ι} (hB : 0 < B) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) {H : ℝ} (hG : EqOff i₀ G G')
    (hH : ∀ t h, ‖residual C₁ G t i₀ h‖ ≤ H) (hH' : ∀ t h, ‖residual C₁ G' t i₀ h‖ ≤ H) (T : ℕ) (y : ℕ → E) :
    ∑ t ∈ range T, ‖value B C₁ C₂ b G t (fun i => y i) - value B C₁ C₂ b G' t fun i => y i‖ ^ 2
      ≤ ((2 * C₁ * √(ErrorFeedback.participations i₀ b T) + 2 * H * ErrorFeedback.participations i₀ b T) / B) ^ 2 := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 fun i => y i)
  have h1 := replace_bounds hC₁ hH hH'
  refine (shift_le_any hB hC₂ hG h1.1 h1.2 T y).trans ?_
  have h2 : ErrorFeedback.participations i₀ b (T - 1) ≤ ErrorFeedback.participations i₀ b T := by
    unfold ErrorFeedback.participations; gcongr; omega
  rw [add_div]
  gcongr

/-- **Fixed batches below the threshold.** The record `i₀` is exchanged. All raw residuals have a norm of at most `H`, and `#b_t H ≤ B C₂`. If `i₀` is
in `k` of the `T` batches, the divergence of the two transcripts is at most that of `N(2 (C₁ + H) √k / B, σ²)` and `N(0, σ²)`, in both orders and for each real `ε`. -/
theorem run_close_below {G G' : ∀ t : ℕ, ι → (Fin t → E) → E} {i₀ : ι} {b : ℕ → Finset ι} {σ : ℝ≥0} (hσ : σ ≠ 0) (hB : 0 < B)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {H : ℝ} (hG : EqOff i₀ G G') (hm : ∀ t i, Measurable (G t i)) (hm' : ∀ t i, Measurable (G' t i))
    (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (hH' : ∀ t i h, ‖residual C₁ G' t i h‖ ≤ H) (hb : ∀ t, (#(b t) : ℝ) * H ≤ B * C₂)
    (T : ℕ) (ε : ℝ) :
    hockeyStick ε (run σ B C₁ C₂ b hm T) (run σ B C₁ C₂ b hm' T)
      ≤ pairDelta σ (2 * (C₁ + H) * √(ErrorFeedback.participations i₀ b T) / B) ε ∧
    hockeyStick ε (run σ B C₁ C₂ b hm' T) (run σ B C₁ C₂ b hm T)
      ≤ pairDelta σ (2 * (C₁ + H) * √(ErrorFeedback.participations i₀ b T) / B) ε := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 i₀ fun _ => 0)
  exact run_close hσ b hm hm' T (by positivity) (replace_shift_le_below hB hC₁ hC₂ hG hH hH' hb T) ε

/-- **Random batches below the threshold.** The batches have any law on a countable set. Each batch satisfies `#b_t H ≤ B C₂`. The divergence is at most the average
over the number `K` of participations of the curve for `2 (C₁ + H) √K / B`. -/
theorem mixedRun_close_below {C : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] (π : Measure C)
    (b : C → ℕ → Finset ι) {G G' : ∀ t : ℕ, ι → (Fin t → E) → E} {i₀ : ι} {σ : ℝ≥0} (hσ : σ ≠ 0) (hB : 0 < B)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {H : ℝ} (hG : EqOff i₀ G G') (hm : ∀ t i, Measurable (G t i)) (hm' : ∀ t i, Measurable (G' t i))
    (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (hH' : ∀ t i h, ‖residual C₁ G' t i h‖ ≤ H)
    (hb : ∀ c t, (#(b c t) : ℝ) * H ≤ B * C₂) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (mixedRun π b σ B C₁ C₂ hm T) (mixedRun π b σ B C₁ C₂ hm' T)
      ≤ ∫⁻ c, pairDelta σ (2 * (C₁ + H) * √(ErrorFeedback.participations i₀ (b c) T) / B) ε ∂π ∧
    hockeyStick ε (mixedRun π b σ B C₁ C₂ hm' T) (mixedRun π b σ B C₁ C₂ hm T)
      ≤ ∫⁻ c, pairDelta σ (2 * (C₁ + H) * √(ErrorFeedback.participations i₀ (b c) T) / B) ε ∂π := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 i₀ fun _ => 0)
  exact mixedRun_close π b hσ hm hm' T (fun c => by positivity) (fun c => replace_shift_le_below hB hC₁ hC₂ hG hH hH' (hb c) T) ε

/-- **The account below the threshold, for uniform batches of `B` of the `N` records.** One record is exchanged, and all raw residuals have a norm of
at most `H ≤ C₂`. Then `δ(ε) ≤ ∑_k P(K = k) δ_{2 (C₁ + H) √k / (B σ)}(ε)` with `K ~ Bin(T, B/N)`, in both orders and for each real `ε`. -/
theorem uniformRun_close_below {G G' : ∀ t : ℕ, Fin N → (Fin t → E) → E} {i₀ : Fin N} {σ : ℝ≥0} (hσ : σ ≠ 0) (hB : 0 < B) (hBN : B ≤ N)
    (hC₁ : 0 ≤ C₁) {H : ℝ} (hHC : H ≤ C₂) (hG : EqOff i₀ G G') (hm : ∀ t i, Measurable (G t i)) (hm' : ∀ t i, Measurable (G' t i))
    (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (hH' : ∀ t i h, ‖residual C₁ G' t i h‖ ≤ H) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (uniformRun σ B C₁ C₂ hm T) (uniformRun σ B C₁ C₂ hm' T)
      ≤ ∑ k ∈ range (T + 1), ENNReal.ofReal (binWeight T B N k) * pairDelta σ (2 * (C₁ + H) * √k / B) ε ∧
    hockeyStick ε (uniformRun σ B C₁ C₂ hm' T) (uniformRun σ B C₁ C₂ hm T)
      ≤ ∑ k ∈ range (T + 1), ENNReal.ofReal (binWeight T B N k) * pairDelta σ (2 * (C₁ + H) * √k / B) ε := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 i₀ fun _ => 0)
  have h1 := mixedRun_close_below (Measure.pi fun _ : Fin T => batchLaw N B) (batchSeq T) hσ hB hC₁ (hH0.trans hHC) hG hm hm' hH hH'
    (fun c t => mul_le_mul (by exact_mod_cast card_batchSeq_le T c t) hHC hH0 (Nat.cast_nonneg _)) T ε
  have h2 := lintegral_window hB hBN i₀ (n := 0) (M := T) (T := T) (by omega) fun k => pairDelta σ (2 * (C₁ + H) * √k / B) ε
  simp only [zero_add] at h2
  rw [h2] at h1
  exact h1

/-- **The account for each size of the raw gradients, for uniform batches of `B` of the `N` records.** One record is exchanged. The raw residuals of this record have
a norm of at most `H` in both data sets. There is no condition on the other records. Then `δ(ε) ≤ ∑_k P(K = k) δ_{R_k}(ε)` with `K ~ Bin(T, B/N)` and
`R_k = (2 C₁ √k + 2 H k) / (B σ)`, in both orders and for each real `ε`. -/
theorem uniformRun_close_any {G G' : ∀ t : ℕ, Fin N → (Fin t → E) → E} {i₀ : Fin N} {σ : ℝ≥0} (hσ : σ ≠ 0) (hB : 0 < B) (hBN : B ≤ N)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {H : ℝ} (hG : EqOff i₀ G G') (hm : ∀ t i, Measurable (G t i)) (hm' : ∀ t i, Measurable (G' t i))
    (hH : ∀ t h, ‖residual C₁ G t i₀ h‖ ≤ H) (hH' : ∀ t h, ‖residual C₁ G' t i₀ h‖ ≤ H) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (uniformRun σ B C₁ C₂ hm T) (uniformRun σ B C₁ C₂ hm' T)
      ≤ ∑ k ∈ range (T + 1), ENNReal.ofReal (binWeight T B N k) * pairDelta σ ((2 * C₁ * √k + 2 * H * k) / B) ε ∧
    hockeyStick ε (uniformRun σ B C₁ C₂ hm' T) (uniformRun σ B C₁ C₂ hm T)
      ≤ ∑ k ∈ range (T + 1), ENNReal.ofReal (binWeight T B N k) * pairDelta σ ((2 * C₁ * √k + 2 * H * k) / B) ε := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 fun _ => 0)
  have h1 := mixedRun_close (Measure.pi fun _ : Fin T => batchLaw N B) (batchSeq T) hσ hm hm' T (fun c => by positivity)
    (fun c => replace_shift_le_any (b := batchSeq T c) hB hC₁ hC₂ hG hH hH' T) ε
  have h2 := lintegral_window hB hBN i₀ (n := 0) (M := T) (T := T) (by omega)
    fun k => pairDelta σ ((2 * C₁ * √k + 2 * H * k) / B) ε
  simp only [zero_add] at h2
  rw [h2] at h1
  exact h1

end Accounts

/-! ### Below the threshold the transcript is a function of a run of DP-SGD -/

section Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Condition on the history of the last step. -/
private lemma lintegral_meanRun_succ (σ : ℝ≥0) {f : ∀ t : ℕ, (Fin t → E) → E} (hf : ∀ t, Measurable (f t)) (T : ℕ)
    {F : (Fin (T + 1) → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(meanRun σ f hf (T + 1))
      = ∫⁻ h, ∫⁻ z, F (Fin.snoc (α := fun _ => E) h (f T h + (σ : ℝ) • z)) ∂(stdGaussian E) ∂(meanRun σ f hf T) := by
  have hm : Measurable fun p : (Fin T → E) × E => F (Fin.snoc (α := fun _ => E) p.1 p.2) := hF.comp measurable_snoc
  rw [meanRun, adaptiveRun, lintegral_map hF measurable_snoc, Measure.lintegral_compProd hm]
  refine lintegral_congr fun h => ?_
  change ∫⁻ y, _ ∂((stdGaussian E).map fun z => f T h + (σ : ℝ) • z) = _
  exact lintegral_map (f := fun y => F (Fin.snoc (α := fun _ => E) h y)) (hm.comp measurable_prodMk_left) (by fun_prop)

/-- An integral over a run depends measurably on a parameter of the means. -/
private lemma measurable_lintegral_meanRun {X : Type*} [MeasurableSpace X] (σ : ℝ≥0) {f : X → ∀ t : ℕ, (Fin t → E) → E}
    (hf : ∀ t, Measurable fun p : X × (Fin t → E) => f p.1 t p.2) (T : ℕ) {F : X × (Fin T → E) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x => ∫⁻ y, F (x, y) ∂(meanRun σ (f x) (fun t => (hf t).comp measurable_prodMk_left) T) := by
  induction T with
  | zero =>
    have : ∀ x, ∫⁻ y, F (x, y) ∂(meanRun σ (f x) (fun t => (hf t).comp measurable_prodMk_left) 0) = F (x, Fin.elim0) := fun x =>
      lintegral_dirac' _ (hF.comp measurable_prodMk_left)
    simp only [this]
    exact hF.comp measurable_prodMk_right
  | succ T ih =>
    have h1 : ∀ x, ∫⁻ y, F (x, y) ∂(meanRun σ (f x) (fun t => (hf t).comp measurable_prodMk_left) (T + 1))
        = ∫⁻ h, ∫⁻ z, F (x, Fin.snoc (α := fun _ => E) h (f x T h + (σ : ℝ) • z)) ∂(stdGaussian E)
          ∂(meanRun σ (f x) (fun t => (hf t).comp measurable_prodMk_left) T) := fun x =>
      lintegral_meanRun_succ σ _ T (hF.comp measurable_prodMk_left)
    simp only [h1]
    refine ih (F := fun p => ∫⁻ z, F (p.1, Fin.snoc (α := fun _ => E) p.2 (f p.1 T p.2 + (σ : ℝ) • z)) ∂(stdGaussian E)) ?_
    refine Measurable.lintegral_prod_right' (f := fun q : (X × (Fin T → E)) × E =>
      F (q.1.1, Fin.snoc (α := fun _ => E) q.1.2 (f q.1.1 T q.1.2 + (σ : ℝ) • q.2))) (hF.comp ?_)
    refine (measurable_fst.comp measurable_fst).prodMk (measurable_snoc.comp ((measurable_snd.comp measurable_fst).prodMk ?_))
    exact ((hf T).comp measurable_fst).add (measurable_snd.const_smul _)

/-- Two independent standard Gaussians are one standard Gaussian in the product space. -/
private lemma stdGaussian_prod :
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2) = stdGaussian (WithLp 2 (E × E)) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h : ‖t‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 t
  have h' : (‖t‖ : ℂ) ^ 2 = (‖t.ofLp.1‖ : ℂ) ^ 2 + (‖t.ofLp.2‖ : ℂ) ^ 2 := by exact_mod_cast h
  rw [h']
  ring

/-- The sum of two independent Gaussians: if `r² + s² = 1`, then `r a + s b` is a standard Gaussian. -/
private lemma stdGaussian_rotate {r s : ℝ} (h : r ^ 2 + s ^ 2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p => r • p.1 + s • p.2) = stdGaussian E := by
  have e : ((stdGaussian E).prod (stdGaussian E)).map (fun p => r • p.1 + s • p.2)
      = ((stdGaussian E).map fun x => r • x) ∗ ((stdGaussian E).map fun x => s • x) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [e, charFun_conv, charFun_map_smul, charFun_map_smul, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have h' : (r : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have e1 : ∀ c : ℝ, ((‖c • t‖ : ℝ) : ℂ) ^ 2 = (c : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 := fun c => by
    have h1 : ((‖c‖ : ℝ) : ℂ) ^ 2 = (c : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
    rw [norm_smul, Complex.ofReal_mul, mul_pow, h1]
  rw [e1, e1]
  linear_combination (-(‖t‖ : ℂ) ^ 2 / 2) * h'

private lemma lintegral_std_prod {K : WithLp 2 (E × E) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, K x ∂(stdGaussian (WithLp 2 (E × E))) = ∫⁻ z, ∫⁻ z', K (WithLp.toLp 2 (z, z')) ∂(stdGaussian E) ∂(stdGaussian E) := by
  rw [← stdGaussian_prod, lintegral_map hK (WithLp.measurable_toLp 2 (E × E))]
  exact lintegral_prod _ (hK.comp (WithLp.measurable_toLp 2 (E × E))).aemeasurable

private lemma lintegral_rotate {r s : ℝ} (h : r ^ 2 + s ^ 2 = 1) {K : E → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, K x ∂(stdGaussian E) = ∫⁻ z, ∫⁻ z', K (r • z + s • z') ∂(stdGaussian E) ∂(stdGaussian E) := by
  have hm : Measurable fun p : E × E => r • p.1 + s • p.2 := by fun_prop
  conv_lhs => rw [← stdGaussian_rotate (E := E) h]
  rw [lintegral_map hK hm]
  exact lintegral_prod _ (hK.comp hm).aemeasurable

/-- The part of the last block that is released one step later. Before the first step it is the public noise `u`. -/
noncomputable def pending (β : ℝ) (u : E) : ∀ t : ℕ, (Fin t → WithLp 2 (E × E)) → E
  | 0, _ => u
  | t + 1, U => β⁻¹ • (U (Fin.last t)).snd

/-- **The outputs of Algorithm 2 from the blocks**: `y_t = α⁻¹ U_t^{(1)} + β⁻¹ U_{t-1}^{(2)}`, with the public noise `u` in the place of the second term for `t = 0`. -/
noncomputable def outputs (α β : ℝ) (u : E) : ∀ t : ℕ, (Fin t → WithLp 2 (E × E)) → Fin t → E
  | 0, _ => Fin.elim0
  | t + 1, U => Fin.snoc (α := fun _ => E) (outputs α β u t fun i => U i.castSucc)
      (pending β u t (fun i => U i.castSucc) + α⁻¹ • (U (Fin.last t)).fst)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pending_succ (β : ℝ) (u : E) (t : ℕ) (U : Fin (t + 1) → WithLp 2 (E × E)) :
    pending β u (t + 1) U = β⁻¹ • (U (Fin.last t)).snd := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma outputs_succ (α β : ℝ) (u : E) (t : ℕ) (U : Fin (t + 1) → WithLp 2 (E × E)) :
    outputs α β u (t + 1) U = Fin.snoc (α := fun _ => E) (outputs α β u t fun i => U i.castSucc)
      (pending β u t (fun i => U i.castSucc) + α⁻¹ • (U (Fin.last t)).fst) := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma measurable_fstL : Measurable fun x : WithLp 2 (E × E) => x.fst :=
  measurable_fst.comp (WithLp.measurable_ofLp 2 (E × E))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma measurable_sndL : Measurable fun x : WithLp 2 (E × E) => x.snd :=
  measurable_snd.comp (WithLp.measurable_ofLp 2 (E × E))

omit [FiniteDimensional ℝ E] in
theorem measurable_pending (β : ℝ) (t : ℕ) : Measurable fun p : E × (Fin t → WithLp 2 (E × E)) => pending β p.1 t p.2 := by
  cases t with
  | zero => exact measurable_fst
  | succ t => exact (measurable_sndL.comp ((measurable_pi_apply _).comp measurable_snd)).const_smul _

theorem measurable_outputs (α β : ℝ) (t : ℕ) : Measurable fun p : E × (Fin t → WithLp 2 (E × E)) => outputs α β p.1 t p.2 := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : Measurable fun p : E × (Fin (t + 1) → WithLp 2 (E × E)) => (p.1, fun i : Fin t => p.2 i.castSucc) := by fun_prop
    refine measurable_snoc.comp ((ih.comp h1).prodMk (((measurable_pending β t).comp h1).add ?_))
    exact (measurable_fstL.comp ((measurable_pi_apply _).comp measurable_snd)).const_smul _

variable {ι : Type*} {B : ℕ} {C₁ C₂ : ℝ} {G G' : ∀ t : ℕ, ι → (Fin t → E) → E}

/-- **The vector of one record in the block run**: `(α clip (g, C₁), β (g - clip (g, C₁)))`, with the gradient `g` at the outputs that the blocks give. -/
noncomputable def blockGrad (C₁ α β : ℝ) (u : E) (G : ∀ t : ℕ, ι → (Fin t → E) → E) (t : ℕ) (i : ι) (U : Fin t → WithLp 2 (E × E)) :
    WithLp 2 (E × E) :=
  WithLp.toLp 2 (α • clipped C₁ G t i (outputs α β u t U), β • residual C₁ G t i (outputs α β u t U))

theorem measurable_blockGrad (C₁ α β : ℝ) (hG : ∀ t i, Measurable (G t i)) (t : ℕ) (i : ι) :
    Measurable fun p : E × (Fin t → WithLp 2 (E × E)) => blockGrad C₁ α β p.1 G t i p.2 := by
  have h1 := (measurable_clipped C₁ hG t i).comp (measurable_outputs (E := E) α β t)
  have h2 := (hG t i).comp (measurable_outputs (E := E) α β t)
  exact (WithLp.measurable_toLp 2 (E × E)).comp ((h1.const_smul α).prodMk ((h2.sub h1).const_smul β))

/-- **A run of DP-SGD** with the batches `b` and the vectors `Ψ t i` of the records: step `t` releases `(1/B) ∑_{i ∈ b_t} Ψ_{t,i} + N(0, σ² I)`. The vectors can depend
on the history. There is no error state. -/
noncomputable def dpsgdRun {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ψ : ∀ t : ℕ, ι → (Fin t → F) → F} (σ : ℝ≥0) (B : ℕ) (b : ℕ → Finset ι) (hΨ : ∀ t i, Measurable (Ψ t i)) (T : ℕ) : Measure (Fin T → F) :=
  meanRun σ (batchMean B b Ψ) (measurable_batchMean B b hΨ) T

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma batchMean_blockGrad (α β : ℝ) (u : E) (b : ℕ → Finset ι) (t : ℕ) (U : Fin t → WithLp 2 (E × E)) :
    batchMean B b (blockGrad C₁ α β u G) t U
      = WithLp.toLp 2 (α • batchMean B b (clipped C₁ G) t (outputs α β u t U), β • batchMean B b (residual C₁ G) t (outputs α β u t U)) := by
  have h : ∀ s : Finset ι, ∑ i ∈ s, blockGrad C₁ α β u G t i U
      = WithLp.toLp 2 (α • ∑ i ∈ s, clipped C₁ G t i (outputs α β u t U), β • ∑ i ∈ s, residual C₁ G t i (outputs α β u t U)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty, smul_zero]; rfl
    | insert i s hi ih => rw [sum_insert hi, sum_insert hi, sum_insert hi, ih, smul_add, smul_add]; rfl
  simp only [batchMean, h, smul_comm α, smul_comm β]
  rfl

private lemma measurable_batchMean_block (α β : ℝ) (b : ℕ → Finset ι) (hG : ∀ t i, Measurable (G t i)) (t : ℕ) :
    Measurable fun p : E × (Fin t → WithLp 2 (E × E)) => batchMean B b (blockGrad C₁ α β p.1 G) t p.2 := by
  have h : Measurable fun p : E × (Fin t → WithLp 2 (E × E)) => ∑ i ∈ b t, blockGrad C₁ α β p.1 G t i p.2 :=
    Finset.measurable_fun_sum _ fun i _ => measurable_blockGrad C₁ α β hG t i
  exact h.const_smul (1 / B : ℝ)

theorem measurable_state (B : ℕ) (C₁ C₂ : ℝ) (b : ℕ → Finset ι) (hG : ∀ t i, Measurable (G t i)) (t : ℕ) : Measurable (state B C₁ C₂ b G t) :=
  measurable_errorState C₂ (measurable_batchMean B b hG) (measurable_batchMean B b (measurable_clipped C₁ hG)) t

/-- The joint law of the outputs and the pending part. -/
private lemma lintegral_block {σ : ℝ≥0} {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : β⁻¹ ^ 2 + α⁻¹ ^ 2 = 1) (hB : 0 < B) (hC₂ : 0 ≤ C₂) {H : ℝ}
    {b : ℕ → Finset ι} (hG : ∀ t i, Measurable (G t i)) (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (hb : ∀ t, (#(b t) : ℝ) * H ≤ B * C₂) (T : ℕ)
    {F : (Fin T → E) × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, ∫⁻ U, F (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T U, pending β ((σ * β⁻¹ : ℝ) • ξ) T U)
        ∂(dpsgdRun σ B b (fun t i => (measurable_blockGrad C₁ α β hG t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T) ∂(stdGaussian E)
      = ∫⁻ y, ∫⁻ ξ, F (y, state B C₁ C₂ b G T y + (σ * β⁻¹ : ℝ) • ξ) ∂(stdGaussian E) ∂(run σ B C₁ C₂ b hG T) := by
  induction T with
  | zero =>
    have h1 : ∀ ξ : E, ∫⁻ U, F (outputs α β ((σ * β⁻¹ : ℝ) • ξ) 0 U, pending β ((σ * β⁻¹ : ℝ) • ξ) 0 U)
        ∂(dpsgdRun σ B b (fun t i => (measurable_blockGrad C₁ α β hG t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) 0)
          = F (Fin.elim0, (σ * β⁻¹ : ℝ) • ξ) := fun ξ => by
      have : IsProbabilityMeasure (dpsgdRun σ B b (fun t i => (measurable_blockGrad C₁ α β hG t i).comp
        (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) 0) := isProbabilityMeasure_meanRun _ _ _ _
      simp only [outputs, pending, lintegral_const, measure_univ, mul_one]
    have h2 : ∀ y : Fin 0 → E, ∫⁻ ξ, F (y, state B C₁ C₂ b G 0 y + (σ * β⁻¹ : ℝ) • ξ) ∂(stdGaussian E)
        = ∫⁻ ξ, F (Fin.elim0, (σ * β⁻¹ : ℝ) • ξ) ∂(stdGaussian E) := fun y => by
      rw [Subsingleton.elim y Fin.elim0]
      simp [state, errorState]
    simp only [h1, h2, lintegral_const, measure_univ, mul_one]
  | succ T ih =>
    set c := fun y => batchMean B b (clipped C₁ G) T y with hc
    set r := fun y => batchMean B b (residual C₁ G) T y with hr
    have hcm : Measurable c := measurable_batchMean B b (measurable_clipped C₁ hG) T
    have hrm : Measurable r := measurable_batchMean B b (fun t i => (hG t i).sub (measurable_clipped C₁ hG t i)) T
    -- the function of the outputs and the pending part before the step
    let Φ : (Fin T → E) × E → ℝ≥0∞ := fun p => ∫⁻ z, ∫⁻ z', F (Fin.snoc (α := fun _ => E) p.1 (p.2 + c p.1 + (σ * α⁻¹ : ℝ) • z),
      r p.1 + (σ * β⁻¹ : ℝ) • z') ∂(stdGaussian E) ∂(stdGaussian E)
    have hK : Measurable fun q : (((Fin T → E) × E) × E) × E =>
        F (Fin.snoc (α := fun _ => E) q.1.1.1 (q.1.1.2 + c q.1.1.1 + (σ * α⁻¹ : ℝ) • q.1.2), r q.1.1.1 + (σ * β⁻¹ : ℝ) • q.2) := by
      refine hF.comp ((measurable_snoc.comp (Measurable.prodMk (by fun_prop) ?_)).prodMk ?_)
      · exact ((measurable_snd.comp (measurable_fst.comp measurable_fst)).add
          (hcm.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))).add ((measurable_snd.comp measurable_fst).const_smul _)
      · exact (hrm.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).add (measurable_snd.const_smul _)
    have hΦ : Measurable Φ := hK.lintegral_prod_right'.lintegral_prod_right'
    -- the left side
    have hL : ∀ ξ : E, ∫⁻ U, F (outputs α β ((σ * β⁻¹ : ℝ) • ξ) (T + 1) U, pending β ((σ * β⁻¹ : ℝ) • ξ) (T + 1) U)
        ∂(dpsgdRun σ B b (fun t i => (measurable_blockGrad C₁ α β hG t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) (T + 1))
        = ∫⁻ U, Φ (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T U, pending β ((σ * β⁻¹ : ℝ) • ξ) T U)
          ∂(dpsgdRun σ B b (fun t i => (measurable_blockGrad C₁ α β hG t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T) := by
      intro ξ
      set u := (σ * β⁻¹ : ℝ) • ξ
      have hm : Measurable fun U : Fin (T + 1) → WithLp 2 (E × E) => F (outputs α β u (T + 1) U, pending β u (T + 1) U) :=
        hF.comp (((measurable_outputs α β _).comp (measurable_prodMk_left (x := u))).prodMk ((measurable_pending β _).comp (measurable_prodMk_left (x := u))))
      rw [dpsgdRun, lintegral_meanRun_succ σ _ T hm]
      refine lintegral_congr fun U => ?_
      have hm2 : Measurable fun z : WithLp 2 (E × E) => F (outputs α β u (T + 1) (Fin.snoc (α := fun _ => WithLp 2 (E × E)) U
          (batchMean B b (blockGrad C₁ α β u G) T U + (σ : ℝ) • z)), pending β u (T + 1) (Fin.snoc (α := fun _ => WithLp 2 (E × E)) U
          (batchMean B b (blockGrad C₁ α β u G) T U + (σ : ℝ) • z))) :=
        hm.comp (measurable_snoc.comp (measurable_const.prodMk (by fun_prop)))
      refine (lintegral_std_prod hm2).trans ?_
      refine lintegral_congr fun z => lintegral_congr fun z' => ?_
      simp only [outputs_succ, pending_succ, Fin.snoc_castSucc, Fin.snoc_last, batchMean_blockGrad]
      congr 2
      · congr 1
        change pending β u T U + α⁻¹ • (α • c (outputs α β u T U) + (σ : ℝ) • z) = _
        rw [smul_add, inv_smul_smul₀ hα, smul_smul, mul_comm α⁻¹, add_assoc]
      · change β⁻¹ • (β • r (outputs α β u T U) + (σ : ℝ) • z') = _
        rw [smul_add, inv_smul_smul₀ hβ, smul_smul, mul_comm β⁻¹]
    simp only [hL]
    rw [ih hΦ]
    -- the right side
    have hR : Measurable fun y : Fin (T + 1) → E => ∫⁻ ξ, F (y, state B C₁ C₂ b G (T + 1) y + (σ * β⁻¹ : ℝ) • ξ) ∂(stdGaussian E) :=
      Measurable.lintegral_prod_right' (f := fun q : (Fin (T + 1) → E) × E => F (q.1, state B C₁ C₂ b G (T + 1) q.1 + (σ * β⁻¹ : ℝ) • q.2))
        (hF.comp (measurable_fst.prodMk (((measurable_state B C₁ C₂ b hG _).comp measurable_fst).add (measurable_snd.const_smul _))))
    refine Eq.trans ?_ (lintegral_meanRun_succ σ _ T hR).symm
    refine lintegral_congr fun y => ?_
    have hs : clip C₂ (state B C₁ C₂ b G T y) = state B C₁ C₂ b G T y := clip_of_norm_le (norm_state_le hB hC₂ hH hb T y)
    have hv : releasedMean C₂ (batchMean B b G) (batchMean B b (clipped C₁ G)) T y = c y + state B C₁ C₂ b G T y := by
      change value B C₁ C₂ b G T y = _
      rw [value_eq, hs]
    have hs1 : ∀ x : E, state B C₁ C₂ b G (T + 1) (Fin.snoc (α := fun _ => E) y x) = r y := fun x => by
      rw [state_eq_batchMean_residual hB hC₂ hH hb]
      simp only [Fin.snoc_castSucc, hr]
    simp only [hs1, hv]
    -- one Gaussian in the place of two
    have hm3 : Measurable fun x : E => ∫⁻ z', F (Fin.snoc (α := fun _ => E) y (c y + state B C₁ C₂ b G T y + (σ : ℝ) • x),
        r y + (σ * β⁻¹ : ℝ) • z') ∂(stdGaussian E) := by
      refine Measurable.lintegral_prod_right' (f := fun q : E × E => F (Fin.snoc (α := fun _ => E) y
        (c y + state B C₁ C₂ b G T y + (σ : ℝ) • q.1), r y + (σ * β⁻¹ : ℝ) • q.2)) (hF.comp (Measurable.prodMk ?_ (by fun_prop)))
      exact measurable_snoc.comp (measurable_const.prodMk (by fun_prop))
    refine Eq.trans ?_ (lintegral_rotate hαβ hm3).symm
    refine lintegral_congr fun ξ => lintegral_congr fun z => lintegral_congr fun z' => ?_
    congr 3
    simp only [smul_add, smul_smul]
    abel

/-- **The transcript is a function of DP-SGD blocks.** All raw residuals have a norm of at most `H`, and `#b_t H ≤ B C₂` for each batch. Let `α⁻² + β⁻² = 1`. Draw the public noise
`ξ`. Then run DP-SGD in `E × E` with the same batches, the same `σ` and the vectors `blockGrad`. The function `outputs` of the blocks has the law of the transcript of
Algorithm 2. The equation is for each event `S`. -/
theorem run_eq_dpsgd {σ : ℝ≥0} {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : β⁻¹ ^ 2 + α⁻¹ ^ 2 = 1) (hB : 0 < B) (hC₂ : 0 ≤ C₂) {H : ℝ}
    {b : ℕ → Finset ι} (hG : ∀ t i, Measurable (G t i)) (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (hb : ∀ t, (#(b t) : ℝ) * H ≤ B * C₂) (T : ℕ)
    {S : Set (Fin T → E)} (hS : MeasurableSet S) :
    run σ B C₁ C₂ b hG T S = ∫⁻ ξ, dpsgdRun σ B b
      (fun t i => (measurable_blockGrad C₁ α β hG t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T
        (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T ⁻¹' S) ∂(stdGaussian E) := by
  have h := lintegral_block (σ := σ) hα hβ hαβ hB hC₂ hG hH hb T (F := fun p => S.indicator 1 p.1) ((measurable_one.indicator hS).comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [lintegral_indicator_one hS] at h
  rw [← h]
  refine lintegral_congr fun ξ => ?_
  have hm : Measurable (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T) := (measurable_outputs α β T).comp measurable_prodMk_left
  rw [← lintegral_indicator_one (hm hS)]
  rfl

/-- The probability of an event in the block run depends measurably on the public noise. -/
private lemma measurable_dpsgdRun_apply (σ : ℝ≥0) (α β : ℝ) (b : ℕ → Finset ι) (hG : ∀ t i, Measurable (G t i)) (T : ℕ) {S : Set (Fin T → E)}
    (hS : MeasurableSet S) :
    Measurable fun ξ : E => dpsgdRun σ B b
      (fun t i => (measurable_blockGrad C₁ α β hG t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T
        (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T ⁻¹' S) := by
  have hF : Measurable fun p : E × (Fin T → WithLp 2 (E × E)) => S.indicator (1 : (Fin T → E) → ℝ≥0∞) (outputs α β p.1 T p.2) :=
    (measurable_one.indicator hS).comp (measurable_outputs α β T)
  have h := (measurable_lintegral_meanRun σ (f := fun u => batchMean B b (blockGrad C₁ α β u G)) (measurable_batchMean_block α β b hG) T hF).comp
    (measurable_id.const_smul (σ * β⁻¹ : ℝ))
  refine (congrArg Measurable (funext fun ξ => ?_)).mp h
  have hm : Measurable (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T) := (measurable_outputs α β T).comp measurable_prodMk_left
  rw [← lintegral_indicator_one (hm hS)]
  rfl

variable {C : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]

/-- **Transfer from DP-SGD, for random batches.** If for each value `ξ` of the public noise the two block runs of DP-SGD have a divergence of at most `δ`, then
the two transcripts of Algorithm 2 have a divergence of at most `δ`. The law `π` of the batches is the same in all four runs. -/
theorem mixedRun_le_of_block (π : Measure C) [SFinite π] (b : C → ℕ → Finset ι) {σ : ℝ≥0} {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : β⁻¹ ^ 2 + α⁻¹ ^ 2 = 1) (hB : 0 < B) (hC₂ : 0 ≤ C₂) {H : ℝ} (hm : ∀ t i, Measurable (G t i)) (hm' : ∀ t i, Measurable (G' t i))
    (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (hH' : ∀ t i h, ‖residual C₁ G' t i h‖ ≤ H) (hb : ∀ c t, (#(b c t) : ℝ) * H ≤ B * C₂)
    (T : ℕ) (ε : ℝ) {δ : ℝ≥0∞}
    (h : ∀ ξ : E, hockeyStick ε
      (π.bind fun c => dpsgdRun σ B (b c) (fun t i => (measurable_blockGrad C₁ α β hm t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T)
      (π.bind fun c => dpsgdRun σ B (b c) (fun t i => (measurable_blockGrad C₁ α β hm' t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T)
        ≤ δ) :
    hockeyStick ε (mixedRun π b σ B C₁ C₂ hm T) (mixedRun π b σ B C₁ C₂ hm' T) ≤ δ := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  -- one run as an average over the public noise
  have key : ∀ {G : ∀ t : ℕ, ι → (Fin t → E) → E} (hm : ∀ t i, Measurable (G t i)), (∀ t i h, ‖residual C₁ G t i h‖ ≤ H) →
      mixedRun π b σ B C₁ C₂ hm T S = ∫⁻ ξ, (π.bind fun c => dpsgdRun σ B (b c)
        (fun t i => (measurable_blockGrad C₁ α β hm t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T)
          (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T ⁻¹' S) ∂(stdGaussian E) ∧
      Measurable fun ξ : E => (π.bind fun c => dpsgdRun σ B (b c)
        (fun t i => (measurable_blockGrad C₁ α β hm t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T)
          (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T ⁻¹' S) := by
    intro G hm hH
    have hq : Measurable fun p : C × E => dpsgdRun σ B (b p.1)
        (fun t i => (measurable_blockGrad C₁ α β hm t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • p.2))) T
          (outputs α β ((σ * β⁻¹ : ℝ) • p.2) T ⁻¹' S) :=
      measurable_from_prod_countable_right fun c => measurable_dpsgdRun_apply σ α β (b c) hm T hS
    have e : ∀ ξ : E, (π.bind fun c => dpsgdRun σ B (b c)
        (fun t i => (measurable_blockGrad C₁ α β hm t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T)
          (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T ⁻¹' S) = ∫⁻ c, dpsgdRun σ B (b c)
        (fun t i => (measurable_blockGrad C₁ α β hm t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T
          (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T ⁻¹' S) ∂π := fun ξ => by
      have ho : Measurable (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T) := (measurable_outputs α β T).comp measurable_prodMk_left
      exact Measure.bind_apply (ho hS) Measurable.of_discrete.aemeasurable
    simp only [e]
    refine ⟨?_, hq.lintegral_prod_left'⟩
    rw [mixedRun, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
    simp only [run_eq_dpsgd hα hβ hαβ hB hC₂ hm hH (hb _) T hS]
    exact lintegral_lintegral_swap hq.aemeasurable
  rw [(key hm hH).1, (key hm' hH').1, ← lintegral_const_mul _ (key hm' hH').2]
  calc _ ≤ ∫⁻ ξ, (ENNReal.ofReal (Real.exp ε) * (π.bind fun c => dpsgdRun σ B (b c)
        (fun t i => (measurable_blockGrad C₁ α β hm' t i).comp (measurable_prodMk_left (x := (σ * β⁻¹ : ℝ) • ξ))) T)
          (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T ⁻¹' S) + δ) ∂(stdGaussian E) := by
        refine lintegral_mono fun ξ => ?_
        have ho : Measurable (outputs α β ((σ * β⁻¹ : ℝ) • ξ) T) := (measurable_outputs α β T).comp measurable_prodMk_left
        exact indist_approx_iff.1 (hockeyStick_le_iff.1 (h ξ)) _ (ho hS)
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The vectors of the block run have a norm of at most `C₁ + H`, for `α² = (C₁ + H)/C₁` and `β² = (C₁ + H)/H`. -/
theorem norm_blockGrad_le {H : ℝ} (hC₁ : 0 < C₁) (hH0 : 0 < H) (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (u : E) (t : ℕ) (i : ι)
    (U : Fin t → WithLp 2 (E × E)) : ‖blockGrad C₁ (√((C₁ + H) / C₁)) (√((C₁ + H) / H)) u G t i U‖ ≤ C₁ + H := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [blockGrad, WithLp.prod_norm_sq_eq_of_L2]
  change ‖√((C₁ + H) / C₁) • clipped C₁ G t i _‖ ^ 2 + ‖√((C₁ + H) / H) • residual C₁ G t i _‖ ^ 2 ≤ _
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have h1 : ‖clipped C₁ G t i (outputs (√((C₁ + H) / C₁)) (√((C₁ + H) / H)) u t U)‖ ≤ C₁ := norm_clip_le hC₁.le _
  calc _ ≤ (C₁ + H) / C₁ * C₁ ^ 2 + (C₁ + H) / H * H ^ 2 := by
        gcongr
        exact hH _ _ _
    _ = _ := by field_simp

/-- **Below the threshold, transfer from DP-SGD with the clip norm `C₁ + H`.** The record `i₀` is exchanged, all raw residuals have a norm of at
most `H`, and `#b_t H ≤ B C₂` for each batch. The hypothesis `hacc` says: for the same law of the batches, the same divisor `B`, the same `σ` and the same number `T` of steps, all pairs of
DP-SGD runs in `E × E` that differ in the record `i₀`, with vectors of norm at most `C₁ + H` that depend measurably on the history, have a divergence of at most `δ` at this `ε` and in this order. The dimension is doubled. -/
theorem mixedRun_le_of_dpsgd (π : Measure C) [SFinite π] (b : C → ℕ → Finset ι) {σ : ℝ≥0} (hB : 0 < B) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) {H : ℝ}
    (hH0 : 0 < H) {i₀ : ι} (hG : EqOff i₀ G G') (hm : ∀ t i, Measurable (G t i)) (hm' : ∀ t i, Measurable (G' t i))
    (hH : ∀ t i h, ‖residual C₁ G t i h‖ ≤ H) (hH' : ∀ t i h, ‖residual C₁ G' t i h‖ ≤ H) (hb : ∀ c t, (#(b c t) : ℝ) * H ≤ B * C₂)
    (T : ℕ) (ε : ℝ) {δ : ℝ≥0∞}
    (hacc : ∀ (Ψ Ψ' : ∀ t : ℕ, ι → (Fin t → WithLp 2 (E × E)) → WithLp 2 (E × E)) (hΨ : ∀ t i, Measurable (Ψ t i))
      (hΨ' : ∀ t i, Measurable (Ψ' t i)), EqOff i₀ Ψ Ψ' → (∀ t i U, ‖Ψ t i U‖ ≤ C₁ + H) → (∀ t i U, ‖Ψ' t i U‖ ≤ C₁ + H) →
        hockeyStick ε (π.bind fun c => dpsgdRun σ B (b c) hΨ T) (π.bind fun c => dpsgdRun σ B (b c) hΨ' T) ≤ δ) :
    hockeyStick ε (mixedRun π b σ B C₁ C₂ hm T) (mixedRun π b σ B C₁ C₂ hm' T) ≤ δ := by
  have hα : √((C₁ + H) / C₁) ≠ 0 := by positivity
  have hβ : √((C₁ + H) / H) ≠ 0 := by positivity
  refine mixedRun_le_of_block π b hα hβ ?_ hB hC₂ hm hm' hH hH' hb T ε fun ξ => hacc _ _ _ _ (fun t i hi => ?_)
    (norm_blockGrad_le hC₁ hH0 hH _) (norm_blockGrad_le hC₁ hH0 hH' _)
  · rw [inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
    ring
  · funext U
    simp only [blockGrad, clipped, residual, hG t i hi]

end Block

/-! ### The link to the steps of Algorithm 2 -/

section Link

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The model `x^t` as a function of the released values: `x₀ - ∑_{s<t} η_s y_s`. -/
noncomputable def modelOf (η : ℕ → ℝ) (x₀ : E) (t : ℕ) (h : Fin t → E) : E := x₀ - ∑ s : Fin t, η s • h s

/-- **`state` and `value` are the quantities of Algorithm 2.** Take the run `efRun` with the gradients `g`, the step sizes `η`, the batches `b` and the
noises `w`. Let `y_t = v^t + w^t` be its released values. Then the error state is `state` and the visible part is `value` at the history `y`,
for the gradients `g_{t,i} (x^t)` with the model `x^t` from `modelOf`. -/
theorem efRun_eq (B : ℕ) (C₁ C₂ : ℝ) (g : ℕ → ι → E → E) (η : ℕ → ℝ) (x₀ : E) (b : ℕ → Finset ι) (w : ℕ → E) (t : ℕ) :
    let y : ℕ → E := fun s => visibleAt B C₁ C₂ g η x₀ b w s + w s
    let G : ∀ t : ℕ, ι → (Fin t → E) → E := fun t i h => g t i (modelOf η x₀ t h)
    (efRun B C₁ C₂ g η x₀ b w t).x = modelOf η x₀ t (fun s => y s) ∧
      (efRun B C₁ C₂ g η x₀ b w t).e = state B C₁ C₂ b G t (fun s => y s) ∧
      visibleAt B C₁ C₂ g η x₀ b w t = value B C₁ C₂ b G t fun s => y s := by
  intro y G
  have h : (efRun B C₁ C₂ g η x₀ b w t).x = modelOf η x₀ t (fun s => y s) ∧
      (efRun B C₁ C₂ g η x₀ b w t).e = state B C₁ C₂ b G t (fun s => y s) := by
    induction t with
    | zero => exact ⟨by simp [efRun, modelOf], rfl⟩
    | succ t ih =>
      constructor
      · have e : modelOf η x₀ (t + 1) (fun s => y s) = modelOf η x₀ t (fun s => y s) - η t • y t := by
          simp only [modelOf, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
          abel
        rw [e, ← ih.1]
        rfl
      · rw [state_succ_path, batchMean_residual, ← ih.2]
        simp only [efRun, efStep, visiblePart, batchMean, clipped, G, ← ih.1]
        abel
  refine ⟨h.1, h.2, ?_⟩
  rw [value_eq, ← h.2]
  simp only [visibleAt, visiblePart, batchMean, clipped, G, ← h.1]

end Link

/-! ### Above the threshold: fill, store, drain, release -/

section Phases

/-- A raw gradient in dimension one with the residual `r`: `C₁ + r` for `r ≥ 0`, and `r - C₁` for `r < 0`. -/
noncomputable def withResidual (C₁ r : ℝ) : ℝ := if 0 ≤ r then C₁ + r else r - C₁

theorem clip_neg_real (C x : ℝ) : clip C (-x) = -clip C x := by simp [clip]

theorem clip_real_of_ge {C x : ℝ} (hC : 0 ≤ C) (hx : C ≤ x) : clip C x = C := by
  rw [clip_real_of_nonneg hC (hC.trans hx), min_eq_right hx]

/-- The clipped part of `withResidual C₁ r` is `C₁` or `-C₁`. -/
theorem clip_withResidual {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (r : ℝ) : clip C₁ (withResidual C₁ r) = if 0 ≤ r then C₁ else -C₁ := by
  unfold withResidual
  split_ifs with h
  · exact clip_real_of_ge hC₁ (by linarith)
  · rw [show r - C₁ = -(C₁ - r) by ring, clip_neg_real, clip_real_of_ge hC₁ (by linarith)]

/-- The residual of `withResidual C₁ r` is `r`. -/
theorem withResidual_sub_clip {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (r : ℝ) : withResidual C₁ r - clip C₁ (withResidual C₁ r) = r := by
  rw [clip_withResidual hC₁]
  unfold withResidual
  split_ifs <;> ring

variable {ι : Type*} [DecidableEq ι]

/-- **The gradients of the example.** They depend on the step, and not on the history. In the *fill* phase (`n` steps) each record has the
residual `f`. In the *store* phase (`M` steps) the record `i₀` has the residual `q` and each other record has the residual `p`. In the *drain* step
each record has the residual `z`. In the *release* step the gradients are `0`. -/
noncomputable def phaseGrad (C₁ : ℝ) (n M : ℕ) (f p z : ℝ) (i₀ : ι) (q : ℝ) (t : ℕ) (i : ι) (_ : Fin t → ℝ) : ℝ :=
  if t < n then withResidual C₁ f
  else if t < n + M then withResidual C₁ (if i = i₀ then q else p)
  else if t = n + M then withResidual C₁ z else 0

variable {B : ℕ} {C₁ C₂ : ℝ} {n M : ℕ} {f p z q : ℝ} {i₀ : ι} {b : ℕ → Finset ι}

/-- Two values of `q` give two data sets that differ only in the record `i₀`. -/
theorem phaseGrad_eqOff (C₁ : ℝ) (n M : ℕ) (f p z : ℝ) (i₀ : ι) (q q' : ℝ) :
    EqOff i₀ (phaseGrad C₁ n M f p z i₀ q) (phaseGrad C₁ n M f p z i₀ q') := fun t i hi => by
  funext h; simp [phaseGrad, hi]

theorem measurable_phaseGrad (C₁ : ℝ) (n M : ℕ) (f p z : ℝ) (i₀ : ι) (q : ℝ) (t : ℕ) (i : ι) :
    Measurable (phaseGrad C₁ n M f p z i₀ q t i) := measurable_const

/-- The residuals of the example. -/
theorem residual_phaseGrad (hC₁ : 0 ≤ C₁) (t : ℕ) (i : ι) (h : Fin t → ℝ) :
    residual C₁ (phaseGrad C₁ n M f p z i₀ q) t i h
      = if t < n then f else if t < n + M then (if i = i₀ then q else p) else if t = n + M then z else 0 := by
  unfold residual phaseGrad
  split_ifs <;> first | exact withResidual_sub_clip hC₁ _ | simp

/-- All residuals of the example have an absolute value of at most `H` if `f, p, q, z` have. -/
theorem norm_residual_phaseGrad_le (hC₁ : 0 ≤ C₁) {H : ℝ} (hf : |f| ≤ H) (hp : |p| ≤ H) (hq : |q| ≤ H) (hz : |z| ≤ H) (t : ℕ) (i : ι)
    (h : Fin t → ℝ) : ‖residual C₁ (phaseGrad C₁ n M f p z i₀ q) t i h‖ ≤ H := by
  rw [residual_phaseGrad hC₁, Real.norm_eq_abs]
  have := (abs_nonneg f).trans hf
  split_ifs <;> simp [*]

/-- The mean residual of a batch of `B` records. -/
private lemma mean_residual (hB : 0 < B) (hC₁ : 0 ≤ C₁) {t : ℕ} (hb : #(b t) = B) (h : Fin t → ℝ) :
    batchMean B b (residual C₁ (phaseGrad C₁ n M f p z i₀ q)) t h
      = if t < n then f else if t < n + M then p + (if i₀ ∈ b t then (q - p) / B else 0) else if t = n + M then z else 0 := by
  have hB' : (B : ℝ) ≠ 0 := by positivity
  simp only [batchMean, residual_phaseGrad hC₁, smul_eq_mul]
  split_ifs with h1 h2 h3 h4
  · rw [sum_const, hb, nsmul_eq_mul]; field_simp
  · have e : ∀ i, (if i = i₀ then q else p) = p + if i = i₀ then q - p else 0 := fun i => by split_ifs <;> ring
    simp only [e]
    rw [sum_raw, hb, ite_eq_left h3]; field_simp
  · have e : ∀ i, (if i = i₀ then q else p) = p + if i = i₀ then q - p else 0 := fun i => by split_ifs <;> ring
    simp only [e]
    rw [sum_raw, hb, ite_eq_right h3]; field_simp; ring
  · rw [sum_const, hb, nsmul_eq_mul]; field_simp
  · simp

/-- The number of participations of `i₀` in the first `j` steps of the store phase. -/
def stored (i₀ : ι) (b : ℕ → Finset ι) (n j : ℕ) : ℕ := ErrorFeedback.participations i₀ (fun s => b (n + s)) j

theorem stored_le (i₀ : ι) (b : ℕ → Finset ι) (n j : ℕ) : stored i₀ b n j ≤ j := by
  simpa [stored, ErrorFeedback.participations] using card_filter_le (range j) fun s => i₀ ∈ b (n + s)

theorem stored_mono (i₀ : ι) (b : ℕ → Finset ι) (n : ℕ) {j k : ℕ} (h : j ≤ k) : stored i₀ b n j ≤ stored i₀ b n k := by
  unfold stored ErrorFeedback.participations; gcongr

/-- **After the fill phase.** The residual `C₂ + a` with `a ≥ 0` in each step gives the state `C₂ + t a` after `t ≥ 1` steps. -/
theorem state_fill (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {a : ℝ} (ha : 0 ≤ a) (hb : ∀ t ≤ n + M, #(b t) = B) {t : ℕ} (ht : t + 1 ≤ n)
    (h : Fin (t + 1) → ℝ) : state B C₁ C₂ b (phaseGrad C₁ n M (C₂ + a) p z i₀ q) (t + 1) h = C₂ + (t + 1) * a := by
  induction t with
  | zero =>
    rw [state_succ, mean_residual hB hC₁ (hb 0 (by omega)), ite_eq_left (by omega)]
    simp [state, errorState]
  | succ t ih =>
    rw [state_succ, mean_residual hB hC₁ (hb _ (by omega)), ite_eq_left (by omega), ih (by omega), clip_real_of_ge hC₂ (by nlinarith)]
    push_cast
    ring

/-- **In the store phase.** After `j` steps the state is `C₂ + n a + j (p - C₂) + k_j (q - p) / B`, with `k_j` the number of participations of `i₀` in
these steps. The hypothesis `hstay` says that the state stays at least `C₂`. -/
theorem state_store (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (hb : ∀ t ≤ n + M, #(b t) = B)
    (hstay : ∀ j ≤ M, 0 ≤ n * a + j * (p - C₂) + stored i₀ b n j * ((q - p) / B)) {j : ℕ} (hj : j ≤ M) (h : Fin (n + j) → ℝ) :
    state B C₁ C₂ b (phaseGrad C₁ n M (C₂ + a) p z i₀ q) (n + j) h
      = C₂ + n * a + j * (p - C₂) + stored i₀ b n j * ((q - p) / B) := by
  induction j with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := state_fill (i₀ := i₀) (p := p) (z := z) (q := q) hB hC₁ hC₂ ha hb (t := m) le_rfl h
    refine h1.trans ?_
    simp [stored, ErrorFeedback.participations]
  | succ j ih =>
    have h1 := hstay j (by omega)
    have h2 := state_succ (B := B) (C₁ := C₁) (C₂ := C₂) (b := b) (G := phaseGrad C₁ n M (C₂ + a) p z i₀ q) (n + j) h
    refine h2.trans ?_
    rw [mean_residual hB hC₁ (hb _ (by omega)), ite_eq_right (by omega), ite_eq_left (by omega), ih (by omega),
      clip_real_of_ge hC₂ (by linarith)]
    have h3 : stored i₀ b n (j + 1) = stored i₀ b n j + if i₀ ∈ b (n + j) then 1 else 0 := participations_succ _ _ _
    rw [h3]
    split_ifs <;> push_cast <;> ring

/-- **After the drain step** the state is `n a + M (p - C₂) + z + k (q - p) / B`, with `k` the number of participations in the store phase. -/
theorem state_drain (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (hb : ∀ t ≤ n + M, #(b t) = B)
    (hstay : ∀ j ≤ M, 0 ≤ n * a + j * (p - C₂) + stored i₀ b n j * ((q - p) / B)) (h : Fin (n + M + 1) → ℝ) :
    state B C₁ C₂ b (phaseGrad C₁ n M (C₂ + a) p z i₀ q) (n + M + 1) h
      = n * a + M * (p - C₂) + z + stored i₀ b n M * ((q - p) / B) := by
  have h1 := hstay M le_rfl
  rw [state_succ, mean_residual hB hC₁ (hb _ le_rfl), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    state_store hB hC₁ hC₂ hn ha hb hstay le_rfl, clip_real_of_ge hC₂ (by linarith)]
  ring

/-- **The last output** is the clipped state, because the gradients of the last step are `0`. -/
theorem value_release (h : Fin (n + M + 1) → ℝ) :
    value B C₁ C₂ b (phaseGrad C₁ n M f p z i₀ q) (n + M + 1) h
      = clip C₂ (state B C₁ C₂ b (phaseGrad C₁ n M f p z i₀ q) (n + M + 1) h) := by
  rw [value_eq]
  have e : batchMean B b (clipped C₁ (phaseGrad C₁ n M f p z i₀ q)) (n + M + 1) h = 0 := by
    have : ∀ i, phaseGrad C₁ n M f p z i₀ q (n + M + 1) i h = 0 := fun i => by
      unfold phaseGrad
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [batchMean, clipped, this]
  rw [e, zero_add]

/-- **The released part of the state before the last step** is `0` in step `0`, and `C₂` in the steps `1, …, n + M`. It does not depend on `q`. -/
theorem clip_state_eq (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (hb : ∀ t ≤ n + M, #(b t) = B)
    (hstay : ∀ j ≤ M, 0 ≤ n * a + j * (p - C₂) + stored i₀ b n j * ((q - p) / B)) {t : ℕ} (ht : t ≤ n + M) (h : Fin t → ℝ) :
    clip C₂ (state B C₁ C₂ b (phaseGrad C₁ n M (C₂ + a) p z i₀ q) t h) = if t = 0 then 0 else C₂ := by
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · simp [state, errorState]
  rw [ite_eq_right h0.ne']
  rcases le_total t n with h1 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    rw [state_fill hB hC₁ hC₂ ha hb h1]
    exact clip_real_of_ge hC₂ (by nlinarith)
  · obtain ⟨j, rfl⟩ : ∃ j, t = n + j := ⟨t - n, by omega⟩
    have := hstay j (by omega)
    rw [state_store hB hC₁ hC₂ hn ha hb hstay (by omega)]
    exact clip_real_of_ge hC₂ (by linarith)

/-- **The difference of the released values before the last step** is only the difference of the clipped gradients of `i₀` in the store phase. -/
theorem value_sub_before (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (hb : ∀ t ≤ n + M, #(b t) = B)
    (hstay : ∀ j ≤ M, 0 ≤ n * a + j * (p - C₂) + stored i₀ b n j * ((q - p) / B))
    (hstay' : ∀ j ≤ M, 0 ≤ (n * a + j * (p - C₂) : ℝ)) {t : ℕ} (ht : t ≤ n + M) (h : Fin t → ℝ) :
    value B C₁ C₂ b (phaseGrad C₁ n M (C₂ + a) p z i₀ q) t h - value B C₁ C₂ b (phaseGrad C₁ n M (C₂ + a) p z i₀ p) t h
      = if n ≤ t ∧ t < n + M ∧ i₀ ∈ b t then (clip C₁ (withResidual C₁ q) - clip C₁ (withResidual C₁ p)) / B else 0 := by
  rw [value_eq, value_eq, clip_state_eq hB hC₁ hC₂ hn ha hb hstay ht,
    clip_state_eq hB hC₁ hC₂ hn ha hb (fun j hj => by simpa using hstay' j hj) ht, add_sub_add_right_eq_sub,
    batchMean_sub ((phaseGrad_eqOff C₁ n M (C₂ + a) p z i₀ q p).clipped C₁)]
  by_cases h1 : i₀ ∈ b t
  · by_cases h2 : t < n
    · simp [clipped, phaseGrad, h1, h2]
    · by_cases h3 : t < n + M
      · simp only [clipped, phaseGrad, h1, h2, h3, ite_true, ite_false, not_lt.1 h2, and_self, smul_eq_mul]
        ring
      · simp [clipped, phaseGrad, h1, h2, h3]
  · simp [h1]

end Phases

section Examples

variable {ι : Type*} [DecidableEq ι] {B : ℕ} {C₁ C₂ H : ℝ} {n M : ℕ} {i₀ : ι} {b : ℕ → Finset ι}

/-! ### The store with opposite signs -/

/-- **The example with opposite residuals.** Fill: `n` steps with the residual `C₂ + H/n`. Store: `M` steps with the residual `C₂` for the ordinary records and
`q` for the record `i₀`. Drain: the residual `-H`. Release: the gradient `0`. The ordinary data set has `q = C₂`, the special one has `q = -H`. -/
noncomputable def oppositeGrad (C₁ C₂ H : ℝ) (n M : ℕ) (i₀ : ι) (q : ℝ) : ∀ t : ℕ, ι → (Fin t → ℝ) → ℝ :=
  phaseGrad C₁ n M (C₂ + H / n) C₂ (-H) i₀ q

theorem measurable_oppositeGrad (C₁ C₂ H : ℝ) (n M : ℕ) (i₀ : ι) (q : ℝ) (t : ℕ) (i : ι) :
    Measurable (oppositeGrad C₁ C₂ H n M i₀ q t i) := measurable_const

/-- All residuals of the two data sets have an absolute value of at most `H`. The fill phase needs `H ≤ n (H - C₂)`. -/
theorem oppositeGrad_residual_le (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : C₂ < H) (hn : 0 < n) (hfill : H ≤ n * (H - C₂)) {q : ℝ} (hq : |q| ≤ H)
    (t : ℕ) (i : ι) (h : Fin t → ℝ) : ‖residual C₁ (oppositeGrad C₁ C₂ H n M i₀ q) t i h‖ ≤ H := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH0 : 0 < H := hC₂.trans_lt hH
  have h1 : H / n ≤ H - C₂ := by rw [div_le_iff₀ hn']; linarith
  refine norm_residual_phaseGrad_le hC₁ ?_ ?_ hq ?_ t i h
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg hC₂]; exact hH.le
  · rw [abs_neg, abs_of_pos hH0]

private lemma opposite_stay (hB : 0 < B) (hC₂ : 0 ≤ C₂) (hH : C₂ < H) (hn : 0 < n) (hk : stored i₀ b n M * (H + C₂) ≤ B * H) :
    ∀ j ≤ M, 0 ≤ n * (H / n) + j * (C₂ - C₂) + stored i₀ b n j * ((-H - C₂) / B) := by
  intro j hj
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : (stored i₀ b n j : ℝ) ≤ stored i₀ b n M := by exact_mod_cast stored_mono i₀ b n hj
  have h2 : (stored i₀ b n j : ℝ) * (H + C₂) / B ≤ H := by
    rw [div_le_iff₀ hB']
    calc _ ≤ (stored i₀ b n M : ℝ) * (H + C₂) := by gcongr; linarith
      _ ≤ _ := by linarith
  have e : n * (H / n) + j * (C₂ - C₂) + stored i₀ b n j * ((-H - C₂) / B) = H - stored i₀ b n j * (H + C₂) / B := by
    field_simp; ring
  rw [e]; linarith

private lemma opposite_stay' (hC₂ : 0 ≤ C₂) (hH : C₂ < H) (hn : 0 < n) : ∀ j ≤ M, 0 ≤ (n * (H / n) + j * (C₂ - C₂) : ℝ) := by
  intro j _
  have := hC₂.trans hH.le
  simp only [sub_self, mul_zero, add_zero]
  positivity

/-- **The identity for the opposite store.** `H > C₂ ≥ 0`, `C₁ ≥ 0`, `n ≥ 1`, the batches of the steps before the release have `B ≥ 1` records, and the record `i₀` is in `k` batches
of the store phase with `k (H + C₂) ≤ B H`. The run has `n + M + 2` steps. For each history: before the last step the released parts of the two
states are equal, and the released values differ only by the clipped gradient of `i₀`: `-2 C₁ / B` in each participation of the store phase. After the drain step the
state is `0` in the ordinary run and `-k (H + C₂) / B` in the special run. The last released values are `0` and `-min (k (H + C₂) / B) C₂`. The condition `H ≤ n (H - C₂)` is needed only for the bound `H` on the
residuals (`oppositeGrad_residual_le`). -/
theorem opposite_identity (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : C₂ < H) (hn : 0 < n) (hb : ∀ t ≤ n + M, #(b t) = B)
    (hk : stored i₀ b n M * (H + C₂) ≤ B * H) :
    (∀ t ≤ n + M, ∀ h : Fin t → ℝ, clip C₂ (state B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ (-H)) t h)
        = clip C₂ (state B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ C₂) t h)) ∧
      (∀ t ≤ n + M, ∀ h : Fin t → ℝ, value B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ (-H)) t h - value B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ C₂) t h
        = if n ≤ t ∧ t < n + M ∧ i₀ ∈ b t then -(2 * C₁) / B else 0) ∧
      ∀ h : Fin (n + M + 1) → ℝ,
        state B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ C₂) (n + M + 1) h = 0 ∧
        state B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ (-H)) (n + M + 1) h = -(stored i₀ b n M * (H + C₂) / B) ∧
        value B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ C₂) (n + M + 1) h = 0 ∧
        value B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ (-H)) (n + M + 1) h = -min (stored i₀ b n M * (H + C₂) / B) C₂ := by
  have hH0 : 0 < H := hC₂.trans_lt hH
  have ha : 0 ≤ H / n := by positivity
  have hs := opposite_stay hB hC₂ hH hn hk
  have hs' := opposite_stay' (M := M) hC₂ hH hn
  have hs0 : ∀ j ≤ M, 0 ≤ n * (H / n) + j * (C₂ - C₂) + stored i₀ b n j * ((C₂ - C₂) / B) := fun j hj => by simpa using hs' j hj
  refine ⟨fun t ht h => ?_, fun t ht h => ?_, fun h => ?_⟩
  · exact (clip_state_eq hB hC₁ hC₂ hn ha hb hs ht h).trans (clip_state_eq hB hC₁ hC₂ hn ha hb hs0 ht h).symm
  · have hneg : ¬(0 : ℝ) ≤ -H := by linarith
    refine (value_sub_before hB hC₁ hC₂ hn ha hb hs hs' ht h).trans ?_
    rw [clip_withResidual hC₁, clip_withResidual hC₁, ite_eq_right hneg, ite_eq_left hC₂]
    congr 1
    ring
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    have e1 : state B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ C₂) (n + M + 1) h = 0 := by
      refine (state_drain hB hC₁ hC₂ hn ha hb hs0 h).trans ?_
      field_simp; ring
    have e2 : state B C₁ C₂ b (oppositeGrad C₁ C₂ H n M i₀ (-H)) (n + M + 1) h = -(stored i₀ b n M * (H + C₂) / B) := by
      refine (state_drain hB hC₁ hC₂ hn ha hb hs h).trans ?_
      field_simp; ring
    refine ⟨e1, e2, ?_, ?_⟩
    · refine (value_release h).trans ?_
      rw [show state B C₁ C₂ b (phaseGrad C₁ n M (C₂ + H / n) C₂ (-H) i₀ C₂) (n + M + 1) h = 0 from e1, clip_zero]
    · refine (value_release h).trans ?_
      rw [show state B C₁ C₂ b (phaseGrad C₁ n M (C₂ + H / n) C₂ (-H) i₀ (-H)) (n + M + 1) h = _ from e2, clip_neg_real,
        clip_real_of_nonneg hC₂ (by positivity)]

/-! ### The silent store -/

/-- **The example with a silent store.** Fill: `n` steps with the residual `C₂ + M C₂ / n`. Store: `M` steps with the residual `0` for the ordinary
records and `q` for the record `i₀`. Drain: the residual `0`. Release: the gradient `0`. The ordinary data set has `q = 0`, the special one has
`q = H`. In all steps before the last one all clipped gradients are `C₁`. -/
noncomputable def silentGrad (C₁ C₂ : ℝ) (n M : ℕ) (i₀ : ι) (q : ℝ) : ∀ t : ℕ, ι → (Fin t → ℝ) → ℝ :=
  phaseGrad C₁ n M (C₂ + M * C₂ / n) 0 0 i₀ q

theorem measurable_silentGrad (C₁ C₂ : ℝ) (n M : ℕ) (i₀ : ι) (q : ℝ) (t : ℕ) (i : ι) :
    Measurable (silentGrad C₁ C₂ n M i₀ q t i) := measurable_const

/-- All residuals of the two data sets have an absolute value of at most `H`. The fill phase needs `M C₂ ≤ n (H - C₂)`. -/
theorem silentGrad_residual_le (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : C₂ < H) (hn : 0 < n) (hfill : M * C₂ ≤ n * (H - C₂)) {q : ℝ} (hq : |q| ≤ H)
    (t : ℕ) (i : ι) (h : Fin t → ℝ) : ‖residual C₁ (silentGrad C₁ C₂ n M i₀ q) t i h‖ ≤ H := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH0 : 0 < H := hC₂.trans_lt hH
  have h1 : M * C₂ / n ≤ H - C₂ := by rw [div_le_iff₀ hn']; linarith
  refine norm_residual_phaseGrad_le hC₁ ?_ (by simpa using hH0.le) hq (by simpa using hH0.le) t i h
  rw [abs_of_nonneg (by positivity)]; linarith

private lemma silent_stay (hC₂ : 0 ≤ C₂) (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) :
    ∀ j ≤ M, 0 ≤ n * (M * C₂ / n) + j * (0 - C₂) + stored i₀ b n j * ((q - 0) / B) := by
  intro j hj
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : (j : ℝ) ≤ M := by exact_mod_cast hj
  have h2 : 0 ≤ (stored i₀ b n j : ℝ) * ((q - 0) / B) := by rw [sub_zero]; positivity
  have e : n * (M * C₂ / n) + j * (0 - C₂) = (M - j) * C₂ := by field_simp; ring
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hC₂]

/-- **The identity for the silent store.** `C₁ ≥ 0`, `C₂ ≥ 0`, `H ≥ 0`, `n ≥ 1`, and the batches of the steps before the release have `B` records. The run has `n + M + 2` steps. For each
history: *all* released values before the last step are equal in the two runs. After the drain step the state is `0` in the ordinary run and `k H / B`
in the special run, where `k` is the number of participations of `i₀` in the store phase. The last released values are `0` and `min (k H / B) C₂`. -/
theorem silent_identity (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : 0 ≤ H) (hn : 0 < n) (hb : ∀ t ≤ n + M, #(b t) = B) :
    (∀ t ≤ n + M, ∀ h : Fin t → ℝ, value B C₁ C₂ b (silentGrad C₁ C₂ n M i₀ H) t h = value B C₁ C₂ b (silentGrad C₁ C₂ n M i₀ 0) t h) ∧
      ∀ h : Fin (n + M + 1) → ℝ,
        state B C₁ C₂ b (silentGrad C₁ C₂ n M i₀ 0) (n + M + 1) h = 0 ∧
        state B C₁ C₂ b (silentGrad C₁ C₂ n M i₀ H) (n + M + 1) h = stored i₀ b n M * H / B ∧
        value B C₁ C₂ b (silentGrad C₁ C₂ n M i₀ 0) (n + M + 1) h = 0 ∧
        value B C₁ C₂ b (silentGrad C₁ C₂ n M i₀ H) (n + M + 1) h = min (stored i₀ b n M * H / B) C₂ := by
  have ha : 0 ≤ M * C₂ / n := by positivity
  have hs := silent_stay (i₀ := i₀) (b := b) (B := B) (M := M) hC₂ hn hH
  have hs0 := silent_stay (i₀ := i₀) (b := b) (B := B) (M := M) hC₂ hn le_rfl
  refine ⟨fun t ht h => sub_eq_zero.1 ?_, fun h => ?_⟩
  · refine (value_sub_before hB hC₁ hC₂ hn ha hb hs (fun j hj => by simpa using hs0 j hj) ht h).trans ?_
    rw [clip_withResidual hC₁, clip_withResidual hC₁, ite_eq_left hH, ite_eq_left le_rfl]
    simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    have e1 : state B C₁ C₂ b (silentGrad C₁ C₂ n M i₀ 0) (n + M + 1) h = 0 := by
      refine (state_drain hB hC₁ hC₂ hn ha hb hs0 h).trans ?_
      field_simp; ring
    have e2 : state B C₁ C₂ b (silentGrad C₁ C₂ n M i₀ H) (n + M + 1) h = stored i₀ b n M * H / B := by
      refine (state_drain hB hC₁ hC₂ hn ha hb hs h).trans ?_
      field_simp; ring
    refine ⟨e1, e2, ?_, ?_⟩
    · refine (value_release h).trans ?_
      rw [show state B C₁ C₂ b (phaseGrad C₁ n M (C₂ + M * C₂ / n) 0 0 i₀ 0) (n + M + 1) h = 0 from e1, clip_zero]
    · refine (value_release h).trans ?_
      rw [show state B C₁ C₂ b (phaseGrad C₁ n M (C₂ + M * C₂ / n) 0 0 i₀ H) (n + M + 1) h = _ from e2,
        clip_real_of_nonneg hC₂ (by positivity)]

/-- **Each `H > C₂ > 0` permits a store.** For each `H > C₂ ≥ 0`, each `C₁ ≥ 0`, each divisor `B ≥ 1` and each number `M` of store steps there are a number `n ≥ 1` of fill steps and two families of gradients
in dimension one with these properties. They differ only in the record `i₀`. All raw residuals have an absolute value of at most `H`. For all batches of `B` records and each history, the released values
of the first `n + M + 1` steps are equal. In the last step, the released values differ by `min (k H / B) C₂`, with `k` the number of participations of `i₀` in the steps `n, …, n + M - 1`. (For `C₂ = 0` the statement is true, but the difference is `0`.) -/
theorem exists_silent_store (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : C₂ < H) (M : ℕ) (i₀ : ι) :
    ∃ n : ℕ, 0 < n ∧ ∃ G G' : ∀ t : ℕ, ι → (Fin t → ℝ) → ℝ, EqOff i₀ G G' ∧ (∀ t i h, ‖residual C₁ G t i h‖ ≤ H) ∧
      (∀ t i h, ‖residual C₁ G' t i h‖ ≤ H) ∧ ∀ b : ℕ → Finset ι, (∀ t, #(b t) = B) →
        (∀ t < n + M + 1, ∀ h : Fin t → ℝ, value B C₁ C₂ b G t h = value B C₁ C₂ b G' t h) ∧
        ∀ h : Fin (n + M + 1) → ℝ,
          value B C₁ C₂ b G (n + M + 1) h - value B C₁ C₂ b G' (n + M + 1) h = min (stored i₀ b n M * H / B) C₂ := by
  obtain ⟨m, hm⟩ := exists_nat_ge (M * C₂ / (H - C₂))
  have hd : 0 < H - C₂ := sub_pos.2 hH
  have hfill : M * C₂ ≤ (m + 1 : ℕ) * (H - C₂) := by
    rw [div_le_iff₀ hd] at hm
    push_cast
    linarith
  have hH0 : 0 ≤ H := hC₂.trans hH.le
  refine ⟨m + 1, m.succ_pos, silentGrad C₁ C₂ (m + 1) M i₀ H, silentGrad C₁ C₂ (m + 1) M i₀ 0, phaseGrad_eqOff _ _ _ _ _ _ _ _ _,
    silentGrad_residual_le hC₁ hC₂ hH m.succ_pos hfill (abs_of_nonneg hH0).le,
    silentGrad_residual_le hC₁ hC₂ hH m.succ_pos hfill (by simpa using hH0), fun b hb => ?_⟩
  have h1 := silent_identity (i₀ := i₀) (n := m + 1) (M := M) hB hC₁ hC₂ hH0 m.succ_pos fun t _ => hb t
  refine ⟨fun t ht h => h1.1 t (by omega) h, fun h => ?_⟩
  rw [(h1.2 h).2.2.1, (h1.2 h).2.2.2, sub_zero]

end Examples

/-! ### The law of the last output -/

section LastLaw

/-- **The mixture of the last step**: `∑_k P(K = k) N(φ k, σ²)` with `K ~ Bin(M, B/N)`. -/
noncomputable def countMixture (σ : ℝ≥0) (M B N : ℕ) (φ : ℕ → ℝ) : Measure ℝ :=
  ∑ k ∈ range (M + 1), ENNReal.ofReal (binWeight M B N k) • gaussianReal (φ k) (σ ^ 2)

variable {ι : Type*} {B : ℕ} {C₁ C₂ : ℝ} {G : ∀ t : ℕ, ι → (Fin t → ℝ) → ℝ}

/-- If the released value of the last step does not depend on the history, the last output is Gaussian. -/
theorem run_last (σ : ℝ≥0) (b : ℕ → Finset ι) (hG : ∀ t i, Measurable (G t i)) (T : ℕ) {v : ℝ} (hv : ∀ h, value B C₁ C₂ b G T h = v) :
    (run σ B C₁ C₂ b hG (T + 1)).map (fun y => y (Fin.last T)) = gaussianReal v (σ ^ 2) := by
  have hstd : stdGaussian ℝ = gaussianReal 0 1 := by
    have h := isoGaussian_map_inner (E := ℝ) 1 (e := 1) (by simp)
    simpa [isoGaussian] using h
  have hk : ∀ h : Fin T → ℝ, (stdGaussian ℝ).map (fun z => value B C₁ C₂ b G T h + (σ : ℝ) • z) = gaussianReal v (σ ^ 2) := by
    intro h
    rw [hv]
    have h1 : (fun z : ℝ => v + (σ : ℝ) • z) = (fun y => v + y) ∘ fun z => (σ : ℝ) * z := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hstd, gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp
  unfold run errorFeedbackRun meanRun adaptiveRun
  rw [Measure.map_map (measurable_pi_apply _) measurable_snoc]
  have e : (fun y : Fin (T + 1) → ℝ => y (Fin.last T)) ∘ (fun p : (Fin T → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (T + 1) → ℝ)) = Prod.snd := by
    funext p; simp
  rw [e]
  ext S hS
  rw [Measure.map_apply measurable_snd hS, Measure.compProd_apply (measurable_snd hS)]
  have h2 : ∀ h : Fin T → ℝ, (meanKernel σ (releasedMean C₂ (batchMean B b G) (batchMean B b (clipped C₁ G)) T)
      (measurable_releasedMean C₂ (measurable_batchMean B b hG) (measurable_batchMean B b (measurable_clipped C₁ hG)) T)) h
        (Prod.mk h ⁻¹' (Prod.snd ⁻¹' S)) = gaussianReal v (σ ^ 2) S := fun h => by rw [← hk h]; rfl
  simp only [h2, lintegral_const]
  have : IsProbabilityMeasure (adaptiveRun (fun t => meanKernel σ (releasedMean C₂ (batchMean B b G) (batchMean B b (clipped C₁ G)) t)
      (measurable_releasedMean C₂ (measurable_batchMean B b hG) (measurable_batchMean B b (measurable_clipped C₁ hG)) t)) T) :=
    adaptiveRun_isProbabilityMeasure _ T
  rw [measure_univ, mul_one]

/-- The last output with uniform batches, if the released value of the last step depends only on the number of participations of `i₀` in the `M` steps from step `n`. -/
theorem uniformRun_last {N : ℕ} {G : ∀ t : ℕ, Fin N → (Fin t → ℝ) → ℝ} (σ : ℝ≥0) (hB : 0 < B) (hBN : B ≤ N) (hG : ∀ t i, Measurable (G t i))
    (i₀ : Fin N) {n M T : ℕ} (hT : n + M ≤ T + 1) {φ : ℕ → ℝ}
    (hv : ∀ (c : Fin (T + 1) → Batch N B) h, value B C₁ C₂ (batchSeq (T + 1) c) G T h = φ (stored i₀ (batchSeq (T + 1) c) n M)) :
    (uniformRun σ B C₁ C₂ hG (T + 1)).map (fun y => y (Fin.last T)) = countMixture σ M B N φ := by
  have hl : Measurable fun y : Fin (T + 1) → ℝ => y (Fin.last T) := measurable_pi_apply _
  ext S hS
  rw [Measure.map_apply hl hS, uniformRun, mixedRun, Measure.bind_apply (hl hS) Measurable.of_discrete.aemeasurable]
  have h1 : ∀ c : Fin (T + 1) → Batch N B, run σ B C₁ C₂ (batchSeq (T + 1) c) hG (T + 1) ((fun y => y (Fin.last T)) ⁻¹' S)
      = gaussianReal (φ (stored i₀ (batchSeq (T + 1) c) n M)) (σ ^ 2) S := fun c => by
    rw [← run_last σ _ hG T (hv c), Measure.map_apply hl hS]
  simp only [h1]
  refine (lintegral_window hB hBN i₀ hT fun k => gaussianReal (φ k) (σ ^ 2) S).trans ?_
  simp [countMixture, Measure.finsetSum_apply]

/-- The weights of the binomial law have the sum `1`: a mixture of equal laws is this law. -/
theorem countMixture_const (σ : ℝ≥0) {M B N : ℕ} (hBN : B ≤ N) (x : ℝ) : countMixture σ M B N (fun _ => x) = gaussianReal x (σ ^ 2) := by
  have h : ∑ k ∈ range (M + 1), binWeight M B N k = 1 := by
    have := add_pow (B / N : ℝ) (1 - B / N) M
    rw [add_sub_cancel, one_pow] at this
    rw [this]
    exact sum_congr rfl fun k _ => by rw [binWeight]; ring
  have h0 : ∀ k ∈ range (M + 1), 0 ≤ binWeight M B N k := fun k _ => by
    have : (B / N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hBN) (by positivity)
    have := sub_nonneg.2 this
    unfold binWeight; positivity
  rw [countMixture, ← sum_smul, ← ENNReal.ofReal_sum_of_nonneg h0, h, ENNReal.ofReal_one, one_smul]

variable {N : ℕ} {H : ℝ}

theorem card_batchSeq {N B T : ℕ} (c : Fin T → Batch N B) {t : ℕ} (ht : t < T) : #(batchSeq T c t) = B := by
  rw [batchSeq, pad_of_lt _ _ ht]; exact (c _).2

/-- **The last output of the silent store.** With uniform batches of `B` of the `N` records, the output of step `n + M + 1` (the last of `n + M + 2` steps) has the law
`∑_k P(K = k) N(min (k H / B) C₂, σ²)` with `K ~ Bin(M, B/N)` in the special run, and `N(0, σ²)` in the ordinary run. -/
theorem silent_last_law (σ : ℝ≥0) (hB : 0 < B) (hBN : B ≤ N) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : 0 ≤ H) {n : ℕ} (hn : 0 < n) (M : ℕ) (i₀ : Fin N) :
    (uniformRun σ B C₁ C₂ (measurable_silentGrad C₁ C₂ n M i₀ H) (n + M + 1 + 1)).map
        (fun y => y (Fin.last _)) = countMixture σ M B N (fun k => min (k * H / B) C₂) ∧
      (uniformRun σ B C₁ C₂ (measurable_silentGrad C₁ C₂ n M i₀ 0) (n + M + 1 + 1)).map
        (fun y => y (Fin.last _)) = gaussianReal 0 (σ ^ 2) := by
  have h := fun c : Fin (n + M + 1 + 1) → Batch N B => silent_identity (i₀ := i₀) (n := n) (M := M) hB hC₁ hC₂ hH hn
    fun t ht => card_batchSeq c (t := t) (by omega)
  constructor
  · exact uniformRun_last σ hB hBN _ i₀ (n := n) (M := M) (by omega) fun c y => ((h c).2 y).2.2.2
  · rw [uniformRun_last σ hB hBN _ i₀ (n := n) (M := M) (φ := fun _ => 0) (by omega) fun c y => ((h c).2 y).2.2.1, countMixture_const σ hBN]

/-- **The last output of the opposite store.** If `H > C₂ ≥ 0`, `C₁ ≥ 0`, `n ≥ 1` and `M (H + C₂) ≤ B H`, the last output has the law `∑_k P(K = k) N(-min (k (H + C₂) / B) C₂, σ²)` with
`K ~ Bin(M, B/N)` in the special run, and `N(0, σ²)` in the ordinary run. -/
theorem opposite_last_law (σ : ℝ≥0) (hB : 0 < B) (hBN : B ≤ N) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : C₂ < H) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (hM : M * (H + C₂) ≤ B * H) (i₀ : Fin N) :
    (uniformRun σ B C₁ C₂ (measurable_oppositeGrad C₁ C₂ H n M i₀ (-H)) (n + M + 1 + 1)).map
        (fun y => y (Fin.last _)) = countMixture σ M B N (fun k => -min (k * (H + C₂) / B) C₂) ∧
      (uniformRun σ B C₁ C₂ (measurable_oppositeGrad C₁ C₂ H n M i₀ C₂) (n + M + 1 + 1)).map
        (fun y => y (Fin.last _)) = gaussianReal 0 (σ ^ 2) := by
  have h := fun c : Fin (n + M + 1 + 1) → Batch N B => opposite_identity (i₀ := i₀) (n := n) (M := M) hB hC₁ hC₂ hH hn
    (fun t ht => card_batchSeq c (t := t) (by omega)) (le_trans (by
      have : (stored i₀ (batchSeq (n + M + 1 + 1) c) n M : ℝ) ≤ M := by exact_mod_cast stored_le _ _ _ _
      gcongr; linarith) hM)
  constructor
  · exact uniformRun_last σ hB hBN _ i₀ (n := n) (M := M) (by omega) fun c y => ((h c).2.2 y).2.2.2
  · rw [uniformRun_last σ hB hBN _ i₀ (n := n) (M := M) (φ := fun _ => 0) (by omega) fun c y => ((h c).2.2 y).2.2.1, countMixture_const σ hBN]

/-- **A lower bound for the transcripts of the silent store**, in both orders and for each real `ε`. -/
theorem silent_hockeyStick_ge (σ : ℝ≥0) (hB : 0 < B) (hBN : B ≤ N) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : 0 ≤ H) {n : ℕ} (hn : 0 < n) (M : ℕ) (i₀ : Fin N)
    (ε : ℝ) :
    hockeyStick ε (countMixture σ M B N fun k => min (k * H / B) C₂) (gaussianReal 0 (σ ^ 2))
      ≤ hockeyStick ε (uniformRun σ B C₁ C₂ (measurable_silentGrad C₁ C₂ n M i₀ H) (n + M + 1 + 1))
          (uniformRun σ B C₁ C₂ (measurable_silentGrad C₁ C₂ n M i₀ 0) (n + M + 1 + 1)) ∧
    hockeyStick ε (gaussianReal 0 (σ ^ 2)) (countMixture σ M B N fun k => min (k * H / B) C₂)
      ≤ hockeyStick ε (uniformRun σ B C₁ C₂ (measurable_silentGrad C₁ C₂ n M i₀ 0) (n + M + 1 + 1))
          (uniformRun σ B C₁ C₂ (measurable_silentGrad C₁ C₂ n M i₀ H) (n + M + 1 + 1)) := by
  have h := silent_last_law σ hB hBN hC₁ hC₂ hH hn M i₀
  rw [← h.1, ← h.2]
  exact ⟨hockeyStick_map_le ε _ _ (measurable_pi_apply _), hockeyStick_map_le ε _ _ (measurable_pi_apply _)⟩

/-- **A lower bound for the transcripts of the opposite store**, in both orders and for each real `ε`. By the reflection `x ↦ -x` the mixture has positive
shifts here. -/
theorem opposite_hockeyStick_ge (σ : ℝ≥0) (hB : 0 < B) (hBN : B ≤ N) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : C₂ < H) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (hM : M * (H + C₂) ≤ B * H) (i₀ : Fin N) (ε : ℝ) :
    hockeyStick ε (countMixture σ M B N fun k => min (k * (H + C₂) / B) C₂) (gaussianReal 0 (σ ^ 2))
      ≤ hockeyStick ε (uniformRun σ B C₁ C₂ (measurable_oppositeGrad C₁ C₂ H n M i₀ (-H)) (n + M + 1 + 1))
          (uniformRun σ B C₁ C₂ (measurable_oppositeGrad C₁ C₂ H n M i₀ C₂) (n + M + 1 + 1)) ∧
    hockeyStick ε (gaussianReal 0 (σ ^ 2)) (countMixture σ M B N fun k => min (k * (H + C₂) / B) C₂)
      ≤ hockeyStick ε (uniformRun σ B C₁ C₂ (measurable_oppositeGrad C₁ C₂ H n M i₀ C₂) (n + M + 1 + 1))
          (uniformRun σ B C₁ C₂ (measurable_oppositeGrad C₁ C₂ H n M i₀ (-H)) (n + M + 1 + 1)) := by
  have h := opposite_last_law σ hB hBN hC₁ hC₂ hH hn hM i₀
  have e1 : countMixture σ M B N (fun k => min (k * (H + C₂) / B) C₂)
      = (countMixture σ M B N fun k => -min (k * (H + C₂) / B) C₂).map fun x => -x := by
    ext S hS
    rw [Measure.map_apply measurable_neg hS]
    simp only [countMixture, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [← Measure.map_apply measurable_neg hS, gaussianReal_map_neg, neg_neg]
  have e2 : gaussianReal 0 (σ ^ 2) = (gaussianReal 0 (σ ^ 2)).map fun x => -x := by rw [gaussianReal_map_neg, neg_zero]
  rw [e1, e2, ← h.1, ← h.2]
  exact ⟨(hockeyStick_map_le ε _ _ measurable_neg).trans (hockeyStick_map_le ε _ _ (measurable_pi_apply _)),
    (hockeyStick_map_le ε _ _ measurable_neg).trans (hockeyStick_map_le ε _ _ (measurable_pi_apply _))⟩

end LastLaw

/-! ### The noise that is needed -/

section Noise

/-- The tail of a shifted Gaussian law: `P(N(m, v) ≥ a) ≥ exp ((m a - m²/2) / v) P(N(0, v) ≥ a)` for `m ≥ 0`. -/
theorem gaussian_Ici_tilt {v : ℝ≥0} (hv : v ≠ 0) {m : ℝ} (hm : 0 ≤ m) (a : ℝ) :
    Real.exp ((m * a - m ^ 2 / 2) / v) * (gaussianReal 0 v).real (Set.Ici a) ≤ (gaussianReal m v).real (Set.Ici a) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h : ENNReal.ofReal (Real.exp ((m * a - m ^ 2 / 2) / v)) * gaussianReal 0 v (Set.Ici a) ≤ gaussianReal m v (Set.Ici a) := by
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ measurableSet_Ici,
      withDensity_apply _ measurableSet_Ici, ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    refine setLIntegral_mono (measurable_gaussianPDF _ _) fun x hx => ?_
    have hx : a ≤ x := hx
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have e : -(x - m) ^ 2 / (2 * v) - ((m * a - m ^ 2 / 2) / v + -(x - 0) ^ 2 / (2 * v)) = m * (x - a) / v := by field_simp; ring
    have : 0 ≤ m * (x - a) / v := div_nonneg (mul_nonneg hm (sub_nonneg.2 hx)) hv'.le
    linarith
  have h2 := ENNReal.toReal_mono (by finiteness) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2

/-- A lower bound for the Gaussian tail: `P(N(0, v) ≥ a) ≥ exp (-a²/v) / (2 √2)`. -/
theorem gaussian_Ici_ge {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    Real.exp (-(a ^ 2 / v)) / (2 * √2) ≤ (gaussianReal 0 v).real (Set.Ici a) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hv2 : v / 2 ≠ 0 := by positivity
  have h1 := gaussian_Ici_shift (-a) v 0
  rw [zero_sub, neg_neg] at h1
  have h : ENNReal.ofReal (Real.exp (-(a ^ 2 / v)) / √2) * gaussianReal 0 (v / 2) (Set.Ici 0) ≤ gaussianReal (-a) v (Set.Ici 0) := by
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv2, withDensity_apply _ measurableSet_Ici,
      withDensity_apply _ measurableSet_Ici, ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    refine setLIntegral_mono (measurable_gaussianPDF _ _) fun x _ => ?_
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, gaussianPDFReal]
    have e1 : √(2 * Real.pi * v) = √2 * √(2 * Real.pi * (v / 2 : ℝ≥0)) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
    have e2 : Real.exp (-(a ^ 2 / v)) / √2 * ((√(2 * Real.pi * (v / 2 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v / 2 : ℝ≥0))))
        = (√(2 * Real.pi * v))⁻¹ * Real.exp (-(a ^ 2 / v) + -(x - 0) ^ 2 / (2 * (v / 2 : ℝ≥0))) := by
      rw [e1, Real.exp_add, mul_inv]; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have e : -(x - -a) ^ 2 / (2 * v) - (-(a ^ 2 / v) + -(x - 0) ^ 2 / (2 * (v / 2 : ℝ≥0))) = (x - a) ^ 2 / (2 * v) := by
      push_cast; field_simp; ring
    have : 0 ≤ (x - a) ^ 2 / (2 * v) := by positivity
    linarith
  have h2 := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def, ← measureReal_def, gaussian_Ici_zero hv2, h1] at h2
  refine le_trans (le_of_eq ?_) h2
  field_simp

/-- An event of the mixture: if `φ k ≥ m₀` for all `k ≥ m`, then `P(K ≥ m) P(N(m₀, σ²) ≥ a)` is a lower bound. -/
theorem countMixture_Ici_ge (σ : ℝ≥0) {M B N : ℕ} (hBN : B ≤ N) {φ : ℕ → ℝ} {m : ℕ} {m₀ : ℝ} (hφ : ∀ k, m ≤ k → m₀ ≤ φ k) (a : ℝ) :
    Bin(M, rate N B hBN).real {k | m ≤ k} * (gaussianReal m₀ (σ ^ 2)).real (Set.Ici a) ≤ (countMixture σ M B N φ).real (Set.Ici a) := by
  have h0 : ∀ S, countMixture σ M B N φ S = ∫⁻ k, gaussianReal (φ k) (σ ^ 2) S ∂Bin(M, rate N B hBN) := by
    intro S
    rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure, countMixture, Measure.finsetSum_apply, Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply]
    rfl
  have h1 : ∀ k ∈ {k : ℕ | m ≤ k}, gaussianReal m₀ (σ ^ 2) (Set.Ici a) ≤ gaussianReal (φ k) (σ ^ 2) (Set.Ici a) := by
    intro k hk
    have e : ∀ s : ℝ, gaussianReal s (σ ^ 2) (Set.Ici a) = gaussianReal 0 (σ ^ 2) (Set.Ici (a - s)) := fun s => by
      have := gaussian_Ici_shift s (σ ^ 2) a
      rwa [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)] at this
    rw [e, e]
    exact measure_mono (Set.Ici_subset_Ici.2 (by linarith [hφ k hk]))
  have h2 : gaussianReal m₀ (σ ^ 2) (Set.Ici a) * Bin(M, rate N B hBN) {k | m ≤ k} ≤ countMixture σ M B N φ (Set.Ici a) := by
    rw [h0, ← setLIntegral_const]
    exact (setLIntegral_mono' .of_discrete h1).trans (setLIntegral_le_lintegral _ _)
  have hfin : countMixture σ M B N φ (Set.Ici a) ≠ ⊤ := by
    rw [h0]
    refine ((lintegral_mono fun k => prob_le_one).trans_lt ?_).ne
    simp
  have h3 := ENNReal.toReal_mono hfin h2
  rw [ENNReal.toReal_mul, mul_comm] at h3
  exact h3

/-- The real inequality at the end of the test. -/
private lemma noise_contradiction {ε δ P : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hP0 : 0 ≤ P)
    (h5 : (1 - ε / 4) * (Real.exp (2 * ε) * P) ≤ Real.exp ε * P + δ) (hP1 : 8 * δ / ε / (2 * √2) ≤ P) : False := by
  have h6 : ε / 2 ≤ (1 - ε / 4) * Real.exp (2 * ε) - Real.exp ε := by
    have e1 : Real.exp (2 * ε) = Real.exp ε * Real.exp ε := by rw [← Real.exp_add]; ring_nf
    have e2 := Real.add_one_le_exp ε
    have e4 : (1 - ε / 4) * (ε + 1) ≤ (1 - ε / 4) * Real.exp ε := mul_le_mul_of_nonneg_left e2 (by linarith)
    have e3 : ε / 2 ≤ (1 - ε / 4) * Real.exp ε - 1 := by nlinarith
    calc ε / 2 ≤ 1 * ((1 - ε / 4) * Real.exp ε - 1) := by linarith
      _ ≤ Real.exp ε * ((1 - ε / 4) * Real.exp ε - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by rw [e1]; ring
  have h7 : ε / 2 * P ≤ δ := (mul_le_mul_of_nonneg_right h6 hP0).trans (by linarith)
  have h8 : ε / 2 * (8 * δ / ε / (2 * √2)) ≤ δ := (mul_le_mul_of_nonneg_left hP1 (by positivity)).trans h7
  have h9 : ε / 2 * (8 * δ / ε / (2 * √2)) = √2 * δ := by
    calc _ = 2 / √2 * δ := by field_simp; ring
      _ = _ := by rw [Real.div_sqrt]
  have h10 : 1 < √2 := by rw [Real.lt_sqrt] <;> norm_num
  rw [h9] at h8
  nlinarith

/-- **The noise that the mixture needs.** `0 < ε ≤ 1`, `0 < δ ≤ (ε/8) exp (-6.25)`, and the mean number of participations `M B / N` is at least `16/ε`. If the mixture with the
shifts `min (k s / B) C₂` has a divergence of at most `δ` from `N(0, σ²)`, then `σ ≥ (2/5) min (M s / (2 N)) C₂ √(log (ε / (8 δ))) / ε`. -/
theorem noise_ge_of_countMixture {σ : ℝ≥0} (hσ : σ ≠ 0) {M B N : ℕ} (hB : 0 < B) (hBN : B ≤ N) {s C₂ ε δ : ℝ} (hs : 0 ≤ s)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ ε / 8 * Real.exp (-6.25)) (hκ : 16 / ε ≤ M * B / N)
    (h : hockeyStick ε (countMixture σ M B N fun k => min (k * s / B) C₂) (gaussianReal 0 (σ ^ 2)) ≤ ENNReal.ofReal δ) :
    2 / 5 * min (M * s / (2 * N)) C₂ * √(Real.log (ε / (8 * δ))) / ε ≤ σ := by
  by_contra hcon
  rw [not_le] at hcon
  have hσ' : (0 : ℝ) < σ := by positivity
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hN' : (0 : ℝ) < N := by exact_mod_cast hB.trans_le hBN
  set m₀ := min (M * s / (2 * N)) C₂ with hm₀
  set ℓ := Real.log (ε / (8 * δ)) with hℓ
  have hexp : Real.exp (-ℓ) = 8 * δ / ε := by
    rw [Real.exp_neg, hℓ, Real.exp_log (by positivity), inv_div]
  have hℓ1 : 6.25 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    calc Real.exp 6.25 * (8 * δ) ≤ Real.exp 6.25 * (8 * (ε / 8 * Real.exp (-6.25))) := by gcongr
      _ = ε * (Real.exp 6.25 * Real.exp (-6.25)) := by ring
      _ = ε := by rw [← Real.exp_add]; norm_num
  set r := √ℓ with hr
  have hr2 : r ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  -- the shift that is enough for the test
  set μ := 5 / 2 * ε / r with hμ
  have hμ0 : 0 < μ := by positivity
  have hm1 : μ * σ ≤ m₀ := by
    rw [lt_div_iff₀ hε] at hcon
    rw [hμ, div_mul_eq_mul_div, div_le_iff₀ hr0]
    linarith
  set u := 2 * ε / μ + μ / 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ r := by
    have e : u = 4 / 5 * r + 5 / 4 * ε / r := by rw [hu, hμ]; field_simp; ring
    have : 5 / 4 * ε / r ≤ 1 / 5 * r := by rw [div_le_iff₀ hr0]; nlinarith
    linarith
  set P := (gaussianReal 0 (σ ^ 2)).real (Set.Ici (σ * u)) with hP
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ
  have hP1 : 8 * δ / ε / (2 * √2) ≤ P := by
    refine le_trans ?_ (gaussian_Ici_ge hv (σ * u))
    rw [← hexp]
    gcongr
    have : (σ * u) ^ 2 / ((σ ^ 2 : ℝ≥0) : ℝ) = u ^ 2 := by push_cast; field_simp
    rw [this, ← hr2]
    gcongr
  have hP2 : Real.exp (2 * ε) * P ≤ (gaussianReal (μ * σ) (σ ^ 2)).real (Set.Ici (σ * u)) := by
    refine le_trans (le_of_eq ?_) (gaussian_Ici_tilt hv (by positivity) (σ * u))
    have : (μ * σ * (σ * u) - (μ * σ) ^ 2 / 2) / ((σ ^ 2 : ℝ≥0) : ℝ) = 2 * ε := by
      push_cast; rw [hu]; field_simp; ring
    rw [this]
  -- the count is at least half of its mean
  set κ : ℝ := M * B / N with hκd
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hrate : (M : ℝ) * (rate N B hBN : ℝ) = κ := by change (M : ℝ) * (B / N) = _; rw [hκd]; ring
  have hc : 1 - ε / 4 ≤ Bin(M, rate N B hBN).real {k | ⌈κ / 2⌉₊ ≤ k} := by
    refine le_trans ?_ (binomial_ge M (rate N B hBN) (a := κ / 2) (by positivity) (by
      rw [hrate]; have := Nat.ceil_lt_add_one (a := κ / 2) (by positivity); linarith))
    rw [hrate]
    have hp0 : 0 ≤ (rate N B hBN : ℝ) := (rate N B hBN).2.1
    have hp1 : (rate N B hBN : ℝ) ≤ 1 := (rate N B hBN).2.2
    have hV0 : 0 ≤ κ * (1 - (rate N B hBN : ℝ)) := mul_nonneg hκ0.le (by linarith)
    have hV1 : κ * (1 - (rate N B hBN : ℝ)) ≤ κ := by nlinarith
    have h16 : 16 ≤ ε * κ := by rw [div_le_iff₀ hε] at hκ; linarith
    have : κ * (1 - (rate N B hBN : ℝ)) / (κ * (1 - (rate N B hBN : ℝ)) + (κ / 2) ^ 2) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h16 hκ0.le, mul_nonneg hε.le hV0]
    linarith
  have hφ : ∀ k : ℕ, ⌈κ / 2⌉₊ ≤ k → μ * σ ≤ min (k * s / B) C₂ := by
    intro k hk
    refine hm1.trans (min_le_min_right _ ?_)
    have hk : κ / 2 ≤ k := Nat.ceil_le.1 hk
    have e : M * s / (2 * N) = κ / 2 * s / B := by rw [hκd]; field_simp
    rw [e]; gcongr
  have h1 := countMixture_Ici_ge σ (M := M) hBN hφ (σ * u)
  have h2 : (countMixture σ M B N fun k => min (k * s / B) C₂).real (Set.Ici (σ * u)) ≤ Real.exp ε * P + δ := by
    have h3 := (apply_le_hockeyStick ε (countMixture σ M B N fun k => min (k * s / B) C₂) (gaussianReal 0 (σ ^ 2))
      (measurableSet_Ici (a := σ * u))).trans (add_le_add_right h _)
    have h4 := ENNReal.toReal_mono (by finiteness) h3
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hδ.le] at h4
  have hP0 : 0 ≤ P := measureReal_nonneg
  exact noise_contradiction hε hε1 hδ measureReal_nonneg ((mul_le_mul hc hP2 (by positivity) measureReal_nonneg).trans (h1.trans h2)) hP1

/-- **The noise for the silent store.** `C₁ ≥ 0`, `C₂ ≥ 0` and `H ≥ 0`. If the transcripts of the special and the ordinary run (`n + M + 2` steps, uniform batches of `B` of the `N`
records) have a divergence of at most `δ` at `ε`, then `σ ≥ (2/5) min (M H / (2 N)) C₂ √(log (ε / (8 δ))) / ε`. The conditions are `0 < ε ≤ 1`,
`0 < δ ≤ (ε/8) exp (-6.25)` and `M B / N ≥ 16/ε`. -/
theorem silent_noise_ge {σ : ℝ≥0} (hσ : σ ≠ 0) {M B N n : ℕ} (hB : 0 < B) (hBN : B ≤ N) {C₁ C₂ H ε δ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hH : 0 ≤ H)
    (hn : 0 < n) (i₀ : Fin N) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ ε / 8 * Real.exp (-6.25)) (hκ : 16 / ε ≤ M * B / N)
    (h : hockeyStick ε (uniformRun σ B C₁ C₂ (measurable_silentGrad C₁ C₂ n M i₀ H) (n + M + 1 + 1))
      (uniformRun σ B C₁ C₂ (measurable_silentGrad C₁ C₂ n M i₀ 0) (n + M + 1 + 1)) ≤ ENNReal.ofReal δ) :
    2 / 5 * min (M * H / (2 * N)) C₂ * √(Real.log (ε / (8 * δ))) / ε ≤ σ :=
  noise_ge_of_countMixture hσ hB hBN hH hε hε1 hδ hδ1 hκ ((silent_hockeyStick_ge σ hB hBN hC₁ hC₂ hH hn M i₀ ε).1.trans h)

/-- **The noise for the opposite store**: the same with `H + C₂` in the place of `H`, for `H > C₂` and `M (H + C₂) ≤ B H`. So the bound does not go to `0` if `H` goes down
to `C₂`. -/
theorem opposite_noise_ge {σ : ℝ≥0} (hσ : σ ≠ 0) {M B N n : ℕ} (hB : 0 < B) (hBN : B ≤ N) {C₁ C₂ H ε δ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hH : C₂ < H) (hn : 0 < n) (hM : M * (H + C₂) ≤ B * H) (i₀ : Fin N) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ ε / 8 * Real.exp (-6.25)) (hκ : 16 / ε ≤ M * B / N)
    (h : hockeyStick ε (uniformRun σ B C₁ C₂ (measurable_oppositeGrad C₁ C₂ H n M i₀ (-H)) (n + M + 1 + 1))
      (uniformRun σ B C₁ C₂ (measurable_oppositeGrad C₁ C₂ H n M i₀ C₂) (n + M + 1 + 1)) ≤ ENNReal.ofReal δ) :
    2 / 5 * min (M * (H + C₂) / (2 * N)) C₂ * √(Real.log (ε / (8 * δ))) / ε ≤ σ :=
  noise_ge_of_countMixture hσ hB hBN (by linarith) hε hε1 hδ hδ1 hκ ((opposite_hockeyStick_ge σ hB hBN hC₁ hC₂ hH hn hM i₀ ε).1.trans h)

end Noise

end FeedbackThreshold

end DPLean
