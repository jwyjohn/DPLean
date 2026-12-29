import DPLean.Allocation.Adaptive
import DPLean.Core.Sensitivity
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# A privacy budget for the whole path, and an account for error feedback

## The setting

A training run releases `T` outputs. Each output is a mean plus Gaussian noise with the standard deviation `σ` in each direction of a
finite dimensional space `E`. The mean of a step can depend on all outputs before. There is a hidden *scenario* `j` with the weight
`p j ≥ 0`, for example the set of the steps in which one record is in the batch. The weights are fixed before the run. All scenarios have the same
baseline mean, which does not depend on `j`. In scenario `j` the mean of step `t` has the extra shift
`m j t h`, where `h` is the history. The question is how much the outputs show about the presence of the record.

`adaptive_mixture_le` in `DPLean.Allocation.Adaptive` needs a bound for the shift of *each step*. Some algorithms keep a hidden state
that depends on the record: for example error feedback. Then the shift of one step can be large, but only if the shifts of the other steps
are small. For this case the file has a bound that needs only a budget `R j ≥ 0` for the *whole path*: `∑ t, ‖m j t h‖ ^ 2 ≤ R j ^ 2`.

The example is error feedback with two clip radii. This is Algorithm 2 of arXiv 2311.14632, version 2 (DiceSGD). The error state starts at
`e⁰ = 0`. With the batch divisor `B` and the per-record gradients `g_i`, the step `t` is

* `v^t = (1/B) ∑ clip (g_i, C₁) + clip (e^t, C₂)`, and the output is `v^t` plus noise,
* `e^{t+1} = e^t + (1/B) ∑ g_i - v^t`. The state is not released.

*The reading.* The paper draws the minibatch "randomly" and speaks of the size `B`. Its proof puts each record in the batch independently
with the probability `B/N` and adds one record. The account of this file is for this reading of the proof, with the fixed divisor `B`. It does
not cover batches with exactly `B` records: there the special record takes the place of a different record.

This file shows no failure of a printed statement. It does not use the noise condition of Theorem 3.7 of that paper, and it does not
evaluate it. The module `DPLean.Correlated.ErrorFeedbackRelease` examines that condition. The theorems about the algorithm are upper bounds for all radii `C₁, C₂ ≥ 0`, each divisor `B > 0` and each `σ > 0`.

## The results

*The energy lemma.*

* `errorFeedback_energy`: let `P` be the metric projection onto a convex set of a real inner product space. Two states start at the same
  point and follow `e ↦ e - P e + s`. If the inputs of step `t` differ by at most `b t`, then
  `∑_{t<T} ‖P e'_t - P e_t‖² + ‖e'_T - e_T‖² ≤ (∑_{t<T} b t)²`. The set can be a closed ball (`isMetricProjection_clip`).
* `errorFeedback_energy_sharp`: for each `T` and each list `b t ≥ 0` there are two runs with equality. In this
  example the released parts of the two runs are equal, and the whole difference is still in the state.
* `errorFeedback_release_sharp`: if `∑_{t<T} b t ≤ C`, there are two runs that show no difference in the steps `0, …, T - 1` and release the whole sum
  in the step with the index `T`. This is one release more than the `T` releases in the energy lemma. Both examples have free inputs. They do not show that
  `errorBudget` is the smallest budget for the training.

*The mixture with a budget.*

* `adaptive_budget_mixture_le`: if `R j ≥ 0` and `∑ t, ‖m j t h‖ ^ 2 ≤ R j ^ 2` for each scenario and along each path, then in both directions and for
  each real `ε` the hockey-stick divergence between the mixture of the runs and the run without shifts is at most the divergence between
  `∑ j, p j • N(R j, σ²)` and `N(0, σ²)` on the real line.
* `adaptive_budget_mixture_attained`: one step in dimension one attains this bound.
* `budgetPair_mono`: if nonnegative budgets `R j` become larger, the divergences do not become smaller, in both directions. So each upper bound for `R j` can be used.

*The account for error feedback.* Let `K` be the number of participations of the special record, `J` its first participation with the count
from zero, and `H` a bound for the norm of the raw residual `g - clip (g, C₁)` of this record, for each history. For `K = 0` the budget is `0`.

* `errorFeedback_shift_le`: the vector of all changes of the means has a norm of at most
  `errorBudget = (√K C₁ + min (K H) (2 C₂ B √(T - 1 - J))) / B`. The number `T - 1 - J` is `stepsAfter` (`stepsAfter_eq`). If the steps
  have the numbers `1, ..., T`, this number is `T - J`.
* `errorFeedback_account`: the two curves of the outputs are at most the curves of `∑ j, p j • N(errorBudget j, σ²)` against `N(0, σ²)`.
* `errorFeedback_account_outside`: the same bound if the batches of the other records are random, with a finite law that is the same in both data sets and
  independent of the scenario.
* `errorFeedback_account_count`: the simpler bound with `(√K C₁ + K H) / B`.
* `errorFeedback_account_radius`: without a bound `H`, the bound with `√K C₁ / B + 2 C₂ √(T - 1 - J)`.
* `norm_sub_clip`: the raw residual has the norm `max (‖g‖ - C₁) 0`. So a public bound `G` for the raw gradients gives
  `H = max (G - C₁) 0`.

## The proof

*Energy.* Let `A` be the difference of the released parts and `R` the difference of the kept parts. The projection is firmly nonexpansive, which gives `⟪R, A⟫ ≥ 0`. So
`‖A‖² + ‖R‖² ≤ ‖e' - e‖²`: what is released is no longer in the state. The rest is an induction on `T`.

*Mixture.* After `t` steps, scenario `j` has a likelihood ratio and a remaining budget. We pay the remaining budget at once, in one extra
Gaussian coordinate in `ℝ`. In the last step, the shift and the extra coordinate are one vector in `E × ℝ`. The square of its norm is
the remaining budget before this step. So Kahane's inequality (`kahane_call`, `kahane_put`) moves the step into the extra coordinate, and the price does
not decrease. After all steps are removed, only the Gaussian with the shifts `R j` is left.

*Error feedback.* The shift of a step is the clipped gradient of the record, divided by `B`, plus the change of the released part of the state. The norm of
the clipped gradients is at most `√K C₁ / B`. The energy lemma gives `K H / B` for the state. Each change is also at most `2 C₂`, and
it is zero up to the first participation.

## Modelling choices

| Choice | In this file |
|---|---|
| Observer | Sees all `T` noisy outputs `v^t + noise`. The iterates of the model are functions of them if the start and the step sizes are public. The bound then follows from `hockeyStick_map_le`; this last step is not in Lean for the iterates. |
| Error state | Not released |
| Adjacency | One record is added or removed. The divisor `B` is public and the same in both runs |
| Replacement of a record | Not covered. Then the run without the shift also depends on the hidden scenario, and `adaptive_budget_mixture_le` does not apply |
| Participation | Each finite law `p` of the set `S j` of steps. The steps can depend on each other. Examples are a fixed schedule, Poisson sampling, and balls-in-bins if each record draws its steps independently of the other records |
| Other records | Their batches have the same law in both runs and are independent of the scenario. If a fixed batch size makes them depend on the special record, the account does not apply |
| Gradients | Arbitrary measurable functions of the released history |
| Bound `H` | A public bound for the raw residual of the special record, for each history |

## Limits

`errorBudget` is an upper bound. The file does not show that it is the smallest possible norm. For example, the residual of a participation
in the last step is never released, but `errorBudget` counts it. The scenarios are a finite set.

## Earlier work

* KNOWN: one scenario with a budget for the whole path. This is Theorem 11 of arXiv 2209.15596 and Theorem 1 of
  arXiv 2210.17520.
* KNOWN: a mixture with a fixed bound for each step. This is Lemma 4.5 of arXiv 2310.15526 (see `DPLean.Allocation.Adaptive`).
* FOLLOWS EASILY from the case of one scenario: the mixture with a budget for the whole path, `adaptive_budget_mixture_le`. For an event with the baseline
  probability `a`, the known result bounds its probability in scenario `j` by that of a half-line with the baseline probability `a` for the shift `R j`. All `R j`
  are nonnegative, so the same half-line serves all scenarios, and the average over `j` gives the bound. We did not find the statement itself. The search was
  not complete. The proof in this file is different.
* KNOWN: Kahane's inequality (J.-P. Kahane, 1986, see `DPLean.OneDirection.Kahane`).
* FOLLOWS EASILY from the case with a fixed bound for each step: the account without a bound `H`.
* KNOWN: one step of the energy lemma. It says that the projection onto a convex set is firmly nonexpansive.
* FOLLOWS EASILY from this step: the energy lemma for `T` steps, by induction and the triangle inequality. We did not find the statement for
  `T` steps, or its use for error feedback, in the sources that we read.
* Related: arXiv 2602.06756 shows that the natural filter for f-DP is not valid for subsampled Gaussian steps with adaptive parameters. Here
  the weights `p j` are fixed in advance.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

namespace BudgetMix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The energy lemma -/

section Energy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `P` is a metric projection onto `K`: `P x` is a point of `K` with the smallest distance to `x`. -/
def IsMetricProjection (K : Set F) (P : F → F) : Prop := ∀ x, P x ∈ K ∧ ∀ w ∈ K, ‖x - P x‖ ≤ ‖x - w‖

/-- The variational inequality of a metric projection onto a convex set. -/
theorem IsMetricProjection.inner_le_zero {K : Set F} (hK : Convex ℝ K) {P : F → F} (hP : IsMetricProjection K P) (x : F)
    {w : F} (hw : w ∈ K) : ⟪x - P x, w - P x⟫ ≤ 0 := by
  have hne : Nonempty K := ⟨⟨P x, (hP x).1⟩⟩
  refine (norm_eq_iInf_iff_real_inner_le_zero hK (hP x).1).1 (le_antisymm ?_ ?_) w hw
  · exact le_ciInf fun v => (hP x).2 v v.2
  · exact ciInf_le (f := fun v : K => ‖x - v‖) ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ ⟨P x, (hP x).1⟩

/-- Clipping is the metric projection onto the closed ball. -/
theorem isMetricProjection_clip {C : ℝ} (hC : 0 ≤ C) : IsMetricProjection (Metric.closedBall (0 : F) C) (clip C) := by
  refine fun x => ⟨by simpa using norm_clip_le hC x, fun w hw => ?_⟩
  have hw' : ‖w‖ ≤ C := by simpa using hw
  by_cases hx : ‖x‖ ≤ C
  · rw [clip_of_norm_le hx]; simp
  · rw [not_le] at hx
    have hpos : 0 < ‖x‖ := lt_of_le_of_lt hC hx
    have h1 : C / ‖x‖ ≤ 1 := (div_le_one hpos).2 hx.le
    have h2 : x - clip C x = (1 - C / ‖x‖) • x := by rw [clip, min_eq_right h1, sub_smul, one_smul]
    rw [h2, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    linarith [norm_sub_norm_le x w]

/-- The part that stays and the part that is released move in directions with a nonnegative inner product. So the squares add. -/
private lemma sq_add_sq_le {K : Set F} (hK : Convex ℝ K) {P : F → F} (hP : IsMetricProjection K P) (x y : F) :
    ‖(x - P x) - (y - P y)‖ ^ 2 + ‖P x - P y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have h1 := hP.inner_le_zero hK x (hP y).1
  have h2 := hP.inner_le_zero hK y (hP x).1
  have h3 : x - y = ((x - P x) - (y - P y)) + (P x - P y) := by abel
  have h4 : ⟪(x - P x) - (y - P y), P x - P y⟫ = -⟪x - P x, P y - P x⟫ - ⟪y - P y, P x - P y⟫ := by
    rw [inner_sub_left, ← inner_neg_right, neg_sub]
  rw [h3, norm_add_sq_real, h4]
  linarith

/-- **The energy lemma.** `P` is the metric projection onto a convex set `K`. Two states start at the same point. In each step a
state `e` releases `P e`, keeps `e - P e`, and gets the input `s`. The inputs of the two states differ by at most `b t` in step
`t`. Then the sum of the squares of all released differences, plus the square of the difference that is still in the state, is at
most the square of `∑ b t`. -/
theorem errorFeedback_energy {K : Set F} (hK : Convex ℝ K) {P : F → F} (hP : IsMetricProjection K P) {e e' s s' : ℕ → F}
    {b : ℕ → ℝ} (h0 : e 0 = e' 0) (T : ℕ) (he : ∀ t < T, e (t + 1) = e t - P (e t) + s t)
    (he' : ∀ t < T, e' (t + 1) = e' t - P (e' t) + s' t) (hb : ∀ t < T, ‖s' t - s t‖ ≤ b t) :
    ∑ t ∈ range T, ‖P (e' t) - P (e t)‖ ^ 2 + ‖e' T - e T‖ ^ 2 ≤ (∑ t ∈ range T, b t) ^ 2 := by
  induction T with
  | zero => simp [h0]
  | succ T ih =>
    have ih' := ih (fun t ht => he t (by omega)) (fun t ht => he' t (by omega)) fun t ht => hb t (by omega)
    have hbT := hb T T.lt_succ_self
    have hb0 : 0 ≤ b T := (norm_nonneg _).trans hbT
    have hW : 0 ≤ ∑ t ∈ range T, b t :=
      sum_nonneg fun t ht => (norm_nonneg _).trans (hb t (by have := mem_range.1 ht; omega))
    have hS : 0 ≤ ∑ t ∈ range T, ‖P (e' t) - P (e t)‖ ^ 2 := sum_nonneg fun t _ => sq_nonneg _
    have h1 := sq_add_sq_le hK hP (e' T) (e T)
    have h2 : ‖e' (T + 1) - e (T + 1)‖ ≤ ‖(e' T - P (e' T)) - (e T - P (e T))‖ + b T := by
      rw [he T T.lt_succ_self, he' T T.lt_succ_self, add_sub_add_comm]
      exact (norm_add_le _ _).trans (by gcongr)
    set r := ‖(e' T - P (e' T)) - (e T - P (e T))‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have h3 : r ≤ ∑ t ∈ range T, b t := by
      refine le_of_sq_le_sq ?_ hW
      nlinarith [sq_nonneg ‖P (e' T) - P (e T)‖]
    have h4 : ‖e' (T + 1) - e (T + 1)‖ ^ 2 ≤ (r + b T) ^ 2 := by gcongr
    rw [sum_range_succ, sum_range_succ]
    nlinarith [mul_le_mul_of_nonneg_left h3 hb0]

/-- **The constant is sharp.** For each list of bounds `b t ≥ 0`, each length `T` and each radius `C > 0` there are two runs in
dimension one with equality. The first state stays at the radius `C`. The second state collects the differences behind the radius.
The released parts of the two runs are equal. -/
theorem errorFeedback_energy_sharp {C : ℝ} (hC : 0 < C) {b : ℕ → ℝ} (hb : ∀ t, 0 ≤ b t) :
    ∃ e e' s s' : ℕ → ℝ, e 0 = e' 0 ∧ (∀ t, e (t + 1) = e t - clip C (e t) + s t) ∧
      (∀ t, e' (t + 1) = e' t - clip C (e' t) + s' t) ∧ (∀ t, ‖s' t - s t‖ ≤ b t) ∧
      ∀ T, ∑ t ∈ range T, ‖clip C (e' t) - clip C (e t)‖ ^ 2 + ‖e' T - e T‖ ^ 2 = (∑ t ∈ range T, b t) ^ 2 := by
  have hcl : ∀ x, 0 ≤ x → clip C (C + x) = C := by
    intro x hx
    have h1 : 0 < C + x := by linarith
    have h2 : C / ‖C + x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg h1.le, div_le_one h1]; linarith
    rw [clip, min_eq_right h2, Real.norm_of_nonneg h1.le, smul_eq_mul, div_mul_cancel₀ _ h1.ne']
  have hB : ∀ t, 0 ≤ ∑ i ∈ range t, b i := fun t => sum_nonneg fun i _ => hb i
  have h0 := fun t => hcl _ (hB t)
  have h1 : clip C C = C := by simpa using hcl 0 le_rfl
  refine ⟨fun _ => C, fun t => C + ∑ i ∈ range t, b i, fun _ => C, fun t => C + b t, by simp, fun t => ?_, fun t => ?_,
    fun t => ?_, fun T => ?_⟩
  · simp [h1]
  · simp only [h0, sum_range_succ]; ring
  · simp [abs_of_nonneg (hb t)]
  · simp [h0, h1]

/-- **Store and release.** The energy lemma is also sharp for the released part alone. If `∑_{t<T} b t ≤ C`, there are two runs in dimension
one that release no difference in the steps `0, …, T - 1`, and release the whole sum in the step with the index `T`. -/
theorem errorFeedback_release_sharp {C : ℝ} (hC : 0 < C) {b : ℕ → ℝ} (hb : ∀ t, 0 ≤ b t) {T : ℕ}
    (hbC : ∑ t ∈ range T, b t ≤ C) :
    ∃ e e' s s' : ℕ → ℝ, e 0 = e' 0 ∧ (∀ t < T, e (t + 1) = e t - clip C (e t) + s t) ∧
      (∀ t < T, e' (t + 1) = e' t - clip C (e' t) + s' t) ∧ (∀ t < T, ‖s' t - s t‖ ≤ b t) ∧
      (∀ t < T, clip C (e' t) = clip C (e t)) ∧ clip C (e' T) - clip C (e T) = ∑ t ∈ range T, b t := by
  have hcl : ∀ x, 0 ≤ x → clip C (C + x) = C := by
    intro x hx
    have h1 : 0 < C + x := by linarith
    have h2 : C / ‖C + x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg h1.le, div_le_one h1]; linarith
    rw [clip, min_eq_right h2, Real.norm_of_nonneg h1.le, smul_eq_mul, div_mul_cancel₀ _ h1.ne']
  have hB : ∀ t, 0 ≤ ∑ i ∈ range t, b i := fun t => sum_nonneg fun i _ => hb i
  have h0 := fun t => hcl _ (hB t)
  have h1 : clip C C = C := by simpa using hcl 0 le_rfl
  refine ⟨fun t => if t < T then C else 0, fun t => (if t < T then C else 0) + ∑ i ∈ range t, b i,
    fun t => if t + 1 < T then C else 0, fun t => (if t + 1 < T then C else 0) + b t, by simp, fun t ht => ?_, fun t ht => ?_,
    fun t _ => ?_, fun t ht => ?_, ?_⟩
  · simp [ht, h1]
  · simp only [ht, ite_true, h0, sum_range_succ]; ring
  · simp [abs_of_nonneg (hb t)]
  · simp only [ht, ite_true, h0, h1]
  · have h2 : clip C (∑ t ∈ range T, b t) = ∑ t ∈ range T, b t :=
      clip_of_norm_le (by rwa [Real.norm_of_nonneg (hB T)])
    simp [h2]

end Energy

/-! ### The mixture with a budget -/

section Mixture

/-! ### The likelihood ratio of an adaptive run

These helper lemmas are the same as in `DPLean.Allocation.Adaptive`, where they are private. -/

/-- The density of the standard Gaussian moved by `v`. -/
private noncomputable def expV (v x : E) : ℝ := Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma expV_pos (v x : E) : 0 < expV v x := Real.exp_pos _

private lemma measurable_expV_uncurry : Measurable fun p : E × E => expV p.1 p.2 := by
  unfold expV; fun_prop

private lemma measurable_expV (v : E) : Measurable (expV v) := by
  unfold expV; fun_prop

/-- **Cameron–Martin** for the standard Gaussian (the same proof as in `DPLean.OneDirection.Kahane`). -/
private lemma stdGaussian_map_add (v : E) :
    (stdGaussian E).map (fun x => v + x)
      = (stdGaussian E).withDensity fun x => ENNReal.ofReal (expV v x) := by
  set b := stdOrthonormalBasis ℝ E
  set w : Fin (Module.finrank ℝ E) → ℝ := fun i => ⟪b i, v⟫ with hw
  set T : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x => ∑ i, x i • b i with hT
  have hTm : Measurable T := by fun_prop
  have hstd : stdGaussian E = (stdPi _).map T := rfl
  have hv : v = ∑ i, w i • b i := (b.sum_repr' v).symm
  have hshift : (stdPi (Fin (Module.finrank ℝ E))).map (fun x => w + x)
      = (stdPi _).withDensity fun x => ENNReal.ofReal (Real.exp (expo w x)) := by
    rw [← pi_gaussian_eq_withDensity]
    have h := Measure.pi_map_pi (μ := fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)
      (f := fun i y => w i + y) fun i => (measurable_const_add (w i)).aemeasurable
    simp_rw [gaussianReal_map_const_add, zero_add] at h
    exact h
  have hexpo : ∀ x, Real.exp (expo w x) = expV v (T x) := by
    intro x
    have h1 : ⟪v, T x⟫ = ∑ i, w i * x i := by
      rw [hT]; simp only [inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => by rw [hw, real_inner_comm, mul_comm]
    have h2 : ‖v‖ ^ 2 = ∑ i, w i ^ 2 := (b.sum_sq_inner_right v).symm
    rw [expV, h1, h2, expo, Finset.sum_sub_distrib, Finset.sum_div]
  have hcomp : (fun x => v + x) ∘ T = T ∘ fun x => w + x := by
    funext x
    simp only [Function.comp_apply, hT, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hv]
  rw [hstd, Measure.map_map (by fun_prop) hTm, hcomp,
    ← Measure.map_map hTm (by fun_prop), hshift]
  ext S hS
  rw [Measure.map_apply hTm hS, withDensity_apply _ (hTm hS), withDensity_apply _ hS,
    setLIntegral_map hS (measurable_expV v).ennreal_ofReal hTm]
  simp_rw [hexpo]

/-- A translation of the noise under the integral. -/
private lemma lintegral_stdGaussian_add (v : E) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (v + z) ∂(stdGaussian E) = ∫⁻ z, ENNReal.ofReal (expV v z) * F z ∂(stdGaussian E) := by
  rw [← lintegral_map (g := fun z => v + z) hF (by fun_prop), stdGaussian_map_add,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_expV v).ennreal_ofReal hF]
  rfl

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

/-- The likelihood ratio of the run with the means `b + m` to the run with the means `b`. -/
private noncomputable def runLR (σ : ℝ≥0) (b m : ∀ t : ℕ, (Fin t → E) → E) : ∀ T : ℕ, (Fin T → E) → ℝ
  | 0, _ => 1
  | T + 1, y => runLR σ b m T (fun i => y i.castSucc) *
      expV ((σ : ℝ)⁻¹ • m T fun i => y i.castSucc) ((σ : ℝ)⁻¹ • (y (Fin.last T) - b T fun i => y i.castSucc))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma runLR_snoc {σ : ℝ≥0} (hσ : σ ≠ 0) (b m : ∀ t : ℕ, (Fin t → E) → E) (T : ℕ) (h : Fin T → E) (z : E) :
    runLR σ b m (T + 1) (Fin.snoc (α := fun _ => E) h (b T h + (σ : ℝ) • z)) = runLR σ b m T h * expV ((σ : ℝ)⁻¹ • m T h) z := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  simp only [runLR, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel_left, inv_smul_smul₀ hσ']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma runLR_pos (σ : ℝ≥0) (b m : ∀ t : ℕ, (Fin t → E) → E) (T : ℕ) (y : Fin T → E) : 0 < runLR σ b m T y := by
  induction T with
  | zero => exact one_pos
  | succ T ih => exact mul_pos (ih _) (expV_pos _ _)

private lemma measurable_runLR (σ : ℝ≥0) {b m : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t))
    (hm : ∀ t, Measurable (m t)) (T : ℕ) : Measurable (runLR σ b m T) := by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    have h1 : Measurable fun (y : Fin (T + 1) → E) (i : Fin T) => y i.castSucc := by fun_prop
    have h2 := (hm T).comp h1
    have h3 := (hb T).comp h1
    refine (ih.comp h1).mul (measurable_expV_uncurry.comp ((h2.const_smul (σ : ℝ)⁻¹).prodMk ?_))
    exact ((measurable_pi_apply _).sub h3).const_smul (σ : ℝ)⁻¹

/-- The change of the means under the integral. -/
private lemma lintegral_meanRun_add {σ : ℝ≥0} (hσ : σ ≠ 0) {b m : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t))
    (hm : ∀ t, Measurable (m t)) (T : ℕ) {F : (Fin T → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(meanRun σ (fun t h => b t h + m t h) (fun t => (hb t).add (hm t)) T)
      = ∫⁻ y, ENNReal.ofReal (runLR σ b m T y) * F y ∂(meanRun σ b hb T) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  induction T with
  | zero => simp [runLR, meanRun, adaptiveRun]
  | succ T ih =>
    have hF' : Measurable fun p : (Fin T → E) × E => F (Fin.snoc (α := fun _ => E) p.1 (b T p.1 + (σ : ℝ) • p.2)) := by
      refine hF.comp (measurable_snoc.comp (measurable_fst.prodMk ?_))
      exact ((hb T).comp measurable_fst).add (measurable_snd.const_smul _)
    have hF'' : Measurable fun p : (Fin T → E) × E =>
        F (Fin.snoc (α := fun _ => E) p.1 (b T p.1 + m T p.1 + (σ : ℝ) • p.2)) := by
      refine hF.comp (measurable_snoc.comp (measurable_fst.prodMk ?_))
      exact (((hb T).comp measurable_fst).add ((hm T).comp measurable_fst)).add (measurable_snd.const_smul _)
    have hR : Measurable fun y => ENNReal.ofReal (runLR σ b m (T + 1) y) * F y := (measurable_runLR σ hb hm _).ennreal_ofReal.mul hF
    rw [lintegral_meanRun_succ σ _ T hF, ih hF''.lintegral_prod_right', lintegral_meanRun_succ σ hb T hR]
    refine lintegral_congr fun h => ?_
    simp only [runLR_snoc hσ]
    have h1 := lintegral_stdGaussian_add ((σ : ℝ)⁻¹ • m T h)
      (F := fun z => F (Fin.snoc (α := fun _ => E) h (b T h + (σ : ℝ) • z))) (hF'.comp measurable_prodMk_left)
    simp only [smul_add, smul_inv_smul₀ hσ', ← add_assoc] at h1
    rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (runLR_pos _ _ _ _ _).le, mul_assoc]

/-- The density of a mixture of runs. -/
private lemma mixture_eq_withDensity {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {b : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t)) {m : J → ∀ t : ℕ, (Fin t → E) → E}
    (hm : ∀ j t, Measurable (m j t)) (T : ℕ) :
    ∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T
      = (meanRun σ b hb T).withDensity fun y => ENNReal.ofReal (∑ j, p j * runLR σ b (m j) T y) := by
  ext S hS
  have h0 : ∀ j y, 0 ≤ p j * runLR σ b (m j) T y := fun j y => mul_nonneg (hp j) (runLR_pos _ _ _ _ _).le
  have hmeas := fun j => measurable_runLR σ hb (hm j) T
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ hS]
  simp only [ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j _]
  rw [lintegral_finsetSum _ fun j _ => ((hmeas j).const_mul _).ennreal_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ENNReal.ofReal_mul (hp j)]
  rw [lintegral_const_mul _ (hmeas j).ennreal_ofReal]
  congr 1
  have h1 := lintegral_meanRun_add hσ hb (hm j) T (F := S.indicator 1) (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at h1
  rw [h1, ← lintegral_indicator hS]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ S <;> simp [hy]

variable {J : Type*} [Fintype J]

private lemma lintegral_call_eq (p : J → ℝ) (a : J → E) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (mixLR p a x - c) ∂(stdGaussian E)
      = ENNReal.ofReal (∫ x, max (mixLR p a x - c) 0 ∂(stdGaussian E)) := by
  have hi : Integrable (fun x => max (mixLR p a x - c) 0) (stdGaussian E) :=
    ((integrable_mixLR p a).sub (integrable_const c)).pos_part
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

private lemma lintegral_put_eq (p : J → ℝ) (a : J → E) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (1 - c * mixLR p a x) ∂(stdGaussian E)
      = ENNReal.ofReal (c * ∫ x, max (c⁻¹ - mixLR p a x) 0 ∂(stdGaussian E)) := by
  have hi : Integrable (fun x => max (c⁻¹ - mixLR p a x) 0) (stdGaussian E) :=
    ((integrable_const c⁻¹).sub (integrable_mixLR p a)).pos_part
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
    (ae_of_all _ fun x => mul_nonneg hc.le (le_max_right _ _))]
  refine lintegral_congr fun x => ?_
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, mul_sub,
    mul_inv_cancel₀ hc.ne']

/-- The two curves of a mixture of runs as integrals over the run without the shifts. -/
private lemma hockeyStick_mixture {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {b : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t)) {m : J → ∀ t : ℕ, (Fin t → E) → E}
    (hm : ∀ j t, Measurable (m j t)) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T)
        (meanRun σ b hb T)
      = ∫⁻ y, ENNReal.ofReal (∑ j, p j * runLR σ b (m j) T y - Real.exp ε) ∂(meanRun σ b hb T) ∧
    hockeyStick ε (meanRun σ b hb T)
        (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T)
      = ∫⁻ y, ENNReal.ofReal (1 - Real.exp ε * ∑ j, p j * runLR σ b (m j) T y) ∂(meanRun σ b hb T) := by
  have hL : Measurable fun y => ∑ j, p j * runLR σ b (m j) T y :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_runLR σ hb (hm j) T).const_mul _
  have h0 : ∀ y, 0 ≤ ∑ j, p j * runLR σ b (m j) T y := fun y =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (runLR_pos _ _ _ _ _).le
  have hd := mixture_eq_withDensity hp hσ hb hm T
  have hi : Integrable (fun y => ∑ j, p j * runLR σ b (m j) T y) (meanRun σ b hb T) := by
    refine ⟨hL.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hd]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.ofReal_lt_top
  have h1 : (meanRun σ b hb T).withDensity (fun _ => ENNReal.ofReal 1) = meanRun σ b hb T := by simp
  rw [hd]
  constructor
  · have h := TwoMix.hockeyStick_densities (μ := meanRun σ b hb T) hL (r := fun _ => 1) measurable_const (fun _ => zero_le_one)
      (integrable_const _) ε
    simpa only [h1, mul_one] using h
  · have h := TwoMix.hockeyStick_densities (μ := meanRun σ b hb T) (p := fun _ => 1) measurable_const hL h0 hi ε
    simpa only [h1] using h

/-! ### The remaining budget -/

/-- The part of the budget that the shifts `m` use along the history `y` of `T` steps. -/
private def used (m : ∀ t : ℕ, (Fin t → E) → E) : ∀ T : ℕ, (Fin T → E) → ℝ
  | 0, _ => 0
  | T + 1, y => used m T (fun i => y i.castSucc) + ‖m T fun i => y i.castSucc‖ ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma used_snoc (m : ∀ t : ℕ, (Fin t → E) → E) (T : ℕ) (h : Fin T → E) (z : E) :
    used m (T + 1) (Fin.snoc (α := fun _ => E) h z) = used m T h + ‖m T h‖ ^ 2 := by
  simp only [used, Fin.snoc_castSucc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma used_eq_sum (m : ∀ t : ℕ, (Fin t → E) → E) (T : ℕ) (y : ℕ → E) :
    used m T (fun i => y i) = ∑ t ∈ range T, ‖m t fun i => y i‖ ^ 2 := by
  induction T with
  | zero => simp [used]
  | succ T ih =>
    rw [sum_range_succ, ← ih]
    simp only [used, Fin.val_castSucc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_used {m : ∀ t : ℕ, (Fin t → E) → E} (hm : ∀ t, Measurable (m t)) (T : ℕ) : Measurable (used m T) := by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    have h1 : Measurable fun (y : Fin (T + 1) → E) (i : Fin T) => y i.castSucc := by fun_prop
    exact (ih.comp h1).add (((hm T).comp h1).norm.pow_const 2)

/-! ### The product of two standard Gaussians -/

private lemma stdGaussian_prod_real :
    ((stdGaussian E).prod (stdGaussian ℝ)).map (WithLp.toLp 2) = stdGaussian (WithLp 2 (E × ℝ)) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h : ‖t‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 t
  have h' : (‖t‖ : ℂ) ^ 2 = (‖t.ofLp.1‖ : ℂ) ^ 2 + (‖t.ofLp.2‖ : ℂ) ^ 2 := by exact_mod_cast h
  rw [h']
  ring

/-- Two independent Gaussians, with the shifts `a j` in `E` and `r j` in `ℝ`, are one Gaussian in the product space. -/
private lemma lintegral_mixLR_prod {J : Type*} [Fintype J] (q : J → ℝ) (a : J → E) (r : J → ℝ) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ z, ∫⁻ g, φ (∑ j, q j * expV (a j) z * expV (r j) g) ∂(stdGaussian ℝ) ∂(stdGaussian E)
      = ∫⁻ x, φ (mixLR q (fun j => WithLp.toLp 2 (a j, r j)) x) ∂(stdGaussian (WithLp 2 (E × ℝ))) := by
  have hm : Measurable fun p : E × ℝ => φ (∑ j, q j * expV (a j) p.1 * expV (r j) p.2) :=
    hφ.comp (Finset.measurable_fun_sum _ fun j _ =>
      (((measurable_expV _).comp measurable_fst).const_mul _).mul ((measurable_expV _).comp measurable_snd))
  have hm' : Measurable fun x => φ (mixLR q (fun j => WithLp.toLp 2 (a j, r j)) x) := by
    refine hφ.comp ?_
    unfold mixLR
    fun_prop
  rw [← stdGaussian_prod_real, lintegral_map hm' (by fun_prop), ← lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun p => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, expV, expV, ← Real.exp_add, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  congr 2
  change _ = ⟪a j, p.1⟫ + ⟪r j, p.2⟫ - (‖a j‖ ^ 2 + ‖r j‖ ^ 2) / 2
  ring

/-! ### The induction -/

/-- **The step from the history to one Gaussian.** `φ` is a payoff that satisfies Kahane's inequality. In scenario `j` the
remaining budget `R j ^ 2 - used` is paid at once in an extra coordinate. The price with the extra coordinate does not increase
with the number of steps. -/
private lemma lintegral_runLR_budget_le {J : Type*} [Fintype J] {σ : ℝ≥0} (hσ : σ ≠ 0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hK : ∀ (q : J → ℝ) (a : J → WithLp 2 (E × ℝ)) (c : J → ℝ), (∀ j, 0 ≤ q j) → (∀ i j, ⟪a i, a j⟫ ≤ ⟪c i, c j⟫) →
      ∫⁻ x, φ (mixLR q a x) ∂(stdGaussian (WithLp 2 (E × ℝ))) ≤ ∫⁻ x, φ (mixLR q c x) ∂(stdGaussian ℝ))
    {b : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t)) {m : J → ∀ t : ℕ, (Fin t → E) → E}
    (hm : ∀ j t, Measurable (m j t)) {R : J → ℝ} (hR : ∀ j, 0 ≤ R j) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (T : ℕ)
    (hbud : ∀ j (h : Fin T → E), used (m j) T h ≤ R j ^ 2) :
    ∫⁻ h, ∫⁻ g, φ (∑ j, p j * runLR σ b (m j) T h * expV ((σ : ℝ)⁻¹ * √(R j ^ 2 - used (m j) T h)) g) ∂(stdGaussian ℝ)
        ∂(meanRun σ b hb T)
      ≤ ∫⁻ g, φ (mixLR p (fun j => (σ : ℝ)⁻¹ * R j) g) ∂(stdGaussian ℝ) := by
  induction T with
  | zero =>
    have h0 : ∀ j, √(R j ^ 2) = R j := fun j => Real.sqrt_sq (hR j)
    simp only [runLR, used, sub_zero, h0, mul_one, lintegral_const, measure_univ]
    exact le_rfl
  | succ T ih =>
    have hbud' : ∀ j (h : Fin T → E), used (m j) T h + ‖m j T h‖ ^ 2 ≤ R j ^ 2 := fun j h => by
      rw [← used_snoc (m j) T h 0]; exact hbud j _
    have hm1 := fun j => measurable_runLR σ hb (hm j) (T + 1)
    have hG : Measurable fun q : (Fin (T + 1) → E) × ℝ =>
        φ (∑ j, p j * runLR σ b (m j) (T + 1) q.1 * expV ((σ : ℝ)⁻¹ * √(R j ^ 2 - used (m j) (T + 1) q.1)) q.2) := by
      refine hφ.comp (Finset.measurable_fun_sum _ fun j _ => (((hm1 j).comp measurable_fst).const_mul _).mul ?_)
      refine (measurable_expV_uncurry (E := ℝ)).comp (Measurable.prodMk ?_ measurable_snd)
      exact (((measurable_used (hm j) (T + 1)).comp measurable_fst).const_sub _).sqrt.const_mul _
    rw [lintegral_meanRun_succ σ hb T hG.lintegral_prod_right']
    refine le_trans (lintegral_mono fun h => ?_) (ih fun j h => ?_)
    · simp only [runLR_snoc hσ, used_snoc]
      have h1 := lintegral_mixLR_prod (fun j => p j * runLR σ b (m j) T h) (fun j => (σ : ℝ)⁻¹ • m j T h)
        (fun j => (σ : ℝ)⁻¹ * √(R j ^ 2 - (used (m j) T h + ‖m j T h‖ ^ 2))) hφ
      simp only [← mul_assoc] at h1 ⊢
      rw [h1]
      refine hK _ _ (fun j => (σ : ℝ)⁻¹ * √(R j ^ 2 - used (m j) T h))
        (fun j => mul_nonneg (hp j) (runLR_pos _ _ _ _ _).le) fun i j => ?_
      -- the extended shift has the norm of the remaining budget
      have hn : ∀ j, ‖(WithLp.toLp 2 ((σ : ℝ)⁻¹ • m j T h, (σ : ℝ)⁻¹ * √(R j ^ 2 - (used (m j) T h + ‖m j T h‖ ^ 2))) :
          WithLp 2 (E × ℝ))‖ = (σ : ℝ)⁻¹ * √(R j ^ 2 - used (m j) T h) := by
        intro j
        have h2 := hbud' j h
        have h3 : 0 ≤ R j ^ 2 - used (m j) T h := by nlinarith [sq_nonneg ‖m j T h‖]
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(σ : ℝ)⁻¹ • m j T h‖ ^ 2 + ‖(σ : ℝ)⁻¹ * √(R j ^ 2 - (used (m j) T h + ‖m j T h‖ ^ 2))‖ ^ 2 = _
        simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt h3, Real.sq_sqrt (by linarith)]
        ring
      refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [hn, hn]
      simp [mul_comm]
    · nlinarith [hbud' j h, sq_nonneg ‖m j T h‖]

/-- The law of the comparison pair as densities. -/
private lemma hockeyStick_budgetPair {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0) (R : J → ℝ)
    (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)) (gaussianReal 0 (σ ^ 2))
      = ∫⁻ x, ENNReal.ofReal (mixLR p (fun j => (σ : ℝ)⁻¹ * R j) x - Real.exp ε) ∂(stdGaussian ℝ) ∧
    hockeyStick ε (gaussianReal 0 (σ ^ 2)) (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2))
      = ∫⁻ x, ENNReal.ofReal (1 - Real.exp ε * mixLR p (fun j => (σ : ℝ)⁻¹ * R j) x) ∂(stdGaussian ℝ) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have hstd : stdGaussian ℝ = gaussianReal 0 1 := by
    have h := isoGaussian_map_inner (E := ℝ) 1 (e := 1) (by simp)
    simpa [isoGaussian] using h
  let L : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ (σ : ℝ) hσ'
  have hL : ∀ x, L x = (σ : ℝ) * x := fun x => rfl
  -- one component
  have h1 : ∀ r : ℝ, gaussianReal r (σ ^ 2)
      = ((stdGaussian ℝ).withDensity fun x => ENNReal.ofReal (expV ((σ : ℝ)⁻¹ * r) x)).map L := by
    intro r
    rw [← stdGaussian_map_add, hstd, gaussianReal_map_const_add]
    change _ = (gaussianReal _ 1).map ((σ : ℝ) * ·)
    rw [gaussianReal_map_const_mul]
    congr 1
    · field_simp; ring
    · ext; simp
  have hmix : Measurable (mixLR p (fun j => (σ : ℝ)⁻¹ * R j)) := by unfold mixLR; fun_prop
  have hmix0 : ∀ x, 0 ≤ mixLR p (fun j => (σ : ℝ)⁻¹ * R j) x := fun x =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le
  have h2 : ∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)
      = ((stdGaussian ℝ).withDensity fun x => ENNReal.ofReal (mixLR p (fun j => (σ : ℝ)⁻¹ * R j) x)).map L := by
    ext S hS
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, h1, L.map_apply]
    have hS' := L.measurable hS
    simp only [withDensity_apply _ hS', mixLR]
    simp only [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le]
    rw [lintegral_finsetSum _ fun j _ => by fun_prop]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ENNReal.ofReal_mul (hp j)]
    rw [lintegral_const_mul _ (by fun_prop)]
    rfl
  have h3 : gaussianReal 0 (σ ^ 2) = ((stdGaussian ℝ).withDensity fun _ => ENNReal.ofReal 1).map L := by
    rw [h1 0]; simp [expV]
  rw [h2, h3, hockeyStick_map_equiv, hockeyStick_map_equiv]
  constructor
  · have h := TwoMix.hockeyStick_densities (μ := stdGaussian ℝ) hmix (r := fun _ => 1) measurable_const (fun _ => zero_le_one)
      (integrable_const _) ε
    simpa only [mul_one] using h
  · exact TwoMix.hockeyStick_densities (μ := stdGaussian ℝ) (p := fun _ => 1) measurable_const hmix hmix0 (integrable_mixLR _ _) ε

/-- The call and the put payoff satisfy the hypothesis `hK` of the induction. -/
private lemma kahane_payoffs {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {J : Type*} [Fintype J] (ε : ℝ) {q : J → ℝ} (hq : ∀ j, 0 ≤ q j) {a : J → F} {c : J → G}
    (hac : ∀ i j, ⟪a i, a j⟫ ≤ ⟪c i, c j⟫) :
    ∫⁻ x, ENNReal.ofReal (mixLR q a x - Real.exp ε) ∂(stdGaussian F)
      ≤ ∫⁻ x, ENNReal.ofReal (mixLR q c x - Real.exp ε) ∂(stdGaussian G) ∧
    ∫⁻ x, ENNReal.ofReal (1 - Real.exp ε * mixLR q a x) ∂(stdGaussian F)
      ≤ ∫⁻ x, ENNReal.ofReal (1 - Real.exp ε * mixLR q c x) ∂(stdGaussian G) := by
  constructor
  · rw [lintegral_call_eq, lintegral_call_eq]
    exact ENNReal.ofReal_le_ofReal (kahane_call hq hac _)
  · rw [lintegral_put_eq q a (Real.exp_pos ε), lintegral_put_eq q c (Real.exp_pos ε)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (kahane_put hq hac _) (Real.exp_pos ε).le)

/-- **Mixture with a budget for the whole path.** The hidden scenario `j` has the weight `p j`. The baseline `b` is the same for all
scenarios. In scenario `j` the mean of step `t` has the extra shift `m j t h`, where `h` is the history of the first `t` outputs. A path
is a sequence `y : ℕ → E`. The hypothesis `hbud` uses only its first `T - 1` values. The budgets `R j` are nonnegative. If the squares of the shifts of scenario `j` have a
sum of at most `R j ^ 2` along each path, then one Gaussian step on the real line with the shifts `R j` is at least as bad, in both
directions and for each real `ε`. The weights are nonnegative. The proof does not need that their sum is one. -/
theorem adaptive_budget_mixture_le {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {b : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t)) {m : J → ∀ t : ℕ, (Fin t → E) → E}
    (hm : ∀ j t, Measurable (m j t)) (T : ℕ) {R : J → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hbud : ∀ j (y : ℕ → E), ∑ t ∈ range T, ‖m j t fun i => y i‖ ^ 2 ≤ R j ^ 2) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T)
        (meanRun σ b hb T)
      ≤ hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) ∧
    hockeyStick ε (meanRun σ b hb T)
        (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T)
      ≤ hockeyStick ε (gaussianReal 0 (σ ^ 2)) (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)) := by
  have hbud' : ∀ j (h : Fin T → E), used (m j) T h ≤ R j ^ 2 := by
    intro j h
    set y : ℕ → E := fun i => if hi : i < T then h ⟨i, hi⟩ else 0 with hy
    have h1 : (fun i : Fin T => y i) = h := by funext i; simp [hy]
    have h2 := (used_eq_sum (m j) T y).trans_le (hbud j y)
    rwa [h1] at h2
  -- the remaining budget is thrown away at the end
  have key : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      (∀ (q : J → ℝ) (a : J → WithLp 2 (E × ℝ)) (c : J → ℝ), (∀ j, 0 ≤ q j) → (∀ i j, ⟪a i, a j⟫ ≤ ⟪c i, c j⟫) →
        ∫⁻ x, φ (mixLR q a x) ∂(stdGaussian (WithLp 2 (E × ℝ))) ≤ ∫⁻ x, φ (mixLR q c x) ∂(stdGaussian ℝ)) →
      ∫⁻ y, φ (∑ j, p j * runLR σ b (m j) T y) ∂(meanRun σ b hb T)
        ≤ ∫⁻ g, φ (mixLR p (fun j => (σ : ℝ)⁻¹ * R j) g) ∂(stdGaussian ℝ) := by
    intro φ hφ hK
    refine le_trans (lintegral_mono fun y => ?_) (lintegral_runLR_budget_le hσ hφ hK hb hm hR hp T hbud')
    have h1 := hK (fun j => p j * runLR σ b (m j) T y) (fun _ => 0) (fun j => (σ : ℝ)⁻¹ * √(R j ^ 2 - used (m j) T y))
      (fun j => mul_nonneg (hp j) (runLR_pos _ _ _ _ _).le) fun i j => by
        rw [inner_zero_left]
        exact mul_nonneg (by positivity) (by simp; positivity)
    refine le_trans (le_of_eq ?_) h1
    simp [mixLR]
  have h1 := hockeyStick_mixture hp hσ hb hm T ε
  have h2 := hockeyStick_budgetPair hp hσ R ε
  rw [h1.1, h1.2, h2.1, h2.2]
  exact ⟨key (fun r => ENNReal.ofReal (r - Real.exp ε)) (by fun_prop) fun q a c hq hac => (kahane_payoffs ε hq hac).1,
    key (fun r => ENNReal.ofReal (1 - Real.exp ε * r)) (by fun_prop) fun q a c hq hac => (kahane_payoffs ε hq hac).2⟩

/-- **Monotone in the budgets.** If each budget becomes larger, the two divergences of the comparison pair do not become smaller. So an
upper bound for the budgets is sufficient in `adaptive_budget_mixture_le`. -/
theorem budgetPair_mono {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0) {R R' : J → ℝ}
    (hR : ∀ j, 0 ≤ R j) (hRR' : ∀ j, R j ≤ R' j) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)) (gaussianReal 0 (σ ^ 2))
      ≤ hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal (R' j) (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) ∧
    hockeyStick ε (gaussianReal 0 (σ ^ 2)) (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2))
      ≤ hockeyStick ε (gaussianReal 0 (σ ^ 2)) (∑ j, ENNReal.ofReal (p j) • gaussianReal (R' j) (σ ^ 2)) := by
  have h1 := hockeyStick_budgetPair hp hσ R ε
  have h2 := hockeyStick_budgetPair hp hσ R' ε
  rw [h1.1, h1.2, h2.1, h2.2]
  refine kahane_payoffs ε hp fun i j => ?_
  have hi := mul_le_mul_of_nonneg_left (hRR' i) (inv_nonneg.2 σ.coe_nonneg)
  have hj := mul_le_mul_of_nonneg_left (hRR' j) (inv_nonneg.2 σ.coe_nonneg)
  have hi0 : 0 ≤ (σ : ℝ)⁻¹ * R i := mul_nonneg (inv_nonneg.2 σ.coe_nonneg) (hR i)
  have hj0 : 0 ≤ (σ : ℝ)⁻¹ * R j := mul_nonneg (inv_nonneg.2 σ.coe_nonneg) (hR j)
  have e : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by simp [mul_comm]
  rw [e, e]
  exact mul_le_mul hi hj hj0 (hi0.trans hi)

/-- **The bound is attained.** Take dimension one, one step, no baseline and the constant shift `R j`. Then the run and the comparison
pair have the same two curves. So no smaller bound that uses only `p` and `R` is true for all runs. -/
theorem adaptive_budget_mixture_attained {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (R : J → ℝ) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) •
          meanRun σ (fun _ _ => (0 : ℝ) + R j) (fun _ => measurable_const.add measurable_const) 1)
        (meanRun σ (fun _ _ => (0 : ℝ)) (fun _ => measurable_const) 1)
      = hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) ∧
    hockeyStick ε (meanRun σ (fun _ _ => (0 : ℝ)) (fun _ => measurable_const) 1)
        (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun _ _ => (0 : ℝ) + R j) (fun _ => measurable_const.add measurable_const) 1)
      = hockeyStick ε (gaussianReal 0 (σ ^ 2)) (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)) := by
  have h1 := hockeyStick_mixture (E := ℝ) hp hσ (b := fun _ _ => (0 : ℝ)) (fun _ => measurable_const) (m := fun j _ _ => R j)
    (fun _ _ => measurable_const) 1 ε
  have h2 := hockeyStick_budgetPair hp hσ R ε
  have h3 : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ y, φ (∑ j, p j * runLR σ (fun _ _ => (0 : ℝ)) (fun _ _ => R j) 1 y)
          ∂(meanRun σ (fun _ _ => (0 : ℝ)) (fun _ => measurable_const) 1)
        = ∫⁻ g, φ (mixLR p (fun j => (σ : ℝ)⁻¹ * R j) g) ∂(stdGaussian ℝ) := by
    intro φ hφ
    have hm : Measurable fun y => φ (∑ j, p j * runLR σ (fun _ _ => (0 : ℝ)) (fun _ _ => R j) 1 y) :=
      hφ.comp (Finset.measurable_fun_sum _ fun j _ =>
        (measurable_runLR (E := ℝ) σ (fun _ => measurable_const) (fun _ => measurable_const) 1).const_mul _)
    rw [lintegral_meanRun_succ σ _ 0 hm]
    simp only [runLR_snoc hσ]
    simp only [runLR, one_mul, lintegral_const, measure_univ, mul_one]
    rfl
  rw [h1.1, h1.2, h2.1, h2.2]
  exact ⟨h3 (fun r => ENNReal.ofReal (r - Real.exp ε)) (by fun_prop), h3 (fun r => ENNReal.ofReal (1 - Real.exp ε * r)) (by fun_prop)⟩

end Mixture

/-! ### Error feedback -/

section ErrorFeedback

/-- The error state of the training, as a function of the released history. It starts at zero. In step `t` the state `e` goes to
`e + raw - (clipped + clip C₂ e)`. Here `raw` is the scaled sum of the raw gradients of the batch, and `clipped` is the scaled sum of
the clipped gradients. Both can depend on the history. -/
noncomputable def errorState (C₂ : ℝ) (raw clipped : ∀ t : ℕ, (Fin t → E) → E) : ∀ t : ℕ, (Fin t → E) → E
  | 0, _ => 0
  | t + 1, y =>
    let h : Fin t → E := fun i => y i.castSucc
    errorState C₂ raw clipped t h + raw t h - (clipped t h + clip C₂ (errorState C₂ raw clipped t h))

/-- The mean of the release of step `t`: the clipped gradients plus the clipped error state. -/
noncomputable def releasedMean (C₂ : ℝ) (raw clipped : ∀ t : ℕ, (Fin t → E) → E) (t : ℕ) (h : Fin t → E) : E :=
  clipped t h + clip C₂ (errorState C₂ raw clipped t h)

/-- The scaled sum `a` of the other records (it already contains the factor `1/B`), plus `g/B` in the steps `S`. Here `g` is the vector of the special
record, and `S` is the set of the steps with this record in the batch. -/
noncomputable def addRecord (B : ℝ) (S : Finset ℕ) (a g : ∀ t : ℕ, (Fin t → E) → E) (t : ℕ) (h : Fin t → E) : E :=
  a t h + if t ∈ S then B⁻¹ • g t h else 0

omit [InnerProductSpace ℝ E] in
private lemma measurable_clip_fun [NormedSpace ℝ E] (C : ℝ) : Measurable (clip C : E → E) := by
  unfold clip
  exact (measurable_const.min (measurable_const.div measurable_norm)).smul measurable_id

theorem measurable_errorState (C₂ : ℝ) {raw clipped : ∀ t : ℕ, (Fin t → E) → E} (hraw : ∀ t, Measurable (raw t))
    (hcl : ∀ t, Measurable (clipped t)) (t : ℕ) : Measurable (errorState C₂ raw clipped t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : Measurable fun (y : Fin (t + 1) → E) (i : Fin t) => y i.castSucc := by fun_prop
    exact ((ih.comp h1).add ((hraw t).comp h1)).sub (((hcl t).comp h1).add ((measurable_clip_fun C₂).comp (ih.comp h1)))

theorem measurable_releasedMean (C₂ : ℝ) {raw clipped : ∀ t : ℕ, (Fin t → E) → E} (hraw : ∀ t, Measurable (raw t))
    (hcl : ∀ t, Measurable (clipped t)) (t : ℕ) : Measurable (releasedMean C₂ raw clipped t) :=
  (hcl t).add ((measurable_clip_fun C₂).comp (measurable_errorState C₂ hraw hcl t))

theorem measurable_addRecord (B : ℝ) (S : Finset ℕ) {a g : ∀ t : ℕ, (Fin t → E) → E} (ha : ∀ t, Measurable (a t))
    (hg : ∀ t, Measurable (g t)) (t : ℕ) : Measurable (addRecord B S a g t) := by
  unfold addRecord
  refine (ha t).add ?_
  split_ifs
  exacts [(hg t).const_smul _, measurable_const]

/-- The transcript of `T` steps with error feedback: in step `t` the output is `releasedMean` plus Gaussian noise. -/
noncomputable def errorFeedbackRun (σ : ℝ≥0) (C₂ : ℝ) {raw clipped : ∀ t : ℕ, (Fin t → E) → E} (hraw : ∀ t, Measurable (raw t))
    (hcl : ∀ t, Measurable (clipped t)) (T : ℕ) : Measure (Fin T → E) :=
  meanRun σ (releasedMean C₂ raw clipped) (measurable_releasedMean C₂ hraw hcl) T

/-- The transcript with the special record in the batches of the steps `S`. Its raw gradient is `g`. The record adds `g / B` to the raw
sum and `clip C₁ g / B` to the clipped sum. The error state changes with it. -/
noncomputable def errorFeedbackRunWith (σ : ℝ≥0) (C₁ C₂ B : ℝ) (S : Finset ℕ) {raw clipped g : ∀ t : ℕ, (Fin t → E) → E}
    (hraw : ∀ t, Measurable (raw t)) (hcl : ∀ t, Measurable (clipped t)) (hg : ∀ t, Measurable (g t)) (T : ℕ) :
    Measure (Fin T → E) :=
  errorFeedbackRun σ C₂ (measurable_addRecord B S hraw hg)
    (measurable_addRecord B S hcl (g := fun t h => clip C₁ (g t h)) fun t => (measurable_clip_fun C₁).comp (hg t)) T

/-- The number of steps before `T` that come after the first step of `S`. -/
def stepsAfter (T : ℕ) (S : Finset ℕ) : ℕ := #{t ∈ range T | ∃ s ∈ S, s < t}

/-- If `J` is the first step of `S`, with the count from zero, then `T - 1 - J` steps come after it. -/
theorem stepsAfter_eq (T : ℕ) {S : Finset ℕ} (hS : S.Nonempty) : stepsAfter T S = T - 1 - S.min' hS := by
  have h : {t ∈ range T | ∃ s ∈ S, s < t} = Finset.Ioo (S.min' hS) T := by
    ext t
    simp only [mem_filter, mem_range, Finset.mem_Ioo]
    exact ⟨fun ⟨h1, s, hs, h2⟩ => ⟨(S.min'_le s hs).trans_lt h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, _, S.min'_mem hS, h1⟩⟩
  rw [stepsAfter, h, Nat.card_Ioo]
  omega

/-- The norm budget of the special record for the whole transcript. `#S` is the number of participations. -/
noncomputable def errorBudget (C₁ C₂ B H : ℝ) (T : ℕ) (S : Finset ℕ) : ℝ :=
  (√(#S) * C₁ + min (#S * H) (2 * C₂ * B * √(stepsAfter T S))) / B

section Norms

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
/-- The raw residual `x - clip C x` has the norm `max (‖x‖ - C) 0`. So a bound `G` for the raw gradients gives `H = max (G - C₁) 0`. -/
theorem norm_sub_clip [NormedSpace ℝ F] {C : ℝ} (hC : 0 ≤ C) (x : F) : ‖x - clip C x‖ = max (‖x‖ - C) 0 := by
  by_cases hx : ‖x‖ ≤ C
  · rw [clip_of_norm_le hx, max_eq_right (by linarith)]; simp
  · rw [not_le] at hx
    have hpos : 0 < ‖x‖ := lt_of_le_of_lt hC hx
    have h1 : C / ‖x‖ ≤ 1 := (div_le_one hpos).2 hx.le
    have h2 : x - clip C x = (1 - C / ‖x‖) • x := by rw [clip, min_eq_right h1, sub_smul, one_smul]
    rw [h2, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne', max_eq_left (by linarith)]

omit [InnerProductSpace ℝ F] in
/-- The triangle inequality for the norms of whole transcripts. -/
private lemma sum_norm_add_sq_le (s : Finset ℕ) (u v : ℕ → F) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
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

end Norms

section Account

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {C₁ C₂ B : ℝ} {raw clipped g : ∀ t : ℕ, (Fin t → E) → E} {T : ℕ} {S : Finset ℕ}

/-- The state along a path has the recursion of the energy lemma. -/
private lemma errorState_succ (C₂ : ℝ) (raw clipped : ∀ t : ℕ, (Fin t → E) → E) (y : ℕ → E) (t : ℕ) :
    errorState C₂ raw clipped (t + 1) (fun i => y i)
      = errorState C₂ raw clipped t (fun i => y i) - clip C₂ (errorState C₂ raw clipped t fun i => y i)
        + (raw t (fun i => y i) - clipped t fun i => y i) := by
  simp only [errorState, Fin.val_castSucc]
  abel

/-- The energy lemma for the two error states of one path. -/
private lemma energy_path (hC₂ : 0 ≤ C₂) (y : ℕ → E) {β : ℕ → ℝ}
    (hβ : ∀ t ∈ S, ‖B⁻¹ • g t (fun i => y i) - B⁻¹ • clip C₁ (g t fun i => y i)‖ ≤ β t) (t : ℕ) :
    ∑ i ∈ range t, ‖clip C₂ (errorState C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) i fun k => y k)
          - clip C₂ (errorState C₂ raw clipped i fun k => y k)‖ ^ 2
        + ‖errorState C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t (fun k => y k)
          - errorState C₂ raw clipped t fun k => y k‖ ^ 2
      ≤ (∑ i ∈ range t, if i ∈ S then β i else 0) ^ 2 := by
  refine errorFeedback_energy (convex_closedBall (0 : E) C₂) (isMetricProjection_clip hC₂)
    (e := fun t => errorState C₂ raw clipped t fun k => y k)
    (e' := fun t => errorState C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t fun k => y k)
    rfl t (fun i _ => errorState_succ _ _ _ y i) (fun i _ => errorState_succ _ _ _ y i) fun i _ => ?_
  simp only [addRecord]
  split_ifs with hi
  · refine le_trans (le_of_eq ?_) (hβ i hi)
    congr 1
    abel
  · simp

/-- The whole shift, if `A` is a bound for the released differences of the error state. -/
private lemma shift_le_of_state (hC₁ : 0 ≤ C₁) (hB : 0 < B) (hS : S ⊆ range T) (y : ℕ → E) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∑ t ∈ range T, ‖clip C₂ (errorState C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t fun k => y k)
      - clip C₂ (errorState C₂ raw clipped t fun k => y k)‖ ^ 2 ≤ A ^ 2) :
    ∑ t ∈ range T, ‖releasedMean C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t (fun i => y i)
        - releasedMean C₂ raw clipped t fun i => y i‖ ^ 2 ≤ (√(#S) * C₁ / B + A) ^ 2 := by
  have hB' : 0 ≤ B⁻¹ := inv_nonneg.2 hB.le
  -- the clipped gradients of the record
  have hU : ∑ t ∈ range T, ‖if t ∈ S then B⁻¹ • clip C₁ (g t fun i => y i) else 0‖ ^ 2 ≤ (√(#S) * C₁ / B) ^ 2 := by
    calc _ ≤ ∑ t ∈ range T, if t ∈ S then (B⁻¹ * C₁) ^ 2 else 0 := by
          refine sum_le_sum fun t _ => ?_
          split_ifs
          · rw [norm_smul, Real.norm_of_nonneg hB']
            gcongr
            exact norm_clip_le hC₁ _
          · simp
      _ = _ := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_eq_right.2 hS, div_pow, mul_pow √(#S),
            Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (sum_norm_add_sq_le (range T)
    (fun t => if t ∈ S then B⁻¹ • clip C₁ (g t fun i => y i) else 0) _ (by positivity) hA0 hU hA)
  congr 2
  simp only [releasedMean, addRecord]
  abel

/-- The bound of the released part of the state by the raw residuals. -/
private lemma state_le_residual (hC₂ : 0 ≤ C₂) (hB : 0 < B) {H : ℝ} (hH : ∀ t h, ‖g t h - clip C₁ (g t h)‖ ≤ H) (hS : S ⊆ range T)
    (y : ℕ → E) :
    ∑ t ∈ range T, ‖clip C₂ (errorState C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t fun k => y k)
      - clip C₂ (errorState C₂ raw clipped t fun k => y k)‖ ^ 2 ≤ (#S * H / B) ^ 2 := by
  have hB' : 0 ≤ B⁻¹ := inv_nonneg.2 hB.le
  have h1 := energy_path (C₁ := C₁) (B := B) (S := S) (g := g) (raw := raw) (clipped := clipped) hC₂ y (β := fun _ => B⁻¹ * H)
    (fun t _ => by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hB']
      exact mul_le_mul_of_nonneg_left (hH _ _) hB') T
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_eq_right.2 hS] at h1
  have h2 : (#S : ℝ) * (B⁻¹ * H) = #S * H / B := by ring
  rw [h2] at h1
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h1

/-- The bound of the released part of the state by the radius `C₂`. Before the first participation the two states are equal. -/
private lemma state_le_radius (hC₂ : 0 ≤ C₂) (y : ℕ → E) :
    ∑ t ∈ range T, ‖clip C₂ (errorState C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t fun k => y k)
      - clip C₂ (errorState C₂ raw clipped t fun k => y k)‖ ^ 2 ≤ (2 * C₂ * √(stepsAfter T S)) ^ 2 := by
  have h1 : ∀ t ∈ range T,
      ‖clip C₂ (errorState C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t fun k => y k)
        - clip C₂ (errorState C₂ raw clipped t fun k => y k)‖ ^ 2 ≤ if ∃ s ∈ S, s < t then (2 * C₂) ^ 2 else 0 := by
    intro t _
    split_ifs with hs
    · gcongr
      exact norm_clip_sub_clip_le_two hC₂ _ _
    · have h2 := energy_path (C₁ := C₁) (B := B) (S := S) (g := g) (raw := raw) (clipped := clipped) hC₂ y
        (β := fun i => ‖B⁻¹ • g i (fun k => y k) - B⁻¹ • clip C₁ (g i fun k => y k)‖) (fun i _ => le_rfl) t
      rw [sum_eq_zero fun i hi => ite_eq_right fun hiS => absurd ⟨i, hiS, mem_range.1 hi⟩ hs, zero_pow two_ne_zero] at h2
      have h4 := (le_add_of_nonneg_left (sum_nonneg fun i _ => sq_nonneg _)).trans h2
      have h6 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
      rw [sub_eq_zero.1 h6]
      simp
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_pow (2 * C₂), Real.sq_sqrt (Nat.cast_nonneg _), stepsAfter, mul_comm]

/-- **The norm of the whole shift.** The path `y` of the outputs is the same in both runs. The special record is in the batches of the
steps `S`, and each of its raw residuals `g - clip C₁ g` has a norm of at most `H`. Then the vector of all differences of the means has
a norm of at most `errorBudget`. -/
theorem errorFeedback_shift_le (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B) {H : ℝ} (hH : ∀ t h, ‖g t h - clip C₁ (g t h)‖ ≤ H)
    (hS : S ⊆ range T) (y : ℕ → E) :
    ∑ t ∈ range T, ‖releasedMean C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t (fun i => y i)
        - releasedMean C₂ raw clipped t fun i => y i‖ ^ 2 ≤ errorBudget C₁ C₂ B H T S ^ 2 := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 fun i => y i)
  have hR : √(#S) * C₁ / B + min (#S * H / B) (2 * C₂ * √(stepsAfter T S)) = errorBudget C₁ C₂ B H T S := by
    have h : 2 * C₂ * √(stepsAfter T S) = 2 * C₂ * B * √(stepsAfter T S) / B := by field_simp
    rw [errorBudget, add_div, h, min_div_div_right hB.le]
  rw [← hR]
  refine shift_le_of_state hC₁ hB hS y (by positivity) ?_
  rcases min_choice ((#S : ℝ) * H / B) (2 * C₂ * √(stepsAfter T S)) with h | h <;> rw [h]
  exacts [state_le_residual hC₂ hB hH hS y, state_le_radius hC₂ y]

/-- **The norm of the whole shift without a bound for the raw gradients.** -/
theorem errorFeedback_shift_le_radius (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B) (hS : S ⊆ range T) (y : ℕ → E) :
    ∑ t ∈ range T, ‖releasedMean C₂ (addRecord B S raw g) (addRecord B S clipped fun t h => clip C₁ (g t h)) t (fun i => y i)
        - releasedMean C₂ raw clipped t fun i => y i‖ ^ 2 ≤ (√(#S) * C₁ / B + 2 * C₂ * √(stepsAfter T S)) ^ 2 :=
  shift_le_of_state hC₁ hB hS y (by positivity) (state_le_radius hC₂ y)

omit [InnerProductSpace ℝ E] in
theorem errorBudget_nonneg (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B) {H : ℝ} (hH : 0 ≤ H) (T : ℕ) (S : Finset ℕ) :
    0 ≤ errorBudget C₁ C₂ B H T S := by
  unfold errorBudget; positivity

/-- A simple upper bound for the budget: the number of participations is the only property of `S`. -/
theorem errorBudget_le_simple (hB : 0 < B) (C₁ C₂ H : ℝ) (T : ℕ) (S : Finset ℕ) :
    errorBudget C₁ C₂ B H T S ≤ (√(#S) * C₁ + #S * H) / B := by
  unfold errorBudget
  gcongr
  exact min_le_left _ _

end Account

/-- The common part of the accounts: each bound `R j` for the norm of the whole shift gives an account. -/
private lemma account_of_shift {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0) {C₁ C₂ B : ℝ}
    {raw clipped g : ∀ t : ℕ, (Fin t → E) → E} (hraw : ∀ t, Measurable (raw t)) (hcl : ∀ t, Measurable (clipped t))
    (hg : ∀ t, Measurable (g t)) {T : ℕ} {S : J → Finset ℕ} {R : J → ℝ} (hR : ∀ j, 0 ≤ R j)
    (h : ∀ j (y : ℕ → E), ∑ t ∈ range T,
      ‖releasedMean C₂ (addRecord B (S j) raw g) (addRecord B (S j) clipped fun t h => clip C₁ (g t h)) t (fun i => y i)
        - releasedMean C₂ raw clipped t fun i => y i‖ ^ 2 ≤ R j ^ 2) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) hraw hcl hg T) (errorFeedbackRun σ C₂ hraw hcl T)
      ≤ hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) ∧
    hockeyStick ε (errorFeedbackRun σ C₂ hraw hcl T) (∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) hraw hcl hg T)
      ≤ hockeyStick ε (gaussianReal 0 (σ ^ 2)) (∑ j, ENNReal.ofReal (p j) • gaussianReal (R j) (σ ^ 2)) := by
  have hb := measurable_releasedMean C₂ hraw hcl
  have hb' := fun j => measurable_releasedMean C₂ (measurable_addRecord B (S j) hraw hg)
    (measurable_addRecord B (S j) hcl (g := fun t h => clip C₁ (g t h)) fun t => (measurable_clip_fun C₁).comp (hg t))
  have h1 := adaptive_budget_mixture_le hp hσ hb (m := fun j t h =>
      releasedMean C₂ (addRecord B (S j) raw g) (addRecord B (S j) clipped fun t h => clip C₁ (g t h)) t h
        - releasedMean C₂ raw clipped t h) (fun j t => (hb' j t).sub (hb t)) T hR h ε
  simp only [add_sub_cancel] at h1
  exact h1

/-- **The account for error feedback.** The hidden scenario `j` has the probability `p j`. In this scenario the special record is in the
batches of the steps `S j`. The gradient `g t h` of the record can depend on the whole released history `h`, and its raw residual has a
norm of at most `H`. The batches of the other records are the same in both runs (`raw` and `clipped`). -/
theorem errorFeedback_account {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0) {C₁ C₂ B H : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B) {raw clipped g : ∀ t : ℕ, (Fin t → E) → E} (hraw : ∀ t, Measurable (raw t))
    (hcl : ∀ t, Measurable (clipped t)) (hg : ∀ t, Measurable (g t)) (hH : ∀ t h, ‖g t h - clip C₁ (g t h)‖ ≤ H) {T : ℕ}
    {S : J → Finset ℕ} (hS : ∀ j, S j ⊆ range T) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) hraw hcl hg T) (errorFeedbackRun σ C₂ hraw hcl T)
      ≤ hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal (errorBudget C₁ C₂ B H T (S j)) (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) ∧
    hockeyStick ε (errorFeedbackRun σ C₂ hraw hcl T) (∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) hraw hcl hg T)
      ≤ hockeyStick ε (gaussianReal 0 (σ ^ 2)) (∑ j, ENNReal.ofReal (p j) • gaussianReal (errorBudget C₁ C₂ B H T (S j)) (σ ^ 2)) :=
  account_of_shift hp hσ hraw hcl hg
    (fun j => errorBudget_nonneg hC₁ hC₂ hB ((norm_nonneg _).trans (hH 0 fun _ => 0)) T (S j))
    (fun j y => errorFeedback_shift_le hC₁ hC₂ hB hH (hS j) y) ε

/-- **The account without a bound for the raw gradients.** The error state costs `2 C₂` in each step after the first participation. -/
theorem errorFeedback_account_radius {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0) {C₁ C₂ B : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B) {raw clipped g : ∀ t : ℕ, (Fin t → E) → E} (hraw : ∀ t, Measurable (raw t))
    (hcl : ∀ t, Measurable (clipped t)) (hg : ∀ t, Measurable (g t)) {T : ℕ} {S : J → Finset ℕ} (hS : ∀ j, S j ⊆ range T) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) hraw hcl hg T) (errorFeedbackRun σ C₂ hraw hcl T)
      ≤ hockeyStick ε
          (∑ j, ENNReal.ofReal (p j) • gaussianReal (√(#(S j)) * C₁ / B + 2 * C₂ * √(stepsAfter T (S j))) (σ ^ 2))
          (gaussianReal 0 (σ ^ 2)) ∧
    hockeyStick ε (errorFeedbackRun σ C₂ hraw hcl T) (∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) hraw hcl hg T)
      ≤ hockeyStick ε (gaussianReal 0 (σ ^ 2))
          (∑ j, ENNReal.ofReal (p j) • gaussianReal (√(#(S j)) * C₁ / B + 2 * C₂ * √(stepsAfter T (S j))) (σ ^ 2)) :=
  account_of_shift hp hσ hraw hcl hg (fun j => by positivity)
    (fun j y => errorFeedback_shift_le_radius hC₁ hC₂ hB (hS j) y) ε

/-- **The account with the number of participations only**, from the monotonicity `budgetPair_mono`. -/
theorem errorFeedback_account_count {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0) {C₁ C₂ B H : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B) {raw clipped g : ∀ t : ℕ, (Fin t → E) → E} (hraw : ∀ t, Measurable (raw t))
    (hcl : ∀ t, Measurable (clipped t)) (hg : ∀ t, Measurable (g t)) (hH : ∀ t h, ‖g t h - clip C₁ (g t h)‖ ≤ H) {T : ℕ}
    {S : J → Finset ℕ} (hS : ∀ j, S j ⊆ range T) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) hraw hcl hg T) (errorFeedbackRun σ C₂ hraw hcl T)
      ≤ hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal ((√(#(S j)) * C₁ + #(S j) * H) / B) (σ ^ 2))
          (gaussianReal 0 (σ ^ 2)) ∧
    hockeyStick ε (errorFeedbackRun σ C₂ hraw hcl T) (∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) hraw hcl hg T)
      ≤ hockeyStick ε (gaussianReal 0 (σ ^ 2))
          (∑ j, ENNReal.ofReal (p j) • gaussianReal ((√(#(S j)) * C₁ + #(S j) * H) / B) (σ ^ 2)) := by
  have h1 := errorFeedback_account hp hσ hC₁ hC₂ hB hraw hcl hg hH hS ε
  have h2 := budgetPair_mono hp hσ
    (fun j => errorBudget_nonneg hC₁ hC₂ hB ((norm_nonneg _).trans (hH 0 fun _ => 0)) T (S j))
    (fun j => errorBudget_le_simple hB C₁ C₂ H T (S j)) ε
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Two mixtures with the same weights: a bound for the parts is a bound for the mixtures. -/
private lemma hockeyStick_outside_le {O Ω : Type*} [Fintype O] [MeasurableSpace Ω] {w : O → ℝ} (hw : ∀ o, 0 ≤ w o)
    (hw1 : ∑ o, w o = 1) {M N : O → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞} (h : ∀ o, hockeyStick ε (M o) (N o) ≤ δ) :
    hockeyStick ε (∑ o, ENNReal.ofReal (w o) • M o) (∑ o, ENNReal.ofReal (w o) • N o) ≤ δ := by
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  calc ∑ o, ENNReal.ofReal (w o) * M o S
      ≤ ∑ o, (ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (w o) * N o S) + ENNReal.ofReal (w o) * δ) := by
        refine Finset.sum_le_sum fun o _ => ?_
        rw [mul_left_comm, ← mul_add]
        gcongr
        exact (apply_le_hockeyStick ε (M o) (N o) hS).trans (by gcongr; exact h o)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun o _ => hw o, hw1,
          ENNReal.ofReal_one, one_mul]

/-- **The account with random batches of the other records.** The outside state `o` has the weight `w o` and is independent of the
scenario `j` of the special record. It can contain the random batches of the other records. The bound is the same. -/
theorem errorFeedback_account_outside {O J : Type*} [Fintype O] [Fintype J] {w : O → ℝ} (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0) {C₁ C₂ B H : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B)
    {raw clipped g : O → ∀ t : ℕ, (Fin t → E) → E} (hraw : ∀ o t, Measurable (raw o t)) (hcl : ∀ o t, Measurable (clipped o t))
    (hg : ∀ o t, Measurable (g o t)) (hH : ∀ o t h, ‖g o t h - clip C₁ (g o t h)‖ ≤ H) {T : ℕ} {S : J → Finset ℕ}
    (hS : ∀ j, S j ⊆ range T) (ε : ℝ) :
    hockeyStick ε
        (∑ o, ENNReal.ofReal (w o) • ∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) (hraw o) (hcl o) (hg o) T)
        (∑ o, ENNReal.ofReal (w o) • errorFeedbackRun σ C₂ (hraw o) (hcl o) T)
      ≤ hockeyStick ε (∑ j, ENNReal.ofReal (p j) • gaussianReal (errorBudget C₁ C₂ B H T (S j)) (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) ∧
    hockeyStick ε (∑ o, ENNReal.ofReal (w o) • errorFeedbackRun σ C₂ (hraw o) (hcl o) T)
        (∑ o, ENNReal.ofReal (w o) • ∑ j, ENNReal.ofReal (p j) • errorFeedbackRunWith σ C₁ C₂ B (S j) (hraw o) (hcl o) (hg o) T)
      ≤ hockeyStick ε (gaussianReal 0 (σ ^ 2))
          (∑ j, ENNReal.ofReal (p j) • gaussianReal (errorBudget C₁ C₂ B H T (S j)) (σ ^ 2)) := by
  have h := fun o => errorFeedback_account hp hσ hC₁ hC₂ hB (hraw o) (hcl o) (hg o) (hH o) hS ε
  exact ⟨hockeyStick_outside_le hw hw1 fun o => (h o).1, hockeyStick_outside_le hw hw1 fun o => (h o).2⟩

end ErrorFeedback

end BudgetMix

end DPLean
