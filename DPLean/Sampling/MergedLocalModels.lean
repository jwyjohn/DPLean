import DPLean.Noise.ClassicalGaussianRange
import DPLean.Sampling.LocalStepsAggregation

/-!
# Merged local models: which noise counts when only the average is released

**Read this first.** `N` hospitals start at the same public point. Each of them runs `T` private local steps with per-record clipping
and its own Gaussian noise. Only the sum (or the average) of the `N` final models is released. This file examines the guarantee of
arXiv 2407.19286v2 (24 March 2025, "On Using Secure Aggregation in Differentially Private Federated Learning with Multiple Local
Steps"), Theorem 4.6 with the Gaussian mechanism of its Example 4.3. In the units of this file (clipping norm `1`, noise `N(0, σ² I)` in
each local step of each hospital, one record is added or removed) the accounting of the theorem gives `√(T/N)/σ`-GDP (the paper writes
`S` for our `T`): each of the `T` steps is given the noise of all `N` clients. The result depends on one reading: **the auxiliary values
of the theorem are the hidden local states**, that is, the gradients of a step are computed at the current local model, as in Algorithm 2
of the paper. With this reading
**the inequality as printed fails for these parameters**: all `N ≥ 2`, all `T ≥ 2`, all `σ > 0`, in each finite dimension `d ≥ 1`
(`printedParam_fails`), also with convex losses and stable steps (`printedParam_fails_convex`). The paper states the theorem for `(ε, δ)`:
for each `ε ≥ 0`, the `δ` of the accounting also fails (`convexData_not_approx`, `printedParam_lt` and `deltaGauss_strictMono`).
For this Gaussian case the accounting is valid if the auxiliary values are fixed public values, or functions of the earlier sums over the
clients that the accounting already contains. For the model of this file, `syncRelease_gdp` is the case of a
synchronisation after each step, for the release of the last average.
The data sets of this file are built for the test. We do not say that a trained model of the paper exceeds its budget.

The least valid parameter is `√((T - 1) + 1/N)/σ`, also for gradient fields that do not depend on the step (`mergedSum_gdp_iff`,
`mergedSum_steady_iff`). In the worst case the noise of the other hospitals helps only in the last local step.

## The setting

A record is a gradient field `g_t(x)` that is measurable in the model `x` and can depend on the number `t` of the step (`GradRecord`). The
definition does not require that the field is the gradient of a loss. So the upper bounds cover all losses with measurable gradients, and
the least values `mergedSum_gdp_iff` and `mergedSum_steady_iff` are for all measurable fields. The convex data have genuine convex losses
(`HasConvexLoss`).
A hospital has a finite multiset of records. Its local model starts at `0` and follows `θ_{t+1} = θ_t - ∑_g clip₁(g_t(θ_t)) + ξ_t` with
independent `ξ_t ~ N(0, σ² I)` (`localModel`). The observer sees the sum of the `N` local models after `T` steps (`mergedSum`). Data sets
are adjacent if one record of one hospital is added or removed (`MergeAdj`). The models are in a Euclidean space `E` of any finite
dimension. The average has the same privacy bounds as the sum (`mergedMean_gdp_iff`).

## The results

* `mergedSum_gdp`: for `T ≥ 1` and `σ > 0`, the released sum is `√((T - 1) + 1/N)/σ`-GDP, for all data sets.
* `mergedSum_gdp_iff`: a number `μ₀` is a valid GDP parameter for all pairs of adjacent data sets if and only if
  `μ₀ ≥ √((T - 1) + 1/N)/σ`. `mergedSum_approx_iff` is the same for `(ε, δ)`: the released sum is `(ε, δ)`-DP if and only if `δ` is at least
  the Gaussian profile at this parameter (`ε ≥ 0`).
* `convexData_not_gdp`: hospital `i₀` has only the added record, with the linear loss `-⟪e, x⟫`, `‖e‖ = 1`. Each other hospital has `r`
  records with the loss `‖x‖²/(2r)`. For each `μ₀ < T/(σ √(T + N - 1))` and all large `r`, the released sum is not `μ₀`-GDP for these two
  data sets, in both orders. `convexData_not_approx` is the version for `(ε, δ)`. All losses are convex (`convexData_convex`). The total
  clipped gradient of each hospital is `1`-Lipschitz, and the step size is `1` (`convexData_lipschitz`).
* `printedParam_lt`: `√(T/N)/σ < T/(σ √(T + N - 1))` for all `N, T ≥ 2`. So the printed parameter fails for the convex data
  (`printedParam_fails_convex`).
* `copyData_not_gdp`, `copyData_not_approx`: with `r` more records in hospital `i₀`, active only in the last step, each parameter below
  `√((T - 1) + 1/N)/σ` fails for all large `r`.
* `mergedSum_steady_iff`: the least valid parameter is the same if each record has a steady gradient field, that is, a field that does not
  depend on the step. This is for all `N, T ≥ 1` and all `σ > 0`. The example is `clockData` (`clockData_not_gdp`): the position of the
  local model shows the number of the step. The field of the clock records is measurable, but it is not the gradient of a smooth loss,
  because it has a jump at the switch (not in Lean). For `T = 2` no switch is necessary: the steady field `-(κ/r) x` gives the same local
  model as the copying records (`steadyCopy_two`).
* `ten_hospitals_example`: `N = 10`, `T = 2`, `σ = 5/3`, `ε = 1`. The printed parameter gives `δ ≤ 1/40000`. With convex losses the
  released sum is not `(1, 1/10000)`-DP. With the copying data it is not `(1, 1/100)`-DP. (Numerical values of `δ(1)`: printed
  `1.02 · 10⁻⁵`, convex data in the limit `5.05 · 10⁻⁴`, least valid value `2.386 · 10⁻²`.)
* **The best weights for one synchronised step.** The queries of the hospitals are arbitrary vectors (`PatientAdj`). Hospital `i` has the
  sensitivity `Δᵢ > 0` and the noise `N(0, sᵢ² I)`, `sᵢ > 0`, `μᵢ = Δᵢ/sᵢ`, and a patient can change the queries of at most `h` of the `H`
  hospitals, `1 ≤ h ≤ H`. The least valid patient-level parameter of the weighted sum is `weightParam`
  (`weightedMerge_gdp_iff`). Its smallest value over all nonnegative weights, not all `0`, is `min (minᵢ μᵢ) (h/√(∑ μᵢ⁻²))`, and it is
  attained (`weightParam_isLeast`). For equal hospitals, `h μ/√H < μ` if and only if `H > h²` (`equal_merge_lt_iff`). `Best` means the
  smallest privacy parameter. The utility of the merged model is not considered.

## What stays valid

* One local step: for `T = 1` the least valid parameter is the printed one (`exactParam_one` with `mergedSum_gdp_iff`).
* Synchronisation after each step: if each step starts from the average of all models, the last average is `√(T/N)/σ`-GDP
  (`syncRelease_gdp`). The same bound for the release of all averages is not in Lean.
* Each local model alone, and the joint release of all local models, are `√T/σ`-GDP (`localLaw_gdp`, `allModels_gdp`).
* Not in Lean: clipping and noise one time on the whole update of a client; the composition over communication rounds.

## The proof

*Upper bound.* Release more: the hidden states of all hospitals after `T - 1` steps. This costs `√(T - 1)/σ`, because only the hospital with
the changed record matters. From fixed states, the sum after the last step is a Gaussian with the noise `N(0, N σ² I)`, and the two
centres differ by at most `1` (`mergedSum_succ`). The composition theorem of Gaussian DP gives the result.

*Lower bound.* A hospital with the reset records goes to `0` plus its newest noise in each step, if its state has a norm of at most `r`
(`localModel_pull`). For fixed noises this is true in each step if `r` is large, and then it brings only its last noise to the sum. Hospital
`i₀` keeps the sum of its noises and `T` times the added gradient. In the copying data the last step also multiplies the hidden state `x` of
hospital `i₀` by `N`, if `(N - 1) ‖x‖ ≤ r`. For fixed noises, the released sum
is equal to a linear read-out of the noises plus a shift for all large `r` (`convexData_eventually`, `copyData_eventually`). A privacy
bound that holds for infinitely many `r` passes to this limit (`indist_of_eventually_eq`), and the limit is a Gaussian shift with a
known exact parameter. No tail bound is necessary.

*Steady gradient fields.* Hospital `i₀` has `r` clock records. They push its state by `r e` in each step before the last one, so its
state after `t` steps is near `t r e` for large `r`. In the last step the state is behind the switch at `(T - 3/2) r`, and the records copy
the state relative to `(T - 1) r e`. So the released sum is the limit read-out of the copying data plus the public constant `(T - 1) r e`
(`clockData_eventually`). A public constant does not change the privacy bound.

*Where the printed argument needs more (a written remark, not in Lean).* Adaptive composition permits states that are functions of the
earlier outputs of the composed mechanisms. The local state of a hospital is not a function of the earlier sums over the clients. The
place is the use of Lemma 4.4 (composition over the steps) in the proof of Theorem 4.6. It needs a privacy bound for the next sum when the
earlier sums are given. The composition theorem that the paper cites (arXiv 2106.08567, Theorem 10) states this condition. A sensitivity
bound at one fixed local state does not give this bound. Lemma 4.5 (from the vector of the sums to the total sum) is post-processing, and it
holds when its hypothesis holds.

## Modelling choices

The column on the right is a comparison with the text of arXiv 2407.19286v2. It is not in Lean.

| Choice in this file | Relation to the paper |
|---|---|
| The gradient of step `t` is taken at the hidden local model | Algorithm 2. The proof of Theorem 4.6 calls these values auxiliary values, for example the state after the previous step |
| `N` hospitals with disjoint data; only the sum is released | the setting of the paper (a trusted aggregator releases the sum of the updates) |
| Sum of clipped per-record gradients plus Gaussian noise, no divisor | Algorithm 2. A fixed public divisor of the sum and of its noise is a part of the common step size |
| Clipping norm `1`, step size `1` | a choice of the units (one public constant step size for all hospitals and all steps) |
| Full batch | the case of sampling rate `1`. The paper also uses Poisson sampling, which is not in this file |
| Continuous Gaussian noise | Example 4.3. The experiments of the paper use discrete (Skellam) noise |
| Add or remove one record | sensitivity `1`. For the replacement of a record the values change by a constant factor (not in Lean) |
| Gradient fields that can depend on the step | Algorithm 2 has one fixed loss for each record. The upper bound also permits fields that depend on the step. The lower bounds do not need them: the convex data and the clock data have steady fields |
| The steady field of a clock record has a jump | not the gradient of a smooth loss (not in Lean). The convex data have smooth losses |
| The clipped gradient of `‖x‖²/(2r)` | it is the gradient of a Huber loss (not in Lean) |

## Limits

The theorems say that a parameter is not valid for all data sets. They do not give the parameter of one real training run. This file does
not give the exact worst case for convex losses with stable steps: it gives `T²/(T + N - 1)` as a lower value and `(T - 1) + 1/N` as an
upper value for `σ² μ²`. For `T ≥ 3` the lower bound with steady fields uses a field with a jump. A smooth cut-off function of
`⟪e, x⟫/r` can join the two scalar losses in the zone `(T - 7/4) r < ⟪e, x⟫ < (T - 5/4) r`. This gives a smooth loss that is the same in all
steps, with the same gradients outside the zone. For fixed noises and all large `r` no state
before a step is in this zone, so the same proof gives the same least valid parameter (a written argument, not in Lean).

The least valid parameter is the least number that is valid for all finite data sets. For `N = 1` or `T = 1` the added record alone
reaches it, if its gradient is constant with norm `1`. For `N, T ≥ 2` the theorems give finite examples that approach it. That no pair of
finite data sets reaches it needs an additional argument with two parts. At each test level between `0` and `1` the inequality is strict: the
clipped gradient sum of another hospital is bounded, so its hidden state cannot leave the released sum completely. In the limits of the test
levels `0` and `1` the parameter of a finite pair is at most the printed value `√(T/N)/σ`, because all `N T` noises count there. (All these
statements are written arguments, not in Lean.)

Not in Lean: different noise levels, step sizes and weights of the hospitals in the case of several local steps, and Poisson sampling.
The parameters of the example are a small case chosen for this file. They are not the experiments of the paper.

**A related paper.** arXiv 2604.20985v3 (18 December 2026), Section 6.2, also gives the noise of all models to the merged model. There all
models use the same data, and one record is replaced. The paper discusses that the local models are not fixed, and it uses a bound for
all pairs of hidden states: the merged gradients differ by at most `2 ∑ λᵢ ηᵢ Cᵢ` (Appendices C.6 and C.7). This bound holds if the whole
gradient of each update has a norm of at most `Cᵢ`, as in Section 6.2. We read the sensitivity in Theorems 6.2 and 6.3 as this bound for all
pairs of hidden states; a smaller sensitivity at one common state is not enough for the proof. A sum of many gradients that are clipped one by
one to the norm `Cᵢ` does not satisfy the bound. Their mean satisfies it, and then the noise must have the same scale. Section 2 and Appendix
D.2 of the paper describe per-example clipping. We did not check the noise scale of the experiments. (Not in Lean.)

## Earlier work

* The formula `√((T - 1) + 1/N)/σ` for the merged model, and the verdict on Theorem 4.6 of 2407.19286v2 for hidden local states: NOT FOUND in
  the sources that were searched.
* The idea that other records copy or forget the hidden signal is KNOWN for one model: Annamalai, arXiv 2407.06496, and Cebere et al.,
  arXiv 2405.14457. The fact that the other clients can forget their noise before the aggregation is used in
  `DPLean/Sampling/LocalStepsAggregation.lean`. That file has an asymptotic lower bound for sampled records, the bound `√m/σ` for `m` local
  steps, and the case of one local step. This file has the exact value for a full batch.
* The objection is KNOWN: Malekzadeh et al., arXiv 2101.11693 (2021), Section 2, say that several local steps with secure aggregation may
  violate the sequential assumption of the accountant, because each step starts from the previous local output. They give no lower bound
  and no exact value. 2407.19286v2 cites this remark (footnote 2).
* Related guarantees that also use the noise of several clients for several noisy local steps: arXiv 1812.03224v2, Section 5.2 and Algorithm 4
  (each party divides its noise variance by `t - 1`, where `t` is the least number of honest parties that do not collude); arXiv 2003.13761v4,
  Theorem 1 (the factor `1/r` in the cost, for `r` selected devices, Section V); arXiv 2111.09278v3, Theorem 4.1 (the proof uses the number
  `l M` of selected users, for an observer who is not the server). This file gives no verdict on them.
* The best weights for one step: FOLLOWS EASILY from the geometry of the sum of the `h` largest entries: Zeng and Figueiredo,
  arXiv 1409.4271v5, Theorem 1, gives the atoms of the ordered weighted `ℓ₁` norm, and the largest value of `∑ xᵢ²/μᵢ²` over these atoms
  gives the formula.

The statements about the papers in this docstring are not in Lean. They come from a comparison with the versions named here.
Some of the earlier works are named without a version number.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

set_option linter.unusedSectionVars false

namespace DPLean.MergedLocal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The model: records, local runs, the released sum -/

variable (E) in
/-- **A record**: a gradient field `grad t x` at the model `x`, before the clipping. The field can depend on
the number `t` of the local step (`t = 0, 1, …`). It must be measurable in `x`. It has no bound: the mechanism clips it. The definition does
not require that the field is the gradient of a loss (`HasConvexLoss` is the condition for a convex loss). -/
structure GradRecord where
  /-- The gradient at step `t` and model `x`, before the clipping. -/
  grad : ℕ → E → E
  /-- The gradient is a measurable function of the model. -/
  measurable_grad : ∀ t, Measurable (grad t)

/-- The sum of the clipped gradients of the records `d` of one hospital: `∑_{g ∈ d} clip₁ (g_t(x))`. -/
noncomputable def gradSum (d : Multiset (GradRecord E)) (t : ℕ) (x : E) : E :=
  (d.map fun g => clip 1 (g.grad t x)).sum

/-- **Noisy descent** from the public point `0` with the total gradients `G t` and the fixed noises `ξ t`:
`θ₀ = 0` and `θ_{t+1} = θ_t - G_t(θ_t) + ξ_t`. -/
def runSteps (G : ℕ → E → E) (ξ : ℕ → E) : ℕ → E
  | 0 => 0
  | t + 1 => runSteps G ξ t - G t (runSteps G ξ t) + ξ t

/-- **The local model** of a hospital with the records `d` after `T` steps, for the fixed noises `ξ 0, ξ 1, …`:
`θ₀ = 0` and `θ_{t+1} = θ_t - ∑_{g ∈ d} clip₁ (g_t(θ_t)) + ξ_t`. -/
noncomputable def localModel (d : Multiset (GradRecord E)) (ξ : ℕ → E) (T : ℕ) : E :=
  runSteps (gradSum d) ξ T

variable (E) in
/-- The noises of one hospital: independent `N(0, σ² I)`, one for each step. -/
noncomputable def stepNoise (σ : ℝ) : Measure (ℕ → E) :=
  Measure.infinitePi fun _ : ℕ => isoGaussian E σ

variable (E) in
/-- The noises of `N` hospitals: independent `N(0, σ² I)`, one for each hospital and each step. -/
noncomputable def allNoise (N : ℕ) (σ : ℝ) : Measure (Fin N → ℕ → E) :=
  Measure.pi fun _ => stepNoise E σ

/-- **The release**: the law of the sum of the `N` local models after `T` steps. The observer sees only this sum. -/
noncomputable def mergedSum {N : ℕ} (σ : ℝ) (T : ℕ) (D : Fin N → Multiset (GradRecord E)) :
    Measure E :=
  (allNoise E N σ).map fun ξ => ∑ i, localModel (D i) (ξ i) T

/-- The law of the average of the `N` local models after `T` steps. -/
noncomputable def mergedMean {N : ℕ} (σ : ℝ) (T : ℕ) (D : Fin N → Multiset (GradRecord E)) :
    Measure E :=
  (allNoise E N σ).map fun ξ => (N : ℝ)⁻¹ • ∑ i, localModel (D i) (ξ i) T

/-- **Adjacency**: one record is added to the data of one hospital, or removed from it. -/
def MergeAdj {N : ℕ} {R : Type*} (D D' : Fin N → Multiset R) : Prop :=
  ∃ (i₀ : Fin N) (g : R), (D' i₀ = g ::ₘ D i₀ ∨ D i₀ = g ::ₘ D' i₀) ∧ ∀ i, i ≠ i₀ → D' i = D i

/-- **The printed GDP parameter** of the released sum: each of the `T` steps gets the noise of all `N` clients. -/
noncomputable def printedParam (N T : ℕ) (σ : ℝ) : ℝ := √(T / N) / σ

/-- **The least valid GDP parameter**: the full local cost of `T - 1` steps, and the noise of all `N` clients only in the
last step. -/
noncomputable def exactParam (N T : ℕ) (σ : ℝ) : ℝ := √((T - 1 : ℝ) + 1 / N) / σ

instance stepNoise_prob (σ : ℝ) : IsProbabilityMeasure (stepNoise E σ) := by
  unfold stepNoise; infer_instance

instance allNoise_prob (N : ℕ) (σ : ℝ) : IsProbabilityMeasure (allNoise E N σ) := by
  unfold allNoise; infer_instance

/-- The clipped sum without records is `0`. -/
@[simp] theorem gradSum_zero (t : ℕ) (x : E) :
    gradSum (0 : Multiset (GradRecord E)) t x = 0 := by
  simp [gradSum]

/-- One more record adds its clipped gradient. -/
theorem gradSum_cons (g : GradRecord E) (d : Multiset (GradRecord E)) (t : ℕ) (x : E) :
    gradSum (g ::ₘ d) t x = clip 1 (g.grad t x) + gradSum d t x := by
  simp [gradSum]

/-- The clipped sum of `r` equal records. -/
theorem gradSum_replicate (g : GradRecord E) (r t : ℕ) (x : E) :
    gradSum (Multiset.replicate r g) t x = r • clip 1 (g.grad t x) := by
  simp [gradSum]

/-- The clipped sum is a measurable function of the model. -/
theorem measurable_gradSum (d : Multiset (GradRecord E)) (t : ℕ) : Measurable (gradSum d t) := by
  induction d using Multiset.induction_on with
  | empty =>
    rw [show gradSum (0 : Multiset (GradRecord E)) t = fun _ => 0 from funext (gradSum_zero t)]
    exact measurable_const
  | cons g d ih =>
    have : gradSum (g ::ₘ d) t = fun x => clip 1 (g.grad t x) + gradSum d t x :=
      funext (gradSum_cons g d t)
    rw [this]
    exact ((sun_measurable_clip zero_le_one).comp (g.measurable_grad t)).add ih

/-- The state of a noisy descent is a measurable function of the noises. -/
theorem measurable_runSteps {G : ℕ → E → E} (hG : ∀ t, Measurable (G t)) (t : ℕ) :
    Measurable fun ξ : ℕ → E => runSteps G ξ t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (ih.sub ((hG t).comp ih)).add (measurable_pi_apply t)

/-- The local model is a measurable function of the noises. -/
theorem measurable_localModel (d : Multiset (GradRecord E)) (t : ℕ) :
    Measurable fun ξ : ℕ → E => localModel d ξ t :=
  measurable_runSteps (measurable_gradSum d) t

/-- The sum of the local models is a measurable function of the noises. -/
theorem measurable_release {N : ℕ} (T : ℕ) (D : Fin N → Multiset (GradRecord E)) :
    Measurable fun ξ : Fin N → ℕ → E => ∑ i, localModel (D i) (ξ i) T :=
  Finset.measurable_sum _ fun i _ => (measurable_localModel (D i) T).comp (measurable_pi_apply i)

instance mergedSum_prob {N : ℕ} (σ : ℝ) (T : ℕ) (D : Fin N → Multiset (GradRecord E)) :
    IsProbabilityMeasure (mergedSum σ T D) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_release T D).aemeasurable).2 inferInstance

/-- **Adjacent data sets change the clipped sum by at most `1`** at each step, from the same local state. -/
theorem norm_gradSum_sub_le {N : ℕ} {D D' : Fin N → Multiset (GradRecord E)} {i₀ : Fin N}
    {g : GradRecord E} (h : D' i₀ = g ::ₘ D i₀ ∨ D i₀ = g ::ₘ D' i₀) (t : ℕ) (x : E) :
    ‖gradSum (D i₀) t x - gradSum (D' i₀) t x‖ ≤ 1 := by
  rcases h with h | h
  · rw [h, gradSum_cons, norm_sub_rev, add_sub_cancel_right]
    exact norm_clip_le zero_le_one _
  · rw [h, gradSum_cons, add_sub_cancel_right]
    exact norm_clip_le zero_le_one _

/-- The symmetry of the adjacency. -/
theorem MergeAdj.symm {N : ℕ} {R : Type*} {D D' : Fin N → Multiset R} (h : MergeAdj D D') :
    MergeAdj D' D := by
  obtain ⟨i₀, g, h1, h2⟩ := h
  exact ⟨i₀, g, h1.symm, fun i hi => (h2 i hi).symm⟩

/-! ### The upper bound -/

/-- **One Gaussian step after a private state.** The state is `μ`-GDP close under the two data sets. From each fixed state the
two centres differ by at most `1`, and the step adds the noise `N(0, s² I)`. Then the output is `√(μ² + 1/s²)`-GDP close. -/
theorem gdp_step {A : Type u} [MeasurableSpace A] {P Q : Measure A} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {μ s : ℝ} (hs : 0 < s) (h : Indist (Curve.gdp μ) P Q) {F F' : A → E}
    (hF : Measurable F) (hF' : Measurable F') (hd : ∀ a, ‖F a - F' a‖ ≤ 1) :
    Indist (Curve.gdp √(μ ^ 2 + (1 / s) ^ 2))
      ((P.prod (isoGaussian E s)).map fun p => F p.1 + p.2)
      ((Q.prod (isoGaussian E s)).map fun p => F' p.1 + p.2) := by
  let κ : (A → E) → Kernel A E := fun F =>
    (Kernel.id ×ₖ Kernel.const A (isoGaussian E s)).map fun p : A × E => F p.1 + p.2
  have hm : ∀ {F : A → E}, Measurable F → Measurable fun p : A × E => F p.1 + p.2 :=
    fun hF => (hF.comp measurable_fst).add measurable_snd
  have hκ : ∀ {F : A → E}, Measurable F → ∀ a,
      κ F a = (isoGaussian E s).map fun z => F a + z := by
    intro F hF a
    change (Kernel.map _ _) a = _
    rw [Kernel.map_apply _ (hm hF), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map (hm hF) measurable_prodMk_left]
    rfl
  have hM : ∀ {F : A → E}, Measurable F → IsMarkovKernel (κ F) := fun hF =>
    Kernel.IsMarkovKernel.map _ (hm hF)
  have hb : ∀ {F : A → E}, Measurable F → ∀ (P : Measure A) [IsProbabilityMeasure P],
      (P.prod (isoGaussian E s)).map (fun p => F p.1 + p.2) = P.bind (κ F) := by
    intro F hF P _
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (hm hF), Measure.lintegral_bind (κ F).aemeasurable hf.aemeasurable,
      lintegral_prod (fun p : A × E => f (F p.1 + p.2)) (hf.comp (hm hF)).aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [hκ hF, lintegral_map hf (measurable_const_add _)]
  have := hM hF
  have := hM hF'
  rw [hb hF, hb hF']
  refine (gdp_composes μ (1 / s)).bind h fun a => ?_
  rw [hκ hF, hκ hF']
  exact (ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).indist_of_dist_le
    (by rw [dist_eq_norm]; exact hd a)

/-- The law of the state of a noisy descent after `T` steps, with the noise `N(0, σ² I)` in each step. -/
noncomputable def stepsLaw (σ : ℝ) (G : ℕ → E → E) (T : ℕ) : Measure E :=
  (stepNoise E σ).map fun ξ => runSteps G ξ T

/-- The law of a noisy descent is a probability measure. -/
theorem stepsLaw_prob (σ : ℝ) {G : ℕ → E → E} (hG : ∀ t, Measurable (G t)) (T : ℕ) :
    IsProbabilityMeasure (stepsLaw σ G T) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_runSteps hG T).aemeasurable).2 inferInstance

/-- The state after `t` steps depends only on the noises of these steps. -/
theorem runSteps_factor {G : ℕ → E → E} (hG : ∀ t, Measurable (G t)) (t : ℕ) :
    ∃ g : ({i // i ∈ Finset.range t} → E) → E, Measurable g ∧
      (fun ξ : ℕ → E => runSteps G ξ t) = g ∘ fun ξ i => ξ i := by
  induction t with
  | zero => exact ⟨fun _ => 0, measurable_const, rfl⟩
  | succ t ih =>
    obtain ⟨g, hg, he⟩ := ih
    have hr : Measurable fun (y : {i // i ∈ Finset.range (t + 1)} → E)
        (i : {i // i ∈ Finset.range t}) => y ⟨i, Finset.mem_range.2
          ((Finset.mem_range.1 i.2).trans (Nat.lt_succ_self _))⟩ :=
      Measurable.of_eval fun i => measurable_pi_apply _
    refine ⟨fun y => g (fun i => y ⟨i, Finset.mem_range.2
      ((Finset.mem_range.1 i.2).trans (Nat.lt_succ_self _))⟩) - G t (g (fun i => y ⟨i,
        Finset.mem_range.2 ((Finset.mem_range.1 i.2).trans (Nat.lt_succ_self _))⟩))
        + y ⟨t, Finset.self_mem_range_succ _⟩, ?_, ?_⟩
    · exact ((hg.comp hr).sub ((hG t).comp (hg.comp hr))).add (measurable_pi_apply _)
    · funext ξ
      have h1 : runSteps G ξ t = g fun i => ξ i := congrFun he ξ
      simp only [runSteps, h1, Function.comp]

/-- **One more step**: the noise of the last step is independent of the earlier state. -/
theorem stepsLaw_succ (σ : ℝ) {G : ℕ → E → E} (hG : ∀ t, Measurable (G t)) (T : ℕ) :
    stepsLaw σ G (T + 1) = ((stepsLaw σ G T).prod (isoGaussian E σ)).map
      fun p => (p.1 - G T p.1) + p.2 := by
  have hind : IndepFun (fun ξ : ℕ → E => runSteps G ξ T) (fun ξ => ξ T) (stepNoise E σ) := by
    obtain ⟨g, hg, he⟩ := runSteps_factor hG T
    have h0 : iIndepFun (fun (i : ℕ) (ξ : ℕ → E) => ξ i) (stepNoise E σ) :=
      iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
    have h := h0.indepFun_finset (Finset.range T) {T} (by simp) fun i => measurable_pi_apply i
    rw [he]
    exact h.comp hg (measurable_pi_apply (⟨T, Finset.mem_singleton_self _⟩ : ({T} : Finset ℕ)))
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_runSteps hG T).aemeasurable
    (measurable_pi_apply T).aemeasurable).1 hind
  have e : (stepNoise E σ).map (fun ξ => ξ T) = isoGaussian E σ :=
    Measure.infinitePi_map_eval _ T
  rw [e] at h
  have hs : Measurable fun p : E × E => (p.1 - G T p.1) + p.2 :=
    (measurable_fst.sub ((hG T).comp measurable_fst)).add measurable_snd
  rw [show (stepsLaw σ G T).prod (isoGaussian E σ) = _ from h.symm, Measure.map_map hs
    ((measurable_runSteps hG T).prodMk (measurable_pi_apply T))]
  rfl

/-- **The composition of `T` steps**: if the total gradients of the two runs differ by at most `1` at each step and each state,
the final states are `√T/σ`-GDP close. -/
theorem stepsLaw_gdp {σ : ℝ} (hσ : 0 < σ) {G G' : ℕ → E → E} (hG : ∀ t, Measurable (G t))
    (hG' : ∀ t, Measurable (G' t)) (h : ∀ t x, ‖G t x - G' t x‖ ≤ 1) (T : ℕ) :
    Indist (Curve.gdp (√T / σ)) (stepsLaw σ G T) (stepsLaw σ G' T) := by
  induction T with
  | zero => simpa [stepsLaw, runSteps, Curve.gdp_zero] using Indist.refl _
  | succ T ih =>
    have := stepsLaw_prob σ hG T
    have := stepsLaw_prob σ hG' T
    have h1 := gdp_step hσ ih (measurable_id.sub (hG T)) (measurable_id.sub (hG' T)) (fun x => by
        simp only [Pi.sub_apply, id, sub_sub_sub_cancel_left]
        rw [norm_sub_rev]; exact h T x)
    have e : √((√T / σ) ^ 2 + (1 / σ) ^ 2) = √((T + 1 : ℕ) : ℝ) / σ := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
      push_cast; simp
    rw [e] at h1
    rwa [stepsLaw_succ σ hG, stepsLaw_succ σ hG']

/-- The law of the local model of one hospital after `T` steps. -/
noncomputable def localLaw (σ : ℝ) (d : Multiset (GradRecord E)) (T : ℕ) : Measure E :=
  stepsLaw σ (gradSum d) T

instance localLaw_prob (σ : ℝ) (d : Multiset (GradRecord E)) (T : ℕ) :
    IsProbabilityMeasure (localLaw σ d T) := stepsLaw_prob σ (measurable_gradSum d) T

/-- One more step of one hospital. -/
theorem localLaw_succ (σ : ℝ) (d : Multiset (GradRecord E)) (T : ℕ) :
    localLaw σ d (T + 1) = ((localLaw σ d T).prod (isoGaussian E σ)).map
      fun p => (p.1 - gradSum d T p.1) + p.2 := stepsLaw_succ σ (measurable_gradSum d) T

/-- **The guarantee of one local model**: `T` local steps are `√T/σ`-GDP. -/
theorem localLaw_gdp {σ : ℝ} (hσ : 0 < σ) {d d' : Multiset (GradRecord E)}
    (h : ∀ t x, ‖gradSum d t x - gradSum d' t x‖ ≤ 1) (T : ℕ) :
    Indist (Curve.gdp (√T / σ)) (localLaw σ d T) (localLaw σ d' T) :=
  stepsLaw_gdp hσ (measurable_gradSum d) (measurable_gradSum d') h T

/-- If only one factor of a product law changes, the GDP bound of this factor is a bound for the product. -/
theorem pi_gdp_one_factor {N : ℕ} (μ μ' : Fin N → Measure E) [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, IsProbabilityMeasure (μ' k)] (k₀ : Fin N) (h : ∀ k, k ≠ k₀ → μ' k = μ k) {θ : ℝ}
    (hθ : 0 ≤ θ) (h0 : Indist (Curve.gdp θ) (μ k₀) (μ' k₀)) :
    Indist (Curve.gdp θ) (Measure.pi μ) (Measure.pi μ') := by
  obtain _ | N := N
  · exact k₀.elim0
  have e : ∀ ν : Fin (N + 1) → Measure E, (∀ k, IsProbabilityMeasure (ν k)) → Measure.pi ν
      = ((ν k₀).prod (Measure.pi fun j => ν (k₀.succAbove j))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ => E) k₀).symm := by
    intro ν hν
    exact ((measurePreserving_piFinSuccAbove ν k₀).symm _).map_eq.symm
  have hrest : (fun j => μ' (k₀.succAbove j)) = fun j => μ (k₀.succAbove j) :=
    funext fun j => h _ (Fin.succAbove_ne k₀ j)
  rw [e μ inferInstance, e μ' inferInstance, hrest]
  refine Indist.map ?_ (MeasurableEquiv.measurable _)
  rw [← Measure.compProd_const, ← Measure.compProd_const]
  have h2 := (gdp_composes θ 0).comp (μ k₀) (μ' k₀)
    (Kernel.const E (Measure.pi fun j => μ (k₀.succAbove j)))
    (Kernel.const E (Measure.pi fun j => μ (k₀.succAbove j))) h0
    (fun _ => by rw [Curve.gdp_zero]; exact Indist.refl _)
  rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hθ] at h2

/-- The joint law of all local models is a product. -/
theorem allModels_law {N : ℕ} (σ : ℝ) (T : ℕ) (D : Fin N → Multiset (GradRecord E)) :
    (allNoise E N σ).map (fun ξ i => localModel (D i) (ξ i) T)
      = Measure.pi fun i => localLaw σ (D i) T := by
  have : ∀ i, SigmaFinite ((stepNoise E σ).map fun ξ => localModel (D i) ξ T) := fun i =>
    inferInstanceAs (SigmaFinite (localLaw σ (D i) T))
  exact Measure.pi_map_pi (f := fun i ξ => localModel (D i) ξ T)
    fun i => (measurable_localModel (D i) T).aemeasurable

/-- **The guarantee of the joint release of all local models**: `√T/σ`-GDP. -/
theorem allModels_gdp {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (T : ℕ) :
    DP (MergeAdj (N := N)) (Curve.gdp (√T / σ))
      fun D : Fin N → Multiset (GradRecord E) =>
        (allNoise E N σ).map fun ξ i => localModel (D i) (ξ i) T := by
  rintro D D' ⟨i₀, g, h1, h2⟩
  change Indist _ ((allNoise E N σ).map _) ((allNoise E N σ).map _)
  rw [allModels_law, allModels_law]
  exact pi_gdp_one_factor _ _ i₀ (fun i hi => by rw [h2 i hi]) (by positivity)
    (localLaw_gdp hσ (norm_gradSum_sub_le h1) T)

/-- **The merged last step.** The sum after `T + 1` steps is a function of the hidden states after `T` steps plus one noise
`N(0, N σ² I)` that is independent of these states. -/
theorem mergedSum_succ {N : ℕ} (σ : ℝ) (T : ℕ) (D : Fin N → Multiset (GradRecord E)) :
    mergedSum σ (T + 1) D = ((Measure.pi fun i => localLaw σ (D i) T).prod
      (isoGaussian E (σ * √N))).map fun p => (∑ i, (p.1 i - gradSum (D i) T (p.1 i))) + p.2 := by
  have hf : ∀ i, Measurable fun p : E × E => (p.1 - gradSum (D i) T p.1) + p.2 := fun i =>
    (measurable_fst.sub ((measurable_gradSum _ T).comp measurable_fst)).add measurable_snd
  have h1 : mergedSum σ (T + 1) D
      = (Measure.pi fun i => localLaw σ (D i) (T + 1)).map fun x => ∑ i, x i := by
    have hj : Measurable fun (ξ : Fin N → ℕ → E) i => localModel (D i) (ξ i) (T + 1) :=
      Measurable.of_eval fun i => (measurable_localModel (D i) (T + 1)).comp (measurable_pi_apply i)
    rw [← allModels_law, Measure.map_map (by fun_prop) hj]
    rfl
  have h2 : (Measure.pi fun i => localLaw σ (D i) (T + 1))
      = (Measure.pi fun i => (localLaw σ (D i) T).prod (isoGaussian E σ)).map
        fun z i => (((z i).1 - gradSum (D i) T (z i).1) + (z i).2) := by
    have : ∀ i, SigmaFinite (((localLaw σ (D i) T).prod (isoGaussian E σ)).map
        fun p => (p.1 - gradSum (D i) T p.1) + p.2) := fun i => by
      rw [← localLaw_succ]; infer_instance
    rw [Measure.pi_map_pi (f := fun i (p : E × E) => (p.1 - gradSum (D i) T p.1) + p.2)
      fun i => (hf i).aemeasurable]
    simp_rw [← localLaw_succ]
  have h3 := measurePreserving_arrowProdEquivProdArrow E E (Fin N)
    (fun i => localLaw σ (D i) T) (fun _ => isoGaussian E σ)
  have h4 := sun_noise_sum (S := Fin N) (E := E) σ
  rw [Fintype.card_fin] at h4
  have hG : Measurable fun x : Fin N → E => ∑ i, (x i - gradSum (D i) T (x i)) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).sub
      ((measurable_gradSum _ T).comp (measurable_pi_apply i))
  have h5 : (Measure.pi fun i => localLaw σ (D i) T).prod (isoGaussian E (σ * √N))
      = ((Measure.pi fun i => localLaw σ (D i) T).prod
          (Measure.pi fun _ : Fin N => isoGaussian E σ)).map
        (Prod.map id fun z => ∑ i, z i) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, h4]
  have hj : Measurable fun (z : Fin N → E × E) i => ((z i).1 - gradSum (D i) T (z i).1) + (z i).2 :=
    Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hG' : Measurable fun p : (Fin N → E) × E =>
      (∑ i, (p.1 i - gradSum (D i) T (p.1 i))) + p.2 := (hG.comp measurable_fst).add measurable_snd
  rw [h1, h2, h5, ← h3.map_eq, Measure.map_map (by fun_prop) hj,
    Measure.map_map (measurable_id.prodMap (by fun_prop)) h3.measurable,
    Measure.map_map hG'
      ((measurable_id.prodMap (by fun_prop)).comp h3.measurable)]
  congr 1
  funext z
  simp only [Function.comp, MeasurableEquiv.arrowProdEquivProdArrow, Prod.map]
  exact Finset.sum_add_distrib

/-- **The upper bound.** For each data set and each family of clipped gradient fields, the released sum of the `N` local models
after `T ≥ 1` local steps is `√((T - 1) + 1/N)/σ`-GDP. -/
theorem mergedSum_gdp {N T : ℕ} (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) :
    DP (MergeAdj (N := N)) (Curve.gdp (exactParam N T σ))
      (mergedSum (E := E) σ T) := by
  obtain ⟨T, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  rintro D D' ⟨i₀, g, h1, h2⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i₀
  have hs : 0 < σ * √N := by positivity
  have h3 := pi_gdp_one_factor (fun i => localLaw σ (D i) T) (fun i => localLaw σ (D' i) T) i₀
    (fun i hi => by rw [h2 i hi]) (by positivity)
    (localLaw_gdp hσ (norm_gradSum_sub_le h1) T)
  have hG : ∀ D : Fin N → Multiset (GradRecord E),
      Measurable fun x : Fin N → E => ∑ i, (x i - gradSum (D i) T (x i)) := fun D =>
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).sub
      ((measurable_gradSum _ T).comp (measurable_pi_apply i))
  have h4 := gdp_step hs h3 (hG D) (hG D') (fun x => by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · rw [sub_sub_sub_cancel_left, norm_sub_rev]
      exact norm_gradSum_sub_le h1 T (x i₀)
    · intro i _ hi
      rw [h2 i hi, sub_self]
    · exact fun h => absurd (Finset.mem_univ _) h)
  have e : √((√T / σ) ^ 2 + (1 / (σ * √N)) ^ 2) = exactParam N (T + 1) σ := by
    rw [exactParam, div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt hN.le, one_pow, show (T : ℝ) / σ ^ 2 + 1 / (σ ^ 2 * N)
        = (((T + 1 : ℕ) : ℝ) - 1 + 1 / N) / σ ^ 2 by push_cast; field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [e] at h4
  rwa [mergedSum_succ, mergedSum_succ]

/-! ### Linear combinations of the noises -/

/-- The characteristic function of `N(0, σ² I)`. -/
theorem iso_charFun (σ : ℝ) (t : E) :
    charFun (isoGaussian E σ) t = Complex.exp ((-(σ ^ 2 * ‖t‖ ^ 2) / 2 : ℝ) : ℂ) := by
  rw [isoGaussian, charFun_map_smul, charFun_stdGaussian, norm_smul, ← Complex.ofReal_pow, mul_pow,
    Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

/-- A multiple of the noise `N(0, σ² I)` is `N(0, c² σ² I)`. -/
theorem iso_smul (c σ : ℝ) :
    (isoGaussian E σ).map (fun x => c • x) = isoGaussian E (c * σ) := by
  rw [isoGaussian, isoGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  exact smul_smul c σ x

/-- **The sum of independent noises with different scales** is `N(0, (∑ sᵢ²) I)`. -/
theorem iso_sum {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (Measure.pi fun i => isoGaussian E (s i)).map (fun z => ∑ i, z i)
      = isoGaussian E √(∑ i, s i ^ 2) := by
  have hm : Measurable fun z : ι → E => ∑ i, z i := by fun_prop
  have : IsProbabilityMeasure ((Measure.pi fun i => isoGaussian E (s i)).map fun z => ∑ i, z i) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [iso_charFun, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ z : ι → E, Complex.exp ((inner ℝ (∑ i, z i) t : ℝ) * Complex.I)
        = ∏ i, Complex.exp ((inner ℝ (z i) t : ℝ) * Complex.I) := by
    intro z
    rw [← Complex.exp_sum, sum_inner, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod
    (f := fun _ (x : E) => Complex.exp ((inner ℝ x t : ℝ) * Complex.I))]
  simp_rw [← charFun_apply, iso_charFun]
  rw [← Complex.exp_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← Complex.ofReal_sum]
  congr 2
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_div]

/-- A linear combination of the noises of one hospital. -/
theorem stepNoise_lin (σ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (stepNoise E σ).map (fun ξ => ∑ t ∈ Finset.range n, a t • ξ t)
      = isoGaussian E √(∑ t ∈ Finset.range n, (a t * σ) ^ 2) := by
  have h1 : (stepNoise E σ).map (Finset.range n).restrict
      = Measure.pi fun _ : Finset.range n => isoGaussian E σ := Measure.infinitePi_map_restrict _
  have : ∀ i : Finset.range n, SigmaFinite ((isoGaussian E σ).map fun x => a i • x) := fun i => by
    rw [iso_smul]; infer_instance
  have h2 := Measure.pi_map_pi (μ := fun _ : Finset.range n => isoGaussian E σ)
    (f := fun i x => a i • x) fun i => (by fun_prop : Measurable fun x : E => a i • x).aemeasurable
  simp_rw [iso_smul] at h2
  have h3 := iso_sum (E := E) fun i : Finset.range n => a i * σ
  have hm : Measurable fun (x : Finset.range n → E) (i : Finset.range n) => a i • x i := by fun_prop
  rw [← h2, ← h1, Measure.map_map hm (Finset.measurable_restrict _),
    Measure.map_map (by fun_prop) (hm.comp (Finset.measurable_restrict _)),
    Finset.sum_coe_sort (Finset.range n) fun t => (a t * σ) ^ 2] at h3
  rw [← h3]
  congr 1
  funext ξ
  exact (Finset.sum_coe_sort (Finset.range n) fun t => a t • ξ t).symm

/-- A linear combination of the noises of all hospitals. -/
theorem allNoise_lin {N : ℕ} (σ : ℝ) (a : Fin N → ℕ → ℝ) (n : ℕ) :
    (allNoise E N σ).map (fun ξ => ∑ i, ∑ t ∈ Finset.range n, a i t • ξ i t)
      = isoGaussian E √(∑ i, ∑ t ∈ Finset.range n, (a i t * σ) ^ 2) := by
  have hm : ∀ i, Measurable fun ξ : ℕ → E => ∑ t ∈ Finset.range n, a i t • ξ t := fun i => by
    fun_prop
  have : ∀ i, SigmaFinite ((stepNoise E σ).map fun ξ => ∑ t ∈ Finset.range n, a i t • ξ t) :=
    fun i => by rw [stepNoise_lin]; infer_instance
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin N => stepNoise E σ)
    (f := fun i ξ => ∑ t ∈ Finset.range n, a i t • ξ t) fun i => (hm i).aemeasurable
  simp_rw [stepNoise_lin] at h2
  have h3 := iso_sum (E := E) fun i => √(∑ t ∈ Finset.range n, (a i t * σ) ^ 2)
  have hj : Measurable fun (ξ : Fin N → ℕ → E) i => ∑ t ∈ Finset.range n, a i t • ξ i t :=
    Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  rw [← h2, Measure.map_map (by fun_prop) hj] at h3
  simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3
  exact h3

/-! ### The limit principle -/

/-- **A curve that keeps its inequality in the limit**: if `p r → p'`, `q r → q' ≤ 1` and `q r ≤ c (p r)` for infinitely many `r`, then
`q' ≤ c p'`. -/
def LimitCurve (c : Curve) : Prop :=
  ∀ (p q : ℕ → ℝ≥0∞) (p' q' : ℝ≥0∞), q' ≤ 1 → Tendsto p atTop (𝓝 p') → Tendsto q atTop (𝓝 q') →
    (∃ᶠ r in atTop, q r ≤ c (p r)) → q' ≤ c p'

/-- The GDP curves keep their inequality in the limit. -/
theorem limitCurve_gdp (μ : ℝ) : LimitCurve (Curve.gdp μ) := by
  intro p q p' q' hq' hp hq h
  refine Curve.le_gdp_iff.2 ⟨fun t ht => ?_, hq'.trans (le_max_right _ _)⟩
  have key : ∀ t' > t, q' ≤ Curve.stdNormalCDF (t' + μ) := by
    intro t' ht'
    refine le_of_tendsto_of_frequently hq ?_
    have h3 := hp.eventually_lt_const (ht.trans_lt (Curve.stdNormalCDF_strictMono ht'))
    exact (h.and_eventually h3).mono fun r hr => (Curve.le_gdp_iff.1 hr.1).1 t' hr.2.le
  have hc : Tendsto (fun t' => Curve.stdNormalCDF (t' + μ)) (𝓝[>] t)
      (𝓝 (Curve.stdNormalCDF (t + μ))) :=
    ((Curve.continuous_stdNormalCDF.comp (continuous_id.add continuous_const)).tendsto t).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall key)

/-- The `(ε, δ)` curves keep their inequality in the limit. -/
theorem limitCurve_approx (ε : ℝ) (δ : ℝ≥0∞) : LimitCurve (Curve.approx ε δ) := by
  intro p q p' q' _ hp hq h
  have hc : Tendsto (fun r => Curve.approx ε δ (p r)) atTop (𝓝 (Curve.approx ε δ p')) := by
    simp only [Curve.approx_apply]
    exact (ENNReal.Tendsto.const_mul hp (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds
  by_contra hlt
  obtain ⟨m, h1, h2⟩ := exists_between (not_le.1 hlt)
  obtain ⟨r, hr, hr1, hr2⟩ := (h.and_eventually
    ((hc.eventually_lt_const h1).and (hq.eventually_const_lt h2))).exists
  exact absurd (hr.trans_lt (hr1.trans hr2)) (lt_irrefl _)

/-- **Passage to the limit in the privacy inequality.** The outputs `X r`, `Y r` are functions on one probability space. For each
outcome they are equal to `X'`, `Y'` for all large `r`. If the bound holds for infinitely many `r`, it holds for the limit. -/
theorem indist_of_eventually_eq {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → F} {X' Y' : Ω → F}
    (hX : ∀ r, Measurable (X r)) (hY : ∀ r, Measurable (Y r)) (hX' : Measurable X')
    (hY' : Measurable Y') (h1 : ∀ ω, ∀ᶠ r in atTop, X r ω = X' ω)
    (h2 : ∀ ω, ∀ᶠ r in atTop, Y r ω = Y' ω) {c : Curve} (hc : LimitCurve c)
    (h : ∃ᶠ r in atTop, Indist c (P.map (X r)) (P.map (Y r))) :
    Indist c (P.map X') (P.map Y') := by
  intro S hS
  have lim : ∀ {X : ℕ → Ω → F} {X' : Ω → F}, (∀ r, Measurable (X r)) → Measurable X' →
      (∀ ω, ∀ᶠ r in atTop, X r ω = X' ω) →
      Tendsto (fun r => P.map (X r) S) atTop (𝓝 (P.map X' S)) := by
    intro X X' hX hX' h1
    simp_rw [fun r => Measure.map_apply (μ := P) (hX r) hS]
    rw [Measure.map_apply hX' hS]
    refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop P
      (fun r => hX r hS) fun ω => ?_
    filter_upwards [h1 ω] with r hr
    rw [Set.mem_preimage, Set.mem_preimage, hr]
  have : IsProbabilityMeasure (P.map Y') :=
    (Measure.isProbabilityMeasure_map_iff hY'.aemeasurable).2 inferInstance
  exact hc _ _ _ _ prob_le_one (lim hX hX' h1) (lim hY hY' h2) (h.mono fun r hr => hr hS)

/-! ### The data sets of the lower bounds -/

/-- **The added record**: the constant gradient `-e`. It is the gradient of the linear loss `x ↦ -⟪e, x⟫`. -/
def unitRec (e : E) : GradRecord E := ⟨fun _ _ => -e, fun _ => measurable_const⟩

variable (E) in
/-- **A reset record**: the gradient `x/r` of the loss `x ↦ ‖x‖²/(2r)`. After the clipping it is the gradient of a Huber loss.
A hospital with `r` such records has the total gradient `x` for `‖x‖ ≤ r`. So the step from such a state goes to `0` plus the last noise. -/
noncomputable def pullRec (r : ℕ) : GradRecord E :=
  ⟨fun _ x => (r : ℝ)⁻¹ • x, fun _ => by fun_prop⟩

variable (E) in
/-- **A copying record**: the gradient `-(κ/r) x` in step `n`, and `0` in the other steps. A hospital with `r` such records adds
`κ x` to its state `x` in step `n`, if `r > 0`, `κ ≥ 0` and `κ ‖x‖ ≤ r`. It is the gradient of the concave loss `x ↦ -κ ‖x‖²/(2r)` in step `n` (not in Lean). -/
noncomputable def copyRec (n : ℕ) (κ : ℝ) (r : ℕ) : GradRecord E :=
  ⟨fun t x => if t = n then -((κ / r) • x) else 0, fun t => by split_ifs <;> fun_prop⟩

/-- The added record is present (`b = true`) or absent (`b = false`). -/
def unitPart (e : E) (b : Bool) : Multiset (GradRecord E) := if b then {unitRec e} else 0

/-- **The convex data**: hospital `i₀` has only the added record (or no record), and each other hospital has `r` reset
records. -/
noncomputable def convexData {N : ℕ} (i₀ : Fin N) (e : E) (r : ℕ) (b : Bool) :
    Fin N → Multiset (GradRecord E) :=
  fun i => if i = i₀ then unitPart e b else Multiset.replicate r (pullRec E r)

/-- **The copying data** for `T` steps: hospital `i₀` has the added record (or not) and `r` copying records with the gain `N - 1` in the last step;
each other hospital has `r` reset records. -/
noncomputable def copyData {N : ℕ} (i₀ : Fin N) (e : E) (T r : ℕ) (b : Bool) :
    Fin N → Multiset (GradRecord E) :=
  fun i => if i = i₀ then unitPart e b + Multiset.replicate r (copyRec E (T - 1) (N - 1) r)
    else Multiset.replicate r (pullRec E r)

/-- Two data sets that differ only in the added record are adjacent. -/
theorem mergeAdj_unit {N : ℕ} {D : Bool → Fin N → Multiset (GradRecord E)} {i₀ : Fin N} {e : E}
    {d : Multiset (GradRecord E)} (h : ∀ b, D b i₀ = unitPart e b + d)
    (h' : ∀ b i, i ≠ i₀ → D b i = D false i) : MergeAdj (D false) (D true) :=
  ⟨i₀, unitRec e, Or.inl (by rw [h, h]; simp [unitPart]), fun i hi => h' true i hi⟩

/-- The two convex data sets are adjacent: they differ in one record of hospital `i₀`. -/
theorem convexData_adj {N : ℕ} (i₀ : Fin N) (e : E) (r : ℕ) :
    MergeAdj (convexData i₀ e r false) (convexData i₀ e r true) :=
  mergeAdj_unit (d := 0) (e := e) (i₀ := i₀) (fun b => by simp [convexData])
    fun b i hi => by simp [convexData, hi]

/-- The two copying data sets are adjacent: they differ in one record of hospital `i₀`. -/
theorem copyData_adj {N : ℕ} (i₀ : Fin N) (e : E) (T r : ℕ) :
    MergeAdj (copyData i₀ e T r false) (copyData i₀ e T r true) :=
  mergeAdj_unit (d := Multiset.replicate r (copyRec E (T - 1) (N - 1) r)) (e := e) (i₀ := i₀)
    (fun b => by simp [copyData]) fun b i hi => by simp [copyData, hi]

/-- The indicator of the added record. -/
def unitInd (b : Bool) : ℝ := if b then 1 else 0

/-- The clipped sum of two groups of records. -/
theorem gradSum_add (d d' : Multiset (GradRecord E)) (t : ℕ) (x : E) :
    gradSum (d + d') t x = gradSum d t x + gradSum d' t x := by
  simp [gradSum]

/-- The clipped gradient of the added record is `-e`. -/
theorem gradSum_unitPart {e : E} (he : ‖e‖ = 1) (b : Bool) (t : ℕ) (x : E) :
    gradSum (unitPart e b) t x = -(unitInd b • e) := by
  cases b
  · simp [unitPart, unitInd]
  · have : clip 1 (-e) = -e := clip_of_norm_le (by rw [norm_neg, he])
    simp [unitPart, unitInd, gradSum, unitRec, this]

/-- `r` records with the gradient `(κ/r) x` have the clipped sum `κ x`, if `κ ‖x‖ ≤ r`. -/
theorem nsmul_clip {r : ℕ} (hr : 0 < r) {κ : ℝ} (hκ : 0 ≤ κ) {x : E} (hx : κ * ‖x‖ ≤ r) :
    r • clip 1 ((κ / r) • x) = κ • x := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [clip_of_norm_le, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hr'.ne']
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hr']
  exact hx

/-- **The reset hospital keeps only its last noise**, if the noises before it have norms of at most `r`. -/
theorem localModel_pull {r : ℕ} (hr : 0 < r) (ξ : ℕ → E) :
    ∀ n, (∀ t < n, ‖ξ t‖ ≤ r) →
      localModel (Multiset.replicate r (pullRec E r)) ξ (n + 1) = ξ n := by
  have key : ∀ t (x : E), ‖x‖ ≤ r →
      x - gradSum (Multiset.replicate r (pullRec E r)) t x = 0 := by
    intro t x hx
    have h := nsmul_clip hr zero_le_one (x := x) (by rwa [one_mul])
    rw [one_div, one_smul] at h
    rw [gradSum_replicate]
    exact sub_eq_zero.2 h.symm
  intro n
  induction n with
  | zero =>
    intro _
    rw [localModel, runSteps, key _ _ (by simp [runSteps]), zero_add]
  | succ n ih =>
    intro h
    have h1 := ih fun t ht => h t (ht.trans (Nat.lt_succ_self _))
    rw [localModel, runSteps, ← localModel, h1, key _ _ (h n (Nat.lt_succ_self _)), zero_add]

/-- A hospital whose other records have the gradient `0` before step `n` accumulates its noises and the added record. -/
theorem localModel_free {e : E} (he : ‖e‖ = 1) (b : Bool) {d : Multiset (GradRecord E)} {n : ℕ}
    (hd : ∀ t < n, ∀ x, gradSum d t x = 0) (ξ : ℕ → E) :
    ∀ t ≤ n, localModel (unitPart e b + d) ξ t
      = (t * unitInd b) • e + ∑ s ∈ Finset.range t, ξ s := by
  intro t
  induction t with
  | zero => intro _; simp [localModel, runSteps]
  | succ t ih =>
    intro ht
    rw [localModel, runSteps, ← localModel, ih (by omega), gradSum_add, hd t (by omega), gradSum_unitPart he, add_zero,
      sub_neg_eq_add, Finset.sum_range_succ]
    push_cast
    module

/-! ### The lower bounds -/

/-- The weight of the noise of hospital `i` at step `t` in the limit read-out: `1` in the last step `n`; before it, `c` for
hospital `i₀` and `0` for the others. -/
def readWeight {N : ℕ} (i₀ : Fin N) (c : ℝ) (n : ℕ) (i : Fin N) (t : ℕ) : ℝ :=
  if t = n then 1 else if i = i₀ then c else 0

/-- The limit read-out of one hospital. -/
theorem readWeight_sum {N : ℕ} (i₀ : Fin N) (c : ℝ) (n : ℕ) (i : Fin N) (ξ : ℕ → E) :
    ∑ t ∈ Finset.range (n + 1), readWeight i₀ c n i t • ξ t
      = (if i = i₀ then c else 0) • ∑ t ∈ Finset.range n, ξ t + ξ n := by
  rw [Finset.sum_range_succ, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [readWeight, ite_eq_right (Finset.mem_range.1 ht).ne]
  · rw [readWeight, ite_eq_left rfl, one_smul]

/-- The variance of the limit read-out: `σ² (c² n + N)`. -/
theorem readWeight_var {N : ℕ} (i₀ : Fin N) (c : ℝ) (n : ℕ) (σ : ℝ) :
    ∑ i, ∑ t ∈ Finset.range (n + 1), (readWeight i₀ c n i t * σ) ^ 2
      = σ ^ 2 * (c ^ 2 * n + N) := by
  have h : ∀ i, ∑ t ∈ Finset.range (n + 1), (readWeight i₀ c n i t * σ) ^ 2
      = (if i = i₀ then n * (c * σ) ^ 2 else 0) + σ ^ 2 := by
    intro i
    rw [Finset.sum_range_succ, readWeight, ite_eq_left rfl, one_mul]
    congr 1
    rw [Finset.sum_congr rfl fun t ht => by
      rw [readWeight, ite_eq_right (Finset.mem_range.1 ht).ne]]
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
  simp
  ring

/-- **The common core of the lower bounds.** For each fixed outcome of the noises and all large `r`, the release is the limit
read-out with the gain `c` plus the shift `(c n + 1) e` if the added record is present. Then a privacy bound that holds for
infinitely many `r` holds for a Gaussian shift of the norm `c n + 1` with the noise `N(0, σ² (c² n + N) I)`. The order of the two
data sets is arbitrary. The release can also contain a public constant `a r`, the same for both data sets. -/
theorem limit_core {N n : ℕ} (i₀ : Fin N) {σ : ℝ} (hσ : 0 < σ) {e : E} (he : ‖e‖ = 1) {c : ℝ}
    (hc : 0 ≤ c) {D : ℕ → Bool → Fin N → Multiset (GradRecord E)} (a : ℕ → E)
    (hD : ∀ b (ξ : Fin N → ℕ → E), ∀ᶠ r in atTop,
      ∑ i, localModel (D r b i) (ξ i) (n + 1)
        = a r + ((unitInd b * (c * n + 1)) • e
          + ∑ i, ∑ t ∈ Finset.range (n + 1), readWeight i₀ c n i t • ξ i t))
    {κ : Curve} (hκ : LimitCurve κ) (b : Bool)
    (h : ∃ᶠ r in atTop, Indist κ (mergedSum σ (n + 1) (D r b)) (mergedSum σ (n + 1) (D r !b))) :
    ∃ v : E, v ≠ 0 ∧ ‖v‖ = c * n + 1 ∧ Indist κ (isoGaussian E (σ * √(c ^ 2 * n + N)))
      ((isoGaussian E (σ * √(c ^ 2 * n + N))).map fun z => z + v) := by
  have hW : Measurable fun ξ : Fin N → ℕ → E =>
      ∑ i, ∑ t ∈ Finset.range (n + 1), readWeight i₀ c n i t • ξ i t := by fun_prop
  -- subtract the public constant
  have hm : ∀ r b, Measurable fun ξ : Fin N → ℕ → E =>
      ∑ i, localModel (D r b i) (ξ i) (n + 1) - a r := fun r b =>
    (measurable_release (n + 1) (D r b)).sub_const _
  have hr : ∀ r b, (mergedSum σ (n + 1) (D r b)).map (fun x => x - a r)
      = (allNoise E N σ).map fun ξ => ∑ i, localModel (D r b i) (ξ i) (n + 1) - a r := fun r b =>
    Measure.map_map (measurable_sub_const _) (measurable_release (n + 1) (D r b))
  have h1 := indist_of_eventually_eq (P := allNoise E N σ) (fun r => hm r b) (fun r => hm r !b)
    (hW.const_add ((unitInd b * (c * n + 1)) • e)) (hW.const_add ((unitInd (!b) * (c * n + 1)) • e))
    (fun ξ => (hD b ξ).mono fun r hr => by rw [hr, add_sub_cancel_left])
    (fun ξ => (hD (!b) ξ).mono fun r hr => by rw [hr, add_sub_cancel_left]) hκ
    (h.mono fun r h => by
      have := h.map (measurable_sub_const (a r))
      rwa [hr, hr] at this)
  have hs : √(∑ i, ∑ t ∈ Finset.range (n + 1), (readWeight i₀ c n i t * σ) ^ 2)
      = σ * √(c ^ 2 * n + N) := by
    rw [readWeight_var, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hL : ∀ v : E, (allNoise E N σ).map (fun ξ => v
      + ∑ i, ∑ t ∈ Finset.range (n + 1), readWeight i₀ c n i t • ξ i t)
      = (isoGaussian E (σ * √(c ^ 2 * n + N))).map fun z => v + z := by
    intro v
    rw [← hs, ← allNoise_lin, Measure.map_map (measurable_const_add v) hW]
    rfl
  rw [hL, hL] at h1
  -- subtract the centre of the data set `b`
  have h2 := h1.map (measurable_sub_const ((unitInd b * (c * n + 1)) • e))
  rw [Measure.map_map (measurable_sub_const _) (measurable_const_add _),
    Measure.map_map (measurable_sub_const _) (measurable_const_add _)] at h2
  have e1 : (fun x : E => x - (unitInd b * (c * n + 1)) • e)
      ∘ (fun z => (unitInd b * (c * n + 1)) • e + z) = id := by
    funext z; simp
  have e2 : (fun x : E => x - (unitInd b * (c * n + 1)) • e)
      ∘ (fun z => (unitInd (!b) * (c * n + 1)) • e + z)
        = fun z => z + ((unitInd (!b) - unitInd b) * (c * n + 1)) • e := by
    funext z; simp only [Function.comp_apply]; module
  rw [e1, e2, Measure.map_id] at h2
  have hpos : 0 < c * n + 1 := by positivity
  have hnorm : ‖((unitInd (!b) - unitInd b) * (c * n + 1)) • e‖ = c * n + 1 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    cases b <;> simp [unitInd]
  exact ⟨_, by rw [← norm_pos_iff, hnorm]; exact hpos, hnorm, h2⟩

/-- For fixed noises, all large `r` are above the norms of the noises before step `n`. -/
theorem eventually_noise_le {N : ℕ} (ξ : Fin N → ℕ → E) (n : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ i, ∀ t < n, ‖ξ i t‖ ≤ r := by
  rw [eventually_all]
  intro i
  have h : ∀ᶠ r : ℕ in atTop, ∀ t ∈ Finset.range n, ‖ξ i t‖ ≤ r :=
    (Filter.eventually_all_finset _).2 fun t _ =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h] with r hr t ht using hr t (Finset.mem_range.2 ht)

/-- **The release of the convex data in the limit.** Hospital `i₀` keeps all its noises and `T = n + 1` copies of the added
gradient. Each other hospital keeps only its last noise. -/
theorem convexData_eventually {N n : ℕ} (i₀ : Fin N) {e : E} (he : ‖e‖ = 1) (b : Bool)
    (ξ : Fin N → ℕ → E) : ∀ᶠ r in atTop,
      ∑ i, localModel (convexData i₀ e r b i) (ξ i) (n + 1)
        = (unitInd b * (1 * n + 1)) • e
          + ∑ i, ∑ t ∈ Finset.range (n + 1), readWeight i₀ 1 n i t • ξ i t := by
  filter_upwards [eventually_noise_le ξ n, eventually_gt_atTop 0] with r hr hr0
  have h : ∀ i, localModel (convexData i₀ e r b i) (ξ i) (n + 1)
      = (if i = i₀ then (unitInd b * (1 * n + 1)) • e else 0)
        + ∑ t ∈ Finset.range (n + 1), readWeight i₀ 1 n i t • ξ i t := by
    intro i
    rw [readWeight_sum]
    by_cases hi : i = i₀
    · have h1 := localModel_free he b (d := 0) (n := n + 1) (fun _ _ _ => gradSum_zero _ _) (ξ i)
        (n + 1) le_rfl
      rw [add_zero] at h1
      rw [convexData, ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, h1, Finset.sum_range_succ]
      push_cast
      module
    · rw [convexData, ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, localModel_pull hr0 _ n (hr i)]
      simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
  simp

/-- **The release of the copying data in the limit.** Hospital `i₀` multiplies its hidden state by `N` in the last step. Each
other hospital keeps only its last noise. -/
theorem copyData_eventually {N n : ℕ} (i₀ : Fin N) {e : E} (he : ‖e‖ = 1) (b : Bool)
    (ξ : Fin N → ℕ → E) : ∀ᶠ r in atTop,
      ∑ i, localModel (copyData i₀ e (n + 1) r b i) (ξ i) (n + 1)
        = (unitInd b * (N * n + 1)) • e
          + ∑ i, ∑ t ∈ Finset.range (n + 1), readWeight i₀ N n i t • ξ i t := by
  have hN : (0 : ℝ) ≤ N - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Fin.pos i₀
    linarith
  set S : E := (n * unitInd b) • e + ∑ s ∈ Finset.range n, ξ i₀ s with hS
  filter_upwards [eventually_noise_le ξ n, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((N - 1) * ‖S‖)] with r hr hr0 hrS
  have h : ∀ i, localModel (copyData i₀ e (n + 1) r b i) (ξ i) (n + 1)
      = (if i = i₀ then (unitInd b * (N * n + 1)) • e else 0)
        + ∑ t ∈ Finset.range (n + 1), readWeight i₀ N n i t • ξ i t := by
    intro i
    rw [readWeight_sum]
    by_cases hi : i = i₀
    · subst hi
      have h1 := localModel_free he b (d := Multiset.replicate r (copyRec E n (N - 1) r)) (n := n)
        (fun t ht x => by rw [gradSum_replicate, copyRec]; simp [ht.ne]) (ξ i) n le_rfl
      have h2 : gradSum (Multiset.replicate r (copyRec E n (N - 1) r)) n S
          = -(((N : ℝ) - 1) • S) := by
        have hc : clip 1 (-(((N - 1 : ℝ) / r) • S)) = -clip 1 (((N - 1 : ℝ) / r) • S) := by
          simp [clip]
        rw [gradSum_replicate, copyRec]
        simp only [ite_true]
        rw [hc, smul_neg, nsmul_clip hr0 hN hrS]
      rw [copyData, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, Nat.add_sub_cancel, localModel, runSteps,
        ← localModel, h1, ← hS,
        gradSum_add, gradSum_unitPart he, h2, hS]
      module
    · rw [copyData, ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, localModel_pull hr0 _ n (hr i)]
      simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
  simp

/-- The GDP parameter `T/(σ √(T + N - 1))` that the convex data reach in the limit. -/
noncomputable def convexParam (N T : ℕ) (σ : ℝ) : ℝ := T / (σ * √(T + N - 1))

/-- The convex data in the limit: a Gaussian shift with the parameter `convexParam`. -/
theorem convexData_limit {N T : ℕ} (i₀ : Fin N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : ‖e‖ = 1) {κ : Curve} (hκ : LimitCurve κ)
    (h : ¬ ∀ᶠ r in atTop, ∀ b, ¬ Indist κ (mergedSum σ T (convexData i₀ e r b))
        (mergedSum σ T (convexData i₀ e r !b))) :
    ∃ (s : ℝ) (v : E), 0 < s ∧ v ≠ 0 ∧ ‖v‖ / s = convexParam N T σ ∧
      Indist κ (isoGaussian E s) ((isoGaussian E s).map fun z => z + v) := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i₀
  rw [eventually_all, not_forall] at h
  obtain ⟨b, h⟩ := h
  obtain ⟨v, hv, h1, h2⟩ := limit_core i₀ hσ he zero_le_one (fun _ => 0)
    (fun b ξ => by simpa only [zero_add] using convexData_eventually i₀ he b ξ) hκ b
    ((not_eventually.1 h).mono fun r hr => not_not.1 hr)
  refine ⟨_, v, by positivity, hv, ?_, h2⟩
  rw [h1, convexParam]
  push_cast
  rw [show (n : ℝ) + 1 + N - 1 = 1 ^ 2 * n + N by ring, one_mul]

/-- **The gain `N` in the limit.** If the release is a public constant plus the limit read-out with the gain `N` for all large `r`, the
limit is a Gaussian shift with the parameter `exactParam`. -/
theorem gain_limit {N T : ℕ} (i₀ : Fin N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : ‖e‖ = 1) {D : ℕ → Bool → Fin N → Multiset (GradRecord E)} (a : ℕ → E)
    (hD : ∀ n, T = n + 1 → ∀ b (ξ : Fin N → ℕ → E), ∀ᶠ r in atTop,
      ∑ i, localModel (D r b i) (ξ i) (n + 1)
        = a r + ((unitInd b * (N * n + 1)) • e
          + ∑ i, ∑ t ∈ Finset.range (n + 1), readWeight i₀ N n i t • ξ i t))
    {κ : Curve} (hκ : LimitCurve κ)
    (h : ¬ ∀ᶠ r in atTop, ∀ b, ¬ Indist κ (mergedSum σ T (D r b)) (mergedSum σ T (D r !b))) :
    ∃ (s : ℝ) (v : E), 0 < s ∧ v ≠ 0 ∧ ‖v‖ / s = exactParam N T σ ∧
      Indist κ (isoGaussian E s) ((isoGaussian E s).map fun z => z + v) := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i₀
  rw [eventually_all, not_forall] at h
  obtain ⟨b, h⟩ := h
  obtain ⟨v, hv, h1, h2⟩ := limit_core i₀ hσ he hN.le a (hD n rfl) hκ b
    ((not_eventually.1 h).mono fun r hr => not_not.1 hr)
  refine ⟨_, v, by positivity, hv, ?_, h2⟩
  have hp : (0 : ℝ) < N * n + 1 := by positivity
  rw [h1, exactParam, mul_comm σ, ← div_div]
  congr 1
  push_cast
  rw [show (n : ℝ) + 1 - 1 + 1 / N = (N * n + 1) ^ 2 / ((N : ℝ) ^ 2 * n + N) by field_simp; ring,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le]

/-- The copying data in the limit: a Gaussian shift with the parameter `exactParam`. -/
theorem copyData_limit {N T : ℕ} (i₀ : Fin N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : ‖e‖ = 1) {κ : Curve} (hκ : LimitCurve κ)
    (h : ¬ ∀ᶠ r in atTop, ∀ b, ¬ Indist κ (mergedSum σ T (copyData i₀ e T r b))
        (mergedSum σ T (copyData i₀ e T r !b))) :
    ∃ (s : ℝ) (v : E), 0 < s ∧ v ≠ 0 ∧ ‖v‖ / s = exactParam N T σ ∧
      Indist κ (isoGaussian E s) ((isoGaussian E s).map fun z => z + v) :=
  gain_limit i₀ hT hσ he (fun _ => 0) (fun n hn b ξ => by
    subst hn; simpa only [zero_add] using copyData_eventually i₀ he b ξ) hκ h

/-- **Theorem A (convex losses, stable steps).** `N ≥ 1` hospitals, `T ≥ 1` local steps, `σ > 0`, any finite dimension. Take
`μ₀ < T/(σ √(T + N - 1))`. For all large numbers `r` of reset records in each other hospital, the released sum is not `μ₀`-GDP for
the two convex data sets, in both orders. -/
theorem convexData_not_gdp {N T : ℕ} (i₀ : Fin N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : ‖e‖ = 1) {μ₀ : ℝ} (hμ : μ₀ < T / (σ * √(T + N - 1))) :
    ∀ᶠ r in atTop, ∀ b, ¬ Indist (Curve.gdp μ₀) (mergedSum σ T (convexData i₀ e r b))
        (mergedSum σ T (convexData i₀ e r !b)) := by
  by_contra h
  obtain ⟨s, v, hs, hv, h1, h2⟩ := convexData_limit i₀ hT hσ he (limitCurve_gdp μ₀) h
  have h3 := (isoGaussian_gdp_iff hs hv).1 h2
  rw [h1] at h3
  exact absurd (h3.trans_lt hμ) (lt_irrefl _)

/-- **Theorem A for `(ε, δ)`.** For `ε ≥ 0` and `δ₀` below the Gaussian profile at `T/(σ √(T + N - 1))`, and for all large `r`, the
released sum is not `(ε, δ₀)`-DP for the two convex data sets, in both orders. -/
theorem convexData_not_approx {N T : ℕ} (i₀ : Fin N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) {δ₀ : ℝ≥0∞}
    (hδ : δ₀ < deltaGauss ε (T / (σ * √(T + N - 1)))) :
    ∀ᶠ r in atTop, ∀ b, ¬ Indist (Curve.approx ε δ₀) (mergedSum σ T (convexData i₀ e r b))
        (mergedSum σ T (convexData i₀ e r !b)) := by
  by_contra h
  obtain ⟨s, v, hs, hv, h1, h2⟩ := convexData_limit i₀ hT hσ he (limitCurve_approx ε δ₀) h
  have h3 := (isoGaussian_approx_iff hs hv hε).1 h2
  rw [h1] at h3
  exact absurd (h3.trans_lt hδ) (lt_irrefl _)

/-- **The copying data reach the upper bound in the limit.** For `μ₀ < √((T - 1) + 1/N)/σ` and all large `r`, the released sum is not
`μ₀`-GDP for the two copying data sets, in both orders. -/
theorem copyData_not_gdp {N T : ℕ} (i₀ : Fin N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : ‖e‖ = 1) {μ₀ : ℝ} (hμ : μ₀ < exactParam N T σ) :
    ∀ᶠ r in atTop, ∀ b, ¬ Indist (Curve.gdp μ₀) (mergedSum σ T (copyData i₀ e T r b))
        (mergedSum σ T (copyData i₀ e T r !b)) := by
  by_contra h
  obtain ⟨s, v, hs, hv, h1, h2⟩ := copyData_limit i₀ hT hσ he (limitCurve_gdp μ₀) h
  have h3 := (isoGaussian_gdp_iff hs hv).1 h2
  rw [h1] at h3
  exact absurd (h3.trans_lt hμ) (lt_irrefl _)

/-- **The copying data for `(ε, δ)`.** For `ε ≥ 0`, `δ₀` below the Gaussian profile at `√((T - 1) + 1/N)/σ` and all large `r`, the
released sum is not `(ε, δ₀)`-DP for the two copying data sets, in both orders. -/
theorem copyData_not_approx {N T : ℕ} (i₀ : Fin N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) {δ₀ : ℝ≥0∞} (hδ : δ₀ < deltaGauss ε (exactParam N T σ)) :
    ∀ᶠ r in atTop, ∀ b, ¬ Indist (Curve.approx ε δ₀) (mergedSum σ T (copyData i₀ e T r b))
        (mergedSum σ T (copyData i₀ e T r !b)) := by
  by_contra h
  obtain ⟨s, v, hs, hv, h1, h2⟩ := copyData_limit i₀ hT hσ he (limitCurve_approx ε δ₀) h
  have h3 := (isoGaussian_approx_iff hs hv hε).1 h2
  rw [h1] at h3
  exact absurd (h3.trans_lt hδ) (lt_irrefl _)

/-! ### The losses of the convex data -/

/-- **The record has a convex loss** `ℓ`, the same for all steps, and its gradient field is the gradient of `ℓ`. -/
def HasConvexLoss (g : GradRecord E) : Prop :=
  ∃ ℓ : E → ℝ, ConvexOn ℝ Set.univ ℓ ∧ ∀ t x, HasFDerivAt ℓ (innerSL ℝ (g.grad t x)) x

/-- The added record has the linear loss `x ↦ -⟪e, x⟫`. -/
theorem unitRec_convex (e : E) : HasConvexLoss (unitRec e) :=
  ⟨innerSL ℝ (-e), (innerSL ℝ (-e)).toLinearMap.convexOn convex_univ, fun _ _ =>
    (innerSL ℝ (-e)).hasFDerivAt⟩

/-- A reset record has the quadratic loss `x ↦ ‖x‖²/(2r)`. -/
theorem pullRec_convex (r : ℕ) : HasConvexLoss (pullRec E r) := by
  refine ⟨fun x => (2 * r : ℝ)⁻¹ * ‖x‖ ^ 2, ?_, fun _ x => ?_⟩
  · exact ((convexOn_univ_norm (E := E)).pow (fun _ _ => norm_nonneg _) 2).smul (by positivity)
  · have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (2 * r : ℝ)⁻¹
    refine h.congr_fderiv ?_
    ext y
    simp [pullRec]
    ring

/-- Each record of the convex data has a convex loss. -/
theorem convexData_convex {N : ℕ} (i₀ : Fin N) (e : E) (r : ℕ) (b : Bool) (i : Fin N) :
    ∀ g ∈ convexData i₀ e r b i, HasConvexLoss g := by
  intro g hg
  unfold convexData at hg
  split_ifs at hg
  · cases b
    · simp [unitPart] at hg
    · rw [unitPart, ite_eq_left rfl, Multiset.mem_singleton] at hg
      exact hg ▸ unitRec_convex e
  · exact (Multiset.eq_of_mem_replicate hg) ▸ pullRec_convex r

/-- **The steps are stable**: the total clipped gradient of each hospital of the convex data is `1`-Lipschitz, and the step size
is `1`. -/
theorem convexData_lipschitz {N : ℕ} (i₀ : Fin N) {e : E} (he : ‖e‖ = 1) (r : ℕ) (b : Bool)
    (i : Fin N) (t : ℕ) : LipschitzWith 1 (gradSum (convexData i₀ e r b i) t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  unfold convexData
  split_ifs
  · rw [gradSum_unitPart he, gradSum_unitPart he, sub_self, norm_zero]
    exact norm_nonneg _
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [gradSum_replicate, gradSum_replicate, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_of_nonneg hr'.le]
    calc (r : ℝ) * ‖clip 1 ((pullRec E r).grad t x) - clip 1 ((pullRec E r).grad t y)‖
        ≤ r * ‖(pullRec E r).grad t x - (pullRec E r).grad t y‖ := by
          gcongr
          have h := (lipschitzWith_clip (E := E) zero_le_one).dist_le_mul
            ((pullRec E r).grad t x) ((pullRec E r).grad t y)
          rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
      _ = ‖x - y‖ := by
          simp only [pullRec]
          rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr'.le,
            mul_inv_cancel_left₀ hr'.ne']

/-! ### The main theorems -/

/-- The printed parameter is smaller than the value `T/(σ √(T + N - 1))` of the convex data, for all `N, T ≥ 2`. -/
theorem printedParam_lt {N T : ℕ} (hN : 2 ≤ N) (hT : 2 ≤ T) {σ : ℝ} (hσ : 0 < σ) :
    printedParam N T σ < T / (σ * √(T + N - 1)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hs : (0 : ℝ) < T + N - 1 := by linarith
  rw [printedParam, mul_comm σ, ← div_div]
  refine div_lt_div_of_pos_right ?_ hσ
  rw [lt_div_iff₀ (Real.sqrt_pos.2 hs), ← Real.sqrt_mul (by positivity)]
  refine (Real.sqrt_lt' (by linarith)).2 ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos (show (0 : ℝ) < T - 1 by linarith) (show (0 : ℝ) < N - 1 by linarith)]

/-- **The printed parameter fails for convex losses, for all `N, T ≥ 2` and all `σ > 0`.** There is a number `r ≥ 1` of
reset records such that the released sum is not `√(T/N)/σ`-GDP for the two adjacent convex data sets. Each record has a convex loss, and
the total clipped gradient of each hospital is `1`-Lipschitz (the step size is `1`). -/
theorem printedParam_fails_convex {N T : ℕ} (hN : 2 ≤ N) (hT : 2 ≤ T) {σ : ℝ} (hσ : 0 < σ)
    (i₀ : Fin N) {e : E} (he : ‖e‖ = 1) :
    ∃ r : ℕ, 1 ≤ r ∧ MergeAdj (convexData i₀ e r false) (convexData i₀ e r true) ∧
      (∀ b i, (∀ g ∈ convexData i₀ e r b i, HasConvexLoss g) ∧
        ∀ t, LipschitzWith 1 (gradSum (convexData i₀ e r b i) t)) ∧
      ¬ Indist (Curve.gdp (printedParam N T σ)) (mergedSum σ T (convexData i₀ e r false))
        (mergedSum σ T (convexData i₀ e r true)) := by
  obtain ⟨r, hr, h1⟩ := ((convexData_not_gdp i₀ (by omega) hσ he
    (printedParam_lt hN hT hσ)).and (eventually_ge_atTop 1)).exists
  exact ⟨r, h1, convexData_adj i₀ e r, fun b i => ⟨convexData_convex i₀ e r b i,
    convexData_lipschitz i₀ he r b i⟩, hr false⟩

/-- **The printed guarantee fails** for all `N, T ≥ 2` and all `σ > 0`, in each finite dimension `d ≥ 1`. -/
theorem printedParam_fails [Nontrivial E] {N T : ℕ} (hN : 2 ≤ N) (hT : 2 ≤ T) {σ : ℝ}
    (hσ : 0 < σ) :
    ¬ DP (MergeAdj (N := N)) (Curve.gdp (printedParam N T σ)) (mergedSum (E := E) σ T) := by
  intro h
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨r, _, h1, _, h2⟩ := printedParam_fails_convex hN hT hσ (⟨0, by omega⟩ : Fin N) he
  exact h2 (h h1)

/-- **The least valid GDP parameter.** For `N ≥ 1` hospitals, `T ≥ 1` local steps, `σ > 0` and each finite dimension `d ≥ 1`: a
number `μ₀` is a valid GDP parameter of the released sum for all pairs of adjacent data sets if and only if
`μ₀ ≥ √((T - 1) + 1/N)/σ`. -/
theorem mergedSum_gdp_iff [Nontrivial E] {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ}
    (hσ : 0 < σ) {μ₀ : ℝ} :
    DP (MergeAdj (N := N)) (Curve.gdp μ₀) (mergedSum (E := E) σ T) ↔ exactParam N T σ ≤ μ₀ := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨r, hr⟩ := (copyData_not_gdp (⟨0, hN⟩ : Fin N) hT hσ he (not_le.1 hlt)).exists
    exact hr false (h (copyData_adj _ e T r))
  · intro h
    exact (mergedSum_gdp hT hσ).mono (Curve.gdp_mono h)

/-- The least valid parameter is positive. -/
theorem exactParam_pos {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) :
    0 < exactParam N T σ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have : (0 : ℝ) < (T - 1 : ℝ) + 1 / N := add_pos_of_nonneg_of_pos (by linarith) (by positivity)
  exact div_pos (Real.sqrt_pos.2 this) hσ

/-- **The exact `(ε, δ)` profile.** For each `ε ≥ 0`, the released sum is `(ε, δ)`-DP for all pairs of adjacent data sets if and only if
`δ` is at least the Gaussian profile at the parameter `√((T - 1) + 1/N)/σ`. -/
theorem mergedSum_approx_iff [Nontrivial E] {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ}
    (hσ : 0 < σ) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    DP (MergeAdj (N := N)) (Curve.approx ε δ) (mergedSum (E := E) σ T)
      ↔ deltaGauss ε (exactParam N T σ) ≤ δ := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨r, hr⟩ := (copyData_not_approx (⟨0, hN⟩ : Fin N) hT hσ he hε (not_le.1 hlt)).exists
    exact hr false (h (copyData_adj _ e T r))
  · intro h
    exact (DP.approx_of_gdp (exactParam_pos hN hT hσ) hε (mergedSum_gdp hT hσ)).mono
      (Curve.approx_mono le_rfl h)

/-- **One local step**: the least valid parameter of `mergedSum_gdp_iff` is the printed one. -/
theorem exactParam_one (N : ℕ) (σ : ℝ) : exactParam N 1 σ = printedParam N 1 σ := by
  simp [exactParam, printedParam]

/-- The average has the same GDP parameters as the sum. -/
theorem mergedMean_gdp_iff {N : ℕ} (hN : 0 < N) (σ : ℝ) (T : ℕ) {c : Curve}
    (D D' : Fin N → Multiset (GradRecord E)) :
    Indist c (mergedMean σ T D) (mergedMean σ T D')
      ↔ Indist c (mergedSum σ T D) (mergedSum σ T D') := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ D : Fin N → Multiset (GradRecord E),
      mergedMean σ T D = (mergedSum σ T D).map fun x => (N : ℝ)⁻¹ • x := fun D => by
    rw [mergedSum, Measure.map_map (by fun_prop) (measurable_release T D)]; rfl
  have e' : ∀ D : Fin N → Multiset (GradRecord E),
      mergedSum σ T D = (mergedMean σ T D).map fun x => (N : ℝ) • x := fun D => by
    rw [e, Measure.map_map (by fun_prop) (by fun_prop)]
    have : ((fun x : E => (N : ℝ) • x) ∘ fun x => (N : ℝ)⁻¹ • x) = id := by
      funext x; simp [smul_smul, hN']
    rw [this, Measure.map_id]
  constructor
  · intro h
    rw [e' D, e' D']
    exact h.map (by fun_prop)
  · intro h
    rw [e D, e D']
    exact h.map (by fun_prop)

/-! ### Gradient fields that do not depend on the step -/

/-- **A steady record**: its gradient field does not depend on the step. -/
def GradRecord.Steady (g : GradRecord E) : Prop := ∀ t, g.grad t = g.grad 0

/-- **A clock record** for `T` steps, with a steady gradient field: `-e` if `⟪e, x⟫ < (T - 3/2) r`, and `-(κ/r) (x - (T - 1) r e)` in the
other case. The position in the direction `e` is a clock. For fixed noises and all large `r`, `r` such records push the
state by `r e` in each step before the last one, and in the last step they copy the state relative to the public point `(T - 1) r e`
(`localModel_clock`, `clockData_eventually`). The field is measurable. It is not the gradient of a
smooth loss, because it has a jump at the switch (not in Lean). -/
noncomputable def clockRec (e : E) (T : ℕ) (κ : ℝ) (r : ℕ) : GradRecord E :=
  ⟨fun _ x => if inner ℝ e x < (T - 3 / 2) * r then -e else -((κ / r) • (x - ((T - 1) * r : ℝ) • e)),
    fun _ => Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
      (by fun_prop)⟩

/-- **The clock data** for `T` steps: hospital `i₀` has the added record (or not) and `r` clock records with the gain `N - 1`; each other
hospital has `r` reset records. All gradient fields are steady. -/
noncomputable def clockData {N : ℕ} (i₀ : Fin N) (e : E) (T r : ℕ) (b : Bool) :
    Fin N → Multiset (GradRecord E) :=
  fun i => if i = i₀ then unitPart e b + Multiset.replicate r (clockRec e T (N - 1) r)
    else Multiset.replicate r (pullRec E r)

variable (E) in
/-- A copying record that is active in each step: the steady gradient `-(κ/r) x` of the concave quadratic loss
`x ↦ -κ ‖x‖²/(2r)` (the loss is not in Lean). -/
noncomputable def steadyCopyRec (κ : ℝ) (r : ℕ) : GradRecord E :=
  ⟨fun _ x => -((κ / r) • x), fun _ => by fun_prop⟩

/-- **Two steps need no switch.** At the start `θ₀ = 0` the gradient `-(κ/r) x` is `0`. So for `T = 2` the steady copying records give the
same local model as the copying records of the last step. -/
theorem steadyCopy_two (e : E) (b : Bool) (κ : ℝ) (r : ℕ) (ξ : ℕ → E) :
    localModel (unitPart e b + Multiset.replicate r (steadyCopyRec E κ r)) ξ 2
      = localModel (unitPart e b + Multiset.replicate r (copyRec E 1 κ r)) ξ 2 := by
  have h0 : gradSum (Multiset.replicate r (steadyCopyRec E κ r)) 0 (0 : E)
      = gradSum (Multiset.replicate r (copyRec E 1 κ r)) 0 (0 : E) := by
    simp [gradSum_replicate, steadyCopyRec, copyRec]
  have h1 : ∀ x : E, gradSum (Multiset.replicate r (steadyCopyRec E κ r)) 1 x
      = gradSum (Multiset.replicate r (copyRec E 1 κ r)) 1 x := by
    intro x
    simp [gradSum_replicate, steadyCopyRec, copyRec]
  simp only [localModel, runSteps, gradSum_add, h0, h1]

/-- All records of the clock data are steady. -/
theorem clockData_steady {N : ℕ} (i₀ : Fin N) (e : E) (T r : ℕ) (b : Bool) (i : Fin N) :
    ∀ g ∈ clockData i₀ e T r b i, g.Steady := by
  intro g hg
  unfold clockData at hg
  split_ifs at hg
  · rcases Multiset.mem_add.1 hg with hg | hg
    · cases b
      · simp [unitPart] at hg
      · rw [unitPart, ite_eq_left rfl, Multiset.mem_singleton] at hg
        exact hg ▸ fun _ => rfl
    · exact (Multiset.eq_of_mem_replicate hg) ▸ fun _ => rfl
  · exact (Multiset.eq_of_mem_replicate hg) ▸ fun _ => rfl

/-- The two clock data sets are adjacent: they differ in one record of hospital `i₀`. -/
theorem clockData_adj {N : ℕ} (i₀ : Fin N) (e : E) (T r : ℕ) :
    MergeAdj (clockData i₀ e T r false) (clockData i₀ e T r true) :=
  mergeAdj_unit (d := Multiset.replicate r (clockRec e T (N - 1) r)) (e := e) (i₀ := i₀)
    (fun b => by simp [clockData]) fun b i hi => by simp [clockData, hi]

/-- **The state of the clock hospital** after `t ≤ T - 1 = n` steps: `t r e` plus the state `s t` without the clock records, if
`|⟪e, s t⟫| < r/2` for all these steps. -/
theorem localModel_clock {e : E} (he : ‖e‖ = 1) (b : Bool) {n r : ℕ} {κ : ℝ} (ξ : ℕ → E)
    (hs : ∀ t ≤ n, 2 * |inner ℝ e ((t * unitInd b) • e + ∑ s ∈ Finset.range t, ξ s)| < r) :
    ∀ t ≤ n, localModel (unitPart e b + Multiset.replicate r (clockRec e (n + 1) κ r)) ξ t
      = (t * r : ℝ) • e + ((t * unitInd b) • e + ∑ s ∈ Finset.range t, ξ s) := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  intro t
  induction t with
  | zero => intro _; simp [localModel, runSteps]
  | succ t ih =>
    intro ht
    have h1 := (abs_lt.1 (show |inner ℝ e ((t * unitInd b) • e + ∑ s ∈ Finset.range t, ξ s)| < r / 2 by
      linarith [hs t (by omega)])).2
    have ht' : (t : ℝ) + 1 ≤ n := by exact_mod_cast ht
    have h2 : inner ℝ e ((t * r : ℝ) • e + ((t * unitInd b) • e + ∑ s ∈ Finset.range t, ξ s))
        < (((n + 1 : ℕ) : ℝ) - 3 / 2) * r := by
      rw [inner_add_right, inner_smul_right, hee, mul_one]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) r)]
    have h3 : clip 1 (-e) = -e := clip_of_norm_le (by rw [norm_neg, he])
    rw [localModel, runSteps, ← localModel, ih (by omega), gradSum_add, gradSum_unitPart he,
      gradSum_replicate, clockRec]
    simp only [h2, ite_true]
    rw [h3, Finset.sum_range_succ, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    module

/-- **The release of the clock data in the limit**: the limit read-out of the copying data plus the public constant
`(T - 1) r e`, with `T = n + 1`. -/
theorem clockData_eventually {N n : ℕ} (i₀ : Fin N) {e : E} (he : ‖e‖ = 1) (b : Bool)
    (ξ : Fin N → ℕ → E) : ∀ᶠ r : ℕ in atTop,
      ∑ i, localModel (clockData i₀ e (n + 1) r b i) (ξ i) (n + 1)
        = (n * r : ℝ) • e + ((unitInd b * (N * n + 1)) • e
          + ∑ i, ∑ t ∈ Finset.range (n + 1), readWeight i₀ N n i t • ξ i t) := by
  have hN : (0 : ℝ) ≤ N - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Fin.pos i₀
    linarith
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set S : ℕ → E := fun t => (t * unitInd b) • e + ∑ s ∈ Finset.range t, ξ i₀ s with hS
  have hclock : ∀ᶠ r : ℕ in atTop, ∀ t ∈ Finset.range (n + 1), 2 * |inner ℝ e (S t)| < r :=
    (Filter.eventually_all_finset _).2 fun t _ =>
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [eventually_noise_le ξ n, eventually_gt_atTop 0, hclock,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((N - 1) * ‖S n‖)] with r hr hr0 hrc hrS
  have h : ∀ i, localModel (clockData i₀ e (n + 1) r b i) (ξ i) (n + 1)
      = (if i = i₀ then (n * r : ℝ) • e + (unitInd b * (N * n + 1)) • e else 0)
        + ∑ t ∈ Finset.range (n + 1), readWeight i₀ N n i t • ξ i t := by
    intro i
    rw [readWeight_sum]
    by_cases hi : i = i₀
    · subst hi
      have h1 := localModel_clock he b (n := n) (r := r) (κ := (N : ℝ) - 1) (ξ i)
        (fun t ht => hrc t (Finset.mem_range.2 (by omega))) n le_rfl
      have h2 : ¬ inner ℝ e ((n * r : ℝ) • e + S n) < (((n + 1 : ℕ) : ℝ) - 3 / 2) * r := by
        have h3 := (abs_lt.1 (show |inner ℝ e (S n)| < r / 2 by
          linarith [hrc n (Finset.self_mem_range_succ n)])).1
        rw [inner_add_right, inner_smul_right, hee, mul_one]
        push_cast
        linarith
      have h4 : gradSum (Multiset.replicate r (clockRec e (n + 1) (N - 1) r)) n
          ((n * r : ℝ) • e + S n) = -(((N : ℝ) - 1) • S n) := by
        have hc : clip 1 (-(((N - 1 : ℝ) / r) • S n)) = -clip 1 (((N - 1 : ℝ) / r) • S n) := by
          simp [clip]
        have h5 : (n * r : ℝ) • e + S n - ((((n + 1 : ℕ) : ℝ) - 1) * r) • e = S n := by
          push_cast
          module
        rw [gradSum_replicate, clockRec]
        simp only [h2, ite_false]
        rw [h5, hc, smul_neg, nsmul_clip hr0 hN hrS]
      rw [clockData, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, localModel, runSteps,
        ← localModel, h1, gradSum_add, gradSum_unitPart he, h4, hS]
      module
    · rw [clockData, ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, localModel_pull hr0 _ n (hr i)]
      simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
  simp [add_assoc]

/-- **The clock data reach the upper bound in the limit.** For `μ₀ < √((T - 1) + 1/N)/σ` and all large `r`, the released sum is not
`μ₀`-GDP for the two clock data sets, in both orders. All gradient fields are steady. -/
theorem clockData_not_gdp {N T : ℕ} (i₀ : Fin N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : ‖e‖ = 1) {μ₀ : ℝ} (hμ : μ₀ < exactParam N T σ) :
    ∀ᶠ r in atTop, ∀ b, ¬ Indist (Curve.gdp μ₀) (mergedSum σ T (clockData i₀ e T r b))
        (mergedSum σ T (clockData i₀ e T r !b)) := by
  by_contra h
  obtain ⟨s, v, hs, hv, h1, h2⟩ := gain_limit i₀ hT hσ he (fun r => (((T : ℝ) - 1) * r) • e)
    (fun n hn b ξ => by
      subst hn
      have e1 : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
      simpa only [e1] using clockData_eventually i₀ he b ξ) (limitCurve_gdp μ₀) h
  have h3 := (isoGaussian_gdp_iff hs hv).1 h2
  rw [h1] at h3
  exact absurd (h3.trans_lt hμ) (lt_irrefl _)

/-- **The least valid parameter for steady gradient fields.** For `N ≥ 1` hospitals, `T ≥ 1` local steps, `σ > 0` and each finite
dimension `d ≥ 1`: a number `μ₀` is a valid GDP parameter for all pairs of adjacent data sets with gradient fields that do not depend on
the step if and only if `μ₀ ≥ √((T - 1) + 1/N)/σ`. This is the same value as in `mergedSum_gdp_iff`. -/
theorem mergedSum_steady_iff [Nontrivial E] {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ}
    (hσ : 0 < σ) {μ₀ : ℝ} :
    (∀ D D' : Fin N → Multiset (GradRecord E), MergeAdj D D' →
      (∀ i, ∀ g ∈ D i, g.Steady) → (∀ i, ∀ g ∈ D' i, g.Steady) →
        Indist (Curve.gdp μ₀) (mergedSum σ T D) (mergedSum σ T D')) ↔ exactParam N T σ ≤ μ₀ := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨r, hr⟩ := (clockData_not_gdp (⟨0, hN⟩ : Fin N) hT hσ he (not_le.1 hlt)).exists
    exact hr false (h _ _ (clockData_adj _ e T r) (clockData_steady _ e T r false)
      (clockData_steady _ e T r true))
  · intro h D D' hD _ _
    exact (mergedSum_gdp_iff hN hT hσ).2 h hD

/-! ### What stays valid: synchronisation after each step -/

/-- **The synchronised run.** Before each step each hospital gets the average of all models; then each hospital makes one noisy
step from this common model. -/
noncomputable def syncMean {N : ℕ} (D : Fin N → Multiset (GradRecord E)) (ξ : Fin N → ℕ → E) : ℕ → E
  | 0 => 0
  | t + 1 => (N : ℝ)⁻¹ • ∑ i, (syncMean D ξ t - gradSum (D i) t (syncMean D ξ t) + ξ i t)

/-- The law of the average model after `T` synchronised steps. -/
noncomputable def syncRelease {N : ℕ} (σ : ℝ) (T : ℕ) (D : Fin N → Multiset (GradRecord E)) :
    Measure E :=
  (allNoise E N σ).map fun ξ => syncMean D ξ T

/-- The sums over the hospitals of the noises of the steps are independent `N(0, N σ² I)` noises. -/
theorem allNoise_sum (N : ℕ) (σ : ℝ) :
    (allNoise E N σ).map (fun ξ t => ∑ i, ξ i t) = stepNoise E (σ * √N) := by
  have h1 := Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : ℕ) => isoGaussian E σ)
  have h2 := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin N) => isoGaussian E σ)
  have h3 := Measure.infinitePi_map_piCongrLeft (fun _ : Fin N × ℕ => isoGaussian E σ)
    (Equiv.prodComm ℕ (Fin N))
  have h4 := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.infinitePi fun _ : Fin N =>
    isoGaussian E σ) (f := fun _ z => ∑ i, z i) fun _ => by fun_prop
  have h5 := sun_noise_sum (S := Fin N) (E := E) σ
  rw [Fintype.card_fin] at h5
  simp_rw [Measure.infinitePi_eq_pi (ι := Fin N), h5] at h4
  rw [Measure.infinitePi_eq_pi (ι := Fin N)] at h1
  simp_rw [Measure.infinitePi_eq_pi (ι := Fin N)] at h2
  rw [stepNoise, ← h4, ← h2, allNoise]
  unfold stepNoise
  rw [← h1, ← h3, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The synchronised average is a noisy descent of the sum, with the summed gradients and the summed noises. -/
theorem syncMean_eq {N : ℕ} (hN : 0 < N) (D : Fin N → Multiset (GradRecord E))
    (ξ : Fin N → ℕ → E) (T : ℕ) :
    syncMean D ξ T = (N : ℝ)⁻¹ • runSteps
      (fun t S => ∑ i, gradSum (D i) t ((N : ℝ)⁻¹ • S)) (fun t => ∑ i, ξ i t) T := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  induction T with
  | zero => simp [syncMean, runSteps]
  | succ T ih =>
    rw [syncMean, runSteps, ← ih, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 3
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ih,
      smul_smul, mul_inv_cancel₀ hN', one_smul]

/-- **The printed parameter is valid with a synchronisation after each step.** For all `N, T` and `σ > 0`, the average model after
`T` synchronised steps is `√(T/N)/σ`-GDP. Here the state before each step is a function of the earlier released averages. -/
theorem syncRelease_gdp {N : ℕ} (T : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    DP (MergeAdj (N := N)) (Curve.gdp (printedParam N T σ)) (syncRelease (E := E) σ T) := by
  rintro D D' ⟨i₀, g, h1, h2⟩
  have hN0 : 0 < N := Fin.pos i₀
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  let G : (Fin N → Multiset (GradRecord E)) → ℕ → E → E :=
    fun D t S => ∑ i, gradSum (D i) t ((N : ℝ)⁻¹ • S)
  have hG : ∀ D t, Measurable (G D t) := fun D t => Finset.measurable_sum _ fun i _ =>
    (measurable_gradSum (D i) t).comp (measurable_const_smul _)
  have hlaw : ∀ D, syncRelease (E := E) σ T D
      = (stepsLaw (σ * √N) (G D) T).map fun S => (N : ℝ)⁻¹ • S := by
    intro D
    have hs : Measurable fun (ξ : Fin N → ℕ → E) t => ∑ i, ξ i t := by fun_prop
    rw [stepsLaw, ← allNoise_sum, Measure.map_map (measurable_runSteps (hG D) T) hs,
      Measure.map_map (by fun_prop) ((measurable_runSteps (hG D) T).comp hs), syncRelease]
    congr 1
    funext ξ
    exact syncMean_eq hN0 D ξ T
  have h3 := stepsLaw_gdp (σ := σ * √N) (by positivity) (hG D) (hG D') (fun t x => by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · exact norm_gradSum_sub_le h1 t _
    · intro i _ hi
      rw [h2 i hi, sub_self]
    · exact fun h => absurd (Finset.mem_univ _) h) T
  have e : √T / (σ * √N) = printedParam N T σ := by
    rw [printedParam, Real.sqrt_div (Nat.cast_nonneg _), div_div, mul_comm σ]
  change Indist _ (syncRelease σ T D) (syncRelease σ T D')
  rw [hlaw, hlaw, ← e]
  exact h3.map (by fun_prop)

/-! ### The best weights for one synchronised step -/

section Weights

variable {ι : Type*} [Fintype ι]

/-- **Two neighbouring vectors of hospital queries for one patient.** The patient has records in at most `h` hospitals, and the
records change the query of hospital `i` by at most `Δ i`. -/
def PatientAdj (Δ : ι → ℝ) (h : ℕ) (x x' : ι → E) : Prop :=
  ∃ S : Finset ι, S.card ≤ h ∧ (∀ i ∈ S, ‖x' i - x i‖ ≤ Δ i) ∧ ∀ i, i ∉ S → x' i = x i

/-- **One synchronised merged step with the weights `w`**: hospital `i` adds its own noise `N(0, sᵢ² I)` to its query `x i`, and the
observer sees only `∑ wᵢ (xᵢ + noiseᵢ)`. -/
noncomputable def weightedMerge (w s : ι → ℝ) (x : ι → E) : Measure E :=
  (Measure.pi fun i => isoGaussian E (s i)).map fun z => ∑ i, w i • (x i + z i)

/-- **The patient-level parameter** of the weights `w`: the largest value of `∑_{i ∈ S} wᵢ Δᵢ` for at most `h` hospitals, divided by
the standard deviation `√(∑ (wᵢ sᵢ)²)` of the merged noise. -/
noncomputable def weightParam (Δ s : ι → ℝ) (h : ℕ) (w : ι → ℝ) : ℝ :=
  (⨆ S : {S : Finset ι // S.card ≤ h}, ∑ i ∈ S.1, w i * Δ i) / √(∑ i, (w i * s i) ^ 2)

/-- Each set of at most `h` hospitals is below the largest value. -/
theorem le_weightSup (Δ : ι → ℝ) (h : ℕ) (w : ι → ℝ) {S : Finset ι} (hS : S.card ≤ h) :
    ∑ i ∈ S, w i * Δ i ≤ ⨆ S : {S : Finset ι // S.card ≤ h}, ∑ i ∈ S.1, w i * Δ i :=
  le_ciSup (f := fun S : {S : Finset ι // S.card ≤ h} => ∑ i ∈ S.1, w i * Δ i)
    (Set.finite_range _).bddAbove ⟨S, hS⟩

/-- Some set of at most `h` hospitals reaches the largest value. -/
theorem exists_weightSup (Δ : ι → ℝ) (h : ℕ) (w : ι → ℝ) : ∃ S : Finset ι, S.card ≤ h ∧
    ⨆ S : {S : Finset ι // S.card ≤ h}, ∑ i ∈ S.1, w i * Δ i = ∑ i ∈ S, w i * Δ i := by
  have : Nonempty {S : Finset ι // S.card ≤ h} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨S, hS⟩ := exists_eq_ciSup_of_finite
    (f := fun S : {S : Finset ι // S.card ≤ h} => ∑ i ∈ S.1, w i * Δ i)
  exact ⟨S.1, S.2, hS.symm⟩

/-- Some weight is positive. -/
theorem exists_pos_weight {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) : ∃ i, 0 < w i := by
  by_contra h
  push Not at h
  exact hw0 (funext fun i => le_antisymm (h i) (hw i))

/-- The variance of the merged noise is positive. -/
theorem weightVar_pos {s w : ι → ℝ} (hs : ∀ i, 0 < s i) (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) :
    0 < ∑ i, (w i * s i) ^ 2 := by
  obtain ⟨i, hi⟩ := exists_pos_weight hw hw0
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
    have := hs i; positivity⟩

/-- The merged noise is `N(0, ∑ (wᵢ sᵢ)² I)`. -/
theorem weightedMerge_law (w s : ι → ℝ) (x : ι → E) :
    weightedMerge w s x
      = (isoGaussian E √(∑ i, (w i * s i) ^ 2)).map fun z => ∑ i, w i • x i + z := by
  have : ∀ i, SigmaFinite ((isoGaussian E (s i)).map fun z => w i • z) := fun i => by
    rw [iso_smul]; infer_instance
  have h2 := Measure.pi_map_pi (μ := fun i => isoGaussian E (s i))
    (f := fun i z => w i • z) fun i => (by fun_prop : Measurable fun z : E => w i • z).aemeasurable
  simp_rw [iso_smul] at h2
  rw [← iso_sum, ← h2, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), weightedMerge]
  congr 1
  funext z
  simp [smul_add, Finset.sum_add_distrib]

/-- **`weightParam` is the least valid GDP parameter** of the merged step at the patient level, for nonnegative weights that are
not all `0`. -/
theorem weightedMerge_gdp_iff [Nontrivial E] {Δ s w : ι → ℝ} (hΔ : ∀ i, 0 < Δ i)
    (hs : ∀ i, 0 < s i) (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {h : ℕ} (hh : 1 ≤ h) {μ₀ : ℝ} :
    DP (PatientAdj (E := E) Δ h) (Curve.gdp μ₀) (weightedMerge w s)
      ↔ weightParam Δ s h w ≤ μ₀ := by
  classical
  have hv := Real.sqrt_pos.2 (weightVar_pos hs hw hw0)
  constructor
  · intro hdp
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨S, hS, hmax⟩ := exists_weightSup Δ h w
    obtain ⟨i, hi⟩ := exists_pos_weight hw hw0
    have hpos : 0 < ∑ i ∈ S, w i * Δ i := by
      rw [← hmax]
      refine lt_of_lt_of_le ?_ (le_weightSup Δ h w (S := {i}) (by simpa using hh))
      simpa using mul_pos hi (hΔ i)
    have h1 : PatientAdj (E := E) Δ h (fun _ => 0) (fun i => if i ∈ S then Δ i • e else 0) :=
      ⟨S, hS, fun i hi => by simp [hi, norm_smul, he, abs_of_pos (hΔ i)], fun i hi => by simp [hi]⟩
    have h2 : Indist (Curve.gdp μ₀) (weightedMerge w s fun _ => (0 : E))
      (weightedMerge w s fun i => if i ∈ S then Δ i • e else 0) := hdp h1
    rw [weightedMerge_law, weightedMerge_law] at h2
    have e1 : ∑ i, w i • (if i ∈ S then Δ i • e else 0) = (∑ i ∈ S, w i * Δ i) • e := by
      simp_rw [smul_ite, smul_zero, smul_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_smul]
    have e2 : (fun z : E => (∑ i ∈ S, w i * Δ i) • e + z) = fun z => z + (∑ i ∈ S, w i * Δ i) • e :=
      funext fun z => add_comm _ _
    have e0 : (fun z : E => ∑ i, w i • (0 : E) + z) = id := by
      funext z; simp
    rw [e0, Measure.map_id, e1, e2] at h2
    have hn : ‖(∑ i ∈ S, w i * Δ i) • e‖ = ∑ i ∈ S, w i * Δ i := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg hpos.le]
    have h3 := (isoGaussian_gdp_iff hv (by rw [← norm_pos_iff, hn]; exact hpos)).1 h2
    rwa [hn, ← hmax] at h3
  · intro hle
    rintro x x' ⟨S, hS, h1, h2⟩
    change Indist _ (weightedMerge w s x) (weightedMerge w s x')
    rw [weightedMerge_law, weightedMerge_law]
    refine Indist.mono ((ShiftNoise.ofGDP (isoGaussian E _) _ hv
      (isoGaussian_isGDPNoise hv)).indist_of_dist_le (Δ := ∑ i ∈ S, w i * Δ i) ?_)
      (Curve.gdp_mono ((div_le_div_of_nonneg_right (le_weightSup Δ h w hS) hv.le).trans hle))
    rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [h2 i hi, sub_self]]
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (h1 i hi) (hw i)

/-- **The inequality for the `h` largest entries.** Let `0 ≤ bᵢ ≤ 1` and `∑ bᵢ ≤ h²`. Then `∑ bᵢ xᵢ²` is at most the square of the sum
of some `h` entries of `x ≥ 0`. -/
theorem exists_top_sum {x b : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hb0 : ∀ i, 0 ≤ b i)
    (hb1 : ∀ i, b i ≤ 1) {h : ℕ} (hh : 1 ≤ h) (hH : h ≤ Fintype.card ι)
    (hsum : ∑ i, b i ≤ (h : ℝ) ^ 2) :
    ∃ S : Finset ι, S.card = h ∧ ∑ i, b i * x i ^ 2 ≤ (∑ i ∈ S, x i) ^ 2 := by
  classical
  -- `S` has the largest sum of `h` entries, and `x i₀` is its smallest entry
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.powersetCard h (Finset.univ : Finset ι))
    (fun S => ∑ i ∈ S, x i) (Finset.powersetCard_nonempty.2 (by simpa using hH))
  have hcard : S.card = h := (Finset.mem_powersetCard.1 hS).2
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S x (Finset.card_pos.1 (by omega))
  have hout : ∀ j ∉ S, x j ≤ x i₀ := by
    intro j hj
    have hj' : j ∉ S.erase i₀ := fun h => hj (Finset.mem_of_mem_erase h)
    have h1 := hmax (insert j (S.erase i₀)) (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi₀]; omega⟩)
    rw [Finset.sum_insert hj', ← Finset.add_sum_erase S x hi₀] at h1
    linarith
  refine ⟨S, hcard, ?_⟩
  set r := x i₀
  have hr : 0 ≤ r := hx i₀
  have h1 : ∑ i, b i * x i ^ 2 ≤ ∑ i ∈ S, (x i ^ 2 - r ^ 2) + r ^ 2 * ∑ i, b i := by
    rw [Finset.mul_sum, ← Finset.sum_add_sum_compl S fun i => b i * x i ^ 2,
      ← Finset.sum_add_sum_compl S fun i => r ^ 2 * b i, ← add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum fun i hi => ?_)
    · nlinarith [mul_nonneg (sub_nonneg.2 (hb1 i))
        (sub_nonneg.2 (pow_le_pow_left₀ hr (hmin i hi) 2))]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hx i) (hout i (Finset.mem_compl.1 hi)) 2) (hb0 i)
  have h2 : ∑ i ∈ S, (x i ^ 2 - r ^ 2) + r ^ 2 * (h : ℝ) ^ 2 ≤ (∑ i ∈ S, x i) ^ 2 := by
    -- each entry of `S` is at least `r`
    have h3 : ∀ i ∈ S, x i + (h - 1) * r ≤ ∑ j ∈ S, x j := by
      intro i hi
      rw [← Finset.add_sum_erase S x hi]
      have h4 := Finset.card_nsmul_le_sum (S.erase i) x r fun j hj =>
        hmin j (Finset.mem_of_mem_erase hj)
      rw [Finset.card_erase_of_mem hi, hcard, nsmul_eq_mul, Nat.cast_sub hh, Nat.cast_one] at h4
      linarith
    have h5 : (h : ℝ) * r ≤ ∑ j ∈ S, x j := by
      have h4 := Finset.card_nsmul_le_sum S x r hmin
      rwa [hcard, nsmul_eq_mul] at h4
    have h6 : ∑ i ∈ S, x i * (x i + (h - 1) * r) ≤ (∑ i ∈ S, x i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h3 i hi) (hx i)
    have h7 : ∑ i ∈ S, x i * (x i + (h - 1) * r)
        = ∑ i ∈ S, x i ^ 2 + (h - 1) * r * ∑ i ∈ S, x i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h8 : (0 : ℝ) ≤ (h - 1) * r := by
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh
      exact mul_nonneg (by linarith) hr
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h5 h8]
  exact h1.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg r)) _).trans h2)

/-- **The best weights for one synchronised step.** Let `μᵢ = Δᵢ/sᵢ` be the parameter of hospital `i` alone, and let a patient have
records in at most `h` hospitals, `1 ≤ h ≤ H`. The least patient-level parameter over all nonnegative weights (not all `0`) is
`min (minᵢ μᵢ) (h/√(∑ μᵢ⁻²))`, and it is attained: by one hospital alone, or by the weights `1/Δᵢ`. -/
theorem weightParam_isLeast [Nonempty ι] {Δ s : ι → ℝ} (hΔ : ∀ i, 0 < Δ i) (hs : ∀ i, 0 < s i)
    {h : ℕ} (hh : 1 ≤ h) (hH : h ≤ Fintype.card ι) :
    IsLeast {p | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧ p = weightParam Δ s h w}
      (min (⨅ i, Δ i / s i) (h / √(∑ i, ((Δ i / s i) ^ 2)⁻¹))) := by
  classical
  have hμ : ∀ i, 0 < Δ i / s i := fun i => div_pos (hΔ i) (hs i)
  have hA : 0 < ∑ i, ((Δ i / s i) ^ 2)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.2 (pow_pos (hμ i) 2)) Finset.univ_nonempty
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hbdd : BddBelow (Set.range fun i => Δ i / s i) := (Set.finite_range _).bddBelow
  constructor
  · rcases min_cases (⨅ i, Δ i / s i) (h / √(∑ i, ((Δ i / s i) ^ 2)⁻¹)) with ⟨h1, -⟩ | ⟨h1, -⟩
    · -- one hospital alone
      obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun i => Δ i / s i)
      refine ⟨Pi.single j 1, fun i => ?_, ?_, ?_⟩
      · rw [Pi.single_apply]; split_ifs <;> norm_num
      · intro h0
        have := congrFun h0 j
        simp at this
      · rw [h1, ← hj, weightParam]
        have e1 : ∑ i, ((Pi.single j 1 : ι → ℝ) i * s i) ^ 2 = s j ^ 2 := by
          rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
          simp
        rw [e1, Real.sqrt_sq (hs j).le]
        congr 1
        refine le_antisymm ?_ ?_
        · refine le_trans (le_of_eq ?_) (le_weightSup Δ h _ (S := {j}) (by simpa using hh))
          simp
        · obtain ⟨S, _, hS⟩ := exists_weightSup Δ h (Pi.single j 1)
          rw [hS]
          calc ∑ i ∈ S, (Pi.single j 1 : ι → ℝ) i * Δ i
              ≤ ∑ i, (Pi.single j 1 : ι → ℝ) i * Δ i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ =>
                  mul_nonneg (by rw [Pi.single_apply]; split_ifs <;> norm_num) (hΔ i).le
            _ = Δ j := by
                rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
                simp
    · -- the weights `1/Δᵢ`
      refine ⟨fun i => (Δ i)⁻¹, fun i => (inv_pos.2 (hΔ i)).le, ?_, ?_⟩
      · obtain ⟨j⟩ := ‹Nonempty ι›
        intro h0
        exact (inv_pos.2 (hΔ j)).ne' (congrFun h0 j)
      · rw [h1, weightParam]
        have e1 : ∀ i, (Δ i)⁻¹ * Δ i = 1 := fun i => inv_mul_cancel₀ (hΔ i).ne'
        have e2 : ∑ i, ((Δ i)⁻¹ * s i) ^ 2 = ∑ i, ((Δ i / s i) ^ 2)⁻¹ :=
          Finset.sum_congr rfl fun i _ => by
            have := (hΔ i).ne'
            have := (hs i).ne'
            field_simp
        rw [e2]
        congr 1
        refine le_antisymm ?_ ?_
        · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
            (s := (Finset.univ : Finset ι)) (by simpa using hH)
          refine le_trans (le_of_eq ?_) (le_weightSup Δ h _ hS.le)
          simp [e1, hS]
        · obtain ⟨S, hS, hS'⟩ := exists_weightSup Δ h fun i => (Δ i)⁻¹
          rw [hS']
          simpa [e1] using hS
  · rintro p ⟨w, hw, hw0, rfl⟩
    set v := min (⨅ i, Δ i / s i) (h / √(∑ i, ((Δ i / s i) ^ 2)⁻¹))
    have hv1 : ∀ i, v ≤ Δ i / s i := fun i => (min_le_left _ _).trans (ciInf_le hbdd i)
    have hv2 : v ≤ h / √(∑ i, ((Δ i / s i) ^ 2)⁻¹) := min_le_right _ _
    have hv0 : 0 ≤ v := le_min (Real.iInf_nonneg fun i => (hμ i).le) (by positivity)
    obtain ⟨S, hS, h1⟩ := exists_top_sum (x := fun i => w i * Δ i)
      (b := fun i => v ^ 2 * ((Δ i / s i) ^ 2)⁻¹) (fun i => mul_nonneg (hw i) (hΔ i).le)
      (fun i => by have := hμ i; positivity)
      (fun i => by
        rw [← div_eq_mul_inv, div_le_one (pow_pos (hμ i) 2)]
        exact pow_le_pow_left₀ hv0 (hv1 i) 2) hh hH
      (by
        rw [← Finset.mul_sum]
        calc v ^ 2 * ∑ i, ((Δ i / s i) ^ 2)⁻¹
            ≤ (h / √(∑ i, ((Δ i / s i) ^ 2)⁻¹)) ^ 2 * ∑ i, ((Δ i / s i) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv0 hv2 2) hA.le
          _ = (h : ℝ) ^ 2 := by rw [div_pow, Real.sq_sqrt hA.le, div_mul_cancel₀ _ hA.ne'])
    have h2 : ∑ i, v ^ 2 * ((Δ i / s i) ^ 2)⁻¹ * (w i * Δ i) ^ 2 = v ^ 2 * ∑ i, (w i * s i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hΔ i).ne'
      have := (hs i).ne'
      field_simp
    rw [h2] at h1
    have hV := weightVar_pos hs hw hw0
    rw [weightParam, le_div_iff₀ (Real.sqrt_pos.2 hV)]
    refine le_trans ?_ (le_weightSup Δ h w hS.le)
    refine abs_le_of_sq_le_sq' ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hΔ i).le) |>.2
    rwa [mul_pow, Real.sq_sqrt hV.le]

/-- **Equal hospitals: when does merging help a patient?** `H` hospitals have the same parameter `μ > 0`, and a patient has records in at
most `h` of them. The value `h μ/√H` of the merged model is smaller than the value `μ` of one hospital model if and only if
`H > h²`. The comparison is with the release of one hospital model. If all `H` models are released, the parameter of the patient is
`√h μ`, and the merged model is better if and only if `H > h` (not in Lean). -/
theorem equal_merge_lt_iff {μ : ℝ} (hμ : 0 < μ) {H h : ℕ} (hH : 0 < H) :
    h / √(∑ _i : Fin H, (μ ^ 2)⁻¹) < μ ↔ h ^ 2 < H := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have e : h / √(∑ _i : Fin H, (μ ^ 2)⁻¹) = h * μ / √H := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul hH'.le, Real.sqrt_inv, Real.sqrt_sq hμ.le]
    field_simp
  rw [e, div_lt_iff₀ (Real.sqrt_pos.2 hH'), mul_comm μ, mul_lt_mul_iff_left₀ hμ,
    Real.lt_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast Iff.rfl

end Weights

/-! ### A concrete example: ten hospitals, two local steps -/

/-- `2.5066 < √(2π) < 2.5067`. -/
theorem sqrt_two_pi_mem : 2.5066 < √(2 * Real.pi) ∧ √(2 * Real.pi) < 2.5067 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by nlinarith [Real.pi_gt_d6])
  · exact (Real.sqrt_lt' (by norm_num)).2 (by nlinarith [Real.pi_lt_d6])

/-- **A lower bound for the Gaussian profile at `ε = 1`** from the test with the threshold `-b`, and the two Mills inequalities. -/
theorem profile_one_ge {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b) (h : b - a ≤ μ) :
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹
      * (a / (1 + a ^ 2) * Real.exp (-a ^ 2 / 2) - Real.exp (1 - b ^ 2 / 2) / b))
      ≤ deltaGauss 1 μ := by
  have h1 := stdNormalCDF_shift_le hμ 1 (-b)
  have h2 : Curve.stdNormalCDF (-a) ≤ Curve.stdNormalCDF (-b + μ) :=
    Curve.stdNormalCDF_mono (by linarith)
  have h3 := h2.trans h1
  rw [← ofReal_Phi, ← ofReal_Phi, ← ENNReal.ofReal_mul (Real.exp_pos 1).le] at h3
  have h4 := tsub_le_iff_left.2 h3
  rw [← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos 1).le (Phi_pos _).le)] at h4
  refine (ENNReal.ofReal_le_ofReal ?_).trans h4
  have h5 := mills_lt_Phi_neg ha
  have h6 := mul_le_mul_of_nonneg_left (Phi_neg_lt_mills hb).le (Real.exp_pos 1).le
  rw [phi_eq] at h5 h6
  have h7 : Real.exp (1 - b ^ 2 / 2) = Real.exp 1 * Real.exp (-b ^ 2 / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [h7]
  calc _ = a / (1 + a ^ 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2))
        - Real.exp 1 * ((√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) / b) := by ring
    _ ≤ _ := by linarith

/-- **An upper bound for the Gaussian profile at `ε = 1`** from the two Mills inequalities. -/
theorem profile_one_le {μ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 1 / μ - μ / 2 = a)
    (h2 : 1 / μ + μ / 2 = b) (hab : b ^ 2 = a ^ 2 + 2) :
    deltaGauss 1 μ ≤ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2)
      * (1 / a - b / (1 + b ^ 2))) := by
  have e1 : -1 / μ + μ / 2 = -a := by rw [← h1]; ring
  have e2 : -1 / μ - μ / 2 = -b := by rw [← h2]; ring
  rw [deltaGauss, e1, e2, ← ofReal_Phi, ← ofReal_Phi, ← ENNReal.ofReal_mul (Real.exp_pos 1).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos 1).le (Phi_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 := (Phi_neg_lt_mills ha).le
  have h6 := mul_le_mul_of_nonneg_left (mills_lt_Phi_neg hb).le (Real.exp_pos 1).le
  rw [phi_eq] at h5 h6
  have h7 : Real.exp 1 * Real.exp (-b ^ 2 / 2) = Real.exp (-a ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    linarith
  have h8 : Real.exp 1 * (b / (1 + b ^ 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2)))
      = (√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) * (b / (1 + b ^ 2)) := by
    rw [← h7]; ring
  rw [h8] at h6
  calc _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) / a
        - (√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) * (b / (1 + b ^ 2)) := by linarith
    _ = _ := by ring

/-- Upper bound for `exp x` from the Taylor sum of `exp (x/2)`, for `0 ≤ x ≤ 2`. -/
theorem exp_le_taylor_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2) :
    Real.exp x ≤ (∑ m ∈ Finset.range 7, (x / 2) ^ m / m.factorial
      + (x / 2) ^ 7 * (7 + 1) / (Nat.factorial 7 * 7)) ^ 2 := by
  have h := Real.exp_bound' (x := x / 2) (by linarith) (by linarith) (n := 7) (by norm_num)
  calc Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ _ := by
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2
      exact_mod_cast h

/-- For `N = 10`, `T = 2`, `σ = 5/3` the printed parameter gives `δ(1) ≤ 1/40000`. (Numerical value: `1.02 · 10⁻⁵`.) -/
theorem printed_example : deltaGauss 1 (printedParam 10 2 (5 / 3)) ≤ ENNReal.ofReal (1 / 40000) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hl : 2.236 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hu : √5 < 2.2361 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hμ : printedParam 10 2 (5 / 3) = 3 * √5 / 25 := by
    rw [printedParam, show ((2 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = 5 / 5 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hinv : 1 / (3 * √5 / 25) = 5 * √5 / 3 := by
    field_simp; rw [h5]; norm_num
  have ha2 : (√5 * (241 / 150)) ^ 2 = 58081 / 4500 := by rw [mul_pow, h5]; norm_num
  have hb2 : (√5 * (259 / 150)) ^ 2 = 67081 / 4500 := by rw [mul_pow, h5]; norm_num
  rw [hμ]
  refine (profile_one_le (a := √5 * (241 / 150)) (b := √5 * (259 / 150)) (by positivity)
    (by positivity) (by rw [hinv]; ring) (by rw [hinv]; ring) (by rw [ha2, hb2]; norm_num)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  -- `exp (6.4534…) ≥ 630`
  have hexp : (630 : ℝ) ≤ Real.exp (58081 / 9000) := by
    have h1 : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 6 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
    have h2 := Real.sum_le_exp_of_nonneg (x := 4081 / 9000) (by norm_num) 4
    have h3 : Real.exp (58081 / 9000) = Real.exp 6 * Real.exp (4081 / 9000) := by
      rw [← Real.exp_add]; norm_num
    rw [h3]
    refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) (Real.exp_pos 6).le)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have he : Real.exp (-(√5 * (241 / 150)) ^ 2 / 2) ≤ 1 / 630 := by
    rw [ha2, show -(58081 / 4500 : ℝ) / 2 = -(58081 / 9000) by norm_num, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp
  have hs : (√(2 * Real.pi))⁻¹ ≤ 1 / 2.5066 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) sqrt_two_pi_mem.1.le
  have hr : 1 / (√5 * (241 / 150)) - √5 * (259 / 150) / (1 + (√5 * (259 / 150)) ^ 2) ≤ 0.0361 := by
    rw [hb2]
    have h1 : 1 / (√5 * (241 / 150)) ≤ 1 / (2.236 * (241 / 150)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (2.236 * (259 / 150)) / (1 + 67081 / 4500) ≤ √5 * (259 / 150) / (1 + 67081 / 4500) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have h3 : (1 : ℝ) / (2.236 * (241 / 150)) - (2.236 * (259 / 150)) / (1 + 67081 / 4500) ≤ 0.0361 := by
      norm_num
    linarith
  have hle : (√(2 * Real.pi))⁻¹ * Real.exp (-(√5 * (241 / 150)) ^ 2 / 2)
      ≤ 1 / 2.5066 * (1 / 630) := mul_le_mul hs he (Real.exp_pos _).le (by norm_num)
  exact (mul_le_mul_of_nonneg hle hr (by positivity) (by norm_num)).trans (by norm_num)

/-- For `N = 10`, `T = 2`, `σ = 5/3` the convex data reach `δ(1) > 1/10000`. (Numerical value: `5.05 · 10⁻⁴`.) -/
theorem convex_example :
    ENNReal.ofReal (1 / 10000) < deltaGauss 1 ((2 : ℕ) / (5 / 3 * √((2 : ℕ) + (10 : ℕ) - 1))) := by
  have hs : √(((2 : ℕ) : ℝ) + ((10 : ℕ) : ℝ) - 1) ≤ 3.3167 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs0 : 0 < √(((2 : ℕ) : ℝ) + ((10 : ℕ) : ℝ) - 1) := Real.sqrt_pos.2 (by norm_num)
  have hμ : (0.3618 : ℝ) ≤ (2 : ℕ) / (5 / 3 * √((2 : ℕ) + (10 : ℕ) - 1)) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast at hs ⊢
    linarith
  refine lt_of_lt_of_le ?_ (profile_one_ge (a := 2.8382) (b := 3.2) (by linarith) (by norm_num)
    (by norm_num) (by linarith))
  have h1 : Real.exp (-(2.8382 : ℝ) ^ 2 / 2) ≥ 1 / 57 := by
    rw [show -(2.8382 : ℝ) ^ 2 / 2 = -(2.02768962 + 2) by norm_num, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    have h3 : Real.exp (2.02768962 + 2) = Real.exp 2.02768962 * Real.exp 2 := Real.exp_add _ _
    have h4 : Real.exp 2 ≤ 2.7182818286 ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2
    have h5 : Real.exp 2.02768962 = Real.exp 2 * Real.exp 0.02768962 := by
      rw [← Real.exp_add]; norm_num
    have h6 := Real.exp_bound' (x := 0.02768962) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    have h7 : Real.exp 0.02768962 ≤ 1.0281 :=
      h6.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [h3, h5]
    calc Real.exp 2 * Real.exp 0.02768962 * Real.exp 2
        ≤ 2.7182818286 ^ 2 * 1.0281 * 2.7182818286 ^ 2 := by gcongr
      _ ≤ 57 := by norm_num
  have h2 : Real.exp (1 - (3.2 : ℝ) ^ 2 / 2) ≤ 1 / 60 := by
    rw [show 1 - (3.2 : ℝ) ^ 2 / 2 = -(4 + 0.12) by norm_num, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h4 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    have h5 : (1.12 : ℝ) ≤ Real.exp 0.12 := by
      have := Real.add_one_le_exp 0.12; linarith
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul h4 h5 (by norm_num) (Real.exp_pos 4).le)
    norm_num
  have h3 : (1 : ℝ) / 2.5067 ≤ (√(2 * Real.pi))⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) sqrt_two_pi_mem.2.le
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2 ?_
  have h4 : (2.8382 : ℝ) / (1 + 2.8382 ^ 2) * (1 / 57) - 1 / 60 / 3.2
      ≤ 2.8382 / (1 + 2.8382 ^ 2) * Real.exp (-2.8382 ^ 2 / 2) - Real.exp (1 - 3.2 ^ 2 / 2) / 3.2 := by
    gcongr
  have h5 : (0.00026 : ℝ) < 2.8382 / (1 + 2.8382 ^ 2) * (1 / 57) - 1 / 60 / 3.2 := by norm_num
  calc (1 / 10000 : ℝ) < 1 / 2.5067 * 0.00026 := by norm_num
    _ ≤ _ := mul_le_mul h3 (h5.le.trans h4) (by norm_num) (by positivity)

/-- For `N = 10`, `T = 2`, `σ = 5/3` the least valid parameter gives `δ(1) > 1/100`. (Numerical value: `2.386 · 10⁻²`.) -/
theorem exact_example : ENNReal.ofReal (1 / 100) < deltaGauss 1 (exactParam 10 2 (5 / 3)) := by
  have hμ : (0.629 : ℝ) ≤ exactParam 10 2 (5 / 3) := by
    rw [exactParam, le_div_iff₀ (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  refine lt_of_lt_of_le ?_ (profile_one_ge (a := 1.771) (b := 2.4) (by linarith) (by norm_num)
    (by norm_num) (by linarith))
  have h1 : Real.exp (-(1.771 : ℝ) ^ 2 / 2) ≥ 1 / 4.799 := by
    rw [show -(1.771 : ℝ) ^ 2 / 2 = -1.5682205 by norm_num, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    exact (exp_le_taylor_sq (by norm_num) (by norm_num)).trans
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : Real.exp (1 - (2.4 : ℝ) ^ 2 / 2) ≤ 1 / 6.55 := by
    rw [show 1 - (2.4 : ℝ) ^ 2 / 2 = -1.88 by norm_num, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (x := 1.88) (by norm_num) 10)
  have h3 : (1 : ℝ) / 2.5067 ≤ (√(2 * Real.pi))⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) sqrt_two_pi_mem.2.le
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2 ?_
  have h4 : (1.771 : ℝ) / (1 + 1.771 ^ 2) * (1 / 4.799) - 1 / 6.55 / 2.4
      ≤ 1.771 / (1 + 1.771 ^ 2) * Real.exp (-1.771 ^ 2 / 2) - Real.exp (1 - 2.4 ^ 2 / 2) / 2.4 := by
    gcongr
  have h5 : (0.02555 : ℝ) < 1.771 / (1 + 1.771 ^ 2) * (1 / 4.799) - 1 / 6.55 / 2.4 := by norm_num
  calc (1 / 100 : ℝ) < 1 / 2.5067 * 0.02555 := by norm_num
    _ ≤ _ := mul_le_mul h3 (h5.le.trans h4) (by norm_num) (by positivity)

/-- **Ten hospitals, two local steps, `σ = 5/3`, `ε = 1`.** (1) The printed parameter `√(2/10)/σ` gives a `δ` of at most `1/40000`.
(2) With convex losses there are adjacent data sets for which the released sum is not `(1, 1/10000)`-DP. (3) With the copying data
there are adjacent data sets for which it is not `(1, 1/100)`-DP. -/
theorem ten_hospitals_example (i₀ : Fin 10) {e : E} (he : ‖e‖ = 1) :
    Curve.gdp (printedParam 10 2 (5 / 3)) ≤ Curve.approx 1 (ENNReal.ofReal (1 / 40000)) ∧
    (∃ r : ℕ, 1 ≤ r ∧ ¬ Indist (Curve.approx 1 (ENNReal.ofReal (1 / 10000)))
      (mergedSum (5 / 3) 2 (convexData i₀ e r false)) (mergedSum (5 / 3) 2 (convexData i₀ e r true))) ∧
    ∃ r : ℕ, 1 ≤ r ∧ ¬ Indist (Curve.approx 1 (ENNReal.ofReal (1 / 100)))
      (mergedSum (5 / 3) 2 (copyData i₀ e 2 r false)) (mergedSum (5 / 3) 2 (copyData i₀ e 2 r true)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < printedParam 10 2 (5 / 3) := by
      unfold printedParam; positivity
    exact (Curve.gdp_le_approx hpos zero_le_one).trans (Curve.approx_mono le_rfl printed_example)
  · obtain ⟨r, hr, h1⟩ := ((convexData_not_approx i₀ two_pos (by norm_num) he zero_le_one
      convex_example).and (eventually_ge_atTop 1)).exists
    exact ⟨r, h1, hr false⟩
  · obtain ⟨r, hr, h1⟩ := ((copyData_not_approx i₀ two_pos (by norm_num) he zero_le_one
      exact_example).and (eventually_ge_atTop 1)).exists
    exact ⟨r, h1, hr false⟩

end DPLean.MergedLocal
