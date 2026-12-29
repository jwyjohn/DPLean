import DPLean.Allocation.BudgetMixture
import DPLean.DiscreteGaussian.Vector
import DPLean.Sampling.MergedLocalModels

/-!
# Merged local models with nonexpansive clipped steps

`N` hospitals start at the same public point. Each of them runs `T` private local steps with per-record clipping and its own Gaussian noise.
Only the sum (or the average) of the `N` final models is released. `DPLean.Sampling.MergedLocalModels` gives the least valid GDP parameter
`√((T - 1) + 1/N)/σ` for arbitrary measurable gradient fields, and an example with convex losses that needs at least `T/(σ √(T + N - 1))`.
This file proves that `T/(σ √(T + N - 1))` is the least parameter that is valid for all adjacent pairs for which **the clipped step of the
changed hospital is nonexpansive**: `x ↦ x - ∑_g clip₁ (g_t(x))` does not increase a distance.

**Warning.** The hypothesis is not "convex losses and a small step size". A convex smooth loss in dimension 2 can have an expansive clipped
step, for each positive step size (`warn_expansive_all_steps`; the general fact is known, see "Earlier work"). So do not use
`T/(σ √(T + N - 1))` for a general convex loss. `warn_expansive_all_steps` is about the step, not about privacy: a numerical example for the
privacy parameter is in "Limits".

## The setting

The model is that of `DPLean.Sampling.MergedLocalModels`: clipping norm `1`, step size `1`, noise `N(0, σ² I)` in each local step of each
hospital, full batch, gradient fields that can depend on the step, a Euclidean space of any finite dimension. One record of one hospital is
added or removed. The observer sees only the sum after `T` steps.

## The results

* `chainLaw_gdp` (one hidden chain, any number `T` of steps, any finite dimension). Two chains `X_{t+1} = φ_t(X_t) + ζ_t` and
  `X'_{t+1} = φ'_t(X'_t) + ζ_t` have the same start law and the noise `N(0, v_t² I)`, `v_t > 0`. The maps are measurable,
  `‖φ'_t x - φ_t x‖ ≤ c_t`, and `φ_t` is `L_t`-Lipschitz with `L_t ≥ 0` (this is not assumed for `φ'_t`). If `a_t ≥ 0`, `D_0 = D_T = 0` and
  `D_{t+1} = L_t D_t + c_t - a_t ≥ 0`, the last states are `√(∑_{t<T} (a_t/v_t)²)`-GDP close, in both orders.
* `mergedSum_certificate` (`N ≥ 1` hospitals, `n + 1` steps): the same for the released sum, with `L_t`-Lipschitz steps and a set of changed
  hospitals. The last step has the noise of all hospitals.
* `mergedSum_nonexpansive_gdp` (`N ≥ 1`, `T ≥ 1`, one changed record): if the step maps of the changed hospital are nonexpansive for one of
  the two data sets, the released sums are `T/(σ √(T + N - 1))`-GDP close, in both orders. Nothing is assumed for the other hospitals.
* `mergedSum_nonexpansive_gdp_iff` (`N ≥ 1`, `T ≥ 1`, dimension `d ≥ 1`): `μ₀` is valid for all such pairs if and only if
  `T/(σ √(T + N - 1)) ≤ μ₀`. `mergedSum_nonexpansive_approx_iff` is the version for `(ε, δ)`, `ε ≥ 0`.
  `mergedSum_convexNonexpansive_gdp_iff`: the value is the same for the smaller class with convex losses that do not depend on the step and
  nonexpansive steps of all hospitals for both data sets.
* `mergedSum_patient_gdp` (`N ≥ 1`, `T ≥ 1`): if one record is added or removed in each of at most `h` hospitals, and for one of the two data
  sets all these hospitals have nonexpansive steps, the parameter `hT/(σ √(h(T - 1) + N))` is valid. This is only an upper bound here.
* `stepNonexpansive_scalarLink` (any `T`): the steps are nonexpansive if each record `g` has in each step a gradient `ψ(⟪a, x⟫) • a` with `ψ`
  monotone and `k`-Lipschitz and `k ‖a‖² ≤ b g`, and `∑_g b g ≤ 2`. The function `ψ`, the vector `a` and the constant `k` can depend on the
  step. The bound `b g` is the same for all steps. The clipped gradient has the same form (`clip_scalarLink`).
* `clipStep_lipschitz` (**Lemma C**, one record, one step, any real inner product space): if
  `‖g x - g y‖² ≤ β ⟪x - y, g x - g y⟫` with `0 ≤ β < 4`, then `x ↦ x - clip_C (g x)` is `2/√(4 - β)`-Lipschitz, for each `C ≥ 0`.
  `gradSum_step_lipschitz` is the version for a finite set of records with constants of total at most `β < 4` (one step).
* `mergedSum_two_steps_gdp` (`T = 2`, one changed record): for `L`-Lipschitz steps with `0 ≤ L ≤ N`, the parameter `(L + 1)/(σ √(L² + N))` is
  valid. `mergedSum_two_steps_cocoercive`: this holds with `L = 2/√(4 - β)` for cocoercive records of total constant at most `β ≤ 3`, `N ≥ 2`.
  Both are upper bounds. In dimension `d ≥ 1` only `L ≥ 1` can occur: the clipped sum of finitely many records is bounded, so the step
  cannot be a strict contraction (a written argument, not in Lean).
* `warn_step_expansive`, `warn_inner`, `warnRec_not_stepNonexpansive` (one record, dimension 2, clip norm `1`): the loss
  `f(x₁, x₂) = ¼ (x₁ + x₂)² + x₁` is convex (`warnRec_convex`) and its gradient is cocoercive with `β = 1` (`warnGrad_cocoercive`). The clipped
  step of size `1` maps `(0, 0)` and `(6, 0)`, with the squared distance `36`, to points with the squared distance `194/5`. The clipped gradient
  is not monotone: the inner product of the two differences is `-6/5`. So each positive step size is expansive.

## The proof

*Hidden chain.* We follow pairs `(x, δ)`. Under the law `P` the state `x` is the chain `φ`, and `δ` has no effect on it. Under the law `Q` the
sum `x + δ` is the chain `φ'`. In step `t` the difference of the centres is `d = φ'_t(x + δ) - φ_t(x)`, with `‖d‖ ≤ c_t + L_t ‖δ‖`. The part
`clip_{a_t}(d)` is paid now: it is a shift of the centre of `x`, and it costs `a_t/v_t`. The rest `d - clip_{a_t}(d)` is the next `δ`, with a norm
of at most `max(‖d‖ - a_t, 0) ≤ D_{t+1}`. The new `δ` is a function of the old pair, not of the new noise, so the composition theorem applies
(`gdp_step_keep`, `exists_shifted_pair`). `D_T = 0` means that nothing is left at the end. The conditions are `a_t ≥ 0`, `L_t ≥ 0`, `D_t ≥ 0` and
`v_t > 0`.

*Merged models.* Each changed hospital has its own pair for the steps before the last one. The last step has the noise `N(0, N σ² I)`, and all
that is left is paid there. For `h` changed hospitals with nonexpansive steps, `a_t = α = hT/(h(T - 1) + N)` in each hospital before the last step.
Here `α ≤ 1`, because `h ≤ N`. The last shift has a norm of at most `α N`.

*Lower bound.* This is `convexData_not_gdp` of `DPLean.Sampling.MergedLocalModels`. The step of a hospital with `r` reset records is `x` minus
a multiple of a projection, and it is nonexpansive (`convexData_stepNonexpansive`).

*Lemma C.* Clipping is firmly nonexpansive (`clip_firm`): `‖p‖² ≤ ⟪p, q⟫` for `q = g x - g y` and the difference `p` of the clipped gradients. The
hypothesis gives `‖q - (β/2) z‖ ≤ (β/2) ‖z‖` for `z = x - y`. So `β ⟪p, z⟫ ≥ 2 ‖p‖² - β ‖p‖ ‖z‖`, and the bound for `‖z - p‖²` is a complete square.

## Modelling choices

| Choice | Meaning |
|---|---|
| Clipping norm `1`, step size `1` | a choice of the units |
| Total smoothness | `B = ∑_g L_g`, where `L_g` is a Lipschitz constant of the gradient of record `g` before the clipping. `B` does not contain the step size `η`. For a step size `η` the theorems use `β = η B`; in this file `η = 1` |
| Full batch | no sampling of records |
| Add or remove one record | the clipped sums differ by at most `1`. For a replacement the difference is at most `2` (not in Lean) |
| Hypothesis on the step maps | only for the changed hospital, for the data with or without the changed record |
| Cocoercive gradient fields | the gradient of a convex `β`-smooth loss has this property (theorem of Baillon and Haddad, not in Lean) |
| Gradient fields that depend on the step | permitted in the upper bounds. The lower bound uses fields that do not depend on the step |

## For a practitioner

* Several local steps before a merge: do not divide the noise cost of all steps by `N` (`printedParam_fails`).
* `T/(σ √(T + N - 1))` can be used for losses of the form `ℓ(⟪a, x⟫)` with `ℓ` convex and smooth, a full batch, and `η B ≤ 2` (step size `η`,
  total smoothness `B`). Examples (not in Lean): the head of a binary logistic regression or of a linear regression, with fixed features.
* Weight decay or another term inside the clipping changes the gradient field, so the scalar-link condition or the nonexpansive condition must
  be checked again. Weight decay `λ` outside the clipping gives another step map. For scalar links this map is nonexpansive if `η (B + λ) ≤ 2`,
  but the merged theorems of this file do not contain such a step (not in Lean).
* For other convex smooth losses do not use this value. If `η B ≤ β < 4`,
  `mergedSum_certificate` with the constant `2/√(4 - β)` of `gradSum_step_lipschitz` gives a valid parameter. Without such a bound use
  `√((T - 1) + 1/N)/σ` (`mergedSum_gdp`).

## Limits

* The value `T/(σ √(T + N - 1))` is attained for `N = 1` or `T = 1`, by one added record with a constant gradient of norm `1`. For `N, T ≥ 2` the
  theorems give examples that approach it (`r → ∞`). That no pair of finite data sets reaches it needs an additional argument: strictness at each
  test level between `0` and `1`, and in the limits at the two ends. (Attainment and non-attainment are written arguments, not in Lean.)
* For a softmax head with three classes, a feature vector of norm `1` and clip norm `1`, a numerical search (not in Lean) finds clipped steps that
  expand a distance: by the factor `1.0166` for the step size `2`, `1.0073` for `1`, and `1.0007` for `0.1`. A smaller step size does not repair
  this: for the class probabilities `(1/10, 3/4, 3/20)` and the first class as the label, the derivative of the clipped gradient has a negative
  quadratic form in the direction `(-3, 2, 1)` of the logits (an exact calculation, not in Lean). So this model is not in the nonexpansive case.
* For clip norm `C > 0`, one record and dimension at least `2`, the constant `2/√(4 - β)` of Lemma C is sharp for `0 < β ≤ 3`. For `3 < β < 4` it is
  only an upper bound, and the sharp constant is `β - 1`: the field `g x = β x` reaches it near `0`. (A written argument, checked numerically,
  not in Lean.)
* Numerical, not in Lean: clipped convex data can exceed the value. Take `N = 10`, `T = 2`, `σ = 1`, dimension 2, `c = 7/4000`, `R = 1.01`. For
  `s = ±1` let `u_s = (1/2, s √3/2)` and `n_s = (√3/2, s/2)`. The changed hospital has 150 copies of each of the four losses
  `(c/2) ⟪u_s, x⟫² ± R ⟪n_s, x⟫`, so its total smoothness is `600 c = 1.05`. The added record has the loss `-x₁`. Each other hospital has 8 reset
  records with the loss `‖x‖²/16`. The probability that the first coordinate of the released sum is above `1.06498` differs by `0.2489` between
  the two data sets. So the total variation distance `δ(0)` is at least `0.2488`. The parameter `T/(σ √(T + N - 1)) = 2/√11 ≈ 0.6030` permits
  only `δ(0) ≈ 0.2370`.
* Not in Lean: a lower bound for `mergedSum_patient_gdp` and for the Lipschitz bounds, a closed form for Lipschitz steps with `T ≥ 3`, different
  noise levels or step sizes of the hospitals, Poisson sampling, the composition over several rounds.

## Earlier work

* The method is KNOWN: privacy amplification by iteration, Feldman, Mironov, Talwar and Thakurta, arXiv 1808.06651v2, Theorem 22 (Rényi form, the noise
  can differ by step); shifted interpolation, arXiv 2403.00278v2, Lemma 3.2 and Theorem C.3 (GDP form, one noise level and one Lipschitz
  constant for all steps, both chains Lipschitz). Theorem 22 is for contractive maps. `chainLaw_gdp` is this method with a different noise and a
  different Lipschitz constant in each step, a Lipschitz condition for one chain only, and a clipped shift.
* The upper bound for merged models FOLLOWS EASILY from this method. The value `T/(σ √(T + N - 1))` for merged hospitals: NOT FOUND in the sources that
  were searched.
* The constant `2/√(4 - β)` of a clipped convex step (one record) FOLLOWS EASILY from a known result on the composition of two firmly nonexpansive
  maps: Ryu, Hannah and Yin, arXiv 1902.09788v4, Fact 16. The two maps are `g/β` and the projection to the ball of radius `C/β`. We did not find
  this constant stated for the clipping of gradients. Kong and Ribero, arXiv 2407.05237v3, Proposition 2.1(b), give a constant for private
  gradient steps that is `√2` for convex losses, for small step sizes.
* That the clipped step of convex smooth losses can be expansive for each positive step size is KNOWN: Boudou, Le Bars, Gupta and Bellet,
  arXiv 2606.28123v1 (26 June 2026). Their Theorem 1 says that in dimension at least `2` only positively affine aggregation rules keep the
  gradient field monotone for all convex losses. Theorem 3 and Corollary 7 are the versions for `L`-smooth losses and nonexpansive steps, and
  Section 5 names gradient clipping. The proof (Theorem 1, Step 1) uses the loss `½ xᵀHx + ⟪v, x⟫` with `H = (u - v)(u - v)ᵀ/⟪u - v, δ⟫`. For
  `u = (4, 3)`, `v = (1, 0)` and `δ = (6, 0)` this is `warnLoss`. So `warnLoss` is a special case of a known construction. This file adds only
  the explicit rational numbers and the Lean proof.
* Related: arXiv 2006.06783v2, Theorem 5.3. For softmax regression with at least three classes and a nonzero feature vector, the clipped gradient
  field is not the gradient of a function (differentiable outside a closed null set) on a domain whose interior meets the region where the
  clipping is active. Lemma 5.1 of the same paper treats the clipped gradient of a scalar link as the gradient of a convex loss with linear tails.

The statements about the papers are not in Lean.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace DPLean.MergedLocal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### One Gaussian step that keeps a function of the state -/

/-- **One Gaussian step after a hidden state, with memory.** The states are `μ`-GDP close. From each fixed state `a` the two centres
differ by at most `r`, the step adds the noise `N(0, s² I)`, and the output also contains the same function `R a` of the state. Then the
outputs are `√(μ² + (r/s)²)`-GDP close. -/
theorem gdp_step_keep {A B : Type u} [MeasurableSpace A] [MeasurableSpace B] {P Q : Measure A}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {μ s r : ℝ} (hs : 0 < s)
    (h : Indist (Curve.gdp μ) P Q) {F F' : A → E} {R : A → B} (hF : Measurable F)
    (hF' : Measurable F') (hR : Measurable R) (hd : ∀ a, ‖F a - F' a‖ ≤ r) :
    Indist (Curve.gdp √(μ ^ 2 + (r / s) ^ 2))
      ((P.prod (isoGaussian E s)).map fun p => (F p.1 + p.2, R p.1))
      ((Q.prod (isoGaussian E s)).map fun p => (F' p.1 + p.2, R p.1)) := by
  let κ : (A → E) → Kernel A (E × B) := fun F =>
    (Kernel.id ×ₖ Kernel.const A (isoGaussian E s)).map fun p : A × E => (F p.1 + p.2, R p.1)
  have hm : ∀ {F : A → E}, Measurable F → Measurable fun p : A × E => (F p.1 + p.2, R p.1) :=
    fun hF => ((hF.comp measurable_fst).add measurable_snd).prodMk (hR.comp measurable_fst)
  have hκ : ∀ {F : A → E}, Measurable F → ∀ a,
      κ F a = (isoGaussian E s).map fun z => (F a + z, R a) := by
    intro F hF a
    change (Kernel.map _ _) a = _
    rw [Kernel.map_apply _ (hm hF), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map (hm hF) measurable_prodMk_left]
    rfl
  have hM : ∀ {F : A → E}, Measurable F → IsMarkovKernel (κ F) := fun hF =>
    Kernel.IsMarkovKernel.map _ (hm hF)
  have hb : ∀ {F : A → E}, Measurable F → ∀ (P : Measure A) [IsProbabilityMeasure P],
      (P.prod (isoGaussian E s)).map (fun p => (F p.1 + p.2, R p.1)) = P.bind (κ F) := by
    intro F hF P _
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (hm hF), Measure.lintegral_bind (κ F).aemeasurable hf.aemeasurable,
      lintegral_prod (fun p : A × E => f (F p.1 + p.2, R p.1)) (hf.comp (hm hF)).aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [hκ hF, lintegral_map hf ((measurable_const_add _).prodMk measurable_const)]
  have := hM hF
  have := hM hF'
  rw [hb hF, hb hF']
  refine (gdp_composes μ (r / s)).bind h fun a => ?_
  have h1 := (ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).indist_of_dist_le
    (x := F a) (y := F' a) (Δ := r) (by rw [dist_eq_norm]; exact hd a)
  have h2 := h1.map (f := fun y : E => (y, R a)) (measurable_id.prodMk measurable_const)
  have h3 : ∀ F : A → E, ((isoGaussian E s).map fun z => F a + z).map (fun y : E => (y, R a))
      = (isoGaussian E s).map fun z => (F a + z, R a) := fun F =>
    Measure.map_map (measurable_id.prodMk measurable_const) (measurable_const_add _)
  rw [hκ hF, hκ hF', ← h3 F, ← h3 F']
  exact h2

/-- **One Gaussian step after a hidden state**: `gdp_step` for centres that differ by at most `r`. -/
theorem gdp_step_radius {A : Type u} [MeasurableSpace A] {P Q : Measure A}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {μ s r : ℝ} (hs : 0 < s)
    (h : Indist (Curve.gdp μ) P Q) {F F' : A → E} (hF : Measurable F)
    (hF' : Measurable F') (hd : ∀ a, ‖F a - F' a‖ ≤ r) :
    Indist (Curve.gdp √(μ ^ 2 + (r / s) ^ 2))
      ((P.prod (isoGaussian E s)).map fun p => F p.1 + p.2)
      ((Q.prod (isoGaussian E s)).map fun p => F' p.1 + p.2) := by
  have h1 := (gdp_step_keep hs h hF hF' measurable_id hd).map measurable_fst
  rwa [Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_fst (by fun_prop)]
    at h1

/-! ### The hidden chain -/

/-- **A hidden chain with Gaussian noise**: the state starts with the law `ρ` and follows `X_{t+1} = φ_t(X_t) + ζ_t` with independent
`ζ_t ~ N(0, v_t² I)`. This is the law of `X_T`. -/
noncomputable def chainLaw (ρ : Measure E) (φ : ℕ → E → E) (v : ℕ → ℝ) : ℕ → Measure E
  | 0 => ρ
  | t + 1 => ((chainLaw ρ φ v t).prod (isoGaussian E (v t))).map fun p => φ t p.1 + p.2

/-- The law of a hidden chain is a probability measure. -/
theorem chainLaw_prob {ρ : Measure E} [IsProbabilityMeasure ρ] {φ : ℕ → E → E}
    (hφ : ∀ t, Measurable (φ t)) (v : ℕ → ℝ) (T : ℕ) :
    IsProbabilityMeasure (chainLaw ρ φ v T) := by
  induction T with
  | zero => assumption
  | succ T ih =>
    have := hφ T
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- **The shifted chain.** The two chains have the same start and the same noise levels, `‖φ'_t x - φ_t x‖ ≤ c_t`, and `φ_t` is
`L_t`-Lipschitz (nothing is assumed for `φ'_t` except that it is measurable). Take payments `a_t ≥ 0` and distances `D_t ≥ 0` with
`L_t D_t + c_t - a_t ≤ D_{t+1}`. Then there are two laws `P, Q` of pairs `(x, δ)`: under `P` the state `x` is the state of the chain `φ`;
under `Q` the sum `x + δ` is the state of the chain `φ'` and `‖δ‖ ≤ D_T`; and `P, Q` are `√(∑_{t<T} (a_t/v_t)²)`-GDP close. -/
theorem exists_shifted_pair {ρ : Measure E} [IsProbabilityMeasure ρ] {φ φ' : ℕ → E → E}
    (hφ : ∀ t, Measurable (φ t)) (hφ' : ∀ t, Measurable (φ' t)) {v c a L D : ℕ → ℝ} {T : ℕ}
    (hv : ∀ t < T, 0 < v t) (hc : ∀ t < T, ∀ x, ‖φ' t x - φ t x‖ ≤ c t) (hL0 : ∀ t < T, 0 ≤ L t)
    (hL : ∀ t < T, ∀ x y, ‖φ t x - φ t y‖ ≤ L t * ‖x - y‖) (ha : ∀ t < T, 0 ≤ a t)
    (hD0 : ∀ t ≤ T, 0 ≤ D t) (hD : ∀ t < T, L t * D t + c t - a t ≤ D (t + 1)) :
    ∃ P Q : Measure (E × E), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P.map Prod.fst = chainLaw ρ φ v T ∧ Q.map (fun p => p.1 + p.2) = chainLaw ρ φ' v T ∧
      (∀ᵐ p ∂Q, ‖p.2‖ ≤ D T) ∧
      Indist (Curve.gdp √(∑ t ∈ Finset.range T, (a t / v t) ^ 2)) P Q := by
  induction T with
  | zero =>
    have hm : Measurable fun x : E => (x, (0 : E)) := by fun_prop
    refine ⟨ρ.map fun x => (x, 0), ρ.map fun x => (x, 0),
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
    · rw [Measure.map_map (by fun_prop) hm]
      simp [Function.comp_def, chainLaw]
    · rw [ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
      exact Eventually.of_forall fun _ => by simpa using hD0 0 le_rfl
    · simpa [Curve.gdp_zero] using Indist.refl _
  | succ T ih =>
    obtain ⟨P, Q, hP, hQ, h1, h2, h3, h4⟩ := ih (fun t ht => hv t (by omega))
      (fun t ht => hc t (by omega)) (fun t ht => hL0 t (by omega)) (fun t ht => hL t (by omega))
      (fun t ht => ha t (by omega)) (fun t ht => hD0 t (by omega)) (fun t ht => hD t (by omega))
    have hT := T.lt_succ_self
    have mφ := hφ T
    have mφ' := hφ' T
    let d : E × E → E := fun p => φ' T (p.1 + p.2) - φ T p.1
    have md : Measurable d := by fun_prop
    let s : E × E → E := fun p => clip (a T) (d p)
    have ms : Measurable s := (sun_measurable_clip (ha T hT)).comp md
    let F : E × E → E := fun p => φ T p.1
    have mF : Measurable F := by fun_prop
    have mF' : Measurable (F + s) := mF.add ms
    have mR : Measurable (d - s) := md.sub ms
    have h5 := gdp_step_keep (hv T hT) h4 mF mF' mR (r := a T) fun p => by
      simpa using norm_clip_le (ha T hT) (d p)
    have mP : Measurable fun p : (E × E) × E => (F p.1 + p.2, (d - s) p.1) := by fun_prop
    have mQ : Measurable fun p : (E × E) × E => ((F + s) p.1 + p.2, (d - s) p.1) := by fun_prop
    refine ⟨(P.prod (isoGaussian E (v T))).map fun p => (F p.1 + p.2, (d - s) p.1),
      (Q.prod (isoGaussian E (v T))).map fun p => ((F + s) p.1 + p.2, (d - s) p.1), (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance,
      (Measure.isProbabilityMeasure_map_iff mQ.aemeasurable).2 inferInstance, ?_, ?_, ?_, ?_⟩
    rotate_right
    · rwa [Finset.sum_range_succ, ← Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg _)]
    · rw [Measure.map_map measurable_fst mP, chainLaw, ← h1]
      conv_rhs => rw [← Measure.map_id (μ := isoGaussian E (v T))]
      rw [Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_map (by fun_prop)
        (by fun_prop)]
      rfl
    · rw [Measure.map_map (by fun_prop) mQ, chainLaw, ← h2]
      conv_rhs => rw [← Measure.map_id (μ := isoGaussian E (v T))]
      rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map (by fun_prop)
        (by fun_prop)]
      congr 1
      funext p
      simp only [Function.comp, Pi.add_apply, Pi.sub_apply, F, d, Prod.map, id]
      abel
    · rw [ae_map_iff mQ.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h3] with p hp
      change ‖d p.1 - clip (a T) (d p.1)‖ ≤ _
      rw [BudgetMix.norm_sub_clip (ha T hT)]
      refine max_le ?_ (hD0 _ le_rfl)
      have e1 : d p.1 = (φ' T (p.1.1 + p.1.2) - φ T (p.1.1 + p.1.2))
          + (φ T (p.1.1 + p.1.2) - φ T p.1.1) := by simp only [d]; abel
      have e2 := hL T hT (p.1.1 + p.1.2) p.1.1
      rw [add_sub_cancel_left] at e2
      have e3 := mul_le_mul_of_nonneg_left hp (hL0 T hT)
      have e4 := (norm_add_le _ _).trans (add_le_add (hc T hT (p.1.1 + p.1.2)) e2)
      rw [← e1] at e4
      linarith [hD T hT]

/-- **The hidden chain (privacy amplification by iteration, GDP form).** Two chains `X_{t+1} = φ_t(X_t) + ζ_t` and
`X'_{t+1} = φ'_t(X'_t) + ζ_t` have the same start law and Gaussian noises with the standard deviations `v_t`. For all states
`‖φ'_t x - φ_t x‖ ≤ c_t`; the map `φ_t` is `L_t`-Lipschitz (nothing is assumed for `φ'_t` except that it is measurable). A certificate is a
pair of sequences `a_t ≥ 0`, `D_t ≥ 0` with `D_0 = D_T = 0` and `D_{t+1} = L_t D_t + c_t - a_t`. Then the laws of `X_T` and `X'_T` are
`√(∑_{t<T} (a_t/v_t)²)`-GDP close, in both orders. -/
theorem chainLaw_gdp {ρ : Measure E} [IsProbabilityMeasure ρ] {φ φ' : ℕ → E → E}
    (hφ : ∀ t, Measurable (φ t)) (hφ' : ∀ t, Measurable (φ' t)) {v c a L D : ℕ → ℝ} {T : ℕ}
    (hv : ∀ t < T, 0 < v t) (hc : ∀ t < T, ∀ x, ‖φ' t x - φ t x‖ ≤ c t) (hL0 : ∀ t < T, 0 ≤ L t)
    (hL : ∀ t < T, ∀ x y, ‖φ t x - φ t y‖ ≤ L t * ‖x - y‖) (ha : ∀ t < T, 0 ≤ a t)
    (hD0 : D 0 = 0) (hD : ∀ t < T, D (t + 1) = L t * D t + c t - a t)
    (hDn : ∀ t < T, 0 ≤ D (t + 1)) (hDT : D T = 0) :
    Indist (Curve.gdp √(∑ t ∈ Finset.range T, (a t / v t) ^ 2)) (chainLaw ρ φ v T)
        (chainLaw ρ φ' v T) ∧
      Indist (Curve.gdp √(∑ t ∈ Finset.range T, (a t / v t) ^ 2)) (chainLaw ρ φ' v T)
        (chainLaw ρ φ v T) := by
  have hD0' : ∀ t ≤ T, 0 ≤ D t := by
    rintro (_ | t) ht
    · exact hD0.ge
    · exact hDn t ht
  obtain ⟨P, Q, hP, hQ, h1, h2, h3, h4⟩ := exists_shifted_pair (ρ := ρ) hφ hφ' hv hc hL0 hL ha hD0'
    fun t ht => (hD t ht).ge
  have h5 : Q.map (fun p => p.1 + p.2) = Q.map Prod.fst := by
    refine Measure.map_congr ?_
    filter_upwards [h3] with p hp
    rw [hDT, norm_le_zero_iff] at hp
    rw [hp, add_zero]
  have h6 := h4.map measurable_fst
  rw [h1, ← h5, h2] at h6
  have := chainLaw_prob (ρ := ρ) hφ v T
  have := chainLaw_prob (ρ := ρ) hφ' v T
  exact ⟨h6, h6.gdp_symm⟩

/-! ### The merged models -/

/-- The law of the local model of a hospital is a hidden chain with the step maps `x ↦ x - gradSum d t x`. -/
theorem localLaw_eq_chainLaw (σ : ℝ) (d : Multiset (GradRecord E)) (T : ℕ) :
    localLaw σ d T
      = chainLaw (Measure.dirac 0) (fun t x => x - gradSum d t x) (fun _ => σ) T := by
  induction T with
  | zero =>
    change (stepNoise E σ).map (fun _ => (0 : E)) = _
    rw [Measure.map_const, measure_univ, one_smul]
    rfl
  | succ T ih => rw [localLaw_succ, ih, chainLaw]

/-- The pair of the shifted chain for one hospital, with the bound for the last centre. A hospital with equal data (`w = 0`) pays
nothing. -/
theorem exists_hospital_pair {σ : ℝ} (hσ : 0 < σ) {d d' : Multiset (GradRecord E)} {n : ℕ} {w : ℝ}
    {a L D : ℕ → ℝ}
    (hw : (w = 0 ∧ d' = d) ∨ (w = 1 ∧ (∀ t x, ‖gradSum d t x - gradSum d' t x‖ ≤ 1) ∧
      ∀ t ≤ n, ∀ x y, ‖(x - gradSum d t x) - (y - gradSum d t y)‖ ≤ L t * ‖x - y‖))
    (hL0 : ∀ t ≤ n, 0 ≤ L t) (ha : ∀ t < n, 0 ≤ a t)
    (hD0 : ∀ t ≤ n, 0 ≤ D t) (hD : ∀ t < n, L t * D t + 1 - a t ≤ D (t + 1)) :
    ∃ P Q : Measure (E × E), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P.map Prod.fst = localLaw σ d n ∧ Q.map (fun p => p.1 + p.2) = localLaw σ d' n ∧
      (∀ᵐ p ∂Q, ‖((p.1 + p.2) - gradSum d' n (p.1 + p.2)) - (p.1 - gradSum d n p.1)‖
        ≤ w * (L n * D n + 1)) ∧
      Indist (Curve.gdp (w * √(∑ t ∈ Finset.range n, (a t / σ) ^ 2))) P Q := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, hc, hL⟩
  · have hm : Measurable fun x : E => (x, (0 : E)) := by fun_prop
    have := (Measure.isProbabilityMeasure_map_iff (μ := localLaw σ d' n) hm.aemeasurable).2
      inferInstance
    refine ⟨(localLaw σ d' n).map fun x => (x, 0), (localLaw σ d' n).map fun x => (x, 0),
      this, this, ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
    · rw [Measure.map_map (by fun_prop) hm]
      simp [Function.comp_def]
    · have mG := measurable_gradSum d' n
      rw [ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
      exact Eventually.of_forall fun _ => by simp
    · simpa [Curve.gdp_zero] using Indist.refl _
  · have hc' : ∀ t x, ‖(x - gradSum d' t x) - (x - gradSum d t x)‖ ≤ 1 := fun t x => by
      rw [sub_sub_sub_cancel_left]; exact hc t x
    obtain ⟨P, Q, hP, hQ, h1, h2, h3, h4⟩ := exists_shifted_pair (ρ := Measure.dirac (0 : E))
      (φ := fun t x => x - gradSum d t x) (φ' := fun t x => x - gradSum d' t x)
      (fun t => measurable_id.sub (measurable_gradSum d t))
      (fun t => measurable_id.sub (measurable_gradSum d' t)) (v := fun _ => σ) (c := fun _ => 1)
      (a := a) (L := L) (D := D) (T := n) (fun _ _ => hσ) (fun t _ => hc' t)
      (fun t ht => hL0 t ht.le) (fun t ht => hL t ht.le) ha hD0 hD
    refine ⟨P, Q, hP, hQ, by rw [h1, localLaw_eq_chainLaw], by rw [h2, localLaw_eq_chainLaw], ?_,
      by rwa [one_mul]⟩
    filter_upwards [h3] with p hp
    have e2 := hL n le_rfl (p.1 + p.2) p.1
    rw [add_sub_cancel_left] at e2
    have e3 := mul_le_mul_of_nonneg_left hp (hL0 n le_rfl)
    have e4 := (norm_add_le _ _).trans (add_le_add (hc' n (p.1 + p.2)) e2)
    rw [sub_add_sub_cancel] at e4
    linarith

/-- **The certificate bound for merged models.** `N` hospitals, `n + 1` local steps, `σ > 0`. The data sets `D`, `D'` differ only in the
hospitals of `S`, and there the clipped sums differ by at most `1` at each step and state. For the data `D` (one of the two data sets)
the step map of each hospital of `S` is `L_t`-Lipschitz in step `t`. For payments `a_t ≥ 0` and distances `δ_t ≥ 0` with
`L_t δ_t + 1 - a_t ≤ δ_{t+1}` for `t < n`, the released sums are GDP close, in both orders, with the parameter
`√(|S| ∑_{t<n} (a_t/σ)² + (|S| (L_n δ_n + 1)/(σ√N))²)`. -/
theorem mergedSum_certificate {N n : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    {D D' : Fin N → Multiset (GradRecord E)} {S : Finset (Fin N)} (hS : ∀ i ∉ S, D' i = D i)
    (hc : ∀ i ∈ S, ∀ t x, ‖gradSum (D i) t x - gradSum (D' i) t x‖ ≤ 1) {a L δ : ℕ → ℝ}
    (hL0 : ∀ t ≤ n, 0 ≤ L t)
    (hL : ∀ i ∈ S, ∀ t ≤ n, ∀ x y,
      ‖(x - gradSum (D i) t x) - (y - gradSum (D i) t y)‖ ≤ L t * ‖x - y‖)
    (ha : ∀ t < n, 0 ≤ a t) (hδ0 : ∀ t ≤ n, 0 ≤ δ t)
    (hδ : ∀ t < n, L t * δ t + 1 - a t ≤ δ (t + 1)) :
    SymIndist (Curve.gdp √(S.card * ∑ t ∈ Finset.range n, (a t / σ) ^ 2
      + (S.card * (L n * δ n + 1) / (σ * √N)) ^ 2)) (mergedSum σ (n + 1) D)
      (mergedSum σ (n + 1) D') := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let w : Fin N → ℝ := fun i => if i ∈ S then 1 else 0
  have hw : ∀ i, (w i = 0 ∧ D' i = D i) ∨ (w i = 1 ∧
      (∀ t x, ‖gradSum (D i) t x - gradSum (D' i) t x‖ ≤ 1) ∧
      ∀ t ≤ n, ∀ x y, ‖(x - gradSum (D i) t x) - (y - gradSum (D i) t y)‖ ≤ L t * ‖x - y‖) := by
    intro i
    by_cases hi : i ∈ S
    · exact Or.inr ⟨ite_eq_left hi, hc i hi, hL i hi⟩
    · exact Or.inl ⟨ite_eq_right hi, hS i hi⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [w]; split_ifs <;> norm_num
  have hws : ∑ i, w i = S.card := by simp [w]
  have hws2 : ∑ i, w i ^ 2 = S.card := by simp [w]
  choose P Q hP hQ h1 h2 h3 h4 using fun i =>
    exists_hospital_pair hσ (hw i) hL0 ha hδ0 hδ
  have h5 := indist_gdp_pi P Q _ h4
  let b : ℝ := L n * δ n + 1
  have hb : 0 ≤ b := add_nonneg (mul_nonneg (hL0 n le_rfl) (hδ0 n le_rfl)) zero_le_one
  have mG : ∀ i, Measurable (gradSum (D i) n) := fun i => measurable_gradSum _ _
  have mG' : ∀ i, Measurable (gradSum (D' i) n) := fun i => measurable_gradSum _ _
  let ψ : Fin N → E × E → E := fun i p => p.1 - gradSum (D i) n p.1
  let ψ' : Fin N → E × E → E := fun i p => (p.1 + p.2) - gradSum (D' i) n (p.1 + p.2)
  have mψ : ∀ i, Measurable (ψ i) := fun i => by fun_prop
  have mψ' : ∀ i, Measurable (ψ' i) := fun i => by fun_prop
  let F : (Fin N → E × E) → E := fun z => ∑ i, ψ i (z i)
  let F₁ : (Fin N → E × E) → E := fun z =>
    ∑ i, (ψ i (z i) + clip (w i * b) (ψ' i (z i) - ψ i (z i)))
  let F' : (Fin N → E × E) → E := fun z => ∑ i, ψ' i (z i)
  have mF : Measurable F :=
    Finset.measurable_sum _ fun i _ => (mψ i).comp (measurable_pi_apply i)
  have mF' : Measurable F' :=
    Finset.measurable_sum _ fun i _ => (mψ' i).comp (measurable_pi_apply i)
  have mF₁ : Measurable F₁ := Finset.measurable_sum _ fun i _ =>
    ((mψ i).add ((sun_measurable_clip (mul_nonneg (hw0 i) hb)).comp
      ((mψ' i).sub (mψ i)))).comp (measurable_pi_apply i)
  have hs : 0 < σ * √N := by positivity
  have h6 := gdp_step_radius hs h5 mF mF₁ (r := S.card * b) fun z => by
    rw [norm_sub_rev, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← hws, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [add_sub_cancel_left]
    exact norm_clip_le (mul_nonneg (hw0 i) hb) _
  -- the two laws of the last step are the two releases
  have h7 : ((Measure.pi P).prod (isoGaussian E (σ * √N))).map (fun p => F p.1 + p.2)
      = mergedSum σ (n + 1) D := by
    have mj : Measurable fun (z : Fin N → E × E) i => (z i).1 := by fun_prop
    have e : (Measure.pi fun i => localLaw σ (D i) n)
        = (Measure.pi P).map fun z i => (z i).1 := by
      have : ∀ i, SigmaFinite ((P i).map Prod.fst) := fun i => by rw [h1]; infer_instance
      rw [Measure.pi_map_pi (f := fun _ (p : E × E) => p.1) fun i => measurable_fst.aemeasurable]
      simp_rw [h1]
    rw [mergedSum_succ, e]
    conv_rhs => rw [← Measure.map_id (μ := isoGaussian E (σ * √N))]
    have mH : Measurable fun p : (Fin N → E) × E =>
        (∑ i, (p.1 i - gradSum (D i) n (p.1 i))) + p.2 := by fun_prop
    rw [Measure.map_prod_map _ _ mj measurable_id, Measure.map_map mH (by fun_prop)]
    rfl
  have h8 : ((Measure.pi Q).prod (isoGaussian E (σ * √N))).map (fun p => F₁ p.1 + p.2)
      = mergedSum σ (n + 1) D' := by
    have mj : Measurable fun (z : Fin N → E × E) i => (z i).1 + (z i).2 := by fun_prop
    have e : (Measure.pi fun i => localLaw σ (D' i) n)
        = (Measure.pi Q).map fun z i => (z i).1 + (z i).2 := by
      have : ∀ i, SigmaFinite ((Q i).map fun p => p.1 + p.2) := fun i => by
        rw [h2]; infer_instance
      rw [Measure.pi_map_pi (f := fun _ (p : E × E) => p.1 + p.2) fun i => by fun_prop]
      simp_rw [h2]
    rw [mergedSum_succ, e]
    conv_rhs => rw [← Measure.map_id (μ := isoGaussian E (σ * √N))]
    have mH : Measurable fun p : (Fin N → E) × E =>
        (∑ i, (p.1 i - gradSum (D' i) n (p.1 i))) + p.2 := by fun_prop
    rw [Measure.map_prod_map _ _ mj measurable_id, Measure.map_map mH (by fun_prop)]
    refine Measure.map_congr ?_
    have h9 : ∀ᵐ z ∂Measure.pi Q, ∀ i, ‖ψ' i (z i) - ψ i (z i)‖ ≤ w i * b :=
      ae_all_iff.2 fun i => (measurePreserving_eval Q i).quasiMeasurePreserving.ae (h3 i)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h9] with p hp
    change (∑ i, (ψ i (p.1 i) + clip (w i * b) (ψ' i (p.1 i) - ψ i (p.1 i)))) + p.2
      = (∑ i, ψ' i (p.1 i)) + p.2
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clip_of_norm_le (hp i), add_sub_cancel]
  rw [h7, h8] at h6
  have e : √(∑ i, (w i * √(∑ t ∈ Finset.range n, (a t / σ) ^ 2)) ^ 2) ^ 2
      = S.card * ∑ t ∈ Finset.range n, (a t / σ) ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp_rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun t (_ : t ∈ Finset.range n) =>
      sq_nonneg (a t / σ))]
    rw [← Finset.sum_mul, hws2]
  rw [e] at h6
  exact ⟨h6, h6.gdp_symm⟩

/-! ### Nonexpansive steps: one changed record, and one patient in several hospitals -/

/-- **The step maps are nonexpansive**: for each step `t < T` the map `x ↦ x - ∑_g clip₁ (g_t(x))` of a hospital with the records `d` does
not increase a distance. -/
def StepNonexpansive (T : ℕ) (d : Multiset (GradRecord E)) : Prop :=
  ∀ t < T, ∀ x y, ‖(x - gradSum d t x) - (y - gradSum d t y)‖ ≤ ‖x - y‖

/-- **The parameter of a patient with one record in each of at most `h` hospitals**: `hT/(σ √(h(T - 1) + N))`. -/
noncomputable def patientParam (h N T : ℕ) (σ : ℝ) : ℝ := h * T / (σ * √(h * (T - 1) + N))

/-- For `h = 1` the parameter is `convexParam`. -/
theorem patientParam_one (N T : ℕ) (σ : ℝ) : patientParam 1 N T σ = convexParam N T σ := by
  rw [patientParam, convexParam]
  congr 3 <;> push_cast <;> ring

/-- The parameter of a patient increases with the number `h` of hospitals. -/
theorem patientParam_mono {k h N T : ℕ} (hkh : k ≤ h) (hN : 0 < N) (hT : 0 < T) {σ : ℝ}
    (hσ : 0 < σ) : patientParam k N T σ ≤ patientParam h N T σ := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (k : ℝ) ≤ h := by exact_mod_cast hkh
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hh0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  unfold patientParam
  push_cast
  rw [add_sub_cancel_right, div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [mul_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h1 : (k : ℝ) ^ 2 * (h * n + N) ≤ (h : ℝ) ^ 2 * (k * n + N) := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk0 hh0) hn0) (sub_nonneg.2 hk),
      mul_nonneg hN'.le (mul_nonneg (sub_nonneg.2 hk) (add_nonneg hk0 hh0))]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n + 1) ^ 2 * σ ^ 2 by positivity)]

/-- The bound for a set `S` of changed hospitals with nonexpansive steps for the data `D`. -/
theorem mergedSum_nonexpansive_set {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ)
    {D D' : Fin N → Multiset (GradRecord E)} {S : Finset (Fin N)}
    (hS : ∀ i ∈ S, ∃ g, D' i = g ::ₘ D i ∨ D i = g ::ₘ D' i) (hS' : ∀ i ∉ S, D' i = D i)
    (hne : ∀ i ∈ S, StepNonexpansive T (D i)) :
    SymIndist (Curve.gdp (patientParam S.card N T σ)) (mergedSum σ T D) (mergedSum σ T D') := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hkN : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  set k : ℝ := (S.card : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  have hq : 0 < k * n + N := by positivity
  set α : ℝ := k * (n + 1) / (k * n + N) with hα
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hq]; linarith
  have h1 := mergedSum_certificate (n := n) hN hσ hS'
    (fun i hi => by obtain ⟨g, hg⟩ := hS i hi; exact norm_gradSum_sub_le hg)
    (a := fun _ => α) (L := fun _ => 1) (δ := fun t => t * (1 - α)) (fun _ _ => zero_le_one)
    (fun i hi t ht x y => by rw [one_mul]; exact hne i hi t (by omega) x y) (fun _ _ => hα0)
    (fun t _ => mul_nonneg t.cast_nonneg (by linarith)) (fun t _ => by push_cast; linarith)
  have e : √(k * ∑ t ∈ Finset.range n, (α / σ) ^ 2
      + (k * (1 * (n * (1 - α)) + 1) / (σ * √N)) ^ 2) = patientParam S.card N (n + 1) σ := by
    have e1 : k * (1 * (n * (1 - α)) + 1) = α * N := by rw [hα]; field_simp; ring
    have e2 : k * ∑ t ∈ Finset.range n, (α / σ) ^ 2 + (α * N / (σ * √N)) ^ 2
        = (k * (n + 1) / (σ * √(k * n + N))) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hα]
      simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt hN'.le, Real.sq_sqrt hq.le]
      field_simp
    rw [e1, e2, Real.sqrt_sq (by positivity), patientParam]
    push_cast
    rw [add_sub_cancel_right]
  rwa [← e]

/-- **One patient with a record in at most `h` hospitals.** `N ≥ 1` hospitals, `T ≥ 1` local steps, `σ > 0`. In each of at most `h`
hospitals one record is added or removed. If for one of the two data sets the step maps of all these hospitals are nonexpansive, the
released sums are `hT/(σ √(h(T - 1) + N))`-GDP close, in both orders. This is an upper bound. -/
theorem mergedSum_patient_gdp {N T h : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ)
    {D D' : Fin N → Multiset (GradRecord E)} {S : Finset (Fin N)} (hSh : S.card ≤ h)
    (hS : ∀ i ∈ S, ∃ g, D' i = g ::ₘ D i ∨ D i = g ::ₘ D' i) (hS' : ∀ i ∉ S, D' i = D i)
    (hne : (∀ i ∈ S, StepNonexpansive T (D i)) ∨ ∀ i ∈ S, StepNonexpansive T (D' i)) :
    SymIndist (Curve.gdp (patientParam h N T σ)) (mergedSum σ T D) (mergedSum σ T D') := by
  have hm := Curve.gdp_mono (patientParam_mono hSh hN hT hσ)
  rcases hne with hne | hne
  · have h1 := mergedSum_nonexpansive_set hN hT hσ hS hS' hne
    exact ⟨h1.1.mono hm, h1.2.mono hm⟩
  · have h1 := mergedSum_nonexpansive_set hN hT hσ (D := D') (D' := D) (S := S)
      (fun i hi => (hS i hi).imp fun g hg => hg.symm) (fun i hi => (hS' i hi).symm) hne
    exact ⟨h1.2.mono hm, h1.1.mono hm⟩

/-- **Merged models with nonexpansive clipped steps.** `N` hospitals, `T ≥ 1` local steps, `σ > 0`, any finite dimension. One record `g` of
hospital `i₀` is added or removed. If the step maps of hospital `i₀` are nonexpansive for one of the two data sets, the released sums are
`T/(σ √(T + N - 1))`-GDP close, in both orders. Nothing is assumed for the other hospitals. -/
theorem mergedSum_nonexpansive_gdp {N T : ℕ} (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ)
    {D D' : Fin N → Multiset (GradRecord E)} {i₀ : Fin N} {g : GradRecord E}
    (h : D' i₀ = g ::ₘ D i₀ ∨ D i₀ = g ::ₘ D' i₀) (h' : ∀ i, i ≠ i₀ → D' i = D i)
    (hne : StepNonexpansive T (D i₀) ∨ StepNonexpansive T (D' i₀)) :
    SymIndist (Curve.gdp (convexParam N T σ)) (mergedSum σ T D) (mergedSum σ T D') := by
  rw [← patientParam_one]
  exact mergedSum_patient_gdp (Fin.pos i₀) hT hσ (S := {i₀}) (by simp)
    (by simpa using ⟨g, h⟩) (by simpa using h') (by simpa using hne)

/-! ### When is a clipped step nonexpansive or Lipschitz? -/

section Clip

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Cocoercive field**: `‖g x - g y‖² ≤ β ⟪x - y, g x - g y⟫`. The gradient of a convex `β`-smooth loss has this property (the theorem of
Baillon and Haddad, not in Lean). -/
def Cocoercive (β : ℝ) (g : H → H) : Prop :=
  ∀ x y, ‖g x - g y‖ ^ 2 ≤ β * ⟪x - y, g x - g y⟫

/-- **Clipping is firmly nonexpansive**: `‖clip u - clip v‖² ≤ ⟪clip u - clip v, u - v⟫`. -/
theorem clip_firm {C : ℝ} (hC : 0 ≤ C) (u v : H) :
    ‖clip C u - clip C v‖ ^ 2 ≤ ⟪clip C u - clip C v, u - v⟫ := by
  have hP := BudgetMix.isMetricProjection_clip (F := H) hC
  have h1 := hP.inner_le_zero (convex_closedBall 0 C) u (hP v).1
  have h2 := hP.inner_le_zero (convex_closedBall 0 C) v (hP u).1
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right] at h1 h2 ⊢
  linarith [real_inner_comm (clip C u) u, real_inner_comm (clip C v) u,
    real_inner_comm (clip C u) v, real_inner_comm (clip C v) v,
    real_inner_comm (clip C u) (clip C v)]

/-- The weighted form of Lemma C: for one record with the constant `b ≤ β < 4`, the vector `b z - β p` has a norm of at most
`b · 2/√(4 - β) · ‖z‖`, where `z = x - y` and `p` is the difference of the clipped gradients. -/
theorem norm_weighted_step_le {β b C : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hβ4 : β < 4) (hC : 0 ≤ C)
    {g : H → H} (hg : Cocoercive b g) (x y : H) :
    ‖b • (x - y) - β • (clip C (g x) - clip C (g y))‖ ≤ b * (2 / √(4 - β) * ‖x - y‖) := by
  set z := x - y with hz
  set p := clip C (g x) - clip C (g y) with hp
  have h1 : ‖p‖ ^ 2 ≤ ⟪p, g x - g y⟫ := clip_firm hC _ _
  have h2 : ‖g x - g y‖ ^ 2 ≤ b * ⟪z, g x - g y⟫ := hg x y
  set q := g x - g y with hq
  have h3 : ‖q - (b / 2) • z‖ ≤ b / 2 * ‖z‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_right,
      real_inner_comm]
    linarith
  have h4 : ⟪p, q⟫ - b / 2 * ⟪p, z⟫ ≤ ‖p‖ * (b / 2 * ‖z‖) := by
    rw [← real_inner_smul_right, ← inner_sub_right]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have h5 : 4 * ‖p‖ ^ 2 - 2 * b * (‖p‖ * ‖z‖) ≤ 2 * b * ⟪p, z⟫ := by linarith
  have h4β : 0 < 4 - β := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt h4β.le, div_mul_eq_mul_div, mul_div_assoc',
    le_div_iff₀ h4β, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hb,
    Real.norm_of_nonneg hβ, real_inner_smul_left, real_inner_smul_right, real_inner_comm p z]
  nlinarith [mul_nonneg hβ (sq_nonneg (b * ‖z‖ - (4 - β) * ‖p‖)),
    mul_le_mul_of_nonneg_left h5 (mul_nonneg hβ h4β.le)]

/-- **Lemma C (one record, step size `1`).** If `‖g x - g y‖² ≤ β ⟪x - y, g x - g y⟫` for all `x, y`, with `0 ≤ β < 4`, and `C ≥ 0`,
then the clipped step `x ↦ x - clip_C (g x)` is `2/√(4 - β)`-Lipschitz. This holds in each real inner product space. -/
theorem clipStep_lipschitz {β C : ℝ} (hβ : 0 ≤ β) (hβ4 : β < 4) (hC : 0 ≤ C) {g : H → H}
    (hg : Cocoercive β g) (x y : H) :
    ‖(x - clip C (g x)) - (y - clip C (g y))‖ ≤ 2 / √(4 - β) * ‖x - y‖ := by
  rcases hβ.eq_or_lt with rfl | h0
  · have h1 : g x - g y = 0 := by
      have := hg x y
      rw [zero_mul] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
    rw [sub_eq_zero.1 h1, sub_sub_sub_cancel_right, sub_zero,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    norm_num
  · have h1 := norm_weighted_step_le hβ hβ hβ4 hC hg x y
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hβ] at h1
    rw [show (x - clip C (g x)) - (y - clip C (g y)) = (x - y) - (clip C (g x) - clip C (g y)) by
      abel]
    exact le_of_mul_le_mul_left h1 h0

/-- A cocoercive field stays cocoercive with a larger constant. -/
theorem Cocoercive.mono {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') {g : H → H} (hg : Cocoercive β g) :
    Cocoercive β' g := by
  intro x y
  have h1 := hg x y
  rcases hβ.eq_or_lt with rfl | h0
  · rw [zero_mul] at h1
    have h2 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
    rw [h2, norm_eq_zero.1 h2]; simp
  · have h2 : 0 ≤ ⟪x - y, g x - g y⟫ :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h1) h0
    exact h1.trans (mul_le_mul_of_nonneg_right h h2)

/-- The constants of cocoercive fields add. -/
theorem Cocoercive.add {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') {g g' : H → H}
    (hg : Cocoercive β g) (hg' : Cocoercive β' g') :
    Cocoercive (β + β') fun x => g x + g' x := by
  intro x y
  have h1 := hg.mono hβ le_rfl x y
  have h2 := hg' x y
  have e : g x + g' x - (g y + g' y) = (g x - g y) + (g' x - g' y) := by abel
  rw [e, inner_add_right]
  set p := g x - g y
  set p' := g' x - g' y
  -- the inner products can be replaced by nonnegative ones
  have key : ∀ {b : ℝ} {w : H}, 0 ≤ b → ‖w‖ ^ 2 ≤ b * ⟪x - y, w⟫ → 0 ≤ ⟪x - y, w⟫ := by
    intro b w hb h
    rcases hb.eq_or_lt with rfl | h0
    · rw [zero_mul] at h
      rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))]
      simp
    · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) h0
  have h3 := key hβ h1
  have h4 := key hβ' h2
  set s := ⟪x - y, p⟫
  set s' := ⟪x - y, p'⟫
  have h5 : 2 * (‖p‖ * ‖p'‖) ≤ β * s' + β' * s := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (β * s' - β' * s)]
  have h6 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p p') 2
  nlinarith

/-- A step along a cocoercive field with a constant of at most `2` is nonexpansive. -/
theorem Cocoercive.step_nonexpansive {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2) {g : H → H}
    (hg : Cocoercive β g) (x y : H) : ‖(x - g x) - (y - g y)‖ ≤ ‖x - y‖ := by
  have h1 := hg.mono hβ hβ2 x y
  rw [show (x - g x) - (y - g y) = (x - y) - (g x - g y) by abel]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real]
  linarith

/-- **A scalar link is cocoercive.** For `ψ` monotone and `k`-Lipschitz, the field `x ↦ ψ(⟪a, x⟫) • a` is cocoercive with the constant
`k ‖a‖²`. This is the gradient of a loss `ℓ(⟪a, x⟫)` with `ℓ' = ψ`. -/
theorem cocoercive_scalarLink {ψ : ℝ → ℝ} (hψ : Monotone ψ) {k : ℝ≥0} (hk : LipschitzWith k ψ)
    (a : H) : Cocoercive (k * ‖a‖ ^ 2) fun x => ψ ⟪a, x⟫ • a := by
  intro x y
  have h1 := hk.dist_le_mul ⟪a, x⟫ ⟪a, y⟫
  rw [Real.dist_eq, Real.dist_eq] at h1
  have h2 : ⟪x - y, a⟫ = ⟪a, x⟫ - ⟪a, y⟫ := by rw [real_inner_comm, inner_sub_right]
  rw [← sub_smul, norm_smul, mul_pow, real_inner_smul_right, h2, Real.norm_eq_abs]
  set u := ⟪a, x⟫
  set v := ⟪a, y⟫
  have h3 : |ψ u - ψ v| * |u - v| = (ψ u - ψ v) * (u - v) := by
    rw [← abs_mul, abs_of_nonneg]
    rcases le_total u v with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hψ h)) (sub_nonpos.2 h)
    · exact mul_nonneg (sub_nonneg.2 (hψ h)) (sub_nonneg.2 h)
  have h4 : |ψ u - ψ v| ^ 2 ≤ k * ((ψ u - ψ v) * (u - v)) := by
    rw [← h3]; nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (ψ u - ψ v))]
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖a‖)]

/-- **The clipped gradient of a scalar link is a scalar link** with another monotone `k`-Lipschitz function. -/
theorem clip_scalarLink {ψ : ℝ → ℝ} (hψ : Monotone ψ) {k : ℝ≥0} (hk : LipschitzWith k ψ) (a : H)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ ψ' : ℝ → ℝ, Monotone ψ' ∧ LipschitzWith k ψ' ∧ ∀ s, clip C (ψ s • a) = ψ' s • a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨fun _ => 0, monotone_const, LipschitzWith.const' _, fun s => by simp⟩
  have ha' : 0 < ‖a‖ ^ 2 := by positivity
  let ψ' : ℝ → ℝ := fun s => min 1 (C / ‖ψ s • a‖) * ψ s
  have he : ∀ s, clip C (ψ s • a) = ψ' s • a := fun s => by rw [clip, smul_smul]
  have key : ∀ s t, (ψ' s - ψ' t) ^ 2 ≤ (ψ' s - ψ' t) * (ψ s - ψ t) := by
    intro s t
    have h := clip_firm hC (ψ s • a) (ψ t • a)
    rw [he, he, ← sub_smul, ← sub_smul, norm_smul, mul_pow, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h ha'
  refine ⟨ψ', fun s t hst => ?_, LipschitzWith.of_dist_le_mul fun s t => ?_, he⟩
  · by_contra hlt
    have h1 := key s t
    have h2 := hψ hst
    have h3 : 0 < ψ' s - ψ' t := by linarith
    nlinarith [mul_nonneg h3.le (sub_nonneg.2 h2), pow_pos h3 2]
  · refine le_trans ?_ (hk.dist_le_mul s t)
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := key s t
    rw [← sq_abs] at h1
    have h2 := h1.trans ((le_abs_self _).trans (abs_mul _ _).le)
    by_contra hlt
    have h3 : 0 < |ψ' s - ψ' t| := (abs_nonneg _).trans_lt (not_le.1 hlt)
    nlinarith [mul_pos h3 (sub_pos.2 (not_le.1 hlt))]

end Clip

/-- **Scalar-link records with total smoothness at most `2`.** In each step `t < T` each record `g` of `d` has a gradient
`ψ(⟪a, x⟫) • a` with `ψ` monotone and `k`-Lipschitz and `k ‖a‖² ≤ b g`. If `∑_g b g ≤ 2` (the step size is `1`), the clipped steps are
nonexpansive. Examples (not in Lean): binary logistic regression, linear regression. -/
theorem stepNonexpansive_scalarLink {T : ℕ} {d : Multiset (GradRecord E)} {b : GradRecord E → ℝ}
    (hb : ∀ g ∈ d, ∀ t < T, ∃ (ψ : ℝ → ℝ) (k : ℝ≥0) (a : E), Monotone ψ ∧ LipschitzWith k ψ ∧
      k * ‖a‖ ^ 2 ≤ b g ∧ ∀ x, g.grad t x = ψ ⟪a, x⟫ • a)
    (hb0 : ∀ g ∈ d, 0 ≤ b g) (hsum : (d.map b).sum ≤ 2) : StepNonexpansive T d := by
  intro t ht x y
  have h0 : 0 ≤ (d.map b).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx; exact hb0 g hg
  suffices h : Cocoercive (d.map b).sum (gradSum d t) from h.step_nonexpansive h0 hsum x y
  clear hsum h0
  induction d using Multiset.induction_on with
  | empty => intro x y; simp
  | cons g d ih =>
    obtain ⟨ψ, k, a, h1, h2, h3, h4⟩ := hb g (Multiset.mem_cons_self g d) t ht
    obtain ⟨ψ', h5, h6, h7⟩ := clip_scalarLink h1 h2 a zero_le_one
    have h8 : Cocoercive (b g) fun x => clip 1 (g.grad t x) := by
      have h9 := (cocoercive_scalarLink h5 h6 a).mono (by positivity) h3
      intro x y
      simp only [h4, h7]
      exact h9 x y
    rw [Multiset.map_cons, Multiset.sum_cons, show gradSum (g ::ₘ d) t
      = fun x => clip 1 (g.grad t x) + gradSum d t x from funext (gradSum_cons g d t)]
    exact h8.add (hb0 g (Multiset.mem_cons_self g d)) (Multiset.sum_nonneg fun x hx => by
      obtain ⟨g', hg, rfl⟩ := Multiset.mem_map.1 hx
      exact hb0 g' (Multiset.mem_cons_of_mem hg))
      (ih (fun g' hg => hb g' (Multiset.mem_cons_of_mem hg))
        fun g' hg => hb0 g' (Multiset.mem_cons_of_mem hg))

/-- **Lemma C for a sum of records.** Each record `g` of the hospital has a cocoercive gradient field in step `t`, with the constant
`b g ≥ 0`, and `∑_g b g ≤ β < 4`. Then the clipped step `x ↦ x - ∑_g clip₁ (g_t(x))` is `2/√(4 - β)`-Lipschitz. -/
theorem gradSum_step_lipschitz {d : Multiset (GradRecord E)} {b : GradRecord E → ℝ} {t : ℕ} {β : ℝ}
    (hb0 : ∀ g ∈ d, 0 ≤ b g) (hb : ∀ g ∈ d, Cocoercive (b g) (g.grad t))
    (hsum : (d.map b).sum ≤ β) (hβ4 : β < 4) (x y : E) :
    ‖(x - gradSum d t x) - (y - gradSum d t y)‖ ≤ 2 / √(4 - β) * ‖x - y‖ := by
  set B := (d.map b).sum with hB
  have h0 : 0 ≤ B := Multiset.sum_nonneg fun x hx => by
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx; exact hb0 g hg
  have hB4 : B < 4 := hsum.trans_lt hβ4
  have key : ∀ d' : Multiset (GradRecord E), d' ≤ d →
      ‖(d'.map b).sum • (x - y) - B • (gradSum d' t x - gradSum d' t y)‖
        ≤ (d'.map b).sum * (2 / √(4 - B) * ‖x - y‖) := by
    intro d'
    induction d' using Multiset.induction_on with
    | empty => intro _; simp
    | cons g d' ih =>
      intro hd
      have hg : g ∈ d := Multiset.mem_of_le hd (Multiset.mem_cons_self g d')
      have h1 := norm_weighted_step_le (hb0 g hg) h0 hB4 zero_le_one (hb g hg) x y
      have h2 := ih ((Multiset.le_cons_self d' g).trans hd)
      rw [Multiset.map_cons, Multiset.sum_cons, gradSum_cons, gradSum_cons, add_mul]
      refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add h1 h2))
      congr 1
      module
  have h1 := key d le_rfl
  rw [← hB] at h1
  have h2 : 2 / √(4 - B) ≤ 2 / √(4 - β) :=
    div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  rcases h0.eq_or_lt with h | h
  · -- all constants are `0`: all fields are constant
    have h3 : gradSum d t x = gradSum d t y := by
      unfold gradSum
      congr 1
      refine Multiset.map_congr rfl fun g hg => ?_
      have h4 : b g = 0 := le_antisymm ((Multiset.single_le_sum (fun x hx => by
        obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 hx; exact hb0 g' hg') _
        (Multiset.mem_map_of_mem b hg)).trans_eq h.symm) (hb0 g hg)
      have h5 := hb g hg x y
      rw [h4, zero_mul] at h5
      rw [sub_eq_zero.1 (norm_eq_zero.1
        (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))))]
    rw [h3, sub_sub_sub_cancel_right, ← h, sub_zero,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg h0] at h1
    rw [show (x - gradSum d t x) - (y - gradSum d t y)
      = (x - y) - (gradSum d t x - gradSum d t y) by abel]
    exact le_of_mul_le_mul_left h1 h

/-! ### The exact value for nonexpansive steps -/

/-- **The step maps of the convex data are nonexpansive**, for each hospital, each number `r` of reset records and each number of steps,
with and without the added record. -/
theorem convexData_stepNonexpansive {N : ℕ} (i₀ : Fin N) {e : E} (he : ‖e‖ = 1) (r : ℕ) (b : Bool)
    (i : Fin N) (T : ℕ) : StepNonexpansive T (convexData i₀ e r b i) := by
  intro t _ x y
  unfold convexData
  split_ifs
  · rw [gradSum_unitPart he, gradSum_unitPart he, sub_sub_sub_cancel_right]
  · refine Cocoercive.step_nonexpansive zero_le_one one_le_two (fun x y => ?_) x y
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have h := clip_firm zero_le_one ((r : ℝ)⁻¹ • x) ((r : ℝ)⁻¹ • y)
    rw [← smul_sub, real_inner_smul_right] at h
    rw [gradSum_replicate, gradSum_replicate, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_of_nonneg hr'.le, mul_pow, real_inner_smul_right, one_mul, real_inner_comm]
    change (r : ℝ) ^ 2 * ‖clip 1 ((r : ℝ)⁻¹ • x) - clip 1 ((r : ℝ)⁻¹ • y)‖ ^ 2 ≤ _
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg (r : ℝ))).trans_eq ?_
    change _ = (r : ℝ) * ⟪clip 1 ((r : ℝ)⁻¹ • x) - clip 1 ((r : ℝ)⁻¹ • y), x - y⟫
    field_simp

/-- **Adjacency with nonexpansive steps**: one record of one hospital is added or removed, and for one of the two data sets the `T` step
maps of this hospital are nonexpansive. Nothing is assumed for the other hospitals. -/
def NonexpansiveAdj {N : ℕ} (T : ℕ) (D D' : Fin N → Multiset (GradRecord E)) : Prop :=
  ∃ (i₀ : Fin N) (g : GradRecord E), (D' i₀ = g ::ₘ D i₀ ∨ D i₀ = g ::ₘ D' i₀) ∧
    (∀ i, i ≠ i₀ → D' i = D i) ∧ (StepNonexpansive T (D i₀) ∨ StepNonexpansive T (D' i₀))

/-- **A smaller adjacency**: one record of one hospital is added or removed, for both data sets the `T` step maps of all hospitals are
nonexpansive, and each record has a convex loss that does not depend on the step. -/
def ConvexNonexpansiveAdj {N : ℕ} (T : ℕ) (D D' : Fin N → Multiset (GradRecord E)) : Prop :=
  MergeAdj D D' ∧ ∀ i, (StepNonexpansive T (D i) ∧ StepNonexpansive T (D' i)) ∧
    (∀ g ∈ D i, HasConvexLoss g) ∧ ∀ g ∈ D' i, HasConvexLoss g

/-- The smaller adjacency is a part of `NonexpansiveAdj`. -/
theorem ConvexNonexpansiveAdj.nonexpansiveAdj {N T : ℕ} {D D' : Fin N → Multiset (GradRecord E)}
    (h : ConvexNonexpansiveAdj T D D') : NonexpansiveAdj T D D' := by
  obtain ⟨⟨i₀, g, h1, h2⟩, h3⟩ := h
  exact ⟨i₀, g, h1, h2, Or.inl (h3 i₀).1.1⟩

/-- The convex data are adjacent in the smaller sense. -/
theorem convexData_convexNonexpansiveAdj {N : ℕ} (i₀ : Fin N) {e : E} (he : ‖e‖ = 1) (r T : ℕ) :
    ConvexNonexpansiveAdj T (convexData i₀ e r false) (convexData i₀ e r true) :=
  ⟨convexData_adj i₀ e r, fun i => ⟨⟨convexData_stepNonexpansive i₀ he r _ i T,
    convexData_stepNonexpansive i₀ he r _ i T⟩, convexData_convex i₀ e r _ i,
    convexData_convex i₀ e r _ i⟩⟩

/-- The upper bound as a DP statement for `NonexpansiveAdj`. -/
theorem mergedSum_nonexpansive_dp {N T : ℕ} (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) :
    DP (NonexpansiveAdj (N := N) T) (Curve.gdp (convexParam N T σ)) (mergedSum (E := E) σ T) := by
  rintro D D' ⟨i₀, g, h1, h2, h3⟩
  exact (mergedSum_nonexpansive_gdp hT hσ h1 h2 h3).1

/-- **The least valid GDP parameter for nonexpansive steps.** `N ≥ 1` hospitals, `T ≥ 1` local steps, `σ > 0`, each finite dimension
`d ≥ 1`. A number `μ₀` is a valid GDP parameter of the released sum for all pairs in `NonexpansiveAdj` if and only if
`T/(σ √(T + N - 1)) ≤ μ₀`. -/
theorem mergedSum_nonexpansive_gdp_iff [Nontrivial E] {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ}
    (hσ : 0 < σ) {μ₀ : ℝ} :
    DP (NonexpansiveAdj (N := N) T) (Curve.gdp μ₀) (mergedSum (E := E) σ T)
      ↔ convexParam N T σ ≤ μ₀ := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨r, hr⟩ := (convexData_not_gdp (⟨0, hN⟩ : Fin N) hT hσ he (not_le.1 hlt)).exists
    exact hr false (h (convexData_convexNonexpansiveAdj _ he r T).nonexpansiveAdj)
  · intro h
    exact (mergedSum_nonexpansive_dp hT hσ).mono (Curve.gdp_mono h)

/-- **The same least value for the smaller class** `ConvexNonexpansiveAdj`: convex losses that do not depend on the step, and nonexpansive
step maps of all hospitals for both data sets. -/
theorem mergedSum_convexNonexpansive_gdp_iff [Nontrivial E] {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    {σ : ℝ} (hσ : 0 < σ) {μ₀ : ℝ} :
    DP (ConvexNonexpansiveAdj (N := N) T) (Curve.gdp μ₀) (mergedSum (E := E) σ T)
      ↔ convexParam N T σ ≤ μ₀ := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨r, hr⟩ := (convexData_not_gdp (⟨0, hN⟩ : Fin N) hT hσ he (not_le.1 hlt)).exists
    exact hr false (h (convexData_convexNonexpansiveAdj _ he r T))
  · intro h D D' hD
    exact (mergedSum_nonexpansive_gdp_iff hN hT hσ).2 h hD.nonexpansiveAdj

/-- The parameter `T/(σ √(T + N - 1))` is positive. -/
theorem convexParam_pos {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) :
    0 < convexParam N T σ := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have : (0 : ℝ) < T + N - 1 := by linarith
  unfold convexParam
  positivity

/-- **The `(ε, δ)` profile for nonexpansive steps.** For each `ε ≥ 0`, the released sum is `(ε, δ)`-DP for all pairs in
`NonexpansiveAdj` if and only if `δ` is at least the Gaussian profile at the parameter `T/(σ √(T + N - 1))`. -/
theorem mergedSum_nonexpansive_approx_iff [Nontrivial E] {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {σ : ℝ}
    (hσ : 0 < σ) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    DP (NonexpansiveAdj (N := N) T) (Curve.approx ε δ) (mergedSum (E := E) σ T)
      ↔ deltaGauss ε (convexParam N T σ) ≤ δ := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨r, hr⟩ := (convexData_not_approx (⟨0, hN⟩ : Fin N) hT hσ he hε (not_le.1 hlt)).exists
    exact hr false (h (convexData_convexNonexpansiveAdj _ he r T).nonexpansiveAdj)
  · intro h
    exact (DP.approx_of_gdp (convexParam_pos hN hT hσ) hε (mergedSum_nonexpansive_dp hT hσ)).mono
      (Curve.approx_mono le_rfl h)

/-! ### Two local steps with Lipschitz step maps -/

/-- **Two local steps with `L`-Lipschitz step maps.** `T = 2`, `0 ≤ L ≤ N`, `σ > 0`. One record of hospital `i₀` is added or removed. If the
two step maps of hospital `i₀` are `L`-Lipschitz for one of the two data sets, the released sums are `(L + 1)/(σ √(L² + N))`-GDP close, in
both orders. This is an upper bound. In dimension `d ≥ 1` only `L ≥ 1` can occur (not in Lean). -/
theorem mergedSum_two_steps_gdp {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {D D' : Fin N → Multiset (GradRecord E)} {i₀ : Fin N} {g : GradRecord E}
    (h : D' i₀ = g ::ₘ D i₀ ∨ D i₀ = g ::ₘ D' i₀) (h' : ∀ i, i ≠ i₀ → D' i = D i) {L : ℝ}
    (hL0 : 0 ≤ L) (hLN : L ≤ N)
    (hL : (∀ t < 2, ∀ x y, ‖(x - gradSum (D i₀) t x) - (y - gradSum (D i₀) t y)‖ ≤ L * ‖x - y‖) ∨
      ∀ t < 2, ∀ x y, ‖(x - gradSum (D' i₀) t x) - (y - gradSum (D' i₀) t y)‖ ≤ L * ‖x - y‖) :
    SymIndist (Curve.gdp ((L + 1) / (σ * √(L ^ 2 + N)))) (mergedSum σ 2 D) (mergedSum σ 2 D') := by
  have hN := Fin.pos i₀
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  wlog hw : ∀ t < 2, ∀ x y,
      ‖(x - gradSum (D i₀) t x) - (y - gradSum (D i₀) t y)‖ ≤ L * ‖x - y‖ generalizing D D' with H
  · have h1 := H h.symm (fun i hi => (h' i hi).symm) hL.symm (hL.resolve_left hw)
    exact ⟨h1.2, h1.1⟩
  have hq : 0 < L ^ 2 + N := by positivity
  set α : ℝ := (L ^ 2 + L) / (L ^ 2 + N) with hα
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hq]; linarith
  have h1 := mergedSum_certificate (n := 1) hN hσ (D := D) (D' := D') (S := {i₀})
    (by simpa using h')
    (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact norm_gradSum_sub_le h)
    (a := fun _ => α) (L := fun _ => L) (δ := fun t => t * (1 - α)) (fun _ _ => hL0)
    (fun i hi t ht => by rw [Finset.mem_singleton.1 hi]; exact hw t (by omega))
    (fun _ _ => by positivity)
    (fun t _ => mul_nonneg t.cast_nonneg (by linarith))
    (fun t ht => by obtain rfl : t = 0 := by omega
                    simp)
  have e : √(((({i₀} : Finset (Fin N)).card : ℕ) : ℝ) * ∑ t ∈ Finset.range 1, (α / σ) ^ 2
      + (((({i₀} : Finset (Fin N)).card : ℕ) : ℝ) * (L * (((1 : ℕ) : ℝ) * (1 - α)) + 1)
        / (σ * √N)) ^ 2) = (L + 1) / (σ * √(L ^ 2 + N)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), Finset.card_singleton,
      Finset.sum_range_one, Nat.cast_one, one_mul, one_mul, one_mul,
      show L * (1 - α) + 1 = N * (L + 1) / (L ^ 2 + N) by rw [hα]; field_simp; ring, hα, ← sq]
    simp only [div_pow, mul_pow]
    rw [Real.sq_sqrt hN'.le, Real.sq_sqrt hq.le]
    field_simp
  rwa [← e]

/-- **Two local steps with cocoercive records**, for example convex smooth losses. `N ≥ 2` hospitals, `T = 2`, `σ > 0`. For one of the two data
sets each record `g` of hospital `i₀` has cocoercive gradient fields with the constant `b g ≥ 0`, and `∑_g b g ≤ β` with `0 ≤ β ≤ 3`. Then the
released sums are `(L + 1)/(σ √(L² + N))`-GDP close with `L = 2/√(4 - β)`, in both orders. This is an upper bound. -/
theorem mergedSum_two_steps_cocoercive {N : ℕ} (hN : 2 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    {D D' : Fin N → Multiset (GradRecord E)} {i₀ : Fin N} {g : GradRecord E}
    (h : D' i₀ = g ::ₘ D i₀ ∨ D i₀ = g ::ₘ D' i₀) (h' : ∀ i, i ≠ i₀ → D' i = D i) {β : ℝ}
    (hβ3 : β ≤ 3) {b : GradRecord E → ℝ}
    (hb : (((D i₀).map b).sum ≤ β ∧ ∀ g ∈ D i₀, 0 ≤ b g ∧ ∀ t < 2, Cocoercive (b g) (g.grad t)) ∨
      (((D' i₀).map b).sum ≤ β ∧ ∀ g ∈ D' i₀, 0 ≤ b g ∧ ∀ t < 2, Cocoercive (b g) (g.grad t))) :
    SymIndist (Curve.gdp ((2 / √(4 - β) + 1) / (σ * √((2 / √(4 - β)) ^ 2 + N))))
      (mergedSum σ 2 D) (mergedSum σ 2 D') := by
  have h1 : 1 ≤ √(4 - β) := Real.one_le_sqrt.2 (by linarith)
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine mergedSum_two_steps_gdp hσ h h' (by positivity)
    ((div_le_self zero_le_two h1).trans h2) (hb.imp ?_ ?_) <;>
  exact fun hb t ht => gradSum_step_lipschitz (fun g hg => (hb.2 g hg).1)
    (fun g hg => (hb.2 g hg).2 t ht) hb.1 (by linarith)

/-! ### A warning: a convex smooth loss whose clipped step is expansive -/

/-- The loss `f(x₁, x₂) = ¼ (x₁ + x₂)² + x₁` on the plane. -/
noncomputable def warnLoss (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 + x 1) ^ 2 / 4 + x 0

/-- The gradient of `warnLoss`: `(½ (x₁ + x₂) + 1, ½ (x₁ + x₂))`. -/
noncomputable def warnGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(x 0 + x 1) / 2 + 1, (x 0 + x 1) / 2]

/-- The point `(6, 0)`. -/
noncomputable def warnPoint : EuclideanSpace ℝ (Fin 2) := !₂[6, 0]

/-- The record with the loss `warnLoss` in each step. -/
noncomputable def warnRec : GradRecord (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun _ => warnGrad, fun _ => by unfold warnGrad; fun_prop⟩

/-- `warnLoss` is convex. -/
theorem warnLoss_convex : ConvexOn ℝ Set.univ warnLoss := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [warnLoss, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 + x 1 - (y 0 + y 1)))]

/-- `warnGrad` is the gradient of `warnLoss`. -/
theorem warnLoss_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt warnLoss (innerSL ℝ (warnGrad x)) x := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h2 := (((h0.add h1).pow 2).mul_const (4⁻¹ : ℝ)).add h0
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · ext y
    simp [warnGrad, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · simp [warnLoss, div_eq_mul_inv]

/-- `warnRec` has a convex loss. -/
theorem warnRec_convex : HasConvexLoss warnRec :=
  ⟨warnLoss, warnLoss_convex, fun _ x => warnLoss_hasFDerivAt x⟩

/-- The gradient of `warnLoss` is cocoercive with the constant `1`. -/
theorem warnGrad_cocoercive : Cocoercive 1 warnGrad := by
  intro x y
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, warnGrad,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  simp
  nlinarith

/-- The clipped gradient at `(0, 0)` is `(1, 0)`. -/
theorem clip_warnGrad_zero : clip 1 (warnGrad 0) = !₂[1, 0] := by
  have h : warnGrad 0 = !₂[1, 0] := by ext i; fin_cases i <;> simp [warnGrad]
  rw [h, clip_of_norm_le]
  simp [EuclideanSpace.norm_eq]

/-- The clipped gradient at `(6, 0)` is `(4/5, 3/5)`. -/
theorem clip_warnGrad_point : clip 1 (warnGrad warnPoint) = !₂[4 / 5, 3 / 5] := by
  have h : warnGrad warnPoint = !₂[4, 3] := by
    ext i; fin_cases i <;> simp [warnGrad, warnPoint] <;> norm_num
  have h1 : ‖(!₂[4, 3] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
      show ‖(!₂[4, 3] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2
        + ‖(!₂[4, 3] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = 5 ^ 2 by simp; norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h, clip, h1]
  ext i; fin_cases i <;> norm_num

/-- **The clipped gradient of `warnLoss` is not monotone**: `⟪clip ∇f(q) - clip ∇f(0), q - 0⟫ = -6/5` for `q = (6, 0)`. -/
theorem warn_inner : ⟪clip 1 (warnGrad warnPoint) - clip 1 (warnGrad 0), warnPoint - 0⟫ = -6 / 5 := by
  rw [clip_warnGrad_zero, clip_warnGrad_point]
  simp [warnPoint, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

/-- **The clipped step of a convex smooth loss can be expansive.** Clip norm `1`, step size `1`: the points `(6, 0)` and `(0, 0)` have the
squared distance `36`, and their images under the clipped step have the squared distance `194/5`. -/
theorem warn_step_expansive :
    ‖warnPoint - 0‖ ^ 2 = 36 ∧
      ‖(warnPoint - clip 1 (warnGrad warnPoint)) - (0 - clip 1 (warnGrad 0))‖ ^ 2 = 194 / 5 := by
  rw [clip_warnGrad_zero, clip_warnGrad_point]
  constructor <;> simp [warnPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> norm_num

/-- **A smaller step size does not help**: for each step size `η > 0` the clipped step of `warnLoss` increases the distance between
`(6, 0)` and `(0, 0)`. -/
theorem warn_expansive_all_steps {η : ℝ} (hη : 0 < η) :
    ‖warnPoint - 0‖
      < ‖(warnPoint - η • clip 1 (warnGrad warnPoint)) - (0 - η • clip 1 (warnGrad 0))‖ := by
  have h := warn_inner
  rw [show (warnPoint - η • clip 1 (warnGrad warnPoint)) - (0 - η • clip 1 (warnGrad 0))
    = (warnPoint - 0) - η • (clip 1 (warnGrad warnPoint) - clip 1 (warnGrad 0)) by
      rw [smul_sub]; abel]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sub_sq_real (warnPoint - 0), real_inner_smul_right, real_inner_comm, h]
  nlinarith [sq_nonneg ‖η • (clip 1 (warnGrad warnPoint) - clip 1 (warnGrad 0))‖]

/-- **Convex and smooth is not enough.** The record `warnRec` has a convex loss with a cocoercive gradient (constant `1`), and the clipped
step of the data set with only this record is not nonexpansive, for each number `T ≥ 1` of steps. -/
theorem warnRec_not_stepNonexpansive {T : ℕ} (hT : 0 < T) : ¬ StepNonexpansive T {warnRec} := by
  intro h
  have h1 := h 0 hT warnPoint 0
  have h2 := warn_expansive_all_steps one_pos
  simp only [gradSum, Multiset.map_singleton, Multiset.sum_singleton] at h1
  rw [one_smul, one_smul] at h2
  exact absurd (h2.trans_le h1) (lt_irrefl _)

end DPLean.MergedLocal
