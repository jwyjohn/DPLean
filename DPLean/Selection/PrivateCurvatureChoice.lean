import DPLean.Core.GDPTest

/-!
# Choosing a factor with private curvature

## The two rounds

| Choice | Meaning |
| --- | --- |
| Adjacency | Replace the only record. Its loss at weight `W = BA` changes from `(k/2) W²` to zero. |
| Observer | The final pair `(A²,B²)` of scalar factors. Superscripts count rounds. |
| Sampling | Full batch. The three noises `x,y,z` are independent centered Gaussians of variance `v = σ² > 0`. |
| Construction | Rank one, one layer, `A⁰ = 1`, `B⁰ = 0`, learning rate `η > 0`. Round one updates B. Round two updates the factor with the larger score, with ties to A. |

`factorLoss_initial` gives gradients zero and block Hessians zero and `k` at the initial
state for every real `k`. Thus the noisy gradients there are `x,y`. By `selectB_iff_scores`
the score comparison for B is `x² < (1 - ηk/2)y²`. Round one writes `b = -η y`.
The round two gradients after clipping, `cA k b` and `cB k b`, may be any functions
measurable in `b` for each record parameter. The output is `(1, b - η(cB k b + z))`
on choosing B and `(1 - η(cA k b + z), b)` otherwise.

* `factorLaw_unchangedA` gives the probability of `A² = 1` as the probability of
  selecting B for any real `k` under these conditions. On an A update equality needs
  a single value of `z` for each fixed pair `x,y`. Each such section has measure zero.
* `private_curvature_failure` gives probabilities `1/2` at zero and `0` at `k` when
  `ηk ≥ 2`. For every real `ε` and every extended nonnegative `δ < 1/2`, the directed
  bound from `k` to zero fails. `factorChoiceLaw_failure` gives this for the choice
  alone. Swapping the errors preserves their law and ties have probability zero
  at zero loss. With `ηk ≥ 2` the score of B is nonpositive.
* Under the same sampling and measurability conditions with `η > 0` and `ηk < 2`,
  `factorLaw_arctan` gives `(2/π) arctan √(1 - ηk/2)` for any real `k`. In polar
  coordinates the two opposite sectors have equal mass, proportional to their angle.

## Two private choices

* `noisyGapBit_approx_iff` concerns a separate mechanism. It releases only whether
  a real gap plus centered Gaussian noise of scale `τ > 0` is positive. For `Δ > 0`,
  `ε ≥ 0` and any extended nonnegative `δ`, the bound holds for all ordered real
  gaps at distance at most `Δ` iff `deltaGauss ε (Δ/τ) ≤ δ`. Moving the gaps puts
  the Gaussian test at zero. The false event attains the bound at that ε.
* `noisy_curvature_gdp` allows any adjacency, any natural number `T` of rounds,
  arbitrary measurable spaces and a common initial probability law. For `σ,τ > 0`
  and `Γ ≥ 0`, assume Markov kernels with `1/σ` GDP for the noisy gradient at each
  history and `Γ/τ` GDP for the noisy curvature vector at each history and gradient.
  Any common measurable state updates and final release give `√(T(1/σ² + Γ²/τ²))`
  GDP. The proof composes the two kernels, records their outputs and adds the
  squared parameters across rounds.

## Source and scope (not in Lean)

For arXiv 2605.05769v1, Theorem 1 and Appendix D, the argument as printed fails for this
model and this reading. The gradients are noisy, curvature comes from the same private
mini-batch, selection uses arg-max and the score is computed at the start of the round.
Appendix D states the first three points and does not fix the time of the score.
Algorithm 1 lists the score after the local update, and the listings of the score use
gradients without noise. Those variants are outside the theorems of this file, and the
probabilities above are for the start of the round only.
The example takes full sampling `q = 1`, unit clipping `C = 1`, two rounds and any
`σ > 0`. These parameters describe a small mathematical example, not the experiments.
An adversary chooses the loss of the record, with curvature `k`. The condition `ηk ≥ 2`
is a large curvature compared with the learning rate. Clipping gradients does not bound
it. The only record is the whole batch here. In a larger batch the curvature of the
batch mean enters the score, so one record among `n` contributes its curvature over `n`.
For `ηk ≥ 2` the example does not depend on the printed formula since `δ ≥ 1/2` is
necessary for every `ε` and every positive noise scale.

The privacy guarantee of the gradient updates with a correct accountant stays valid.
Selection is post-processing when it uses only released noisy gradients of both factors
under one joint clip and curvature that is public or comes from earlier private releases
already in the accounting, or omits curvature.
For full batches and add/remove adjacency, a joint clip and Gaussian noise multiplier
`σ` give the gradient assumption above. Clipping each record's vector of directional
curvatures jointly to norm `Γ` and adding Gaussian noise of scale `τ` to the sum gives
the curvature assumption for directions fixed by the released history and gradient.
The composition theorem assumes these bounds. It does not implement clipping. A user must
establish both bounds for the actual queries, with one joint clip for both factors.
For replacement of a record, as in the example above, the two sensitivities double.
The experiments report using privacy accountants. The source code was not read.
The experimental budgets, convergence results and randomized schedule are outside
this analysis.

## Prior art (not in Lean)

The general fact that private selection can cost privacy is KNOWN. See arXiv 2207.01560
Theorem 4.2 on greedy coordinates, 2503.12822 Propositions 4.1 and 4.2 on sparse
fine-tuning and 2605.17432 on layer selection. See also 2610.32175, the text after
Theorem 3 and Appendix F, for geometry from privatized gradients. This final-factor example was NOT FOUND in the
search of 30 December 2026. It FOLLOWS EASILY. This is a remark with a clean exact
example, of at most medium importance.

The bit result follows easily from the Gaussian test in arXiv 1805.06530 Theorem 8.
See 2403.05598 for sign compression. The library theorem `oneCountValues_two_isGreatest`
has the same exact value for the winner of two noisy counts with noise scale `τ/√2` on
each count. The gap of these counts is the noisy gap here, so the bit result is a
restatement as a criterion for `Indist`. The accounting
rule follows easily from arXiv 1905.02383 Corollary 3.3.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace DPLean.CurvatureChoice

/-- Scalar factors with weight `W = b * a`. -/
noncomputable def factorLoss (k a b : ℝ) : ℝ := k / 2 * (b * a) ^ 2

/-- At the initial state both gradients vanish. The two block Hessians are zero and `k`. -/
theorem factorLoss_initial (k : ℝ) :
    deriv (fun a => factorLoss k a 0) 1 = 0 ∧
    deriv (factorLoss k 1) 0 = 0 ∧
    deriv (deriv (fun a => factorLoss k a 0)) 1 = 0 ∧
    deriv (deriv (factorLoss k 1)) 0 = k := by
  have hA : (fun a => factorLoss k a 0) = fun _ => 0 := by ext; simp [factorLoss]
  have hB : deriv (factorLoss k 1) = fun b => k * b := by
    funext b
    have hd := (((hasDerivAt_id' b).pow 2).const_mul (k / 2)).deriv
    unfold factorLoss
    simp only [mul_one]
    exact hd.trans (by norm_num; ring)
  rw [hA, hB, ((hasDerivAt_id' (0 : ℝ)).const_mul k).deriv]
  simp

/-- The private block curvatures weight the two noisy squared gradients. Ties update A. -/
def selectB (η k : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 < (1 - η * k / 2) * p.2 ^ 2}

private theorem measurableSet_selectB (η k : ℝ) : MeasurableSet (selectB η k) :=
  measurableSet_lt (by fun_prop) (by fun_prop)

/-- Compare the scalar scores at the initial state, using the two block Hessians. -/
theorem selectB_iff_scores (η k x y : ℝ) :
    (x, y) ∈ selectB η k ↔
      x ^ 2 - η / 2 * (x * deriv (deriv (fun a => factorLoss k a 0)) 1 * x) <
      y ^ 2 - η / 2 * (y * deriv (deriv (factorLoss k 1)) 0 * y) := by
  obtain ⟨_, _, hA, hB⟩ := factorLoss_initial k
  rw [hA, hB]
  simp only [selectB, Set.mem_ofPred_eq, mul_zero, zero_mul, sub_zero]
  ring_nf

/-- Probability of choosing B under two independent centered errors of variance `v`. -/
noncomputable def selectBProb (v : ℝ≥0) (η k : ℝ) : ℝ≥0∞ :=
  ((gaussianReal 0 v).prod (gaussianReal 0 v)) (selectB η k)

theorem selectBProb_zero_loss {v : ℝ≥0} (hv : v ≠ 0) (η : ℝ) :
    selectBProb v η 0 = 1 / 2 := by
  let γ := gaussianReal 0 v
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal hv
  let S := {p : ℝ × ℝ | p.1 ^ 2 < p.2 ^ 2}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  have hne : ∀ᵐ p ∂γ.prod γ, p.2 ^ 2 ≠ p.1 ^ 2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (by fun_prop) (by fun_prop)).compl).2
    refine Filter.Eventually.of_forall fun x => ?_
    filter_upwards [Measure.ae_ne γ x, Measure.ae_ne γ (-x)] with y hy hn
    exact fun he => (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim hy hn
  have hc : γ.prod γ Sᶜ = γ.prod γ S := by
    calc
      _ = γ.prod γ (Prod.swap ⁻¹' S) := by
        apply measure_congr
        filter_upwards [hne] with p hp
        exact propext (not_lt.trans ⟨fun h => lt_of_le_of_ne h hp, le_of_lt⟩)
      _ = _ := by rw [← Measure.map_apply measurable_swap hS, Measure.prod_swap]
  have h := measure_add_measure_compl (μ := γ.prod γ) hS
  rw [hc, measure_univ] at h
  rw [selectBProb, show selectB η 0 = S by simp [selectB, S]]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  apply_fun ENNReal.toReal at h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  change (γ.prod γ S).toReal = _
  linarith

theorem selectBProb_large (v : ℝ≥0) {η k : ℝ} (hk : 2 ≤ η * k) :
    selectBProb v η k = 0 := by
  have he : selectB η k = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg
      (show 1 - η * k / 2 ≤ 0 by linarith) (sq_nonneg p.2)).trans (sq_nonneg p.1))) hp
  rw [selectBProb, he, measure_empty]

open scoped Classical in
/-- The law if only the identity of the selected factor is released. -/
noncomputable def factorChoiceLaw (v : ℝ≥0) (η k : ℝ) : Measure Bool :=
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).map fun p =>
    if p ∈ selectB η k then true else false

open scoped Classical in
private theorem factorChoiceLaw_true (v : ℝ≥0) (η k : ℝ) :
    factorChoiceLaw v η k {true} = selectBProb v η k := by
  have hm : Measurable fun p => if p ∈ selectB η k then true else false :=
    Measurable.ite (measurableSet_selectB η k) measurable_const measurable_const
  rw [factorChoiceLaw, Measure.map_apply hm (measurableSet_singleton _), selectBProb]
  congr 1
  ext p
  simp

theorem factorChoiceLaw_failure {v : ℝ≥0} (hv : v ≠ 0) {η k : ℝ}
    (hk : 2 ≤ η * k) (ε : ℝ) {δ : ℝ≥0∞} (hδ : δ < 1 / 2) :
    ¬ Indist (Curve.approx ε δ) (factorChoiceLaw v η k) (factorChoiceLaw v η 0) := by
  intro h
  have hb := h (measurableSet_singleton true)
  rw [factorChoiceLaw_true, factorChoiceLaw_true, selectBProb_zero_loss hv,
    selectBProb_large v hk, Curve.approx_apply, mul_zero, zero_add] at hb
  exact hδ.not_ge hb

open scoped Classical in
/-- Round one writes `b = -η y`. Round two updates the winner with fresh error `z`. -/
noncomputable def factorOutput (η k : ℝ) (cA cB : ℝ → ℝ → ℝ)
    (u : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  let b := -η * u.1.2
  if u.1 ∈ selectB η k then (1, b - η * (cB k b + u.2))
  else (1 - η * (cA k b + u.2), b)

private theorem measurable_factorOutput (η k : ℝ) {cA cB : ℝ → ℝ → ℝ}
    (hA : Measurable (cA k)) (hB : Measurable (cB k)) :
    Measurable (factorOutput η k cA cB) := by
  unfold factorOutput
  exact Measurable.ite (measurable_fst (measurableSet_selectB η k)) (by fun_prop) (by fun_prop)

/-- The observer sees only the pair of factors at the end of round two. -/
noncomputable def factorLaw (v : ℝ≥0) (η k : ℝ) (cA cB : ℝ → ℝ → ℝ) : Measure (ℝ × ℝ) :=
  let γ := gaussianReal 0 v
  ((γ.prod γ).prod γ).map (factorOutput η k cA cB)

def unchangedA : Set (ℝ × ℝ) := {p | p.1 = 1}

private theorem measurableSet_unchangedA : MeasurableSet unchangedA :=
  measurableSet_eq_fun measurable_fst measurable_const

/-- A fresh atomless error rules out accidental equality when A is updated. -/
theorem factorLaw_unchangedA {v : ℝ≥0} (hv : v ≠ 0) {η : ℝ} (hη : 0 < η) (k : ℝ)
    {cA cB : ℝ → ℝ → ℝ} (hA : Measurable (cA k)) (hB : Measurable (cB k)) :
    factorLaw v η k cA cB unchangedA = selectBProb v η k := by
  let γ := gaussianReal 0 v
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal hv
  have hm := measurable_factorOutput η k hA hB
  rw [factorLaw, Measure.map_apply hm measurableSet_unchangedA,
    Measure.prod_apply (hm measurableSet_unchangedA), selectBProb,
    ← lintegral_indicator_one (measurableSet_selectB η k)]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ selectB η k
  · have he : Prod.mk p ⁻¹' (factorOutput η k cA cB ⁻¹' unchangedA) = Set.univ := by
      ext z
      simp [unchangedA, factorOutput, hp]
    rw [he, measure_univ, Set.indicator_of_mem hp]
    rfl
  · have he : Prod.mk p ⁻¹' (factorOutput η k cA cB ⁻¹' unchangedA) =
        {-cA k (-η * p.2)} := by
      ext z
      simp only [Set.mem_preimage, unchangedA, Set.mem_ofPred_eq, factorOutput, ite_eq_right hp,
        Set.mem_singleton_iff, sub_eq_self, mul_eq_zero, hη.ne', false_or]
      constructor <;> intro <;> linarith
    rw [he, Set.indicator_of_notMem hp]
    exact measure_singleton _

/-- The final factors distinguish the two records for every noise variance `v ≠ 0`. -/
theorem private_curvature_failure {v : ℝ≥0} (hv : v ≠ 0) {η k : ℝ}
    (hη : 0 < η) (hk : 2 ≤ η * k) {cA cB : ℝ → ℝ → ℝ}
    (hA : ∀ r, Measurable (cA r)) (hB : ∀ r, Measurable (cB r)) :
    factorLaw v η 0 cA cB unchangedA = 1 / 2 ∧
    factorLaw v η k cA cB unchangedA = 0 ∧
    ∀ (ε : ℝ) (δ : ℝ≥0∞), δ < 1 / 2 →
      ¬ Indist (Curve.approx ε δ) (factorLaw v η k cA cB) (factorLaw v η 0 cA cB) := by
  have h0 := (factorLaw_unchangedA hv hη 0 (hA 0) (hB 0)).trans (selectBProb_zero_loss hv η)
  have h1 := (factorLaw_unchangedA hv hη k (hA k) (hB k)).trans (selectBProb_large v hk)
  refine ⟨h0, h1, fun ε δ hδ h => ?_⟩
  have hE := h measurableSet_unchangedA
  rw [h0, h1, Curve.approx_apply, mul_zero, zero_add] at hE
  exact hδ.not_ge hE

/-! ## Release of the sign of a noisy gap -/

/-- Report whether the gap with independent Gaussian error of scale `τ` is positive. -/
noncomputable def noisyGapBit (τ d : ℝ) : Measure Bool :=
  (gaussianReal 0 1).map fun z => if 0 < d + τ * z then true else false

private theorem noisyGapBit_false {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    noisyGapBit τ (-t * τ) {false} = Curve.stdNormalCDF t := by
  have hm : Measurable fun z : ℝ => if 0 < -t * τ + τ * z then true else false :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
  rw [noisyGapBit, Measure.map_apply hm (measurableSet_singleton _), Curve.stdNormalCDF]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic]
  split <;> simp only [Bool.true_eq_false, false_iff, true_iff, not_le] <;>
    nlinarith

/-- For unrestricted real gaps the noisy bit attains the full Gaussian profile at each ε. -/
theorem noisyGapBit_approx_iff {Δ τ ε : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ)
    (hε : 0 ≤ ε) (δ : ℝ≥0∞) :
    (∀ d d' : ℝ, |d - d'| ≤ Δ →
      Indist (Curve.approx ε δ) (noisyGapBit τ d) (noisyGapBit τ d')) ↔
      deltaGauss ε (Δ / τ) ≤ δ := by
  let μ := Δ / τ
  constructor
  · intro h
    let t := -ε / μ - μ / 2
    have hdist : |(-t * τ) - (-(t + μ) * τ)| ≤ Δ := by
      rw [show -t * τ - -(t + μ) * τ = Δ by unfold μ; field_simp; ring, abs_of_pos hΔ]
    have hb := h _ _ hdist (measurableSet_singleton false)
    rw [noisyGapBit_false hτ, noisyGapBit_false hτ, Curve.approx_apply,
      show t + μ = -ε / μ + μ / 2 by unfold t; ring] at hb
    exact tsub_le_iff_left.2 hb
  · intro h d d' hd
    have hshift : Indist (Curve.gdp μ) (gaussianReal (d / τ) 1)
        (gaussianReal (d' / τ) 1) := by
      rw [gaussianReal_gdp_iff one_ne_zero, NNReal.coe_one, Real.sqrt_one, div_one,
        ← sub_div, abs_div, abs_of_pos hτ, abs_sub_comm]
      exact div_le_div_of_nonneg_right hd hτ.le
    let test := fun x : ℝ => if 0 < x then true else false
    have ht : Measurable test :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
    have hmap (a : ℝ) : noisyGapBit τ a = (gaussianReal (a / τ) 1).map test := by
      have he : (gaussianReal 0 1).map (fun z => z + a / τ) = gaussianReal (a / τ) 1 := by
        rw [gaussianReal_map_add_const, zero_add]
      rw [← he, Measure.map_map ht (measurable_add_const _), noisyGapBit]
      congr 1
      funext z
      have hiff : 0 < a + τ * z ↔ 0 < z + a / τ := by
        rw [← mul_pos_iff_of_pos_left hτ (b := z + a / τ), mul_add,
          mul_div_cancel₀ _ hτ.ne', add_comm]
      simp only [Function.comp_apply, test, hiff]
    rw [hmap, hmap]
    exact ((hshift.approx_of_gdp (div_pos hΔ hτ) hε).mono
      (Curve.approx_mono le_rfl h)).map ht

/-! ## Accounting for an adaptive sequence of gradient and curvature releases -/

universe u

/-- The conditional bounds `hg` and `hc` are assumptions that the user must establish.
The curvature query may depend on the current noisy gradient.
The common measurable state update can retain the whole history. -/
theorem noisy_curvature_gdp {D Y : Type*} {Ω G H : Type u}
    [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace Y]
    {Adj : D → D → Prop} {T : ℕ} {σ Γ τ : ℝ} (hσ : 0 < σ) (hΓ : 0 ≤ Γ) (hτ : 0 < τ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Fin T → D → Kernel Ω G) (c : Fin T → D → Kernel (Ω × G) H)
    [∀ i a, IsMarkovKernel (g i a)] [∀ i a, IsMarkovKernel (c i a)]
    (hg : ∀ i s, DP Adj (Curve.gdp (1 / σ)) (fun a => g i a s))
    (hc : ∀ i s x, DP Adj (Curve.gdp (Γ / τ)) (fun a => c i a (s, x)))
    {update : Fin T → Ω × G × H → Ω} (hu : ∀ i, Measurable (update i))
    {release : Ω → Y} (hr : Measurable release) :
    DP Adj (Curve.gdp (Real.sqrt (T * (1 / σ ^ 2 + Γ ^ 2 / τ ^ 2))))
      (fun a => (runStages P (List.ofFn fun i =>
        recordKernel (update i) (g i a ⊗ₖ c i a))).map release) := by
  intro a b hab
  let m : ℝ≥0 := ⟨1 / σ, by positivity⟩
  let n : ℝ≥0 := ⟨Γ / τ, div_nonneg hΓ hτ.le⟩
  let r : ℝ≥0 := ⟨Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2), Real.sqrt_nonneg _⟩
  have step (i : Fin T) (s : Ω) :
      Indist (gdpFam r) ((g i a ⊗ₖ c i a) s) ((g i b ⊗ₖ c i b) s) := by
    rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR]
    exact gdp_compMech (M₂ := fun d => (c i d).sectR s) (μ₂ := Γ / τ)
      (hg i s) (fun _ _ hadj x => hc i s x hadj) hab
  let st (i : Fin T) : Stage Ω gdpFam :=
    Stage.record (hu i) (g i a ⊗ₖ c i a) (g i b ⊗ₖ c i b) r (step i)
  have h0 : Indist (Curve.gdp ((0 : ℝ≥0) : ℝ)) P P := by
    rw [NNReal.coe_zero, Curve.gdp_zero]
    exact Indist.refl _
  have h := (runStages_indist_gdp (List.ofFn st) h0).map hr
  simp only [List.map_ofFn, NNReal.coe_zero, zero_pow two_ne_zero, zero_add] at h
  have he : (List.ofFn ((fun z : Stage Ω gdpFam => (z.θ : ℝ) ^ 2) ∘ st)).sum =
      (T : ℝ) * (1 / σ ^ 2 + Γ ^ 2 / τ ^ 2) := by
    change (List.ofFn fun _ : Fin T => (Real.sqrt ((1 / σ) ^ 2 + (Γ / τ) ^ 2)) ^ 2).sum = _
    rw [List.ofFn_const, List.sum_replicate, nsmul_eq_mul, Real.sq_sqrt (by positivity),
      div_pow, div_pow, one_pow]
  rw [he] at h
  exact h

/-! ## Probability below the curvature threshold -/

private theorem radial_product (v : ℝ≥0) (r t : ℝ) :
    gaussianPDF 0 v (r * Real.cos t) * gaussianPDF 0 v (r * Real.sin t) =
      gaussianPDF 0 v r * gaussianPDF 0 v 0 := by
  have hs : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, zero_pow two_ne_zero, neg_zero,
    zero_div, Real.exp_zero, mul_one]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div, ← neg_add, hs]
  ring

private noncomputable def radialMass (v : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * (gaussianPDF 0 v r * gaussianPDF 0 v 0)

private theorem sector_mass {v : ℝ≥0} (hv : v ≠ 0)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {a : ℝ} (ha : a ≤ π)
    (h : ∀ p ∈ polarCoord.target, polarCoord.symm p ∈ S ↔ p.2 ∈ Set.Ioo (-a) a) :
    (gaussianReal 0 v).prod (gaussianReal 0 v) S =
      radialMass v * ENNReal.ofReal (a - -a) := by
  let f (r : ℝ) := ENNReal.ofReal r * (gaussianPDF 0 v r * gaussianPDF 0 v 0)
  let J := Set.Ioo (-a) a
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hsub : J ⊆ Set.Ioo (-π) π := Set.Ioo_subset_Ioo (neg_le_neg ha) ha
  rw [gaussianReal_of_var_ne_zero _ hv, prod_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _), ← Measure.volume_eq_prod, withDensity_apply _ hS,
    ← lintegral_indicator hS, ← lintegral_comp_polarCoord_symm]
  have hpolar : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      S.indicator (fun q => gaussianPDF 0 v q.1 * gaussianPDF 0 v q.2) (polarCoord.symm p) =
      f p.1 * J.indicator (1 : ℝ → ℝ≥0∞) p.2 := by
    intro p hp
    by_cases ht : p.2 ∈ J
    · rw [Set.indicator_of_mem ((h p hp).mpr ht), Set.indicator_of_mem ht]
      simp only [Pi.one_apply, mul_one, polarCoord_symm_apply, smul_eq_mul, radial_product, f]
    · rw [Set.indicator_of_notMem (mt (h p hp).mp ht), Set.indicator_of_notMem ht,
        smul_zero, mul_zero]
  have hf : Measurable f := by unfold f; fun_prop
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hf.aemeasurable (measurable_one.indicator hJ).aemeasurable,
    lintegral_indicator_one hJ, Measure.restrict_apply hJ, Set.inter_eq_self_of_subset_left hsub,
    Real.volume_Ioo]
  rfl

private theorem sector_angle {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Ioo (-π) π) :
    |Real.sin t| < b * Real.cos t ↔ t ∈ Set.Ioo (-Real.arctan b) (Real.arctan b) := by
  by_cases h : |t| < π / 2
  · have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp h)
    rw [← div_lt_iff₀ hc, ← abs_of_pos hc, ← abs_div, ← Real.tan_eq_sin_div_cos,
      abs_lt, Set.mem_Ioo, ← Real.arctan_lt_arctan_iff, ← Real.arctan_lt_arctan_iff
      (x := Real.tan t), Real.arctan_tan (abs_lt.mp h).1 (abs_lt.mp h).2, Real.arctan_neg]
  · have hpi : |t| < π := abs_lt.mpr ht
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt h)
      (by linarith [Real.pi_pos])
    rw [Real.cos_abs] at hc
    exact iff_of_false (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hb.le hc).trans
      (abs_nonneg _))) (fun he => h ((abs_lt.mpr he).trans (Real.arctan_lt_pi_div_two _)))

private theorem wedge_mass {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ} (hb : 0 < b) :
    (gaussianReal 0 v).prod (gaussianReal 0 v) {p | p.1 ^ 2 < b ^ 2 * p.2 ^ 2} =
      ENNReal.ofReal (2 / π * Real.arctan b) := by
  let γ := gaussianReal 0 v
  let S := {p : ℝ × ℝ | |p.2| < b * p.1}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  have hfull := sector_mass hv MeasurableSet.univ (le_refl π) (by
    intro p hp
    exact iff_of_true (Set.mem_univ _) hp.2)
  rw [measure_univ] at hfull
  apply_fun ENNReal.toReal at hfull
  rw [ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hfull
  have hr : (radialMass v).toReal = 1 / (π - -π) :=
    (eq_div_iff (by linarith [Real.pi_pos])).mpr hfull.symm
  have ha := Real.arctan_pos.mpr hb
  have hm : γ.prod γ S = radialMass v * ENNReal.ofReal (Real.arctan b - -Real.arctan b) := by
    apply sector_mass hv hS (by linarith [Real.arctan_lt_pi_div_two b, Real.pi_pos])
    intro p hp
    have hpos : 0 < p.1 := hp.1
    simp only [S, Set.mem_ofPred_eq, polarCoord_symm_apply, abs_mul, abs_of_pos hpos,
      mul_left_comm b p.1, mul_lt_mul_iff_right₀ hpos]
    exact sector_angle hb hp.2
  let R := Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)
  have hR : Measurable R := measurable_neg.prodMap measurable_neg
  have hmirror : γ.prod γ (R ⁻¹' S) = γ.prod γ S := by
    rw [← Measure.map_apply hR hS]
    unfold R γ
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      gaussianReal_map_neg, neg_zero]
  have hd : Disjoint S (R ⁻¹' S) := by
    apply Set.disjoint_left.mpr
    intro p hp hp'
    simp only [S, Set.mem_ofPred_eq, R, Set.mem_preimage, Prod.map, abs_neg, mul_neg] at hp hp'
    linarith [abs_nonneg p.2]
  have he : {p : ℝ × ℝ | p.1 ^ 2 < b ^ 2 * p.2 ^ 2} =
      Prod.swap ⁻¹' (S ∪ R ⁻¹' S) := by
    ext p
    simp only [Set.mem_ofPred_eq, ← mul_pow, sq_lt_sq, lt_abs, Set.mem_preimage,
      Set.mem_union, S, R, Prod.map, Prod.fst_swap, Prod.snd_swap, abs_neg, mul_neg]
  rw [he, ← Measure.map_apply measurable_swap (hS.union (hR hS)), Measure.prod_swap,
    measure_union hd (hR hS), hmirror]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hm,
    ENNReal.toReal_mul, hr, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Below the threshold, the two opposite sectors give the probability of unchanged A. -/
theorem factorLaw_arctan {v : ℝ≥0} (hv : v ≠ 0) {η k : ℝ}
    (hη : 0 < η) (hk : η * k < 2) {cA cB : ℝ → ℝ → ℝ}
    (hA : Measurable (cA k)) (hB : Measurable (cB k)) :
    factorLaw v η k cA cB unchangedA =
      ENNReal.ofReal (2 / π * Real.arctan (Real.sqrt (1 - η * k / 2))) := by
  have hp : 0 < 1 - η * k / 2 := by linarith
  have h := wedge_mass hv (Real.sqrt_pos.mpr hp)
  rw [Real.sq_sqrt hp.le] at h
  exact (factorLaw_unchangedA hv hη k hA hB).trans h

end DPLean.CurvatureChoice
