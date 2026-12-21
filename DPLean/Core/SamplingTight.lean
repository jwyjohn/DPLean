import DPLean.Core.Sampling
import DPLean.Core.PureTight

/-!
# Sampling bounds: the best possible forms

Notation: `A = 1 + q (e^ε - 1)`, `ε' = log A`, `M = mix q R Q = (1 - q) R + q Q`.

* **Remove direction, sharp slack.** `Indist.mix_amplify_symm` gives the slack `q δ`.
  The best slack is `(1 - A (1 - q))⁺ δ`, and `1 - A (1 - q) ≤ q`
  (`Indist.mix_amplify_symm_sharp`, `sharp_slack_le`). A witness on `Bool` shows that no
  smaller slack is possible (`mix_amplify_symm_sharp_iff`). The same sharp slack holds for
  the real sampler (`Indist.sampled_amplify_symm_sharp`).
* **Add direction, real sampler.** The bound of `Indist.sampled_amplify` is an
  equivalence for the kernel that runs `Q` if unit `u` is sampled and `R` otherwise
  (`sampled_amplify_iff`).
* **Carrier bound, real sampler.** The bound of `Indist.sampled_carrier` is an
  equivalence for this instance (`sampled_carrier_iff`): the kernels are `unitKernel`
  with fixed sampled laws `P`, `Q` and a common unsampled law `R`, and a measurable set
  separates `R` from `P` and `Q` (the output shows whether unit `u` was sampled). For
  general kernels, visibility of the sampled bit alone does not make the bound an
  equivalence.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The remove direction: a sharp slack -/

/-- `exp (log (1 + q (e^ε - 1))) = 1 + q (e^ε - 1)`. -/
private lemma exp_log_amplify' {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) :
    Real.exp (Real.log (1 + q * (Real.exp ε - 1))) = 1 + q * (Real.exp ε - 1) := by
  have h1 : 0 ≤ Real.exp ε - 1 := by linarith [Real.one_le_exp hε]
  exact Real.exp_log (by nlinarith [mul_nonneg hq0 h1])

/-- `1 - ofReal q = ofReal (1 - q)` in `ℝ≥0∞`. -/
private lemma one_sub_ofReal' {q : ℝ} (hq0 : 0 ≤ q) :
    (1 : ℝ≥0∞) - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
  rw [ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]

/-- Real-number core of `mix_amplify_symm_sharp`, case `1 - A (1 - q) > 0`. -/
private lemma real_symm_sharp {r x d e q : ℝ} (hx : 0 ≤ x)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ 1 - (1 + q * (e - 1)) * (1 - q))
    (h : r ≤ e * x + d) :
    r ≤ (1 + q * (e - 1)) * ((1 - q) * r + q * x) + (1 - (1 + q * (e - 1)) * (1 - q)) * d := by
  -- `A q - c e = q (1 - q) (e - 1)^2 ≥ 0`
  have key : (1 - (1 + q * (e - 1)) * (1 - q)) * e ≤ (1 + q * (e - 1)) * q := by
    nlinarith [mul_nonneg (mul_nonneg hq0 (by linarith : (0:ℝ) ≤ 1 - q))
      (sq_nonneg (e - 1))]
  have h1 := mul_le_mul_of_nonneg_left h hc
  nlinarith [mul_le_mul_of_nonneg_right key hx]

/-- The sharp slack factor is at most `q`: `1 - (1 + q (e^ε - 1)) (1 - q) ≤ q`. So the
sharp bound `Indist.mix_amplify_symm_sharp` implies `Indist.mix_amplify_symm`. -/
theorem sharp_slack_le {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 - (1 + q * (Real.exp ε - 1)) * (1 - q) ≤ q := by
  have h1 := Real.one_le_exp hε
  nlinarith [mul_nonneg (mul_nonneg hq0 (by linarith : (0:ℝ) ≤ 1 - q))
    (by linarith : (0:ℝ) ≤ Real.exp ε - 1)]

/-- The sharp slack factor in factored form:
`1 - (1 + q (e^ε - 1)) (1 - q) = q (1 - (1 - q) (e^ε - 1))`. -/
theorem sharp_slack_eq (ε q : ℝ) :
    1 - (1 + q * (Real.exp ε - 1)) * (1 - q) = q * (1 - (1 - q) * (Real.exp ε - 1)) := by
  ring

/-- **Amplification by subsampling (remove direction), sharp slack.** If `R` is
`(ε, δ)`-bounded by the sampled branch `Q`, then `R` is
`(log A, (1 - A (1 - q))⁺ δ)`-bounded by the mixture `(1 - q) R + q Q`, with
`A = 1 + q (e^ε - 1)`. (`ENNReal.ofReal` cuts negative numbers to `0`.) The slack factor is
at most `q` (`sharp_slack_le`). -/
theorem Indist.mix_amplify_symm_sharp {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} {R Q : Measure Ω}
    [IsFiniteMeasure R] [IsFiniteMeasure Q] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : Indist (Curve.approx ε δ) Q R) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1)))
        (ENNReal.ofReal (1 - (1 + q * (Real.exp ε - 1)) * (1 - q)) * δ))
      (mix (ENNReal.ofReal q) R Q) R := by
  intro S hS
  have hR := h hS
  simp only [Curve.approx_apply, mix_apply] at hR ⊢
  rw [exp_log_amplify' hε hq0]
  have h1 := Real.one_le_exp hε
  set c := 1 - (1 + q * (Real.exp ε - 1)) * (1 - q) with hc_def
  have hA : 0 ≤ 1 + q * (Real.exp ε - 1) := by nlinarith
  rcases le_or_gt c 0 with hc | hc
  · -- Case `c ≤ 0`: no slack is needed, since `A (1 - q) ≥ 1`.
    rw [ENNReal.ofReal_eq_zero.2 hc, zero_mul, add_zero, one_sub_ofReal' hq0, mul_add,
      ← mul_assoc, ← ENNReal.ofReal_mul hA]
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + q * (Real.exp ε - 1)) * (1 - q)) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    calc R S ≤ ENNReal.ofReal ((1 + q * (Real.exp ε - 1)) * (1 - q)) * R S :=
          le_mul_of_one_le_left zero_le h2
      _ ≤ _ := le_self_add
  -- Case `c > 0`, `δ = ∞`.
  by_cases hδ : δ = ⊤
  · rw [hδ, ENNReal.mul_top (by simpa using hc)]; simp
  -- Case `c > 0`, `δ < ∞`: move to real numbers.
  have eR : R S = ENNReal.ofReal (R S).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have eQ : Q S = ENNReal.ofReal (Q S).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have eD : δ = ENNReal.ofReal δ.toReal := (ENNReal.ofReal_toReal hδ).symm
  rw [eR, eQ, eD] at hR
  rw [eR, eQ, eD, one_sub_ofReal' hq0]
  set r := (R S).toReal
  set x := (Q S).toReal
  set d := δ.toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hd,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hR
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hq0,
    ← ENNReal.ofReal_add (by nlinarith) (by positivity), ← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_add (mul_nonneg hA (by nlinarith)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (real_symm_sharp hx hq0 hq1 hc.le hR)

/-- The sharp bound implies the old bound `Indist.mix_amplify_symm`: the slack
`(1 - A (1 - q))⁺ δ` is at most `q δ`. -/
theorem sharp_slack_mul_le {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (δ : ℝ≥0∞) :
    ENNReal.ofReal (1 - (1 + q * (Real.exp ε - 1)) * (1 - q)) * δ ≤ ENNReal.ofReal q * δ := by
  gcongr; exact sharp_slack_le hε hq0 hq1

/-! ### The sharp slack is reached -/

/-- Masses of the Bernoulli distribution `mix p (dirac false) (dirac true)` on `Bool`. -/
private lemma bern_apply (p : ℝ≥0∞) (S : Set Bool) :
    mix p (Measure.dirac false) (Measure.dirac true) S =
      (1 - p) * S.indicator 1 false + p * S.indicator 1 true := by
  rw [mix_apply, Measure.dirac_apply, Measure.dirac_apply]

/-- **The witness pair satisfies the hypothesis.** Let `δ ≤ 1` (a negative `δ` acts as `0`). `R` is the Bernoulli
distribution on `Bool` with `R {true} = δ`, and `Q` is the point mass at `false`. Then `R`
is `(ε, δ)`-bounded by `Q` for each `ε ≥ 0`. -/
theorem symm_witness_indist {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ} (hδ1 : δ ≤ 1) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (Measure.dirac false)
      (mix (ENNReal.ofReal δ) (Measure.dirac false) (Measure.dirac true)) := by
  intro S _
  have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  have hp : ENNReal.ofReal δ ≤ 1 := ENNReal.ofReal_le_one.2 hδ1
  rw [Curve.approx_apply, bern_apply, Measure.dirac_apply]
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S <;>
    simp only [hf, ht, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
      Pi.one_apply, mul_one, mul_zero, zero_add, add_zero, le_refl, zero_le]
  · rw [tsub_add_cancel_of_le hp]; exact he.trans le_self_add
  · exact (tsub_le_self.trans he).trans le_self_add

/-- **The sharp slack cannot be made smaller.** Let `ε ≥ 0`, `0 ≤ q ≤ 1`, `0 ≤ δ ≤ 1`, and
`A = 1 + q (e^ε - 1)`. Take the witness pair of `symm_witness_indist`: `R` the Bernoulli
distribution on `Bool` with `R {true} = δ`, `Q` the point mass at `false`. Then `R` is
`(log A, δ'')`-bounded by the mixture `(1 - q) R + q Q` if and only if
`(1 - A (1 - q))⁺ δ ≤ δ''`. The test set is `{true}`. -/
theorem mix_amplify_symm_sharp_iff {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {δ'' : ℝ≥0∞} :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) δ'')
        (mix (ENNReal.ofReal q)
          (mix (ENNReal.ofReal δ) (Measure.dirac false) (Measure.dirac true))
          (Measure.dirac false))
        (mix (ENNReal.ofReal δ) (Measure.dirac false) (Measure.dirac true)) ↔
      ENNReal.ofReal (1 - (1 + q * (Real.exp ε - 1)) * (1 - q)) * ENNReal.ofReal δ ≤ δ'' := by
  have hp : ENNReal.ofReal δ ≤ 1 := ENNReal.ofReal_le_one.2 hδ1
  have := mix_isProbabilityMeasure _ hp (Measure.dirac false) (Measure.dirac true)
  constructor
  · intro h
    have h1 := h (measurableSet_singleton true)
    simp only [Curve.approx_apply, mix_apply, Measure.dirac_apply, Set.indicator_of_mem,
      Set.mem_singleton_iff, Set.indicator_of_notMem, Bool.false_eq_true, not_false_eq_true,
      Pi.one_apply, mul_one, mul_zero, zero_add, add_zero] at h1
    rw [exp_log_amplify' hε hq0, one_sub_ofReal' hq0] at h1
    have h1e := Real.one_le_exp hε
    have hA : 0 ≤ 1 + q * (Real.exp ε - 1) := by nlinarith
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hA] at h1
    rw [← ENNReal.ofReal_mul' hδ0, sub_mul, one_mul,
      ENNReal.ofReal_sub _ (mul_nonneg (mul_nonneg hA (by linarith)) hδ0), mul_assoc]
    exact tsub_le_iff_left.2 h1
  · intro h
    exact (Indist.mix_amplify_symm_sharp hε hq0 hq1 (symm_witness_indist hε hδ1)).mono
      (Curve.approx_mono le_rfl h)

/-! ### The real sampler -/

section Mask

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The update map of one coordinate is measurable (the mask space is discrete). -/
private lemma measurable_update_mask' (u : U) (b : Bool) :
    Measurable (fun m : U → Bool => Function.update m u b) := .of_discrete

/-- A bind over the mask with the bit of `u` forced to `b`, as an integral over the
full mask. -/
private lemma maskSet_bind_apply (q : ℝ≥0∞) (u : U) (b : Bool)
    (K : Kernel (U → Bool) Ω) {S : Set Ω} (hS : MeasurableSet S) :
    (bernoulliMaskSet q u b).bind K S =
      ∫⁻ m, K (Function.update m u b) S ∂(bernoulliMask U q) := by
  rw [Measure.bind_apply hS K.aemeasurable, bernoulliMaskSet,
    lintegral_map (K.measurable_coe hS) (measurable_update_mask' u b)]

/-- If `K m = μ` on all masks with `m u = b`, the bind over the forced mask is `μ`. -/
private lemma maskSet_bind_eq_of {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (b : Bool)
    (K : Kernel (U → Bool) Ω) (μ : Measure Ω) (h : ∀ m, m u = b → K m = μ) :
    (bernoulliMaskSet q u b).bind K = μ := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  ext S hS
  rw [maskSet_bind_apply q u b K hS]
  have e : ∀ m, K (Function.update m u b) S = μ S := fun m => by
    rw [h _ (Function.update_self u b m)]
  simp_rw [e]
  rw [lintegral_const, measure_univ, mul_one]

/-- Two kernels that agree on masks with `m u = b` give the same bind. -/
private lemma maskSet_bind_congr (q : ℝ≥0∞) (u : U) (b : Bool)
    (K K' : Kernel (U → Bool) Ω) (h : ∀ m, m u = b → K m = K' m) :
    (bernoulliMaskSet q u b).bind K = (bernoulliMaskSet q u b).bind K' := by
  ext S hS
  rw [maskSet_bind_apply q u b K hS, maskSet_bind_apply q u b K' hS]
  congr 1; funext m
  rw [h _ (Function.update_self u b m)]

/-- Kernels that are `(ε, δ)`-close on masks with `m u = b` give `(ε, δ)`-close binds. -/
private lemma maskSet_bind_approx {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (b : Bool)
    {ε : ℝ} {δ : ℝ≥0∞} (K K' : Kernel (U → Bool) Ω)
    (h : ∀ m, m u = b → Indist (Curve.approx ε δ) (K m) (K' m)) :
    Indist (Curve.approx ε δ) ((bernoulliMaskSet q u b).bind K)
      ((bernoulliMaskSet q u b).bind K') := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have hf := measurable_update_mask' (U := U) u b
  have e : ∀ L : Kernel (U → Bool) Ω,
      (bernoulliMaskSet q u b).bind L = (bernoulliMask U q).bind (L.comap _ hf) := by
    intro L
    ext S hS
    rw [maskSet_bind_apply q u b L hS, Measure.bind_apply hS (L.comap _ hf).aemeasurable]
    rfl
  rw [e K, e K']
  exact Indist.approx_bind_congr _ _ _ fun m => by
    simpa [Kernel.comap_apply] using h _ (Function.update_self u b m)

/-- The mixture of a measure with itself. -/
private lemma mix_self' {q : ℝ≥0∞} (hq : q ≤ 1) (R : Measure Ω) : mix q R R = R := by
  ext S hS
  rw [mix_apply, ← add_mul, tsub_add_cancel_of_le hq, one_mul]

/-- Mask-set binds of Markov kernels are probability measures. -/
private lemma maskSet_bind_isProb {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (b : Bool)
    (K : Kernel (U → Bool) Ω) [IsMarkovKernel K] :
    IsProbabilityMeasure ((bernoulliMaskSet q u b).bind K) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have : IsProbabilityMeasure (bernoulliMaskSet q u b) := by
    unfold bernoulliMaskSet; infer_instance
  infer_instance

/-- **Amplification by sampling, a real sampler (remove direction), sharp slack.** The
hypotheses are those of `Indist.sampled_amplify_symm`. The slack is
`(1 - A (1 - q))⁺ δ` with `A = 1 + q (e^ε - 1)`, which is at most `q δ`
(`sharp_slack_mul_le`). -/
theorem Indist.sampled_amplify_symm_sharp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ≥0∞} (u : U) (K K' : Kernel (U → Bool) Ω) [IsMarkovKernel K]
    [IsMarkovKernel K']
    (hnull : ∀ m, K' (Function.update m u true) = K' (Function.update m u false))
    (hout : ∀ m, m u = false → K m = K' m)
    (hin : ∀ m, m u = true → Indist (Curve.approx ε δ) (K m) (K' m)) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1)))
        (ENNReal.ofReal (1 - (1 + q * (Real.exp ε - 1)) * (1 - q)) * δ))
      ((bernoulliMask U (ENNReal.ofReal q)).bind K)
      ((bernoulliMask U (ENNReal.ofReal q)).bind K') := by
  have hq' : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  -- The two branches of the sampled mechanisms.
  have e0 : (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K =
      (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K' :=
    maskSet_bind_congr _ u false K K' hout
  have e1 : (bernoulliMaskSet (ENNReal.ofReal q) u true).bind K' =
      (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K' := by
    ext S hS
    rw [maskSet_bind_apply _ u true K' hS, maskSet_bind_apply _ u false K' hS]
    simp_rw [hnull]
  have := maskSet_bind_isProb hq' u false K'
  have := maskSet_bind_isProb hq' u true K
  rw [bernoulliMask_bind_eq_mix hq' u K', bernoulliMask_bind_eq_mix hq' u K, e0, e1,
    mix_self' hq']
  refine Indist.mix_amplify_symm_sharp hε hq0 hq1 ?_
  rw [← e1]
  exact maskSet_bind_approx hq' u true K K' hin

/-- The kernel that runs `P` if unit `u` is sampled (`m u = true`) and `R` otherwise. -/
noncomputable def unitKernel (u : U) (P R : Measure Ω) : Kernel (U → Bool) Ω :=
  Kernel.piecewise (s := {m | m u = true}) (.of_discrete) (Kernel.const _ P) (Kernel.const _ R)

omit [DecidableEq U] in
/-- `unitKernel u P R` runs `P` on masks with `m u = true` and `R` otherwise. -/
theorem unitKernel_apply (u : U) (P R : Measure Ω) (m : U → Bool) :
    unitKernel u P R m = if m u = true then P else R := by
  simp [unitKernel, Kernel.piecewise_apply]

instance (u : U) (P R : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    IsMarkovKernel (unitKernel u P R) := by
  unfold unitKernel; infer_instance

/-- With the real sampler, the kernel `unitKernel u P R` gives the mixture
`(1 - q) R + q P`. -/
theorem bernoulliMask_bind_unitKernel {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (P R : Measure Ω) :
    (bernoulliMask U q).bind (unitKernel u P R) = mix q R P := by
  rw [bernoulliMask_bind_eq_mix hq u,
    maskSet_bind_eq_of hq u false _ R (fun m hm => by simp [unitKernel_apply, hm]),
    maskSet_bind_eq_of hq u true _ P (fun m hm => by simp [unitKernel_apply, hm])]

omit [DecidableEq U] in
/-- With the real sampler, a constant kernel gives its measure. -/
theorem bernoulliMask_bind_const {q : ℝ≥0∞} (hq : q ≤ 1) (R : Measure Ω) :
    (bernoulliMask U q).bind (Kernel.const _ R) = R := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  ext S hS
  rw [Measure.bind_apply hS (Kernel.const _ R).aemeasurable]
  simp

/-- The pair of `sampled_amplify_iff` satisfies the hypotheses of
`Indist.sampled_amplify` (with `K' = const R`, `K = unitKernel u Q R`) whenever `R` and
`Q` are `(ε, δ)`-close. -/
theorem sampled_amplify_instance (u : U) {ε : ℝ} {δ : ℝ≥0∞} {R Q : Measure Ω}
    (h : Indist (Curve.approx ε δ) R Q) :
    (∀ m, (Kernel.const (U → Bool) R) (Function.update m u true) =
        (Kernel.const (U → Bool) R) (Function.update m u false)) ∧
      (∀ m, m u = false → unitKernel u Q R m = Kernel.const (U → Bool) R m) ∧
      (∀ m, m u = true →
        Indist (Curve.approx ε δ) (Kernel.const (U → Bool) R m) (unitKernel u Q R m)) :=
  ⟨fun m => by simp, fun m hm => by simp [unitKernel_apply, hm],
    fun m hm => by simpa [unitKernel_apply, hm] using h⟩

/-- **The bound of `Indist.sampled_amplify` is reached.** Let `0 < q ≤ 1` and `ε ≥ 0`.
Without unit `u` the mechanism outputs `R`. With unit `u` it outputs `Q` if `u` is sampled
and `R` otherwise (`unitKernel u Q R`). Then the sampled mechanisms are
`(log (1 + q (e^ε - 1)), q δ)`-close if and only if `R` and `Q` are `(ε, δ)`-close. -/
theorem sampled_amplify_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (u : U) {R Q : Measure Ω} [IsProbabilityMeasure R] [IsProbabilityMeasure Q] :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
        ((bernoulliMask U (ENNReal.ofReal q)).bind (Kernel.const _ R))
        ((bernoulliMask U (ENNReal.ofReal q)).bind (unitKernel u Q R)) ↔
      Indist (Curve.approx ε δ) R Q := by
  have hq' : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  rw [bernoulliMask_bind_const hq', bernoulliMask_bind_unitKernel hq']
  exact mix_amplify_iff hε hq0 hq1

/-- A sure carrier: the mixtures are `(ε, q δ)`-close iff the sampled branches are
`(ε, δ)`-close. (The mask-free form of `Paper.prop6_sure_carrier_iff`.) -/
private lemma sure_carrier_iff {ε : ℝ} (hε : 0 ≤ ε) {δ q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ⊤)
    {R P Q : Measure Ω} {N : Set Ω} (hN : MeasurableSet N) (hR : R N = 0) (hP : P Nᶜ = 0)
    (hQ : Q Nᶜ = 0) :
    Indist (Curve.approx ε (q * δ)) (mix q R P) (mix q R Q) ↔
      Indist (Curve.approx ε δ) P Q := by
  refine ⟨fun h S hS => ?_, fun h => Indist.mix_common hε h q R⟩
  have h1 := h (hS.inter hN)
  have hRS : R (S ∩ N) = 0 := measure_mono_null Set.inter_subset_right hR
  have key : ∀ M : Measure Ω, M Nᶜ = 0 → M (S ∩ N) = M S := fun M hM => by
    rw [← measure_inter_add_sdiff S hN,
      measure_mono_null (s := S \ N) (Set.sdiff_subset_compl S N) hM, add_zero]
  simp only [Curve.approx_apply, mix_apply, hRS, key P hP, key Q hQ, mul_zero,
    zero_add] at h1 ⊢
  rw [show ENNReal.ofReal (Real.exp ε) * (q * P S) + q * δ
    = q * (ENNReal.ofReal (Real.exp ε) * P S + δ) by ring] at h1
  exact (ENNReal.mul_le_mul_iff_right hq0 hq).1 h1

/-- **The carrier bound of `Indist.sampled_carrier` is reached.** Let `0 < q ≤ 1` and
`ε ≥ 0`. If unit `u` is not sampled, both mechanisms output `R`. If `u` is sampled, they
output `P` and `Q` (`unitKernel u P R` and `unitKernel u Q R`). A measurable set `N` shows
whether `u` was sampled: `R N = 0`, `P Nᶜ = 0`, `Q Nᶜ = 0`. Then the sampled mechanisms are
`(ε, q δ)`-close if and only if `P` and `Q` are `(ε, δ)`-close. So `ε` does not shrink and
`δ` gets exactly the factor `q`. -/
theorem sampled_carrier_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (u : U) {R P Q : Measure Ω} {N : Set Ω} (hN : MeasurableSet N)
    (hR : R N = 0) (hP : P Nᶜ = 0) (hQ : Q Nᶜ = 0) :
    Indist (Curve.approx ε (ENNReal.ofReal q * δ))
        ((bernoulliMask U (ENNReal.ofReal q)).bind (unitKernel u P R))
        ((bernoulliMask U (ENNReal.ofReal q)).bind (unitKernel u Q R)) ↔
      Indist (Curve.approx ε δ) P Q := by
  have hq' : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  rw [bernoulliMask_bind_unitKernel hq', bernoulliMask_bind_unitKernel hq']
  exact sure_carrier_iff hε (by simpa using hq0) ENNReal.ofReal_ne_top hN hR hP hQ

omit [DecidableEq U] in
/-- The pair of `sampled_carrier_iff` satisfies the hypotheses `hout` and `hin` of
`Indist.sampled_carrier` (with `K = unitKernel u P R`, `K' = unitKernel u Q R`) whenever
`P` and `Q` are `(ε, δ)`-close. -/
theorem sampled_carrier_instance (u : U) {ε : ℝ} {δ : ℝ≥0∞} {R P Q : Measure Ω}
    (h : Indist (Curve.approx ε δ) P Q) :
    (∀ m, m u = false → unitKernel u P R m = unitKernel u Q R m) ∧
      (∀ m, m u = true →
        Indist (Curve.approx ε δ) (unitKernel u P R m) (unitKernel u Q R m)) :=
  ⟨fun m hm => by simp [unitKernel_apply, hm],
    fun m hm => by simpa [unitKernel_apply, hm] using h⟩

end Mask

end DPLean
