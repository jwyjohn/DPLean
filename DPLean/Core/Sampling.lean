import DPLean.Core.Subsampling

/-!
# A real sampler: independent inclusion of units

`Core/Subsampling.lean` gives inequalities for mixtures. This module connects them to
a real sampler. Each unit of a finite type `U` (a user, a group) is included with
probability `q`, independently of the others. The result is a *mask* `m : U → Bool`.

A mechanism with sampling first draws a mask and then runs a kernel `K` on the mask.
Its output distribution is `(bernoulliMask U q).bind K`.

Main results:

* `bernoulliMask_eq_mix`: the mask distribution is the mixture of "unit `u` excluded"
  and "unit `u` included". The other units keep their distribution.
* `Indist.sampled_amplify` and `Indist.sampled_amplify_symm`: amplification by
  sampling for add/remove of one unit. `ε` goes to `log (1 + q (e^ε - 1))` and `δ` to
  `q δ`.
* `Indist.sampled_carrier`: the *carrier bound*. The two data sets differ inside unit
  `u`, and neither of them has `u` empty. Then only `δ` gets the factor `q`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mixing over the same distribution keeps an `(ε, δ)` bound: if `κ m` and `η m` are
`(ε, δ)`-close for each `m`, then `ρ.bind κ` and `ρ.bind η` are `(ε, δ)`-close.
Here `ρ` is a probability measure (for example the distribution of a sampling mask). -/
theorem Indist.approx_bind_congr {A : Type*} [MeasurableSpace A] {ε : ℝ} {δ : ℝ≥0∞}
    (ρ : Measure A) [IsProbabilityMeasure ρ] (κ η : Kernel A Ω)
    (h : ∀ a, Indist (Curve.approx ε δ) (κ a) (η a)) :
    Indist (Curve.approx ε δ) (ρ.bind κ) (ρ.bind η) := by
  intro S hS
  rw [Curve.approx_apply, Measure.bind_apply hS η.aemeasurable,
    Measure.bind_apply hS κ.aemeasurable]
  calc ∫⁻ a, η a S ∂ρ ≤ ∫⁻ a, (ENNReal.ofReal (Real.exp ε) * κ a S + δ) ∂ρ :=
        lintegral_mono fun a => h a hS
    _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ a, κ a S ∂ρ + δ := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ (κ.measurable_coe hS), lintegral_const, measure_univ, mul_one]

/-- A Markov kernel bound on a probability measure gives a probability measure. -/
instance bind_isProbabilityMeasure {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    [IsProbabilityMeasure ρ] (κ : Kernel A Ω) [IsMarkovKernel κ] :
    IsProbabilityMeasure (ρ.bind κ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp

section Mask

variable (U : Type*) [Fintype U] [DecidableEq U]

/-- Independent inclusion of each unit with probability `q`: the product of Bernoulli
distributions on masks `U → Bool`. -/
noncomputable def bernoulliMask (q : ℝ≥0∞) : Measure (U → Bool) :=
  Measure.pi fun _ => mix q (Measure.dirac false) (Measure.dirac true)

instance bernoulliMask_isProbabilityMeasure (q : ℝ≥0∞) [Fact (q ≤ 1)] :
    IsProbabilityMeasure (bernoulliMask U q) := by
  have : IsProbabilityMeasure (mix q (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure q (Fact.out) _ _
  unfold bernoulliMask
  infer_instance

variable {U}

/-- The mask distribution with the bit of unit `u` forced to `b`. -/
noncomputable def bernoulliMaskSet (q : ℝ≥0∞) (u : U) (b : Bool) : Measure (U → Bool) :=
  (bernoulliMask U q).map (fun m => Function.update m u b)

/-- The update map of one coordinate is measurable (the mask space is discrete). -/
private lemma measurable_update_mask (u : U) (b : Bool) :
    Measurable (fun m : U → Bool => Function.update m u b) := .of_discrete

/-- Mass of one bit under the Bernoulli factor. -/
private lemma bern_singleton (q : ℝ≥0∞) (b : Bool) :
    mix q (Measure.dirac false) (Measure.dirac true) {b} = if b then q else 1 - q := by
  cases b <;> simp [mix_apply]

/-- Singleton masses of the mask with the bit of `u` forced to `b`. -/
private lemma bernoulliMaskSet_singleton {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (b : Bool)
    (a : U → Bool) :
    bernoulliMaskSet q u b {a} = if a u = b then
      ∏ i ∈ Finset.univ.erase u, mix q (Measure.dirac false) (Measure.dirac true) {a i}
      else 0 := by
  have : IsProbabilityMeasure (mix q (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure q hq _ _
  unfold bernoulliMaskSet bernoulliMask
  rw [Measure.map_apply (measurable_update_mask u b) (measurableSet_singleton a)]
  split_ifs with hab
  · have hpre : (fun m : U → Bool => Function.update m u b) ⁻¹' {a} =
        Set.univ.pi (fun i => if i = u then Set.univ else {a i}) := by
      ext m
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.update_eq_iff,
        Set.mem_univ_pi]
      constructor
      · rintro ⟨-, h⟩ i
        split_ifs with hi
        · trivial
        · exact h i hi
      · intro h
        refine ⟨hab.symm, fun i hi => ?_⟩
        simpa [hi] using h i
    rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    simp only [ite_true, measure_univ, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  · have hpre : (fun m : U → Bool => Function.update m u b) ⁻¹' {a} = ∅ := by
      ext m
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.update_eq_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h; exact absurd h.symm hab
    rw [hpre, measure_empty]

/-- **Decomposition of the sampler.** The mask distribution is the mixture of
"unit `u` excluded" (weight `1 - q`) and "unit `u` included" (weight `q`). -/
theorem bernoulliMask_eq_mix {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) :
    bernoulliMask U q = mix q (bernoulliMaskSet q u false) (bernoulliMaskSet q u true) := by
  have : IsProbabilityMeasure (mix q (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure q hq _ _
  refine Measure.ext_of_singleton fun a => ?_
  rw [mix_apply, bernoulliMaskSet_singleton hq, bernoulliMaskSet_singleton hq]
  unfold bernoulliMask
  rw [Measure.pi_singleton, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), bern_singleton]
  cases h : a u <;> simp

/-- The decomposition for a mechanism with sampling. -/
theorem bernoulliMask_bind_eq_mix {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (K : Kernel (U → Bool) Ω) :
    (bernoulliMask U q).bind K =
      mix q ((bernoulliMaskSet q u false).bind K) ((bernoulliMaskSet q u true).bind K) := by
  ext S hS
  rw [Measure.bind_apply hS K.aemeasurable, mix_apply, Measure.bind_apply hS K.aemeasurable,
    Measure.bind_apply hS K.aemeasurable]
  conv_lhs => rw [bernoulliMask_eq_mix hq u]
  rw [mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  rfl

/-- A bind over the mask with the bit of `u` forced to `b`, as an integral over the
full mask. -/
private lemma bernoulliMaskSet_bind_apply (q : ℝ≥0∞) (u : U) (b : Bool)
    (K : Kernel (U → Bool) Ω) {S : Set Ω} (hS : MeasurableSet S) :
    (bernoulliMaskSet q u b).bind K S =
      ∫⁻ m, K (Function.update m u b) S ∂(bernoulliMask U q) := by
  rw [Measure.bind_apply hS K.aemeasurable, bernoulliMaskSet,
    lintegral_map (K.measurable_coe hS) (measurable_update_mask u b)]

/-- Two kernels that agree on masks with `m u = b` give the same bind. -/
private lemma bernoulliMaskSet_bind_congr (q : ℝ≥0∞) (u : U) (b : Bool)
    (K K' : Kernel (U → Bool) Ω) (h : ∀ m, m u = b → K m = K' m) :
    (bernoulliMaskSet q u b).bind K = (bernoulliMaskSet q u b).bind K' := by
  ext S hS
  rw [bernoulliMaskSet_bind_apply q u b K hS, bernoulliMaskSet_bind_apply q u b K' hS]
  congr 1; funext m
  rw [h _ (Function.update_self u b m)]

/-- Kernels that are `(ε, δ)`-close on masks with `m u = b` give `(ε, δ)`-close binds. -/
private lemma bernoulliMaskSet_bind_approx {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (b : Bool)
    {ε : ℝ} {δ : ℝ≥0∞} (K K' : Kernel (U → Bool) Ω)
    (h : ∀ m, m u = b → Indist (Curve.approx ε δ) (K m) (K' m)) :
    Indist (Curve.approx ε δ) ((bernoulliMaskSet q u b).bind K)
      ((bernoulliMaskSet q u b).bind K') := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have hf := measurable_update_mask (U := U) u b
  have e : ∀ L : Kernel (U → Bool) Ω,
      (bernoulliMaskSet q u b).bind L = (bernoulliMask U q).bind (L.comap _ hf) := by
    intro L
    ext S hS
    rw [bernoulliMaskSet_bind_apply q u b L hS,
      Measure.bind_apply hS (L.comap _ hf).aemeasurable]
    rfl
  rw [e K, e K']
  exact Indist.approx_bind_congr _ _ _ fun m => by
    simpa [Kernel.comap_apply] using h _ (Function.update_self u b m)

/-- The mixture of a measure with itself. -/
private lemma mix_self {q : ℝ≥0∞} (hq : q ≤ 1) (R : Measure Ω) : mix q R R = R := by
  ext S hS
  rw [mix_apply, ← add_mul, tsub_add_cancel_of_le hq, one_mul]

/-- Mask-set binds of Markov kernels are probability measures. -/
private lemma bernoulliMaskSet_bind_isProb {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (b : Bool)
    (K : Kernel (U → Bool) Ω) [IsMarkovKernel K] :
    IsProbabilityMeasure ((bernoulliMaskSet q u b).bind K) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have : IsProbabilityMeasure (bernoulliMaskSet q u b) := by
    unfold bernoulliMaskSet; infer_instance
  infer_instance

/-- **Amplification by sampling, a real sampler (direction "add the unit").**
`K'` is the mechanism for the data set where unit `u` is empty, so the bit of `u` has
no effect on `K'`. `K` is the mechanism for the data set with unit `u`.
If `u` is excluded, both mechanisms are the same. If `u` is included, `K` is
`(ε, δ)`-bounded by `K'`. Then the sampled mechanisms satisfy the bound with
`ε' = log (1 + q (e^ε - 1))` and `δ' = q δ`. -/
theorem Indist.sampled_amplify {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (u : U) (K K' : Kernel (U → Bool) Ω) [IsMarkovKernel K] [IsMarkovKernel K']
    (hnull : ∀ m, K' (Function.update m u true) = K' (Function.update m u false))
    (hout : ∀ m, m u = false → K m = K' m)
    (hin : ∀ m, m u = true → Indist (Curve.approx ε δ) (K' m) (K m)) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
      ((bernoulliMask U (ENNReal.ofReal q)).bind K')
      ((bernoulliMask U (ENNReal.ofReal q)).bind K) := by
  have hq' : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  -- The two branches of the sampled mechanisms.
  have e0 : (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K =
      (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K' :=
    bernoulliMaskSet_bind_congr _ u false K K' hout
  have e1 : (bernoulliMaskSet (ENNReal.ofReal q) u true).bind K' =
      (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K' := by
    ext S hS
    rw [bernoulliMaskSet_bind_apply _ u true K' hS, bernoulliMaskSet_bind_apply _ u false K' hS]
    simp_rw [hnull]
  have := bernoulliMaskSet_bind_isProb hq' u false K'
  have := bernoulliMaskSet_bind_isProb hq' u true K
  rw [bernoulliMask_bind_eq_mix hq' u K', bernoulliMask_bind_eq_mix hq' u K, e0, e1,
    mix_self hq']
  refine Indist.mix_amplify hε hq0 hq1 ?_
  rw [← e1]
  exact bernoulliMaskSet_bind_approx hq' u true K' K hin

/-- **Amplification by sampling, a real sampler (direction "remove the unit").** -/
theorem Indist.sampled_amplify_symm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (u : U) (K K' : Kernel (U → Bool) Ω) [IsMarkovKernel K] [IsMarkovKernel K']
    (hnull : ∀ m, K' (Function.update m u true) = K' (Function.update m u false))
    (hout : ∀ m, m u = false → K m = K' m)
    (hin : ∀ m, m u = true → Indist (Curve.approx ε δ) (K m) (K' m)) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
      ((bernoulliMask U (ENNReal.ofReal q)).bind K)
      ((bernoulliMask U (ENNReal.ofReal q)).bind K') := by
  have hq' : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  -- The two branches of the sampled mechanisms.
  have e0 : (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K =
      (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K' :=
    bernoulliMaskSet_bind_congr _ u false K K' hout
  have e1 : (bernoulliMaskSet (ENNReal.ofReal q) u true).bind K' =
      (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K' := by
    ext S hS
    rw [bernoulliMaskSet_bind_apply _ u true K' hS, bernoulliMaskSet_bind_apply _ u false K' hS]
    simp_rw [hnull]
  have := bernoulliMaskSet_bind_isProb hq' u false K'
  have := bernoulliMaskSet_bind_isProb hq' u true K
  rw [bernoulliMask_bind_eq_mix hq' u K', bernoulliMask_bind_eq_mix hq' u K, e0, e1,
    mix_self hq']
  refine Indist.mix_amplify_symm hε hq0 hq1 ?_
  rw [← e1]
  exact bernoulliMaskSet_bind_approx hq' u true K K' hin

/-- **Carrier bound, a real sampler.** The two data sets differ only inside unit `u`
(the carrier), and unit `u` is not empty in either of them. If `u` is excluded, both
mechanisms are the same. If `u` is included, they are `(ε, δ)`-close.
Then the sampled mechanisms are `(ε, q δ)`-close: only `δ` gets the factor `q`. -/
theorem Indist.sampled_carrier {q : ℝ} (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (u : U) (K K' : Kernel (U → Bool) Ω) [IsMarkovKernel K] [IsMarkovKernel K']
    (hout : ∀ m, m u = false → K m = K' m)
    (hin : ∀ m, m u = true → Indist (Curve.approx ε δ) (K m) (K' m)) :
    Indist (Curve.approx ε (ENNReal.ofReal q * δ))
      ((bernoulliMask U (ENNReal.ofReal q)).bind K)
      ((bernoulliMask U (ENNReal.ofReal q)).bind K') := by
  have hq' : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  have e0 : (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K =
      (bernoulliMaskSet (ENNReal.ofReal q) u false).bind K' :=
    bernoulliMaskSet_bind_congr _ u false K K' hout
  rw [bernoulliMask_bind_eq_mix hq' u K, bernoulliMask_bind_eq_mix hq' u K', e0]
  exact Indist.mix_common hε (bernoulliMaskSet_bind_approx hq' u true K K' hin) _ _

end Mask

end DPLean
