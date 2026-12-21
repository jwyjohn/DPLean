import DPLean.Core.Composition

/-!
# The sharp composition law for `(ε, δ)`-DP

`approx_composes` in `Composition.lean` adds the `δ` values. The sum is not the best
value. This file proves the sharp law and shows that it is the best one.

* `approx_composes_sharp`: the `ε` values add, and the `δ` value is
  `1 - (1 - δ₁) * (1 - δ₂)`. This needs no hypothesis on the `δ` values. (The subtraction
  in `ℝ≥0∞` is truncated. If a `δ` is above `1`, the value is `1`.)
* `sharp_delta_le_add`: the new `δ` is at most `δ₁ + δ₂`, so the new law implies the old
  one. `sharp_delta_eq`: for `δ₁, δ₂ ≤ 1` the new `δ` is `(1 - δ₂) * δ₁ + δ₂`.
* `approx_composes_sharp_tight`: a concrete pair of first outputs and second-stage kernels
  on `Bool × Bool` (`revealMeasure`) where the joint outputs are `(ε, δ)`-close only if
  `1 - (1 - δ₁) * (1 - δ₂) ≤ δ`, for every `ε`. Each stage shows a secret bit with
  probability `δ_i`.
* `approx_composes_sharp_iff`: for `ε₁, ε₂ ≥ 0` and `δ₁, δ₂ ≤ 1`, a composition law with the
  result curve `(ε₁ + ε₂, δ)` holds if and only if `1 - (1 - δ₁) * (1 - δ₂) ≤ δ`.
* `runStages_indist_approx_sharp`: the sharp law for pipelines,
  `δ = 1 - (1 - δ₀) * ∏ (1 - δ_s)`, and `one_sub_mul_prod_le_add_sum`: this `δ` is at most
  `δ₀ + Σ δ_s`.

The proof of the main inequality follows a review note (`delta_bound`): the bound
`(1 - δ₂) * δ₁ + δ₂` for `δ₂ ≤ 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

universe u v

/-! ### Arithmetic of the sharp `δ` -/

/-- For `δ₁, δ₂ ≤ 1` the sharp `δ` is `(1 - δ₂) * δ₁ + δ₂`. -/
theorem sharp_delta_eq {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) :
    1 - (1 - δ₁) * (1 - δ₂) = (1 - δ₂) * δ₁ + δ₂ := by
  have hfin : (1 - δ₁) * (1 - δ₂) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (ENNReal.sub_ne_top ENNReal.one_ne_top)
  refine ENNReal.sub_eq_of_eq_add hfin ?_
  calc (1 : ℝ≥0∞) = (1 - δ₂) * ((1 - δ₁) + δ₁) + δ₂ := by
        rw [tsub_add_cancel_of_le h₁, mul_one, tsub_add_cancel_of_le h₂]
    _ = (1 - δ₂) * δ₁ + δ₂ + (1 - δ₁) * (1 - δ₂) := by ring

/-- The truncated value: if `δ₁` or `δ₂` is at least `1`, the sharp `δ` is `1`. -/
private theorem sharp_delta_eq_one {δ₁ δ₂ : ℝ≥0∞} (h : ¬ (δ₁ ≤ 1 ∧ δ₂ ≤ 1)) :
    1 - (1 - δ₁) * (1 - δ₂) = 1 := by
  rcases not_and_or.1 h with h | h
  · rw [tsub_eq_zero_of_le (not_le.1 h).le, zero_mul, tsub_zero]
  · rw [tsub_eq_zero_of_le (not_le.1 h).le, mul_zero, tsub_zero]

/-- The sharp `δ` is at most `1`. -/
theorem sharp_delta_le_one (δ₁ δ₂ : ℝ≥0∞) : 1 - (1 - δ₁) * (1 - δ₂) ≤ 1 := tsub_le_self

/-- **The sharp `δ` is at most the sum.** So `approx_composes_sharp` implies
`approx_composes`. -/
theorem sharp_delta_le_add (δ₁ δ₂ : ℝ≥0∞) : 1 - (1 - δ₁) * (1 - δ₂) ≤ δ₁ + δ₂ := by
  by_cases h : δ₁ ≤ 1 ∧ δ₂ ≤ 1
  · rw [sharp_delta_eq h.1 h.2]
    gcongr
    calc (1 - δ₂) * δ₁ ≤ 1 * δ₁ := by gcongr; exact tsub_le_self
      _ = δ₁ := one_mul _
  · rw [sharp_delta_eq_one h]
    rcases not_and_or.1 h with h | h
    · exact (not_le.1 h).le.trans le_self_add
    · exact (not_le.1 h).le.trans le_add_self

/-! ### The sharp composition law -/

/-- The `(ε, 1)` curve holds for each pair of probability measures. -/
private theorem indist_approx_one {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P Q : Measure Ω)
    [IsProbabilityMeasure Q] : Indist (Curve.approx ε 1) P Q :=
  fun _ _ => prob_le_one.trans le_add_self

/-- A bounded function: the `(ε, δ)` bound for integrals, scaled by the bound `b`. -/
private theorem bounded_integral {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {ε : ℝ} {δ b : ℝ≥0∞} (h : Indist (Curve.approx ε δ) P Q) (hb : b ≠ ⊤)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (hf' : ∀ x, f x ≤ b) :
    ∫⁻ x, f x ∂Q ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ x, f x ∂P + b * δ := by
  by_cases h0 : b = 0
  · have hzero : f = fun _ => 0 := funext fun x => le_zero_iff.mp (h0 ▸ hf' x)
    simp [hzero]
  have h1 : ∀ x, b⁻¹ * f x ≤ 1 := fun x =>
    (mul_le_mul_right (hf' x) b⁻¹).trans_eq (ENNReal.inv_mul_cancel h0 hb)
  have hint := h.approx_lintegral_le (hf.const_mul b⁻¹) h1
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hf] at hint
  have he := mul_le_mul_right hint b
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hb, one_mul, mul_add, mul_left_comm b,
    ← mul_assoc b, ENNReal.mul_inv_cancel h0 hb, one_mul] at he
  exact he

/-- The main inequality, for `δ₂ ≤ 1`: the `δ` is `(1 - δ₂) * δ₁ + δ₂`. The second stage
adds `δ₂`; the first stage pays `δ₁` only on the part `1 - δ₂` of the second
probability that the second curve does not cover. -/
private theorem approx_composes_aux (ε₁ ε₂ : ℝ) (δ₁ δ₂ : ℝ≥0∞) (hδ : δ₂ ≤ 1) :
    Composes.{u, v} (Curve.approx ε₁ δ₁) (Curve.approx ε₂ δ₂)
      (Curve.approx (ε₁ + ε₂) ((1 - δ₂) * δ₁ + δ₂)) := by
  refine ⟨fun {Ω₁ Ω₂} _ _ P Q _ _ κ η _ _ h₁ h₂ => ?_⟩
  intro S hS
  set g : Ω₁ → ℝ≥0∞ := fun ω => κ ω (Prod.mk ω ⁻¹' S)
  have hg : Measurable g := Kernel.measurable_kernel_prodMk_left hS
  let e := ENNReal.ofReal (Real.exp ε₂)
  -- `f ω` is the second-stage bound without `δ₂`, capped at `1 - δ₂`
  let f : Ω₁ → ℝ≥0∞ := fun ω => min (1 - δ₂) (e * g ω)
  have hf : Measurable f := measurable_const.min (hg.const_mul _)
  have hpt : ∀ ω, η ω (Prod.mk ω ⁻¹' S) ≤ f ω + δ₂ := by
    intro ω
    unfold f
    rw [← min_add_add_right, tsub_add_cancel_of_le hδ]
    exact le_min prob_le_one (h₂ ω (measurable_prodMk_left hS))
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS, Curve.approx_apply]
  have hfin : 1 - δ₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  calc
    _ ≤ ∫⁻ ω, f ω + δ₂ ∂Q := lintegral_mono hpt
    _ = ∫⁻ ω, f ω ∂Q + δ₂ := by rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ ω, f ω ∂P + (1 - δ₂) * δ₁) + δ₂ :=
      add_le_add (bounded_integral h₁ hfin hf fun _ => min_le_left _ _) le_rfl
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * (e * ∫⁻ ω, g ω ∂P) + (1 - δ₂) * δ₁) + δ₂ := by
      gcongr
      rw [← lintegral_const_mul _ hg]
      exact lintegral_mono fun _ => min_le_right _ _
    _ = _ := by
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, add_assoc]

/-- **Sharp adaptive composition for `(ε, δ)`-DP.** The `ε` values add, and the `δ`
value is `1 - (1 - δ₁) * (1 - δ₂)`. There is no hypothesis on the `δ` values: if one of
them is above `1`, the result `δ` is `1` and the claim holds for all probability
measures. -/
theorem approx_composes_sharp (ε₁ ε₂ : ℝ) (δ₁ δ₂ : ℝ≥0∞) :
    Composes.{u, v} (Curve.approx ε₁ δ₁) (Curve.approx ε₂ δ₂)
      (Curve.approx (ε₁ + ε₂) (1 - (1 - δ₁) * (1 - δ₂))) := by
  by_cases h : δ₁ ≤ 1 ∧ δ₂ ≤ 1
  · rw [sharp_delta_eq h.1 h.2]
    exact approx_composes_aux ε₁ ε₂ δ₁ δ₂ h.2
  · rw [sharp_delta_eq_one h]
    exact ⟨fun P Q _ _ κ η _ _ _ _ => indist_approx_one _ _ _⟩

/-! ### The sharp law is the best one -/

/-- The output of one stage of the witness: with probability `δ` the stage shows the
secret bit `b` (output `(true, b)`), otherwise it shows the null output
`(false, false)`. The first component says whether the bit is shown. -/
noncomputable def revealMeasure (δ : ℝ≥0∞) (b : Bool) : Measure (Bool × Bool) :=
  δ • Measure.dirac (true, b) + (1 - δ) • Measure.dirac (false, false)

/-- For `δ ≤ 1`, `revealMeasure δ b` is a probability measure. -/
theorem revealMeasure_isProb {δ : ℝ≥0∞} (h : δ ≤ 1) (b : Bool) :
    IsProbabilityMeasure (revealMeasure δ b) :=
  ⟨by simp [revealMeasure, add_tsub_cancel_of_le h]⟩

/-- **One stage is `(0, δ)`-close**, for each two secret bits. -/
theorem revealMeasure_indist (δ : ℝ≥0∞) (b b' : Bool) :
    Indist (Curve.approx 0 δ) (revealMeasure δ b) (revealMeasure δ b') := by
  intro S hS
  simp only [revealMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Curve.approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  calc δ * Measure.dirac (true, b') S + (1 - δ) * Measure.dirac (false, false) S
      ≤ δ * 1 + (1 - δ) * Measure.dirac (false, false) S := by gcongr; exact prob_le_one
    _ ≤ δ * Measure.dirac (true, b) S + (1 - δ) * Measure.dirac (false, false) S + δ := by
      rw [mul_one, add_comm]; gcongr; exact le_add_self

/-- The event "the secret bit `true` is not shown". -/
def notShown : Set (Bool × Bool) := {(true, true)}ᶜ

/-- The probability that the bit `true` is not shown: `1` if the secret bit is `false`,
and `1 - δ` if the secret bit is `true`. -/
theorem revealMeasure_notShown {δ : ℝ≥0∞} (h : δ ≤ 1) (b : Bool) :
    revealMeasure δ b notShown = if b then 1 - δ else 1 := by
  cases b <;> simp [revealMeasure, notShown, add_tsub_cancel_of_le h]

/-- The probability that a pair of stages shows the bit `true` in at least one stage. -/
theorem revealMeasure_prod_shown {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) (b₁ b₂ : Bool) :
    ((revealMeasure δ₁ b₁).prod (revealMeasure δ₂ b₂)) (notShown ×ˢ notShown)ᶜ =
      1 - (if b₁ then 1 - δ₁ else 1) * (if b₂ then 1 - δ₂ else 1) := by
  have := revealMeasure_isProb h₁ b₁
  have := revealMeasure_isProb h₂ b₂
  rw [measure_compl ((Set.toFinite _).measurableSet) (measure_ne_top _ _), measure_univ,
    Measure.prod_prod, revealMeasure_notShown h₁, revealMeasure_notShown h₂]

/-- **The sharp `δ` is reached.** Let `δ₁, δ₂ ≤ 1`. There are probability measures
`P, Q` on `Bool × Bool` and Markov kernels `κ, η` with these properties: `P` and `Q` are
`(0, δ₁)`-close, `κ ω` and `η ω` are `(0, δ₂)`-close for each `ω`, and if the joint
outputs `P ⊗ₘ κ` and `Q ⊗ₘ η` are `(ε, δ)`-close for some `ε`, then
`1 - (1 - δ₁) * (1 - δ₂) ≤ δ`. Stage `i` shows its secret bit with probability `δ_i`.
The secret bit is `true` under `Q`, `η` and `false` under `P`, `κ`. So the event "a
stage shows the bit `true`" has probability `1 - (1 - δ₁) (1 - δ₂)` under `Q ⊗ₘ η` and
probability 0 under `P ⊗ₘ κ`. -/
theorem approx_composes_sharp_tight {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) :
    ∃ (P Q : Measure (Bool × Bool)) (κ η : Kernel (Bool × Bool) (Bool × Bool)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsMarkovKernel κ ∧
      IsMarkovKernel η ∧ Indist (Curve.approx 0 δ₁) P Q ∧
      (∀ ω, Indist (Curve.approx 0 δ₂) (κ ω) (η ω)) ∧
      ∀ (ε : ℝ) (δ : ℝ≥0∞), Indist (Curve.approx ε δ) (P ⊗ₘ κ) (Q ⊗ₘ η) →
        1 - (1 - δ₁) * (1 - δ₂) ≤ δ := by
  have := revealMeasure_isProb h₁ false
  have := revealMeasure_isProb h₁ true
  have := revealMeasure_isProb h₂ false
  have := revealMeasure_isProb h₂ true
  refine ⟨revealMeasure δ₁ false, revealMeasure δ₁ true,
    Kernel.const _ (revealMeasure δ₂ false), Kernel.const _ (revealMeasure δ₂ true),
    inferInstance, inferInstance, inferInstance, inferInstance,
    revealMeasure_indist δ₁ false true, fun ω => ?_, fun ε δ h => ?_⟩
  · simpa only [Kernel.const_apply] using revealMeasure_indist δ₂ false true
  · have hS := h ((Set.toFinite (notShown ×ˢ notShown)ᶜ).measurableSet)
    rw [Measure.compProd_const, Measure.compProd_const, Curve.approx_apply,
      revealMeasure_prod_shown h₁ h₂, revealMeasure_prod_shown h₁ h₂] at hS
    simpa using hS

/-- **The stage guarantees hold for all `ε₁, ε₂ ≥ 0`.** With the data of
`approx_composes_sharp_tight`, the first outputs are `(ε₁, δ₁)`-close and the second
outputs are `(ε₂, δ₂)`-close. So no composition law with the result curve `(ε, δ)` and
`δ < 1 - (1 - δ₁) * (1 - δ₂)` exists, for any `ε`. -/
theorem approx_composes_sharp_optimal {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) (ε : ℝ) (δ : ℝ≥0∞)
    (h : Composes.{0, 0} (Curve.approx ε₁ δ₁) (Curve.approx ε₂ δ₂) (Curve.approx ε δ)) :
    1 - (1 - δ₁) * (1 - δ₂) ≤ δ := by
  obtain ⟨P, Q, κ, η, _, _, _, _, hPQ, hκη, hlow⟩ := approx_composes_sharp_tight h₁ h₂
  exact hlow ε δ (h.comp P Q κ η (hPQ.mono (Curve.approx_mono hε₁ le_rfl))
    fun ω => (hκη ω).mono (Curve.approx_mono hε₂ le_rfl))

/-- **Equivalence.** For `ε₁, ε₂ ≥ 0` and `δ₁, δ₂ ≤ 1`, the composition law with the
result curve `(ε₁ + ε₂, δ)` holds (for output types in `Type`) if and only if
`1 - (1 - δ₁) * (1 - δ₂) ≤ δ`. -/
theorem approx_composes_sharp_iff {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) (δ : ℝ≥0∞) :
    Composes.{0, 0} (Curve.approx ε₁ δ₁) (Curve.approx ε₂ δ₂) (Curve.approx (ε₁ + ε₂) δ) ↔
      1 - (1 - δ₁) * (1 - δ₂) ≤ δ :=
  ⟨approx_composes_sharp_optimal hε₁ hε₂ h₁ h₂ _ δ, fun h =>
    (approx_composes_sharp ε₁ ε₂ δ₁ δ₂).mono (Curve.approx_mono le_rfl h)⟩

/-! ### Pipelines -/

section Stages

variable {Ω : Type u} [MeasurableSpace Ω]

/-- One step of the product form of the sharp `δ`:
`1 - (1 - (1 - (1 - a) * (1 - b))) * c = 1 - (1 - a) * ((1 - b) * c)`. -/
theorem one_sub_one_sub_sharp (a b c : ℝ≥0∞) :
    1 - (1 - (1 - (1 - a) * (1 - b))) * c = 1 - (1 - a) * ((1 - b) * c) := by
  have hle : (1 - a) * (1 - b) ≤ 1 :=
    (mul_le_mul' tsub_le_self tsub_le_self).trans_eq (one_mul 1)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle, mul_assoc]

/-- The fold of the sharp law over a list of stages, from a start value `δ₀ ≤ 1`. -/
private theorem foldl_approx_sharp_eq (stages : List (Stage Ω approxFam)) (θ₀ : ℝ × ℝ≥0∞)
    (hθ₀ : θ₀.2 ≤ 1) :
    stages.foldl (fun acc s => (acc.1 + s.θ.1, 1 - (1 - acc.2) * (1 - s.θ.2))) θ₀ =
      (θ₀.1 + (stages.map (·.θ.1)).sum,
        1 - (1 - θ₀.2) * (stages.map (fun s => 1 - s.θ.2)).prod) := by
  induction stages generalizing θ₀ with
  | nil => simp [ENNReal.sub_sub_cancel ENNReal.one_ne_top hθ₀]
  | cons s ss ih =>
    rw [List.foldl_cons, ih _ (sharp_delta_le_one _ _)]
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_assoc,
      one_sub_one_sub_sharp]

/-- **Sharp composition of an `(ε, δ)` pipeline for a fixed pair of data sets.** The `ε`
values add. The `δ` value is `1 - (1 - δ₀) * ∏ (1 - δ_s)`. There is no hypothesis on the
`δ` values. -/
theorem runStages_indist_approx_sharp (stages : List (Stage Ω approxFam))
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε₀ : ℝ} {δ₀ : ℝ≥0∞}
    (h0 : Indist (Curve.approx ε₀ δ₀) P Q) :
    Indist (Curve.approx (ε₀ + (stages.map (·.θ.1)).sum)
        (1 - (1 - δ₀) * (stages.map (fun s => 1 - s.θ.2)).prod))
      (runStages P (stages.map (·.κ))) (runStages Q (stages.map (·.η))) := by
  -- start from the truncated value `1 - (1 - δ₀) ≤ 1`
  have h0' : Indist (Curve.approx ε₀ (1 - (1 - δ₀))) P Q := by
    by_cases hδ : δ₀ ≤ 1
    · rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top hδ]
    · rw [tsub_eq_zero_of_le (not_le.1 hδ).le, tsub_zero]
      exact indist_approx_one _ _ _
  have := runStages_indist (fam := approxFam)
    (op := fun a b => (a.1 + b.1, 1 - (1 - a.2) * (1 - b.2)))
    (fun a b => approx_composes_sharp.{u, u} a.1 b.1 a.2 b.2) stages
    (θ₀ := (ε₀, 1 - (1 - δ₀))) h0'
  rw [foldl_approx_sharp_eq _ _ tsub_le_self,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top tsub_le_self] at this
  exact this

end Stages

/-- **The sharp pipeline `δ` is at most the sum.** For each list of stage values `δ_s`,
`1 - (1 - δ₀) * ∏ (1 - δ_s) ≤ δ₀ + Σ δ_s`. -/
theorem one_sub_mul_prod_le_add_sum (δ₀ : ℝ≥0∞) (l : List ℝ≥0∞) :
    1 - (1 - δ₀) * (l.map (fun d => 1 - d)).prod ≤ δ₀ + l.sum := by
  induction l generalizing δ₀ with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, List.sum_nil, add_zero]
    exact tsub_tsub_le
  | cons d l ih =>
    have h := ih (1 - (1 - δ₀) * (1 - d))
    rw [show (1 - (1 - (1 - (1 - δ₀) * (1 - d))) * (l.map (fun d => 1 - d)).prod) =
        1 - (1 - δ₀) * ((1 - d) * (l.map (fun d => 1 - d)).prod) from
        one_sub_one_sub_sharp _ _ _] at h
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc _ ≤ _ := h
      _ ≤ (δ₀ + d) + l.sum := by gcongr; exact sharp_delta_le_add δ₀ d
      _ = _ := by rw [add_assoc]

/-- The pipeline `δ` of `runStages_indist_approx_sharp` is at most the `δ` of
`runStages_indist_approx`. -/
theorem runStages_sharp_delta_le {Ω : Type u} [MeasurableSpace Ω]
    (stages : List (Stage Ω approxFam)) (δ₀ : ℝ≥0∞) :
    1 - (1 - δ₀) * (stages.map (fun s => 1 - s.θ.2)).prod ≤
      δ₀ + (stages.map (·.θ.2)).sum := by
  have := one_sub_mul_prod_le_add_sum δ₀ (stages.map (·.θ.2))
  rwa [List.map_map] at this

end DPLean
