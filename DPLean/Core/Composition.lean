import DPLean.Core.Noise

/-!
# Adaptive composition

`Composes c₁ c₂ c` is the statement of an adaptive composition law for curves:
a `c₁`-close pair of first outputs, followed by `c₂`-close second outputs that can
depend on the first output, is `c`-close as a pair of joint outputs.

* For `(ε, δ)` curves the law is proved here (`approx_composes`): the `ε` values add
  and the `δ` values add.
* For Gaussian DP the law is `μ = sqrt (μ₁² + μ₂²)` (Dong, Roth and Su). The proof needs
  the Gaussian mechanism in dimension 2, so it is in `Core/GaussianComposition.lean`
  (`gdp_composes`).

A *pipeline* is a list of stages. Each stage is a Markov kernel on a state space that
holds all outputs so far. `runStages_indist` composes the stages for a fixed pair of
data sets. This is "compose for each group first, then take the worst group".
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

universe u v

/-- The adaptive composition law for curves: if the first outputs are `c₁`-close and,
from each first output, the second outputs are `c₂`-close, then the joint outputs are
`c`-close. -/
structure Composes (c₁ c₂ c : Curve) : Prop where
  /-- The law, for all output spaces, first distributions and second-stage kernels. -/
  comp : ∀ {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P Q : Measure Ω₁) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] [IsMarkovKernel η],
    Indist c₁ P Q → (∀ ω, Indist c₂ (κ ω) (η ω)) → Indist c (P ⊗ₘ κ) (Q ⊗ₘ η)

/-- A composition law stays true for a weaker result curve. -/
theorem Composes.mono {c₁ c₂ c c' : Curve} (h : Composes.{u, v} c₁ c₂ c) (hc : c ≤ c') :
    Composes.{u, v} c₁ c₂ c' :=
  ⟨fun P Q _ _ κ η _ _ h₁ h₂ => (h.comp P Q κ η h₁ h₂).mono hc⟩

/-- **Basic adaptive composition for `(ε, δ)`-DP.** The `ε` values add and the `δ`
values add. -/
theorem approx_composes (ε₁ ε₂ : ℝ) (δ₁ δ₂ : ℝ≥0∞) :
    Composes.{u, v} (Curve.approx ε₁ δ₁) (Curve.approx ε₂ δ₂)
      (Curve.approx (ε₁ + ε₂) (δ₁ + δ₂)) := by
  refine ⟨fun {Ω₁ Ω₂} _ _ P Q _ _ κ η _ _ h₁ h₂ => ?_⟩
  intro S hS
  simp only [Curve.approx_apply]
  set e₂ := ENNReal.ofReal (Real.exp ε₂) with he₂
  -- `g ω` is the first-pair section probability; `f ω` is its capped bound.
  set g : Ω₁ → ℝ≥0∞ := fun ω => κ ω (Prod.mk ω ⁻¹' S) with hg_def
  have hg : Measurable g := Kernel.measurable_kernel_prodMk_left hS
  set f : Ω₁ → ℝ≥0∞ := fun ω => min 1 (e₂ * g ω) with hf_def
  have hf : Measurable f := measurable_const.min (hg.const_mul _)
  -- Pointwise: `η ω (S_ω) ≤ min 1 (e₂ g ω) + δ₂`.
  have hpt : ∀ ω, η ω (Prod.mk ω ⁻¹' S) ≤ f ω + δ₂ := by
    intro ω
    have a : η ω (Prod.mk ω ⁻¹' S) ≤ e₂ * g ω + δ₂ := h₂ ω (measurable_prodMk_left hS)
    have b : η ω (Prod.mk ω ⁻¹' S) ≤ 1 := prob_le_one
    rcases le_total 1 (e₂ * g ω) with hc | hc
    · simp only [hf_def, min_eq_left hc]
      exact b.trans le_self_add
    · simpa only [hf_def, min_eq_right hc] using a
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
  calc ∫⁻ ω, η ω (Prod.mk ω ⁻¹' S) ∂Q ≤ ∫⁻ ω, f ω + δ₂ ∂Q := lintegral_mono hpt
    _ = ∫⁻ ω, f ω ∂Q + δ₂ := by rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ ω, f ω ∂P + δ₁) + δ₂ := by
        gcongr
        exact Indist.approx_lintegral_le h₁ hf (fun ω => min_le_left _ _)
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * (e₂ * ∫⁻ ω, g ω ∂P) + δ₁) + δ₂ := by
        gcongr
        rw [← lintegral_const_mul _ hg]
        exact lintegral_mono fun ω => min_le_right _ _
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' S) ∂P + (δ₁ + δ₂) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

/-- Adaptive composition for pure DP. -/
theorem pureDP_composes (ε₁ ε₂ : ℝ) :
    Composes.{u, v} (Curve.pureDP ε₁) (Curve.pureDP ε₂) (Curve.pureDP (ε₁ + ε₂)) := by
  have h := approx_composes.{u, v} ε₁ ε₂ 0 0
  rw [add_zero] at h
  exact h

/-- A composition law also bounds the second output alone, when the first output is
hidden: `P.bind κ` is the distribution of the second output. -/
theorem Composes.bind {c₁ c₂ c : Curve} (h : Composes.{u, v} c₁ c₂ c)
    {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P Q : Measure Ω₁} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ η : Kernel Ω₁ Ω₂} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h₁ : Indist c₁ P Q) (h₂ : ∀ ω, Indist c₂ (κ ω) (η ω)) :
    Indist c (P.bind κ) (Q.bind η) := by
  rw [← Measure.snd_compProd P κ, ← Measure.snd_compProd Q η, Measure.snd, Measure.snd]
  exact (h.comp P Q κ η h₁ h₂).map measurable_snd

/-! ### Composition of two mechanisms -/

section TwoMech

variable {D : Type*} {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Adaptive composition of two mechanisms. The second mechanism sees the data and
the output of the first. The result is the joint distribution of both outputs.
The definition has its usual meaning for probability measures and Markov kernels
(`Composes.dp` requires them). -/
noncomputable def compMech (M₁ : D → Measure Ω₁) (M₂ : D → Kernel Ω₁ Ω₂) (a : D) :
    Measure (Ω₁ × Ω₂) :=
  M₁ a ⊗ₘ M₂ a

/-- A composition law for curves gives the DP guarantee of the composed mechanism. -/
theorem Composes.dp {c₁ c₂ c : Curve} (hc : Composes.{u, v} c₁ c₂ c) {Adj : D → D → Prop}
    {M₁ : D → Measure Ω₁} {M₂ : D → Kernel Ω₁ Ω₂} [∀ a, IsProbabilityMeasure (M₁ a)]
    [∀ a, IsMarkovKernel (M₂ a)] (h₁ : DP Adj c₁ M₁)
    (h₂ : ∀ a b, Adj a b → ∀ ω, Indist c₂ (M₂ a ω) (M₂ b ω)) :
    DP Adj c (compMech M₁ M₂) :=
  fun a b hab => hc.comp (M₁ a) (M₁ b) (M₂ a) (M₂ b) (h₁ hab) (h₂ a b hab)

end TwoMech

/-! ### Pipelines of many stages -/

section Stages

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Run a list of stages from an initial distribution on the state space.
Each stage is a Markov kernel from the state to the new state.

The result is the distribution of the *final state* only. A guarantee for the final
state does not cover an output that a later stage deletes. To cover all released
outputs, the state must hold the transcript: use recording stages (`recordKernel`,
`Stage.record`), which keep the old state and append the new output. -/
noncomputable def runStages (init : Measure Ω) : List (Kernel Ω Ω) → Measure Ω
  | [] => init
  | κ :: κs => runStages (init.bind κ) κs

@[simp] theorem runStages_nil (init : Measure Ω) : runStages init [] = init := rfl

@[simp] theorem runStages_cons (init : Measure Ω) (κ : Kernel Ω Ω) (κs : List (Kernel Ω Ω)) :
    runStages init (κ :: κs) = runStages (init.bind κ) κs := rfl

/-- One stage of a pipeline for a fixed pair of data sets: the kernel `κ` for the
first data set, the kernel `η` for the second, and a parameter `θ` such that the two
kernels are `fam θ`-close from each state. -/
structure Stage (Ω : Type u) [MeasurableSpace Ω] {Θ : Type*} (fam : Θ → Curve) where
  /-- The stage kernel for the first data set. -/
  κ : Kernel Ω Ω
  /-- The stage kernel for the second data set. -/
  η : Kernel Ω Ω
  /-- The privacy parameter of this stage for this pair. -/
  θ : Θ
  [markov_κ : IsMarkovKernel κ]
  [markov_η : IsMarkovKernel η]
  /-- The two kernels are close from each state. -/
  indist : ∀ ω, Indist (fam θ) (κ ω) (η ω)

attribute [instance] Stage.markov_κ Stage.markov_η

/-- **Composition of a pipeline for a fixed pair of data sets.**
Let `fam` be a family of curves with a composition law `op` on its parameters.
If the initial distributions are `fam θ₀`-close and stage `s` is `fam s.θ`-close,
then the final states are close with the folded parameter. -/
theorem runStages_indist {Θ : Type*} {fam : Θ → Curve} {op : Θ → Θ → Θ}
    (hop : ∀ a b, Composes.{u, u} (fam a) (fam b) (fam (op a b)))
    (stages : List (Stage Ω fam)) :
    ∀ {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {θ₀ : Θ},
      Indist (fam θ₀) P Q →
      Indist (fam (stages.foldl (fun acc s => op acc s.θ) θ₀))
        (runStages P (stages.map (·.κ))) (runStages Q (stages.map (·.η))) := by
  induction stages with
  | nil => intro P Q _ _ θ₀ h; simpa using h
  | cons s ss ih =>
    intro P Q _ _ θ₀ h
    simp only [List.foldl_cons, List.map_cons, runStages_cons]
    exact ih ((hop θ₀ s.θ).bind h s.indist)

/-- The `(ε, δ)` family with parameter `(ε, δ)`. -/
noncomputable def approxFam (θ : ℝ × ℝ≥0∞) : Curve := Curve.approx θ.1 θ.2

/-- The fold of the `(ε, δ)` addition law over a list of stages adds the parameters. -/
private theorem foldl_approx_eq (stages : List (Stage Ω approxFam)) (θ₀ : ℝ × ℝ≥0∞) :
    stages.foldl (fun acc s => (acc.1 + s.θ.1, acc.2 + s.θ.2)) θ₀ =
      (θ₀.1 + (stages.map (·.θ.1)).sum, θ₀.2 + (stages.map (·.θ.2)).sum) := by
  induction stages generalizing θ₀ with
  | nil => simp
  | cons s ss ih => simp [ih, add_assoc]

/-- **Composition of an `(ε, δ)` pipeline for a fixed pair of data sets.**
The `ε` values and the `δ` values of the stages add. -/
theorem runStages_indist_approx (stages : List (Stage Ω approxFam))
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε₀ : ℝ} {δ₀ : ℝ≥0∞}
    (h0 : Indist (Curve.approx ε₀ δ₀) P Q) :
    Indist (Curve.approx (ε₀ + (stages.map (·.θ.1)).sum) (δ₀ + (stages.map (·.θ.2)).sum))
      (runStages P (stages.map (·.κ))) (runStages Q (stages.map (·.η))) := by
  have := runStages_indist (fam := approxFam)
    (op := fun a b => (a.1 + b.1, a.2 + b.2))
    (fun a b => approx_composes.{u, u} a.1 b.1 a.2 b.2) stages (θ₀ := (ε₀, δ₀)) h0
  rw [foldl_approx_eq] at this
  exact this

/-! ### Recording stages: the state is the transcript -/

section Record

variable {O : Type u} [MeasurableSpace O]

/-- The recording version of a kernel `κ` from states to outputs: draw a new output
`o` from `κ ω`, then go to the state `append (ω, o)`. With a state that is the list of
all outputs so far, a pipeline of recording stages gives the joint distribution of all
outputs. -/
noncomputable def recordKernel (append : Ω × O → Ω) (κ : Kernel Ω O) : Kernel Ω Ω :=
  (Kernel.id ×ₖ κ).map append

/-- The recording kernel at state `ω` is the image of `κ ω` under `o ↦ append (ω, o)`. -/
theorem recordKernel_apply {append : Ω × O → Ω} (happ : Measurable append) (κ : Kernel Ω O)
    [IsSFiniteKernel κ] (ω : Ω) :
    recordKernel append κ ω = (κ ω).map (fun o => append (ω, o)) := by
  rw [recordKernel, Kernel.map_apply _ happ, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map happ measurable_prodMk_left]
  rfl

/-- The recording version of a Markov kernel is a Markov kernel. -/
theorem recordKernel_isMarkovKernel {append : Ω × O → Ω} (happ : Measurable append)
    (κ : Kernel Ω O) [IsMarkovKernel κ] : IsMarkovKernel (recordKernel append κ) := by
  unfold recordKernel
  exact Kernel.IsMarkovKernel.map _ happ

/-- Recording keeps the curve: if `κ ω` and `η ω` are `c`-close, the recording kernels
are `c`-close at `ω`. -/
theorem recordKernel_indist {append : Ω × O → Ω} (happ : Measurable append) {c : Curve}
    {κ η : Kernel Ω O} [IsSFiniteKernel κ] [IsSFiniteKernel η] {ω : Ω}
    (h : Indist c (κ ω) (η ω)) :
    Indist c (recordKernel append κ ω) (recordKernel append η ω) := by
  rw [recordKernel_apply happ, recordKernel_apply happ]
  exact h.map (happ.comp measurable_prodMk_left)

/-- A recording stage of a pipeline. The guarantee of a pipeline of recording stages
covers the full transcript. -/
noncomputable def Stage.record {Θ : Type*} {fam : Θ → Curve} {append : Ω × O → Ω}
    (happ : Measurable append) (κ η : Kernel Ω O) [IsMarkovKernel κ] [IsMarkovKernel η] (θ : Θ)
    (h : ∀ ω, Indist (fam θ) (κ ω) (η ω)) : Stage Ω fam :=
  { κ := recordKernel append κ
    η := recordKernel append η
    θ := θ
    markov_κ := recordKernel_isMarkovKernel happ κ
    markov_η := recordKernel_isMarkovKernel happ η
    indist := fun _ => recordKernel_indist happ (h _) }

end Record

end Stages

end DPLean
