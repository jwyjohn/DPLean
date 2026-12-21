import DPLean.PostTraining.Pipeline
import DPLean.Core.ApproxTight

/-!
# Post-training DP: the sharp `δ` for pipelines

`pipeline_touched` in `Pipeline.lean` adds the `δ` values of the stages that a group
touches. This file uses the sharp composition law (`approx_composes_sharp` in
`Core/ApproxTight.lean`) instead.

* `pipeline_touched_sharp`: the same hypotheses as `pipeline_touched`. The `ε` is the sum
  over the touched stages, and the `δ` is `1 - ∏ (1 - δ_s)` over the touched stages.
* `pipeline_touched_sharp_le`: this `δ` is at most the `δ` of `pipeline_touched`.
* `revealPipeline_both_iff`: a two-stage pipeline on two Boolean records. Stage `s`
  shows record `s` with probability `δ_s`. For the group of both records and `ε ≥ 0`, the pipeline is
  `(ε, δ)`-DP if and only if `1 - (1 - δ₁) * (1 - δ₂) ≤ δ`. So the `δ` of
  `pipeline_touched_sharp` is reached, and the sum `δ₁ + δ₂` is not the best value.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.PostTraining

universe u

variable {ι : Type*} {U : Type*} {α : ι → Type*} {Ω : Type u} [MeasurableSpace Ω] {Θ : Type*}

/-- The bind of a probability measure with a Markov kernel is a probability measure. -/
private theorem bind_isProb' (P : Measure Ω) [IsProbabilityMeasure P] (κ : Kernel Ω Ω)
    [IsMarkovKernel κ] : IsProbabilityMeasure (P.bind κ) :=
  ⟨by rw [Measure.bind_apply .univ κ.aemeasurable]; simp⟩

open Classical in
private theorem touchedStages_cons' (G : Grouping ι U) (u : U) (s : DataStage α Ω Θ)
    (l : List (DataStage α Ω Θ)) :
    touchedStages G u (s :: l) =
      if Touches G u s then s :: touchedStages G u l else touchedStages G u l := by
  unfold touchedStages
  by_cases h : Touches G u s <;> simp [h]

/-- Generalised form of `pipeline_touched_sharp`, with any close start measures. -/
private theorem pipeline_touched_sharp_aux (G : Grouping ι U) (r : RecRel α) (u : U)
    {D D' : ∀ i, α i} (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    ∀ (l : List (DataStage α Ω (ℝ × ℝ≥0∞))),
    (∀ s ∈ l, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω)) →
    ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε₀ : ℝ)
      (δ₀ : ℝ≥0∞), Indist (Curve.approx ε₀ δ₀) P Q →
    Indist (Curve.approx (ε₀ + ((touchedStages G u l).map (·.θ.1)).sum)
        (1 - (1 - δ₀) * ((touchedStages G u l).map fun s => 1 - s.θ.2).prod))
      (runStages P (l.map fun s => s.kernel D)) (runStages Q (l.map fun s => s.kernel D')) := by
  intro l
  induction l with
  | nil =>
    intro _ P Q _ _ ε₀ δ₀ h
    simp only [touchedStages, List.filter_nil, List.map_nil, List.sum_nil, add_zero,
      List.prod_nil, mul_one, runStages_nil]
    -- the truncated value `1 - (1 - δ₀)` is `δ₀` for `δ₀ ≤ 1`, and `1` otherwise
    by_cases hδ : δ₀ ≤ 1
    · rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top hδ]
    · rw [tsub_eq_zero_of_le (not_le.1 hδ).le, tsub_zero]
      exact fun _ _ => prob_le_one.trans le_add_self
  | cons s l ih =>
    intro hst P Q _ _ ε₀ δ₀ h
    have hl : ∀ t ∈ l, ∀ D D', G.Adj r D D' → ∀ ω,
        Indist (Curve.approx t.θ.1 t.θ.2) (t.kernel D ω) (t.kernel D' ω) :=
      fun t ht => hst t (List.mem_cons_of_mem _ ht)
    have := bind_isProb' P (s.kernel D)
    have := bind_isProb' Q (s.kernel D')
    simp only [List.map_cons, runStages_cons]
    rw [touchedStages_cons']
    by_cases hT : Touches G u s
    · -- a touched stage: the sharp law
      simp only [hT, ↓reduceIte, List.map_cons, List.sum_cons, List.prod_cons]
      have h1 := (approx_composes_sharp.{u, u} ε₀ s.θ.1 δ₀ s.θ.2).bind h
        (hst s List.mem_cons_self D D' ⟨u, hr, hD⟩)
      have := ih hl _ _ _ _ h1
      rwa [one_sub_one_sub_sharp, add_assoc] at this
    · -- a stage that the group does not touch is the same for `D` and `D'`
      simp only [hT, ↓reduceIte]
      have hk := kernel_eq_of_not_touches G u s hT hD
      have h1 := (approx_composes.{u, u} ε₀ 0 δ₀ 0).bind h
        (κ := s.kernel D) (η := s.kernel D') fun ω => by
          rw [hk, Curve.approx_zero_zero]; exact Indist.refl _
      rw [add_zero, add_zero] at h1
      exact ih hl _ _ _ _ h1

/-- **A group pays only for the stages that it touches, sharp `δ`.** Take the
hypotheses of `pipeline_touched`. For two data sets that differ in group `u`, the final
states are `(ε, δ)`-close with `ε = Σ ε_s` and `δ = 1 - ∏ (1 - δ_s)`. The sum and the
product are over the stages that `u` touches. -/
theorem pipeline_touched_sharp (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞)))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] (u : U) {D D' : ∀ i, α i}
    (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    Indist
      (Curve.approx (((touchedStages G u stages).map (·.θ.1)).sum)
        (1 - ((touchedStages G u stages).map fun s => 1 - s.θ.2).prod))
      (runPipeline P stages D) (runPipeline P stages D') := by
  have h0 : Indist (Curve.approx 0 0) P P := by
    rw [Curve.approx_zero_zero]; exact Indist.refl P
  have := pipeline_touched_sharp_aux G r u hr hD stages hstage P P 0 0 h0
  simpa [runPipeline] using this

/-- **The sharp `δ` is at most the sum.** The `δ` of `pipeline_touched_sharp` is at most
the `δ` of `pipeline_touched`. -/
theorem pipeline_touched_sharp_le (G : Grouping ι U) (u : U)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) :
    1 - ((touchedStages G u stages).map fun s => 1 - s.θ.2).prod ≤
      ((touchedStages G u stages).map (·.θ.2)).sum := by
  have := one_sub_mul_prod_le_add_sum 0 ((touchedStages G u stages).map (·.θ.2))
  rwa [List.map_map, tsub_zero, one_mul, zero_add] at this

/-! ### The sharp `δ` is reached -/

/-- The state of the two-stage witness: the outputs of the two stages. Each output is
`(shown, bit)`, as in `revealMeasure`. -/
abbrev RevealState := (Bool × Bool) × (Bool × Bool)

/-- Stage 1: with probability `δ₁` it shows record `0`, otherwise the null output. The
result is the first component of the state. The stage reads only record `0`. -/
noncomputable def revealStageFst {δ₁ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) :
    DataStage (fun _ : Fin 2 => Bool) RevealState (ℝ × ℝ≥0∞) where
  reads := {0}
  kernel D := Kernel.ofFunOfCountable fun ω => (revealMeasure δ₁ (D 0)).map fun o => (o, ω.2)
  markov D := ⟨fun ω => by
    have := revealMeasure_isProb h₁ (D 0)
    simp only [Kernel.ofFunOfCountable, Kernel.coe_mk]
    infer_instance⟩
  readsOnly D D' h := by simp only; rw [h 0 rfl]
  θ := (0, δ₁)

/-- Stage 2: with probability `δ₂` it shows record `1`, otherwise the null output. The
result is the second component of the state. The stage reads only record `1`. -/
noncomputable def revealStageSnd {δ₂ : ℝ≥0∞} (h₂ : δ₂ ≤ 1) :
    DataStage (fun _ : Fin 2 => Bool) RevealState (ℝ × ℝ≥0∞) where
  reads := {1}
  kernel D := Kernel.ofFunOfCountable fun ω => (revealMeasure δ₂ (D 1)).map fun o => (ω.1, o)
  markov D := ⟨fun ω => by
    have := revealMeasure_isProb h₂ (D 1)
    simp only [Kernel.ofFunOfCountable, Kernel.coe_mk]
    infer_instance⟩
  readsOnly D D' h := by simp only; rw [h 1 rfl]
  θ := (0, δ₂)

/-- The start state: nothing shown. -/
def revealStart : RevealState := ((false, false), (false, false))

/-- The final state of the two stages is the product of the two stage outputs. -/
theorem revealPipeline_eq {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) (D : Fin 2 → Bool) :
    runPipeline (Measure.dirac revealStart) [revealStageFst h₁, revealStageSnd h₂] D =
      (revealMeasure δ₁ (D 0)).prod (revealMeasure δ₂ (D 1)) := by
  rw [Measure.ext_iff_singleton]
  rintro ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
  simp only [runPipeline, List.map_cons, List.map_nil, runStages_cons, runStages_nil]
  rw [Measure.dirac_bind (Kernel.measurable _), Measure.bind_apply (measurableSet_singleton _)
    (Kernel.aemeasurable _)]
  simp only [revealStageFst, revealStageSnd, Kernel.ofFunOfCountable, Kernel.coe_mk]
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  have hpt : ∀ a' : Bool × Bool, ((revealMeasure δ₂ (D 1)).map fun b' => (a', b')) {(a, b)} =
      ({a} : Set (Bool × Bool)).indicator (fun _ => revealMeasure δ₂ (D 1) {b}) a' := by
    intro a'
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    by_cases h : a' = a
    · subst h; simp [Set.preimage]
    · simp [h, Set.preimage]
  simp only [hpt]
  rw [lintegral_indicator_const (measurableSet_singleton _), mul_comm]

/-- Each of the two stages is `(0, δ_s)`-DP for each grouping, from each state. This is
the stage hypothesis of `pipeline_touched_sharp`. -/
theorem revealStages_dp {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) {U : Type*}
    (G : Grouping (Fin 2) U) :
    ∀ s ∈ [revealStageFst h₁, revealStageSnd h₂], ∀ D D',
      G.Adj (RecRel.replace (α := fun _ : Fin 2 => Bool)) D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω) := by
  intro s hs D D' _ ω
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [revealStageFst, Kernel.ofFunOfCountable, Kernel.coe_mk]
    exact (revealMeasure_indist _ _ _).map (measurable_of_countable _)
  · simp only [revealStageSnd, Kernel.ofFunOfCountable, Kernel.coe_mk]
    exact (revealMeasure_indist _ _ _).map (measurable_of_countable _)

/-- The values of `pipeline_touched_sharp` for the group of both records: the `ε` sum is
`0` and the `δ` is `1 - (1 - δ₁) * (1 - δ₂)`. (The `δ` of `pipeline_touched` is
`δ₁ + δ₂`.) -/
theorem revealPipeline_touched {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) :
    ((touchedStages (Grouping.ofFun fun _ : Fin 2 => ()) ()
        [revealStageFst h₁, revealStageSnd h₂]).map (·.θ.1)).sum = 0 ∧
      1 - ((touchedStages (Grouping.ofFun fun _ : Fin 2 => ()) ()
        [revealStageFst h₁, revealStageSnd h₂]).map fun s => 1 - s.θ.2).prod =
        1 - (1 - δ₁) * (1 - δ₂) ∧
      ((touchedStages (Grouping.ofFun fun _ : Fin 2 => ()) ()
        [revealStageFst h₁, revealStageSnd h₂]).map (·.θ.2)).sum = δ₁ + δ₂ := by
  simp [touchedStages, Touches, revealStageFst, revealStageSnd, Grouping.ofFun]

/-- **Lower bound.** If the two-stage pipeline is `(ε, δ)`-DP for the group of both
records (replace adjacency), then `1 - (1 - δ₁) * (1 - δ₂) ≤ δ`. This holds for every
`ε`. -/
theorem revealPipeline_both_lower {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) (ε : ℝ)
    (δ : ℝ≥0∞)
    (h : DP ((Grouping.ofFun fun _ : Fin 2 => ()).Adj (RecRel.replace (α := fun _ : Fin 2 => Bool)))
      (Curve.approx ε δ)
      (runPipeline (Measure.dirac revealStart) [revealStageFst h₁, revealStageSnd h₂])) :
    1 - (1 - δ₁) * (1 - δ₂) ≤ δ := by
  have hadj : (Grouping.ofFun fun _ : Fin 2 => ()).Adj
      (RecRel.replace (α := fun _ : Fin 2 => Bool)) (fun _ => false) (fun _ => true) :=
    ⟨(), fun _ => trivial, fun i hi => (hi rfl).elim⟩
  -- the event: record value `true` is shown in at least one stage
  have hS := h hadj ((Set.toFinite (notShown ×ˢ notShown)ᶜ).measurableSet)
  rw [revealPipeline_eq, revealPipeline_eq, Curve.approx_apply,
    revealMeasure_prod_shown h₁ h₂, revealMeasure_prod_shown h₁ h₂] at hS
  simpa using hS

/-- **The sharp `δ` is exact for this pipeline.** Let `δ₁, δ₂ ≤ 1` and `0 ≤ ε`. The
two-stage pipeline (stage `s` shows record `s` with probability `δ_s`) is `(ε, δ)`-DP for
the group of both records if and only if `1 - (1 - δ₁) * (1 - δ₂) ≤ δ`. The upper bound
is `pipeline_touched_sharp`. -/
theorem revealPipeline_both_iff {δ₁ δ₂ : ℝ≥0∞} (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) (δ : ℝ≥0∞) :
    DP ((Grouping.ofFun fun _ : Fin 2 => ()).Adj (RecRel.replace (α := fun _ : Fin 2 => Bool)))
        (Curve.approx ε δ)
        (runPipeline (Measure.dirac revealStart) [revealStageFst h₁, revealStageSnd h₂]) ↔
      1 - (1 - δ₁) * (1 - δ₂) ≤ δ := by
  refine ⟨revealPipeline_both_lower h₁ h₂ ε δ, fun h => ?_⟩
  rintro D D' ⟨⟨⟩, hr, hD⟩
  have := pipeline_touched_sharp _ _ _ (revealStages_dp h₁ h₂ _)
    (Measure.dirac revealStart) () hr hD
  rw [(revealPipeline_touched h₁ h₂).1, (revealPipeline_touched h₁ h₂).2.1] at this
  exact this.mono (Curve.approx_mono hε h)

end DPLean.PostTraining
