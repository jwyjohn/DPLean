import DPLean.Core.GaussianComposition
import DPLean.Core.Dispatch

/-!
# Post-training DP: pipelines with several stages

Source: the survey `dp-posttraining-survey` (pipelines: SFT, reward model, RLHF, DPO;
gaps on cross-stage accounting).

A post-training pipeline has several stages. Each stage reads a part of the records
and changes the state (the model). A stage can use the state of the stages before it,
so the pipeline is adaptive.

For record-level privacy with disjoint parts, one record is in one stage only. For a
group (a patient, an annotator) the records can be in several stages.

* `pipeline_touched`: the group pays only for the stages that it touches.
* `pipeline_uniform`: with equal stages, the cost is `τ` times one stage, where `τ` is
  the number of touched stages.
* `pipeline_aligned`: if each group touches at most one stage, the pipeline has the
  cost of one stage (parallel composition for groups).
* `pipeline_touched_gdp`: the same for Gaussian DP (by the GDP composition theorem).
* `rlhf_two_stage`: reward model and policy. One noise budget, two groupings, two
  different guarantees.

The result is a guarantee for the final state (the released model).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.PostTraining

universe u

/-- One stage of a pipeline. The stage reads only the records in `reads`. For the data
set `D` and the state `ω`, it gives the distribution `kernel D ω` of the next state.
`θ` is the privacy parameter of the stage. -/
structure DataStage {ι : Type*} (α : ι → Type*) (Ω : Type u) [MeasurableSpace Ω]
    (Θ : Type*) where
  /-- The records that the stage reads. -/
  reads : Set ι
  /-- The stage: data set and state give the distribution of the next state. -/
  kernel : (∀ i, α i) → Kernel Ω Ω
  [markov : ∀ D, IsMarkovKernel (kernel D)]
  /-- The stage reads only the records in `reads`. -/
  readsOnly : ReadsOnly reads kernel
  /-- The privacy parameter of the stage. -/
  θ : Θ

attribute [instance] DataStage.markov

variable {ι : Type*} {U : Type*} {α : ι → Type*} {Ω : Type u} [MeasurableSpace Ω] {Θ : Type*}

/-- The final state of the pipeline for the data set `D`, from the first state `P`. -/
noncomputable def runPipeline (P : Measure Ω) (stages : List (DataStage α Ω Θ))
    (D : ∀ i, α i) : Measure Ω :=
  runStages P (stages.map fun s => s.kernel D)

/-- Group `u` touches the stage `s`: the stage reads a record of the group. -/
def Touches (G : Grouping ι U) (u : U) (s : DataStage α Ω Θ) : Prop :=
  ∃ i ∈ s.reads, G.mem i u

/-- A stage that reads no private record (a public-data stage) touches no group. -/
theorem not_touches_of_reads_empty (G : Grouping ι U) (u : U) (s : DataStage α Ω Θ)
    (h : s.reads = ∅) : ¬ Touches G u s := by
  rintro ⟨i, hi, -⟩
  rw [h] at hi
  exact hi

/-- If group `u` does not touch the stage, the stage is the same for two data sets
that agree outside the group. -/
theorem kernel_eq_of_not_touches (G : Grouping ι U) (u : U) (s : DataStage α Ω Θ)
    (h : ¬ Touches G u s) {D D' : ∀ i, α i} (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    s.kernel D = s.kernel D' :=
  s.readsOnly D D' fun i hi => hD i fun hm => h ⟨i, hi, hm⟩

open Classical in
/-- The stages that group `u` touches. -/
noncomputable def touchedStages (G : Grouping ι U) (u : U) (stages : List (DataStage α Ω Θ)) :
    List (DataStage α Ω Θ) :=
  stages.filter fun s => decide (Touches G u s)

/-- The bind of a probability measure with a Markov kernel is a probability measure. -/
private theorem bind_isProb (P : Measure Ω) [IsProbabilityMeasure P] (κ : Kernel Ω Ω)
    [IsMarkovKernel κ] : IsProbabilityMeasure (P.bind κ) :=
  ⟨by rw [Measure.bind_apply .univ κ.aemeasurable]; simp⟩

open Classical in
private theorem touchedStages_cons (G : Grouping ι U) (u : U) (s : DataStage α Ω Θ)
    (l : List (DataStage α Ω Θ)) :
    touchedStages G u (s :: l) =
      if Touches G u s then s :: touchedStages G u l else touchedStages G u l := by
  unfold touchedStages
  by_cases h : Touches G u s <;> simp [h]

section Approx

/-- Generalised form of `pipeline_touched`, with any close start measures. -/
private theorem pipeline_touched_aux (G : Grouping ι U) (r : RecRel α) (u : U)
    {D D' : ∀ i, α i} (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    ∀ (l : List (DataStage α Ω (ℝ × ℝ≥0∞))),
    (∀ s ∈ l, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω)) →
    ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε₀ : ℝ)
      (δ₀ : ℝ≥0∞), Indist (Curve.approx ε₀ δ₀) P Q →
    Indist (Curve.approx (ε₀ + ((touchedStages G u l).map (·.θ.1)).sum)
        (δ₀ + ((touchedStages G u l).map (·.θ.2)).sum))
      (runStages P (l.map fun s => s.kernel D)) (runStages Q (l.map fun s => s.kernel D')) := by
  intro l
  induction l with
  | nil => intro _ P Q _ _ ε₀ δ₀ h; simpa [touchedStages] using h
  | cons s l ih =>
    intro hst P Q _ _ ε₀ δ₀ h
    have hl : ∀ t ∈ l, ∀ D D', G.Adj r D D' → ∀ ω,
        Indist (Curve.approx t.θ.1 t.θ.2) (t.kernel D ω) (t.kernel D' ω) :=
      fun t ht => hst t (List.mem_cons_of_mem _ ht)
    have := bind_isProb P (s.kernel D)
    have := bind_isProb Q (s.kernel D')
    simp only [List.map_cons, runStages_cons]
    rw [touchedStages_cons]
    by_cases hT : Touches G u s
    · simp only [hT, ↓reduceIte]
      have h1 := (approx_composes.{u, u} ε₀ s.θ.1 δ₀ s.θ.2).bind h
        (hst s List.mem_cons_self D D' ⟨u, hr, hD⟩)
      have := ih hl _ _ _ _ h1
      simpa [add_assoc] using this
    · simp only [hT, ↓reduceIte]
      have hk := kernel_eq_of_not_touches G u s hT hD
      have h1 := (approx_composes.{u, u} ε₀ 0 δ₀ 0).bind h
        (κ := s.kernel D) (η := s.kernel D') fun ω => by
          rw [hk, Curve.approx_zero_zero]; exact Indist.refl _
      rw [add_zero, add_zero] at h1
      exact ih hl _ _ _ _ h1

/-- **A group pays only for the stages that it touches.** Each stage is
`(ε_s, δ_s)`-DP for the grouping, from each state. For two data sets that differ in
group `u`, the final states are `(Σ ε_s, Σ δ_s)`-close, where the sums are over the
stages that `u` touches.

The stage hypothesis is uniform: it holds for each pair of adjacent data sets and from
each state. A guarantee that holds only on average over the states is not sufficient.
The conclusion is for the final state. For a guarantee on all released states, use
stages that keep the transcript (`Stage.record`). -/
theorem pipeline_touched (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞)))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] (u : U) {D D' : ∀ i, α i}
    (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    Indist
      (Curve.approx (((touchedStages G u stages).map (·.θ.1)).sum)
        (((touchedStages G u stages).map (·.θ.2)).sum))
      (runPipeline P stages D) (runPipeline P stages D') := by
  have h0 : Indist (Curve.approx 0 0) P P := by
    rw [Curve.approx_zero_zero]; exact Indist.refl P
  have := pipeline_touched_aux G r u hr hD stages hstage P P 0 0 h0
  simpa [runPipeline] using this

/-- The touched stages are stages of the pipeline. -/
private theorem mem_of_mem_touchedStages {G : Grouping ι U} {u : U}
    {l : List (DataStage α Ω Θ)} {s : DataStage α Ω Θ} (h : s ∈ touchedStages G u l) :
    s ∈ l := by
  classical
  unfold touchedStages at h
  exact (List.mem_filter.1 h).1

/-- A sum of a constant over a list is the length times the constant. -/
private theorem sum_map_eq_of_forall {β M : Type*} [AddCommMonoid M] (f : β → M) (c : M)
    (l : List β) (h : ∀ x ∈ l, f x = c) : (l.map f).sum = l.length • c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, succ_nsmul']

/-- **Equal stages.** If each stage is `(ε, δ)`-DP and group `u` touches at most `τ`
stages, the final states are `(τ ε, τ δ)`-close. -/
theorem pipeline_uniform (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (hθ : ∀ s ∈ stages, s.θ = (ε, δ))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx ε δ) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] (u : U) {τ : ℕ}
    (hτ : (touchedStages G u stages).length ≤ τ) {D D' : ∀ i, α i}
    (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    Indist (Curve.approx (τ * ε) (τ * δ)) (runPipeline P stages D)
      (runPipeline P stages D') := by
  have hst : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω) := by
    intro s hs; rw [hθ s hs]; exact hstage s hs
  refine (pipeline_touched G r stages hst P u hr hD).mono (Curve.approx_mono ?_ ?_)
  · rw [sum_map_eq_of_forall _ ε _ fun s hs => by rw [hθ s (mem_of_mem_touchedStages hs)],
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hτ) hε
  · rw [sum_map_eq_of_forall _ δ _ fun s hs => by rw [hθ s (mem_of_mem_touchedStages hs)],
      nsmul_eq_mul]
    gcongr

/-- **Stage spread.** If each group touches at most `τ` stages, the pipeline is
`(τ ε, τ δ)`-DP for the grouping. -/
theorem pipeline_dp (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (hθ : ∀ s ∈ stages, s.θ = (ε, δ))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx ε δ) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : ℕ}
    (hτ : ∀ u, (touchedStages G u stages).length ≤ τ) :
    DP (G.Adj r) (Curve.approx (τ * ε) (τ * δ)) (runPipeline P stages) := by
  rintro D D' ⟨u, hr, hD⟩
  exact pipeline_uniform G r stages hε hθ hstage P u (hτ u) hr hD

/-- **Parallel composition for groups.** If each group touches at most one stage (the
split of the records into stages is aligned with the grouping), the pipeline is
`(ε, δ)`-DP for the grouping: the cost of one stage. -/
theorem pipeline_aligned (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (hθ : ∀ s ∈ stages, s.θ = (ε, δ))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx ε δ) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hτ : ∀ u, (touchedStages G u stages).length ≤ 1) :
    DP (G.Adj r) (Curve.approx ε δ) (runPipeline P stages) := by
  have := pipeline_dp G r stages hε hθ hstage P hτ
  simpa only [Nat.cast_one, one_mul] using this

/-- **Reward model and policy (RLHF), two groupings.** The reward-model stage `rm` is
`(ε₁, δ₁)`-DP and the policy stage `pol` is `(ε₂, δ₂)`-DP, for both groupings.
No group of `G₁` (for example the annotators) has a record in the policy stage.
Then the final policy is `(ε₁, δ₁)`-DP for `G₁` and `(ε₁ + ε₂, δ₁ + δ₂)`-DP for `G₂`
(for example the patients, who have records in both stages).

The two conclusions are upper bounds. If the policy stage reads private records, the
hypothesis `hfree` needs records that are in no group of `G₁`. A mechanism with two
different *exact* costs for two units is `two_units_exact` in `Coverage.lean`. -/
theorem rlhf_two_stage {U₁ U₂ : Type*} (G₁ : Grouping ι U₁) (G₂ : Grouping ι U₂) (r : RecRel α)
    (rm pol : DataStage α Ω (ℝ × ℝ≥0∞)) (h1 : 0 ≤ rm.θ.1) (h2 : 0 ≤ pol.θ.1)
    (hrm₁ : ∀ D D', G₁.Adj r D D' → ∀ ω,
      Indist (Curve.approx rm.θ.1 rm.θ.2) (rm.kernel D ω) (rm.kernel D' ω))
    (hrm₂ : ∀ D D', G₂.Adj r D D' → ∀ ω,
      Indist (Curve.approx rm.θ.1 rm.θ.2) (rm.kernel D ω) (rm.kernel D' ω))
    (hpol₂ : ∀ D D', G₂.Adj r D D' → ∀ ω,
      Indist (Curve.approx pol.θ.1 pol.θ.2) (pol.kernel D ω) (pol.kernel D' ω))
    (hfree : ∀ u, ¬ Touches G₁ u pol)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G₁.Adj r) (Curve.approx rm.θ.1 rm.θ.2) (runPipeline P [rm, pol]) ∧
      DP (G₂.Adj r) (Curve.approx (rm.θ.1 + pol.θ.1) (rm.θ.2 + pol.θ.2))
        (runPipeline P [rm, pol]) := by
  constructor
  · rintro D D' ⟨u, hr, hD⟩
    have hst : ∀ s ∈ [rm, pol], ∀ D D', G₁.Adj r D D' → ∀ ω,
        Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω) := by
      intro s hs E E' hE ω
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hrm₁ E E' hE ω
      · obtain ⟨v, -, hEv⟩ := hE
        rw [kernel_eq_of_not_touches G₁ v s (hfree v) hEv]
        exact (Indist.refl _).mono
          (Curve.approx_zero_zero ▸ Curve.approx_mono h2 zero_le)
    refine (pipeline_touched G₁ r [rm, pol] hst P u hr hD).mono ?_
    rw [touchedStages_cons, touchedStages_cons]
    simp only [hfree u, ↓reduceIte]
    split_ifs
    · simp [touchedStages]
    · simpa [touchedStages] using Curve.approx_mono h1 zero_le
  · rintro D D' ⟨u, hr, hD⟩
    have hst : ∀ s ∈ [rm, pol], ∀ D D', G₂.Adj r D D' → ∀ ω,
        Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω) := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hrm₂
      · exact hpol₂
    refine (pipeline_touched G₂ r [rm, pol] hst P u hr hD).mono ?_
    rw [touchedStages_cons, touchedStages_cons]
    split_ifs <;> simp only [touchedStages, List.filter_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    · exact le_rfl
    · exact Curve.approx_mono (by linarith) le_self_add
    · exact Curve.approx_mono (by linarith) le_add_self
    · exact Curve.approx_mono (by linarith) zero_le

end Approx

section GDP

/-- Generalised form of `pipeline_touched_gdp`, with any close start measures. -/
private theorem pipeline_touched_gdp_aux (G : Grouping ι U)
    (r : RecRel α) (u : U) {D D' : ∀ i, α i} (hr : ∀ i, r i (D i) (D' i))
    (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    ∀ (l : List (DataStage α Ω ℝ≥0)),
    (∀ s ∈ l, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.gdp s.θ) (s.kernel D ω) (s.kernel D' ω)) →
    ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (μ₀ : ℝ),
      0 ≤ μ₀ → Indist (Curve.gdp μ₀) P Q →
    Indist (Curve.gdp (Real.sqrt (μ₀ ^ 2 +
        ((touchedStages G u l).map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum)))
      (runStages P (l.map fun s => s.kernel D)) (runStages Q (l.map fun s => s.kernel D')) := by
  intro l
  induction l with
  | nil =>
    intro _ P Q _ _ μ₀ hμ h
    simpa [touchedStages, Real.sqrt_sq hμ] using h
  | cons s l ih =>
    intro hst P Q _ _ μ₀ hμ h
    have hl : ∀ t ∈ l, ∀ D D', G.Adj r D D' → ∀ ω,
        Indist (Curve.gdp t.θ) (t.kernel D ω) (t.kernel D' ω) :=
      fun t ht => hst t (List.mem_cons_of_mem _ ht)
    have := bind_isProb P (s.kernel D)
    have := bind_isProb Q (s.kernel D')
    simp only [List.map_cons, runStages_cons]
    rw [touchedStages_cons]
    by_cases hT : Touches G u s
    · simp only [hT, ↓reduceIte, List.map_cons, List.sum_cons]
      have h1 := (gdp_composes.{u, u} μ₀ s.θ).bind h (hst s List.mem_cons_self D D' ⟨u, hr, hD⟩)
      have := ih hl _ _ _ (Real.sqrt_nonneg _) h1
      rwa [Real.sq_sqrt (by positivity), add_assoc] at this
    · simp only [hT, ↓reduceIte]
      have hk := kernel_eq_of_not_touches G u s hT hD
      have h1 := (gdp_composes.{u, u} μ₀ 0).bind h
        (κ := s.kernel D) (η := s.kernel D') fun ω => by
          rw [hk]; exact (Indist.refl _).mono Curve.one_le_gdp_zero
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hμ] at h1
      exact ih hl _ _ _ hμ h1

/-- **A group pays only for the stages that it touches, Gaussian DP.** The final states are `μ`-GDP close with `μ² = Σ μ_s²`, where the sum
is over the stages that group `u` touches. -/
theorem pipeline_touched_gdp (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω ℝ≥0))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.gdp s.θ) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] (u : U) {D D' : ∀ i, α i}
    (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    Indist
      (Curve.gdp (Real.sqrt (((touchedStages G u stages).map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum)))
      (runPipeline P stages D) (runPipeline P stages D') := by
  have h0 : Indist (Curve.gdp 0) P P := (Indist.refl P).mono Curve.one_le_gdp_zero
  have := pipeline_touched_gdp_aux G r u hr hD stages hstage P P 0 le_rfl h0
  simpa [runPipeline] using this

/-- **Equal stages, Gaussian DP.** If each stage is `μ`-GDP and each group touches at
most `τ` stages, the pipeline is `(sqrt τ · μ)`-GDP for the grouping. -/
theorem pipeline_dp_gdp (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω ℝ≥0)) {μ : ℝ≥0} (hθ : ∀ s ∈ stages, s.θ = μ)
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.gdp μ) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : ℕ}
    (hτ : ∀ u, (touchedStages G u stages).length ≤ τ) :
    DP (G.Adj r) (Curve.gdp (Real.sqrt τ * μ)) (runPipeline P stages) := by
  rintro D D' ⟨u, hr, hD⟩
  have hst : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.gdp s.θ) (s.kernel D ω) (s.kernel D' ω) := by
    intro s hs; rw [hθ s hs]; exact hstage s hs
  refine (pipeline_touched_gdp G r stages hst P u hr hD).mono (Curve.gdp_mono ?_)
  rw [sum_map_eq_of_forall _ ((μ : ℝ) ^ 2) _
      fun s hs => by rw [hθ s (mem_of_mem_touchedStages hs)], nsmul_eq_mul,
    show Real.sqrt τ * μ = Real.sqrt (τ * (μ : ℝ) ^ 2) by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg μ)]]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hτ u) (by positivity))

end GDP

end DPLean.PostTraining
