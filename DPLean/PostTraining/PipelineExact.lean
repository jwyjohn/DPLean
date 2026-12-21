import DPLean.PostTraining.Tight2
import DPLean.PostTraining.PipelineSharp
import DPLean.Paper.Result2Transcript
import DPLean.Paper.Result1Tight

/-!
# Post-training DP: the touched-stage bounds are reached, for any number of stages

`pipeline_touched`, `pipeline_touched_gdp` and `pipeline_touched_sharp` show that a group
pays at most for the pipeline stages that it touches. `Tight.lean`, `Tight2.lean` and
`PipelineSharp.lean` give two-stage pipelines that reach these bounds. This file gives
three witness pipelines with any number `n` of stages that reach them, for each group `R`
of records. So the three general bounds cannot be made smaller, for any number of stages.

The statements are about these three witness pipelines. A pipeline in which stage `s`
reads only record `s` can cost a group less than the bound (for example, a constant
stage, or a later stage that discards an earlier output). The witnesses write independent
outputs into separate coordinates of the state, and the final state keeps all of them.

The setting: there are `n` records, and each record is one bit (`D : Fin n → Bool`). The
state is a function on `Fin n`. Stage `s` reads only record `s` and writes into the
coordinate `s` of the state. The pipeline is the list of the `n` stages in order. The
group is a set `R : Finset (Fin n)`: the single group of the grouping
`Grouping.ofSets fun i => {_u : Unit | i ∈ R}`. The adjacency is replace adjacency.

* `runStages_coordStep_dirac`: if stage `t` writes an independent sample of `ν t` into the
  coordinate `t`, the final state of the `n` stages has the product law `Measure.pi ν`.
* `touchedStages_coord_sum`, `touchedStages_coord_prod`: the group `R` touches exactly the
  stages `s ∈ R`.
* **Gaussian DP** (`pipelineN_gdp_exact`, `pipelineN_gdp_exact_of_nonneg`). Stage `s` writes
  `N(μ s · bit, 1)` with `μ s ≥ 0`. The pipeline is `μ'`-GDP for the group `R` if and only
  if `sqrt (Σ_{s ∈ R} (μ s)²) ≤ μ'`. The first theorem needs `0 < Σ_{s ∈ R} (μ s)²` and
  allows each real `μ'`. The second one needs `0 ≤ μ'` and allows each `R`. (One of the
  two conditions is needed: for `n = 0` the final law is a point mass, and it satisfies
  the event form of GDP for negative `μ'` too.)
* **Pure DP** (`pipelineN_pure_exact`). Stage `s` writes the randomized response
  `rr (ε s)` of record `s`, with `ε s ≥ 0`. The pipeline is `ε'`-pure DP for the group `R`
  if and only if `Σ_{s ∈ R} ε s ≤ ε'`.
* **`(ε, δ)`-DP with disclosure** (`pipelineN_reveal_exact`). Stage `s` shows record `s`
  with probability `δ s ≤ 1`. For `ε' ≥ 0` the pipeline is `(ε', δ')`-DP for the group `R`
  if and only if `1 - ∏_{s ∈ R} (1 - δ s) ≤ δ'`.

So in each of these three witness pipelines the group pays exactly for the stages in `R`,
no more and no less, and the stages outside `R` cost the group nothing.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.PostTraining

universe u

/-! ### Coordinate stages and their product law -/

/-- The coordinate step: from the state `ω`, draw `y ~ ν` and write it into the coordinate
`t` (the new state is `Function.update ω t y`). -/
noncomputable def coordStep {n : ℕ} {X : Type*} [MeasurableSpace X] (t : Fin n)
    (ν : Measure X) : Kernel (Fin n → X) (Fin n → X) :=
  (Kernel.id ×ₖ Kernel.const (Fin n → X) ν).map fun p => Function.update p.1 t p.2

/-- The coordinate step at the state `ω` is the image of `ν` under `Function.update ω t`. -/
theorem coordStep_apply {n : ℕ} {X : Type*} [MeasurableSpace X] (t : Fin n)
    (ν : Measure X) [SFinite ν] (ω : Fin n → X) :
    coordStep t ν ω = ν.map (Function.update ω t) := by
  rw [coordStep, Kernel.map_apply _ measurable_update', Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_update'
    measurable_prodMk_left]
  rfl

/-- For a probability measure `ν`, the coordinate step is a Markov kernel. -/
instance coordStep_isMarkov {n : ℕ} {X : Type*} [MeasurableSpace X] (t : Fin n)
    (ν : Measure X) [IsProbabilityMeasure ν] : IsMarkovKernel (coordStep t ν) := by
  unfold coordStep
  exact Kernel.IsMarkovKernel.map _ measurable_update'

/-- A point mass on `Fin n → X` is the product of the point masses of its coordinates. -/
theorem dirac_eq_pi {n : ℕ} {X : Type*} [MeasurableSpace X] (x : Fin n → X) :
    Measure.dirac x = Measure.pi fun i => Measure.dirac (x i) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [fun i => Measure.dirac_apply' (x i) (hs i)]
  by_cases h : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h]
    rw [Set.mem_univ_pi] at h
    simp [Set.indicator_of_mem (h _)]
  · rw [Set.indicator_of_notMem h]
    rw [Set.mem_univ_pi] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])).symm

/-- A choice between two probability measures is a probability measure. -/
private instance ite_isProb {X : Type*} [MeasurableSpace X] (p : Prop) [Decidable p]
    (a b : Measure X)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] :
    IsProbabilityMeasure (if p then a else b) := by
  split_ifs <;> infer_instance

/-- One coordinate step on a product law replaces the factor `t` by `ν`. -/
theorem pi_bind_coordStep {n : ℕ} {X : Type*} [MeasurableSpace X] (μs : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (μs i)] (t : Fin n) (ν : Measure X) [IsProbabilityMeasure ν] :
    (Measure.pi μs).bind (coordStep t ν) =
      Measure.pi fun i => if i = t then ν else μs i := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (Kernel.aemeasurable _)]
  have hpt : ∀ ω : Fin n → X, coordStep t ν ω (Set.univ.pi s) =
      (Set.univ.pi (Function.update s t Set.univ)).indicator (fun _ => ν (s t)) ω := by
    intro ω
    rw [coordStep_apply, Measure.map_apply (measurable_update ω) (MeasurableSet.univ_pi hs)]
    by_cases h : ω ∈ Set.univ.pi (Function.update s t Set.univ)
    · rw [Set.indicator_of_mem h]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi] at h ⊢
      constructor
      · intro hy; simpa using hy t
      · intro hy i
        by_cases hi : i = t
        · subst hi; simpa using hy
        · have := h i
          rw [Function.update_of_ne hi] at this
          rwa [Function.update_of_ne hi]
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_univ_pi, not_forall] at h
      obtain ⟨i, hi⟩ := h
      have hit : i ≠ t := by rintro rfl; simp at hi
      rw [Function.update_of_ne hit] at hi
      apply measure_mono_null _ (measure_empty (μ := ν))
      intro y hy
      simp only [Set.mem_preimage, Set.mem_univ_pi] at hy
      have := hy i
      rw [Function.update_of_ne hit] at this
      exact hi this
  simp only [hpt]
  rw [lintegral_indicator_const (MeasurableSet.univ_pi fun i => by
      by_cases hi : i = t
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact hs i),
    Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hit : i ≠ t := Finset.ne_of_mem_erase hi
  simp [hit]

/-- The coordinate steps of the list `l`, from a product law, replace the factors of the
coordinates in `l`. -/
theorem runStages_coordStep_pi {n : ℕ} {X : Type*} [MeasurableSpace X] (ν : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (l : List (Fin n)) :
    ∀ (μs : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μs i)],
    runStages (Measure.pi μs) (l.map fun t => coordStep t (ν t)) =
      Measure.pi fun i => if i ∈ l then ν i else μs i := by
  induction l with
  | nil => intro μs _; simp
  | cons t l ih =>
    intro μs _
    rw [List.map_cons, runStages_cons, pi_bind_coordStep, ih]
    congr 1
    funext i
    by_cases hi : i ∈ l
    · simp [hi]
    · by_cases hit : i = t
      · subst hit; simp
      · simp [hi, hit]

/-- **The product law.** Stage `t` writes an independent sample of `ν t` into the coordinate
`t`. From each first state `x`, the final state of the `n` stages (in the order
`0, …, n - 1`) has the law `Measure.pi ν`. -/
theorem runStages_coordStep_dirac {n : ℕ} {X : Type*} [MeasurableSpace X]
    (ν : Fin n → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (x : Fin n → X) :
    runStages (Measure.dirac x) ((List.finRange n).map fun t => coordStep t (ν t)) =
      Measure.pi ν := by
  rw [dirac_eq_pi, runStages_coordStep_pi]
  simp


/-! ### The stages that a group touches -/

/-- The sum over a filtered list is the sum with the value `0` outside the filter. -/
private theorem list_sum_map_filter {β M : Type*} [AddCommMonoid M] (p : β → Bool)
    (f : β → M)
    (l : List β) : ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]

/-- The product over a filtered list is the product with the value `1` outside the
filter. -/
private theorem list_prod_map_filter {β M : Type*} [CommMonoid M] (p : β → Bool) (f : β → M)
    (l : List β) : ((l.filter p).map f).prod = (l.map fun x => if p x then f x else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]


/-- If stage `s` reads only record `s`, the group `R` touches exactly the stages `s ∈ R`. -/
theorem touchedStages_coord {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {Θ : Type*}
    (R : Finset (Fin n)) (st : Fin n → DataStage (fun _ : Fin n => Bool) Ω Θ)
    (hr : ∀ s, (st s).reads = {s}) :
    touchedStages (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}) ()
        ((List.finRange n).map st) =
      ((List.finRange n).filter fun s => decide (s ∈ R)).map st := by
  classical
  unfold touchedStages
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro s _
  simp [Touches, hr]

/-- A sum over the stages that the group `R` touches is the sum over `s ∈ R`. -/
theorem touchedStages_coord_sum {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {Θ : Type*}
    {M : Type*} [AddCommMonoid M] (R : Finset (Fin n))
    (st : Fin n → DataStage (fun _ : Fin n => Bool) Ω Θ) (hr : ∀ s, (st s).reads = {s})
    (f : DataStage (fun _ : Fin n => Bool) Ω Θ → M) :
    ((touchedStages (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}) ()
        ((List.finRange n).map st)).map f).sum = ∑ s ∈ R, f (st s) := by
  rw [touchedStages_coord R st hr, List.map_map, list_sum_map_filter, ← Fin.sum_univ_def]
  simp

/-- A product over the stages that the group `R` touches is the product over `s ∈ R`. -/
theorem touchedStages_coord_prod {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {Θ : Type*}
    {M : Type*} [CommMonoid M] (R : Finset (Fin n))
    (st : Fin n → DataStage (fun _ : Fin n => Bool) Ω Θ) (hr : ∀ s, (st s).reads = {s})
    (f : DataStage (fun _ : Fin n => Bool) Ω Θ → M) :
    ((touchedStages (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}) ()
        ((List.finRange n).map st)).map f).prod = ∏ s ∈ R, f (st s) := by
  rw [touchedStages_coord R st hr, List.map_map, list_prod_map_filter, ← Fin.prod_univ_def]
  simp

/-! ### Pure DP: randomized response in each stage -/

/-- Stage `s` of the pure-DP pipeline: randomized response with `ε s` on record `s`. The
result is written into the coordinate `s` of the state. The stage reads only record `s`. -/
noncomputable def rrStageN {n : ℕ} (ε : Fin n → ℝ) (s : Fin n) :
    DataStage (fun _ : Fin n => Bool) (Fin n → Bool) (ℝ × ℝ≥0∞) where
  reads := {s}
  kernel D := coordStep s (rr (ε s) (D s))
  readsOnly D D' h := by simp only; rw [h s rfl]
  θ := (ε s, 0)

/-- The pure-DP pipeline: the `n` randomized-response stages in order. -/
noncomputable def rrPipelineN {n : ℕ} (ε : Fin n → ℝ) :
    List (DataStage (fun _ : Fin n => Bool) (Fin n → Bool) (ℝ × ℝ≥0∞)) :=
  (List.finRange n).map (rrStageN ε)

/-- From the first state "all false", the final state of the pure-DP pipeline is the
product of independent randomized responses (`rrProd`). -/
theorem rrPipelineN_eq {n : ℕ} (ε : Fin n → ℝ) (D : Fin n → Bool) :
    runPipeline (Measure.dirac fun _ => false) (rrPipelineN ε) D = DPLean.Paper.rrProd ε D := by
  simp only [runPipeline, rrPipelineN, List.map_map]
  exact runStages_coordStep_dirac (fun t => rr (ε t) (D t)) _

/-- Each stage `s` is `(ε s, 0)`-DP for each grouping, from each state. This is the stage
hypothesis of `pipeline_touched`. -/
theorem rrStagesN_dp {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ s, 0 ≤ ε s) {U : Type*}
    (G : Grouping (Fin n) U) :
    ∀ s ∈ rrPipelineN ε, ∀ D D',
      G.Adj (RecRel.replace (α := fun _ : Fin n => Bool)) D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω) := by
  intro s hs D D' _ ω
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
  simp only [rrStageN, coordStep_apply]
  exact (rr_indist (hε t) _ _).map (measurable_update ω)

/-- The sums of `pipeline_touched` for the group `R`: the `ε` sum is `Σ_{s ∈ R} ε s` and the
`δ` sum is `0`. -/
theorem rrPipelineN_touched {n : ℕ} (ε : Fin n → ℝ) (R : Finset (Fin n)) :
    ((touchedStages (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}) ()
        (rrPipelineN ε)).map (·.θ.1)).sum = ∑ s ∈ R, ε s ∧
      ((touchedStages (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}) ()
        (rrPipelineN ε)).map (·.θ.2)).sum = 0 := by
  refine ⟨?_, ?_⟩
  · exact touchedStages_coord_sum R (rrStageN ε) (fun _ => rfl) _
  · rw [rrPipelineN, touchedStages_coord_sum R (rrStageN ε) (fun _ => rfl)]
    simp [rrStageN]

/-- **Pure DP: the group `R` pays exactly `Σ_{s ∈ R} ε s`.** Let `ε s ≥ 0` for each stage.
The `n`-stage randomized-response pipeline is `ε'`-pure DP for the group `R` if and only
if `Σ_{s ∈ R} ε s ≤ ε'`. The upper bound is `pipeline_touched`. The lower bound uses the
data sets "all false" and "true exactly on `R`" and the output "true exactly on `R`": its
probability ratio is `exp (Σ_{s ∈ R} ε s)`. -/
theorem pipelineN_pure_exact {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ s, 0 ≤ ε s)
    (R : Finset (Fin n)) (ε' : ℝ) :
    DP ((Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin n => Bool))) (Curve.pureDP ε')
        (runPipeline (Measure.dirac fun _ => false) (rrPipelineN ε)) ↔
      ∑ s ∈ R, ε s ≤ ε' := by
  constructor
  · intro h
    set D₁ : Fin n → Bool := fun i => decide (i ∈ R)
    have hadj : (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin n => Bool)) (fun _ => false) D₁ :=
      ⟨(), fun _ => trivial, fun i hi => by simp_all [D₁]⟩
    have hb := (h hadj).pureDP_singleton D₁
    rw [rrPipelineN_eq, rrPipelineN_eq, DPLean.Paper.rrProd_singleton,
      DPLean.Paper.rrProd_singleton] at hb
    have key : ∀ i, rr (ε i) (D₁ i) {D₁ i} =
        ENNReal.ofReal (Real.exp (if i ∈ R then ε i else 0)) * rr (ε i) false {D₁ i} := by
      intro i
      by_cases hi : i ∈ R
      · simp only [D₁, hi, decide_true, ↓reduceIte, rr_singleton, Bool.true_eq_false]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_one_div]
      · simp [D₁, hi]
    simp only [key] at hb
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum, Finset.sum_ite_mem,
      Finset.univ_inter] at hb
    have hR0 : ∏ i, rr (ε i) false {D₁ i} ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [rr_singleton]
      split_ifs <;> simp <;> positivity
    have hRt : ∏ i, rr (ε i) false {D₁ i} ≠ ⊤ :=
      ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    have := (ENNReal.mul_le_mul_iff_left hR0 hRt).1 hb
    rwa [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at this
  · rintro h D D' ⟨⟨⟩, hr, hD⟩
    have := pipeline_touched _ _ _ (rrStagesN_dp hε _) (Measure.dirac fun _ => false) () hr hD
    rw [(rrPipelineN_touched ε R).1, (rrPipelineN_touched ε R).2] at this
    exact this.mono (Curve.approx_mono h le_rfl)

/-! ### `(ε, δ)`-DP: each stage shows its record with probability `δ s` -/

/-- Stage `s` of the disclosure pipeline: with probability `δ s` it shows record `s`
(`revealMeasure`), and it writes the output into the coordinate `s` of the state. The
stage reads only record `s`. -/
noncomputable def revealStageN {n : ℕ} {δ : Fin n → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1)
    (s : Fin n) :
    DataStage (fun _ : Fin n => Bool) (Fin n → Bool × Bool) (ℝ × ℝ≥0∞) where
  reads := {s}
  kernel D := coordStep s (revealMeasure (δ s) (D s))
  markov D := by have := revealMeasure_isProb (hδ s) (D s); infer_instance
  readsOnly D D' h := by simp only; rw [h s rfl]
  θ := (0, δ s)

/-- The disclosure pipeline: the `n` stages in order. -/
noncomputable def revealPipelineN {n : ℕ} {δ : Fin n → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1) :
    List (DataStage (fun _ : Fin n => Bool) (Fin n → Bool × Bool) (ℝ × ℝ≥0∞)) :=
  (List.finRange n).map (revealStageN hδ)

/-- From the first state "nothing shown", the final state of the disclosure pipeline is the
product of the `n` stage outputs. -/
theorem revealPipelineN_eq {n : ℕ} {δ : Fin n → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1)
    (D : Fin n → Bool) :
    runPipeline (Measure.dirac fun _ => (false, false)) (revealPipelineN hδ) D =
      Measure.pi fun s => revealMeasure (δ s) (D s) := by
  have := fun s => revealMeasure_isProb (hδ s) (D s)
  simp only [runPipeline, revealPipelineN, List.map_map]
  exact runStages_coordStep_dirac (fun t => revealMeasure (δ t) (D t)) _

/-- Each stage `s` is `(0, δ s)`-DP for each grouping, from each state. This is the stage
hypothesis of `pipeline_touched_sharp`. -/
theorem revealStagesN_dp {n : ℕ} {δ : Fin n → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1) {U : Type*}
    (G : Grouping (Fin n) U) :
    ∀ s ∈ revealPipelineN hδ, ∀ D D',
      G.Adj (RecRel.replace (α := fun _ : Fin n => Bool)) D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω) := by
  intro s hs D D' _ ω
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
  have := revealMeasure_isProb (hδ t) (D t)
  have := revealMeasure_isProb (hδ t) (D' t)
  simp only [revealStageN, coordStep_apply]
  exact (revealMeasure_indist _ _ _).map (measurable_update ω)

/-- The values of `pipeline_touched_sharp` for the group `R`: the `ε` sum is `0` and the `δ`
is `1 - ∏_{s ∈ R} (1 - δ s)`. -/
theorem revealPipelineN_touched {n : ℕ} {δ : Fin n → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1)
    (R : Finset (Fin n)) :
    ((touchedStages (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}) ()
        (revealPipelineN hδ)).map (·.θ.1)).sum = 0 ∧
      1 - ((touchedStages (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}) ()
        (revealPipelineN hδ)).map fun s => 1 - s.θ.2).prod = 1 - ∏ s ∈ R, (1 - δ s) := by
  refine ⟨?_, ?_⟩
  · rw [revealPipelineN, touchedStages_coord_sum R (revealStageN hδ) (fun _ => rfl)]
    simp [revealStageN]
  · rw [revealPipelineN, touchedStages_coord_prod R (revealStageN hδ) (fun _ => rfl)]
    rfl

/-- The probability that some stage shows the bit `true`, for the product of the stage
outputs. -/
theorem revealPi_shown {n : ℕ} {δ : Fin n → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1)
    (D : Fin n → Bool) :
    (Measure.pi fun s => revealMeasure (δ s) (D s)) (Set.univ.pi fun _ => notShown)ᶜ =
      1 - ∏ s, (if D s then 1 - δ s else 1) := by
  have := fun s => revealMeasure_isProb (hδ s) (D s)
  rw [measure_compl ((Set.toFinite _).measurableSet) (measure_ne_top _ _), measure_univ,
    Measure.pi_pi]
  simp only [revealMeasure_notShown (hδ _)]

/-- **`(ε, δ)`-DP: the group `R` pays exactly `δ = 1 - ∏_{s ∈ R} (1 - δ s)`.** Let
`δ s ≤ 1` for each stage and `0 ≤ ε'`. The `n`-stage disclosure pipeline is
`(ε', δ')`-DP for the group `R` if and only if `1 - ∏_{s ∈ R} (1 - δ s) ≤ δ'`. The upper
bound is `pipeline_touched_sharp`. The lower bound uses the event "some stage shows the
bit `true`": it has probability `1 - ∏_{s ∈ R} (1 - δ s)` for the data set "true exactly
on `R`" and probability `0` for "all false". The lower bound holds for every `ε'`. -/
theorem pipelineN_reveal_exact {n : ℕ} {δ : Fin n → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1)
    (R : Finset (Fin n)) {ε' : ℝ} (hε' : 0 ≤ ε') (δ' : ℝ≥0∞) :
    DP ((Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin n => Bool))) (Curve.approx ε' δ')
        (runPipeline (Measure.dirac fun _ => (false, false)) (revealPipelineN hδ)) ↔
      1 - ∏ s ∈ R, (1 - δ s) ≤ δ' := by
  constructor
  · intro h
    have hadj : (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin n => Bool)) (fun _ => false)
        (fun i => decide (i ∈ R)) :=
      ⟨(), fun _ => trivial, fun i hi => by simp_all⟩
    have hS := h hadj ((Set.toFinite (Set.univ.pi fun _ : Fin n => notShown)ᶜ).measurableSet)
    rw [revealPipelineN_eq, revealPipelineN_eq, Curve.approx_apply, revealPi_shown hδ,
      revealPi_shown hδ] at hS
    simpa [Finset.prod_ite_mem] using hS
  · rintro h D D' ⟨⟨⟩, hr, hD⟩
    have := pipeline_touched_sharp _ _ _ (revealStagesN_dp hδ _)
      (Measure.dirac fun _ => (false, false)) () hr hD
    rw [(revealPipelineN_touched hδ R).1, (revealPipelineN_touched hδ R).2] at this
    exact this.mono (Curve.approx_mono hε' h)

/-! ### Gaussian DP: a Gaussian sample in each stage -/

/-- The query of the Gaussian stage `s`: `μ s` times the bit of record `s` (read as
`0/1`). -/
noncomputable def gaussQueryN {n : ℕ} (μ : Fin n → ℝ≥0) (s : Fin n) (D : Fin n → Bool) :
    ℝ :=
  (μ s : ℝ) * (if D s then 1 else 0)

/-- The update of a Gaussian stage is measurable. -/
theorem measurable_coordUpdate {n : ℕ} (s : Fin n) (y : ℝ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => Function.update p.1 s (y + p.2) :=
  (measurable_update' (a := s)).comp (measurable_fst.prodMk (measurable_const.add measurable_snd))

/-- Stage `s` of the Gaussian pipeline: it writes a sample of `N(μ s · bit, 1)` into the
coordinate `s` of the state, where `bit` is record `s` read as `0/1`. The stage reads
only record `s`. The parameter is `μ s`. -/
noncomputable def gaussStageN {n : ℕ} (μ : Fin n → ℝ≥0) (s : Fin n) :
    DataStage (fun _ : Fin n => Bool) (Fin n → ℝ) ℝ≥0 where
  reads := {s}
  kernel D := noisyStep (isoGaussian ℝ 1) (fun _ => gaussQueryN μ s)
    (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 s p.2) D
  markov D := noisyStep_isMarkovKernel _ _ _ _ (measurable_coordUpdate s _)
  readsOnly D D' h := by simp only [noisyStep, gaussQueryN, h s rfl]
  θ := μ s

/-- The Gaussian pipeline: the `n` Gaussian stages in order. -/
noncomputable def gaussPipelineN {n : ℕ} (μ : Fin n → ℝ≥0) :
    List (DataStage (fun _ : Fin n => Bool) (Fin n → ℝ) ℝ≥0) :=
  (List.finRange n).map (gaussStageN μ)

/-- Each Gaussian stage `s` is `(μ s)`-GDP for each grouping, from each state. This is the
stage hypothesis of `pipeline_touched_gdp`. -/
theorem gaussStagesN_gdp {n : ℕ} (μ : Fin n → ℝ≥0) {U : Type*} (G : Grouping (Fin n) U) :
    ∀ s ∈ gaussPipelineN μ, ∀ D D',
      G.Adj (RecRel.replace (α := fun _ : Fin n => Bool)) D D' → ∀ ω,
      Indist (Curve.gdp s.θ) (s.kernel D ω) (s.kernel D' ω) := by
  intro s hs D D' _ ω
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
  let N := ShiftNoise.ofGDP (isoGaussian ℝ 1) 1 one_pos (isoGaussian_isGDPNoise one_pos)
  have : SFinite N.ν := (inferInstance : SFinite (isoGaussian ℝ 1))
  have := noisyStep_indist N (fun _ => gaussQueryN μ t)
    (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 t p.2) (a := D) (b := D')
    (measurable_coordUpdate t _) (measurable_coordUpdate t _) (ω := ω) (Δ := μ t)
    (by
      cases hD : D t <;> cases hD' : D' t <;> simp [gaussQueryN, hD, hD'])
  rw [ShiftNoise.ofGDP_curve, div_one] at this
  exact this

/-- The sum of `pipeline_touched_gdp` for the group `R` is `Σ_{s ∈ R} (μ s)²`. -/
theorem gaussPipelineN_touched_sum {n : ℕ} (μ : Fin n → ℝ≥0) (R : Finset (Fin n)) :
    ((touchedStages (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}) ()
        (gaussPipelineN μ)).map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum =
      ∑ s ∈ R, (μ s : ℝ) ^ 2 :=
  touchedStages_coord_sum R (gaussStageN μ) (fun _ => rfl) _

/-- **The matched projection.** From the first state `0`, the weighted sum
`Σ_t c t * ω t` of the final state of the Gaussian pipeline has the law
`N(Σ_t c t * μ t * bit_t, Σ_t (c t)²)`. -/
theorem gaussPipelineN_map {n : ℕ} (μ : Fin n → ℝ≥0) (c : Fin n → ℝ)
    (D : Fin n → Bool) :
    (runPipeline (Measure.dirac 0) (gaussPipelineN μ) D).map (fun ω => ∑ t, c t * ω t) =
      gaussianReal (∑ t, c t * gaussQueryN μ t D) (∑ t, c t ^ 2).toNNReal := by
  simp only [runPipeline, gaussPipelineN, List.map_map]
  have h := DPLean.Paper.runStages_coord_map_dirac 1 (gaussQueryN μ) c D
  refine h.trans ?_
  rw [← gaussianReal_zero_var,
    DPLean.Paper.runStages_affine n 1 c (fun t => gaussQueryN μ t D) _ D (fun _ _ => rfl) 0 0]
  simp

/-- **Gaussian DP: the group `R` pays exactly `sqrt (Σ_{s ∈ R} (μ s)²)`.** Let
`Σ_{s ∈ R} (μ s)² > 0`. The `n`-stage Gaussian pipeline is `μ'`-GDP for the group `R` if
and only if `sqrt (Σ_{s ∈ R} (μ s)²) ≤ μ'`. The upper bound is `pipeline_touched_gdp`.
The lower bound uses the data sets "all false" and "true exactly on `R`" and the matched
projection `ω ↦ Σ_{t ∈ R} μ t * ω t`. -/
theorem pipelineN_gdp_exact {n : ℕ} (μ : Fin n → ℝ≥0) (R : Finset (Fin n))
    (hpos : 0 < ∑ s ∈ R, (μ s : ℝ) ^ 2) (μ' : ℝ) :
    DP ((Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin n => Bool))) (Curve.gdp μ')
        (runPipeline (Measure.dirac 0) (gaussPipelineN μ)) ↔
      Real.sqrt (∑ s ∈ R, (μ s : ℝ) ^ 2) ≤ μ' := by
  constructor
  · intro h
    set S := ∑ s ∈ R, (μ s : ℝ) ^ 2 with hSdef
    set D₁ : Fin n → Bool := fun i => decide (i ∈ R)
    have hadj : (Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin n => Bool)) (fun _ => false) D₁ :=
      ⟨(), fun _ => trivial, fun i hi => by simp_all [D₁]⟩
    -- the matched linear functional
    set c : Fin n → ℝ := fun t => if t ∈ R then (μ t : ℝ) else 0
    have h' := (h hadj).map (f := fun ω : Fin n → ℝ => ∑ t, c t * ω t) (by fun_prop)
    rw [gaussPipelineN_map, gaussPipelineN_map] at h'
    have h0 : ∑ t, c t * gaussQueryN μ t (fun _ => false) = 0 := by simp [gaussQueryN]
    have h1 : ∑ t, c t * gaussQueryN μ t D₁ = S := by
      rw [hSdef, ← Finset.univ_inter R, ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t ∈ R <;> simp [c, gaussQueryN, D₁, ht, sq]
    have hc : ∑ t, c t ^ 2 = S := by
      rw [hSdef, ← Finset.univ_inter R, ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t ∈ R <;> simp [c, ht]
    rw [h0, h1, hc] at h'
    have hv : S.toNNReal ≠ 0 := by simpa using hpos
    have h2 := gaussianReal_gdp_lower hv h'
    rwa [Real.coe_toNNReal _ hpos.le, sub_zero, abs_of_pos hpos, Real.div_sqrt] at h2
  · rintro h D D' ⟨⟨⟩, hr, hD⟩
    have := pipeline_touched_gdp _ _ _ (gaussStagesN_gdp μ _) (Measure.dirac 0) () hr hD
    rw [gaussPipelineN_touched_sum] at this
    exact this.mono (Curve.gdp_mono h)

/-- **Gaussian DP, upper bound.** The `n`-stage Gaussian pipeline is
`sqrt (Σ_{s ∈ R} (μ s)²)`-GDP for the group `R` (from `pipeline_touched_gdp`). -/
theorem pipelineN_gdp_upper {n : ℕ} (μ : Fin n → ℝ≥0) (R : Finset (Fin n)) :
    DP ((Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin n => Bool)))
        (Curve.gdp (Real.sqrt (∑ s ∈ R, (μ s : ℝ) ^ 2)))
        (runPipeline (Measure.dirac 0) (gaussPipelineN μ)) := by
  rintro D D' ⟨⟨⟩, hr, hD⟩
  have := pipeline_touched_gdp _ _ _ (gaussStagesN_gdp μ _) (Measure.dirac 0) () hr hD
  rwa [gaussPipelineN_touched_sum] at this

/-- **Gaussian DP, any group, `μ' ≥ 0`.** For `0 ≤ μ'` and each group `R` (also a group
with `Σ_{s ∈ R} (μ s)² = 0`, for example `R = ∅`), the `n`-stage Gaussian pipeline is
`μ'`-GDP for the group `R` if and only if `sqrt (Σ_{s ∈ R} (μ s)²) ≤ μ'`. -/
theorem pipelineN_gdp_exact_of_nonneg {n : ℕ} (μ : Fin n → ℝ≥0) (R : Finset (Fin n))
    {μ' : ℝ} (hμ' : 0 ≤ μ') :
    DP ((Grouping.ofSets fun i : Fin n => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin n => Bool))) (Curve.gdp μ')
        (runPipeline (Measure.dirac 0) (gaussPipelineN μ)) ↔
      Real.sqrt (∑ s ∈ R, (μ s : ℝ) ^ 2) ≤ μ' := by
  rcases (Finset.sum_nonneg fun s _ => sq_nonneg (μ s : ℝ) :
      0 ≤ ∑ s ∈ R, (μ s : ℝ) ^ 2).lt_or_eq with hpos | h0
  · exact pipelineN_gdp_exact μ R hpos μ'
  · rw [← h0, Real.sqrt_zero]
    refine ⟨fun _ => hμ', fun _ => ?_⟩
    have := pipelineN_gdp_upper μ R
    rw [← h0, Real.sqrt_zero] at this
    exact this.mono (Curve.gdp_mono hμ')

end DPLean.PostTraining
