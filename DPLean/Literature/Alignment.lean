import DPLean.PostTraining.PipelineExact
import DPLean.PostTraining.Tradeoff
import DPLean.Literature.Audit

/-!
# Literature: DP mechanisms for the post-training stages of language models

This file "fits" published DP mechanisms for post-training (alignment, synthetic
instructions, private prediction, private synthetic data) into the library. Each published
claim becomes a named corollary of a theorem of the library. Each docstring cites the paper
and says how the Lean statement differs from the claim of the paper.

The survey notes for these papers are in
`research_notes/DP LLM 训练近期顶会论文调研/post_training_dp.md`. Some formulas of the papers
in the notes were read from summaries, not from the PDF ("restated" or "unverified" there).
The docstrings below describe the mechanisms at the level of the notes. They do not claim
that a formula is copied from a paper.

## Pipelines of stages (`DataStage`, `runPipeline`)

* **F1, Wu et al. (ICLR 2024), three-stage DP alignment** (supervised fine-tuning, reward
  model, PPO). In the notes, two neighbouring data sets differ by one sample in one of the
  three data sets. The paper also assumes that one user is in at most one of the three
  data sets. That assumption alone does not give privacy for a user with many records in
  the same stage.
  - All `wu_three_stage_*` upper bounds ASSUME that every stage already has the group-level
    guarantee, from every state (`hstage`). This is a substantive premise. The stages
    depend only on the declared record sets (`ReadsOnly`), and the initial law is fixed.
    `Touches` means that the group meets the declared read set of the stage. A record that
    the stage does not use can still be in the declared read set.
  - `pipeline_one_stage_max`, `wu_three_stage_parallel`: their case. A group that touches
    at most one stage pays `(max ε_s, max δ_s)`.
  - `wu_three_stage_touched`, `pipeline_uniform_sharp`, `wu_three_stage_uniform`: the open
    case. A group pays only for the stages that it touches: `ε = Σ ε_s`, and
    `δ = Σ δ_s` or the sharp `δ = 1 - ∏ (1 - δ_s)`. These are upper bounds.
  - `wu_three_stage_pure_exact`, `wu_three_stage_reveal_exact`, `wu_three_stage_gdp_exact`
    (and the `_all` forms): three SEPARATE witnesses where the cost is exact. They use
    Boolean replacement adjacency on `Fin 3`, the group `R`, one record per stage, and
    separate retained output coordinates. Pure: independent RR with `ε_s ≥ 0`, exact
    parameter `Σ ε_s`. GDP: independent Gaussian releases with `μ_s ≥ 0` and target
    `μ' ≥ 0`, exact parameter `sqrt (Σ μ_s²)`. Reveal: independent disclosure with
    `0 ≤ δ_s ≤ 1` and target `ε' ≥ 0`, exact least `δ = 1 - ∏ (1 - δ_s)`. Each witness
    shows that its own bound is sharp. Together they do not characterize the whole optimal
    `(ε, δ)` trade-off at every target `ε'`.
* **F2, PSA (ICLR 2025), composition over edited layers.** `psa_layers`: `n` stages that
  each are `(ε, δ)` give `(n ε, 1 - (1 - δ)^n)`. Lean assumes the same per-stage guarantee
  at every state, `ε ≥ 0`, a fixed initial law and `n` stages. It accounts for the final
  state only. The layer mechanism, its sensitivity and the noise calibration are not
  modelled. `one_sub_one_sub_pow_le` and `one_sub_one_sub_pow_lt`: this `δ` is at most
  `n δ`, and strictly smaller for `n ≥ 2` and `0 < δ ≤ 1`.
* **F3, Yu et al. (ICML 2024), two stages on the same data.** `yu_two_stage`,
  `yu_two_stage_gdp`. The paper uses PRV accounting. The notes report no end-to-end
  theorem of the form `ε₁ + ε₂`. Lean assumes the stage guarantees and gives composition
  upper bounds.

The general tools are `pipeline_full_sharp` and `pipeline_full_gdp`: each group pays at
most for all stages (with the sharp `δ`), without any hypothesis on which stages it touches.

## Partitions and noisy aggregates (`pateAgg`)

The `τ` bounds of F4 multiply an upper bound on the change of ONE PARTITION's output by
the spread `τ`. They do not multiply the record-level sensitivity of the aggregate. A user
with two records in one partition can change that partition's output by more than one
record can (`spread_bound_is_per_partition`). The paper mechanisms are represented only
at the level of the selected aggregates.

* **F4 (a), vote histograms** (PromptPATE, DP-ICL): `voteHist_sens`, `voteHist_gdp`,
  `voteHist_sens_hash`, `voteHist_spread_exact`.
* **F4 (b), averages of clipped vectors** (Amin et al., EMNLP Findings 2024; the
  embedding variant of DP-ICL): `clipAvg_enc_sub_le`, `clipAvg_sens`, `clipAvg_gdp`,
  `spread_bound_is_per_partition`.
* **F4 (c), nearest-neighbour histograms** (Private Evolution, Aug-PE): `nnHist_sens`,
  `nnHist_gdp`.
* **F4 (d), the papers' case.** `record_spread_one`, `voteHist_gdp_record`.
* **F4 (e), one noise, several groupings.** `voteHist_gdp_multi`,
  `voteHist_gdp_record_and_user`.
* **F5, split by user or split at random.** `user_parts_ge`, `user_parts_sens_lower`.
  Both need `L > 0`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Literature

open DPLean.PostTraining

universe u

variable {ι : Type*} {U : Type*} {α : ι → Type*} {Ω : Type u} [MeasurableSpace Ω]

/-! ### Helpers on lists and touched stages -/

/-- A sum over a filtered list of nonnegative terms is at most the sum over the list. -/
private theorem sum_filter_le {β : Type*} (p : β → Bool) (f : β → ℝ) :
    ∀ l : List β, (∀ x ∈ l, 0 ≤ f x) → ((l.filter p).map f).sum ≤ (l.map f).sum
  | [], _ => le_rfl
  | x :: l, h => by
    have ih := sum_filter_le p f l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    by_cases hp : p x
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons]
      linarith
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      linarith

/-- A product over a list of factors at most `1` is at most the product over a filtered
list. -/
private theorem prod_le_prod_filter {β : Type*} (p : β → Bool) (g : β → ℝ≥0∞) :
    ∀ l : List β, (∀ x ∈ l, g x ≤ 1) → (l.map g).prod ≤ ((l.filter p).map g).prod
  | [], _ => le_rfl
  | x :: l, h => by
    have ih := prod_le_prod_filter p g l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    by_cases hp : p x
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.prod_cons]
      gcongr
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.prod_cons]
      exact (mul_le_of_le_one_left' hx).trans ih

/-- A sum over a list of length at most `1` is at most a bound `c ≥ 0` of the terms. -/
private theorem sum_le_of_length_le_one {β M : Type*} [AddMonoid M] [Preorder M] (f : β → M)
    {c : M} (hc : 0 ≤ c) :
    ∀ l : List β, l.length ≤ 1 → (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ c
  | [], _, _ => by simpa using hc
  | [x], _, h => by simpa using h x List.mem_cons_self
  | _ :: _ :: _, hl, _ => by simp at hl

/-- A sum of a constant over a list is the length times the constant. -/
private theorem sum_map_const {β M : Type*} [AddCommMonoid M] (f : β → M) (c : M) :
    ∀ l : List β, (∀ x ∈ l, f x = c) → (l.map f).sum = l.length • c
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, h x List.mem_cons_self,
      sum_map_const f c l fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons,
      succ_nsmul']

/-- A product of a constant over a list is the constant to the power of the length. -/
private theorem prod_map_const {β M : Type*} [CommMonoid M] (f : β → M) (c : M) :
    ∀ l : List β, (∀ x ∈ l, f x = c) → (l.map f).prod = c ^ l.length
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.prod_cons, h x List.mem_cons_self,
      prod_map_const f c l fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons,
      pow_succ']

/-- The touched stages are stages of the pipeline. -/
private theorem mem_of_mem_touched {Θ : Type*} {G : Grouping ι U} {u : U}
    {l : List (DataStage α Ω Θ)} {s : DataStage α Ω Θ} (h : s ∈ touchedStages G u l) :
    s ∈ l := by
  unfold touchedStages at h
  exact (List.mem_filter.1 h).1

open Classical in
/-- One step of `touchedStages` (a copy of a private lemma of `Pipeline.lean`). -/
private theorem touched_cons {Θ : Type*} (G : Grouping ι U) (u : U) (s : DataStage α Ω Θ)
    (l : List (DataStage α Ω Θ)) :
    touchedStages G u (s :: l) =
      if Touches G u s then s :: touchedStages G u l else touchedStages G u l := by
  unfold touchedStages
  by_cases h : Touches G u s <;> simp [h]

/-- A group touches no stage of the empty pipeline. -/
private theorem touched_nil {Θ : Type*} (G : Grouping ι U) (u : U) :
    touchedStages G u ([] : List (DataStage α Ω Θ)) = [] := by
  simp [touchedStages]

open Classical in
private theorem touched_sum_cons {Θ M : Type*} [AddCommMonoid M] (G : Grouping ι U) (u : U)
    (f : DataStage α Ω Θ → M) (s : DataStage α Ω Θ) (l : List (DataStage α Ω Θ)) :
    ((touchedStages G u (s :: l)).map f).sum =
      (if Touches G u s then f s else 0) + ((touchedStages G u l).map f).sum := by
  rw [touched_cons]
  split_ifs <;> simp

open Classical in
private theorem touched_prod_cons {Θ M : Type*} [CommMonoid M] (G : Grouping ι U) (u : U)
    (f : DataStage α Ω Θ → M) (s : DataStage α Ω Θ) (l : List (DataStage α Ω Θ)) :
    ((touchedStages G u (s :: l)).map f).prod =
      (if Touches G u s then f s else 1) * ((touchedStages G u l).map f).prod := by
  rw [touched_cons]
  split_ifs <;> simp

open Classical in
private theorem touched_length_cons {Θ : Type*} (G : Grouping ι U) (u : U)
    (s : DataStage α Ω Θ) (l : List (DataStage α Ω Θ)) :
    (touchedStages G u (s :: l)).length =
      (if Touches G u s then 1 else 0) + (touchedStages G u l).length := by
  rw [touched_cons]
  split_ifs <;> simp [Nat.add_comm]

/-! ### Each group pays at most for all stages -/

/-- **A group pays at most for all the stages, sharp `δ`.** Take the hypotheses of
`pipeline_touched_sharp`, and let each `ε_s ≥ 0`. Then the pipeline is `(ε, δ)`-DP for the
grouping with `ε = Σ ε_s` and `δ = 1 - ∏ (1 - δ_s)`, over all the stages. This needs no
hypothesis on the stages that a group touches. -/
theorem pipeline_full_sharp (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) (hε : ∀ s ∈ stages, 0 ≤ s.θ.1)
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj r)
      (Curve.approx ((stages.map (·.θ.1)).sum) (1 - (stages.map fun s => 1 - s.θ.2).prod))
      (runPipeline P stages) := by
  rintro D D' ⟨u, hr, hD⟩
  refine (pipeline_touched_sharp G r stages hstage P u hr hD).mono (Curve.approx_mono ?_ ?_)
  · unfold touchedStages
    exact sum_filter_le _ _ _ hε
  · unfold touchedStages
    exact tsub_le_tsub_left (prod_le_prod_filter _ _ _ fun _ _ => tsub_le_self) 1

/-- **A group pays at most for all the stages, Gaussian DP.** Each stage is `μ_s`-GDP for
the grouping. Then the pipeline is `sqrt (Σ μ_s²)`-GDP for the grouping, over all the
stages. -/
theorem pipeline_full_gdp (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω ℝ≥0))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.gdp s.θ) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj r) (Curve.gdp (Real.sqrt ((stages.map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum)))
      (runPipeline P stages) := by
  rintro D D' ⟨u, hr, hD⟩
  refine (pipeline_touched_gdp G r stages hstage P u hr hD).mono
    (Curve.gdp_mono (Real.sqrt_le_sqrt ?_))
  unfold touchedStages
  exact sum_filter_le _ _ _ fun _ _ => sq_nonneg _

/-! ### F1. Three-stage DP alignment (Wu et al., ICLR 2024) -/

/-- **One touched stage costs the largest stage parameter.** Let `0 ≤ E`, `ε_s ≤ E` and
`δ_s ≤ Δ` for each stage. If group `u` touches at most one stage, then for two data sets
that differ in group `u` the final states are `(E, Δ)`-close. (From `pipeline_touched`.) -/
theorem pipeline_one_stage_max (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) {E : ℝ} {Δ : ℝ≥0∞} (hE : 0 ≤ E)
    (hεE : ∀ s ∈ stages, s.θ.1 ≤ E) (hδΔ : ∀ s ∈ stages, s.θ.2 ≤ Δ)
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] (u : U)
    (hτ : (touchedStages G u stages).length ≤ 1) {D D' : ∀ i, α i}
    (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    Indist (Curve.approx E Δ) (runPipeline P stages D) (runPipeline P stages D') :=
  (pipeline_touched G r stages hstage P u hr hD).mono (Curve.approx_mono
    (sum_le_of_length_le_one _ hE _ hτ fun s hs => hεE s (mem_of_mem_touched hs))
    (sum_le_of_length_le_one _ zero_le _ hτ fun s hs => hδΔ s (mem_of_mem_touched hs)))

/-- **Wu et al. (ICLR 2024), the three-stage pipeline with disjoint users.**
Source: Wu, Inan, Backurs, Chandrasekaran, Kulkarni, Sim, "Privately Aligning Language
Models with Reinforcement Learning", ICLR 2024.

The pipeline has three stages: supervised fine-tuning `sft`, reward model `rm`, and PPO
`ppo`. Stage `s` is `(ε_s, δ_s)`-DP for the grouping, from each state, with `ε_s ≥ 0`. If
no group touches two of the three stages, the final model is `(max ε_s, max δ_s)`-DP for
the grouping.

Difference from the paper: the paper uses parallel composition over three disjoint data
sets and states one `(ε, δ)` for the whole pipeline. In the notes, neighbouring data sets
differ by one sample in one of the three data sets, and one user is in at most one of the
data sets. Here the stages can be adaptive (each stage reads the model of the stage before
it), the stage parameters can differ, and the unit is any grouping. The hypothesis `hdisj`
is the participation assumption of the paper. The theorem ASSUMES that every stage already
has the group-level guarantee from every state (`hstage`). The participation assumption
alone does not give this for a user with many records in one stage. -/
theorem wu_three_stage_parallel (G : Grouping ι U) (r : RecRel α)
    (sft rm ppo : DataStage α Ω (ℝ × ℝ≥0∞)) (h₁ : 0 ≤ sft.θ.1)
    (hstage : ∀ s ∈ [sft, rm, ppo], ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (hdisj : ∀ u, (Touches G u sft → ¬ Touches G u rm ∧ ¬ Touches G u ppo) ∧
      (Touches G u rm → ¬ Touches G u ppo))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj r)
      (Curve.approx (max (max sft.θ.1 rm.θ.1) ppo.θ.1) (max (max sft.θ.2 rm.θ.2) ppo.θ.2))
      (runPipeline P [sft, rm, ppo]) := by
  classical
  rintro D D' ⟨u, hr, hD⟩
  refine pipeline_one_stage_max G r _ ((le_max_left _ _).trans' h₁ |>.trans (le_max_left _ _))
    ?_ ?_ hstage P u ?_ hr hD
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp
  · obtain ⟨h1, h2⟩ := hdisj u
    rw [touched_length_cons, touched_length_cons, touched_length_cons, touched_nil]
    by_cases ha : Touches G u sft
    · simp [ha, (h1 ha).1, (h1 ha).2]
    · by_cases hb : Touches G u rm
      · simp [ha, hb, h2 hb]
      · simp only [ha, hb, ↓reduceIte, List.length_nil]
        split_ifs <;> simp

open Classical in
/-- **Wu et al. (ICLR 2024), a user in several stages.** The same three-stage pipeline as
`wu_three_stage_parallel`, without the assumption on the users. For two data sets that
differ in group `u`, the final models are `(ε, δ)`-close, where `ε` is the sum of `ε_s`
over the stages that `u` touches, and `δ` is either the sum of `δ_s` over these stages, or
the sharp value `1 - ∏ (1 - δ_s)` over these stages. A stage that `u` does not touch adds
`0` to `ε` and the factor `1` to the product.

This is the case that the paper leaves open. The values are those of `pipeline_touched`
and `pipeline_touched_sharp`, written out for three stages. These are upper bounds. The
theorem ASSUMES that every stage has the group-level guarantee from every state
(`hstage`). -/
theorem wu_three_stage_touched (G : Grouping ι U) (r : RecRel α)
    (sft rm ppo : DataStage α Ω (ℝ × ℝ≥0∞))
    (hstage : ∀ s ∈ [sft, rm, ppo], ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] (u : U) {D D' : ∀ i, α i}
    (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    Indist (Curve.approx
        ((if Touches G u sft then sft.θ.1 else 0) + (if Touches G u rm then rm.θ.1 else 0) +
          (if Touches G u ppo then ppo.θ.1 else 0))
        ((if Touches G u sft then sft.θ.2 else 0) + (if Touches G u rm then rm.θ.2 else 0) +
          (if Touches G u ppo then ppo.θ.2 else 0)))
      (runPipeline P [sft, rm, ppo] D) (runPipeline P [sft, rm, ppo] D') ∧
    Indist (Curve.approx
        ((if Touches G u sft then sft.θ.1 else 0) + (if Touches G u rm then rm.θ.1 else 0) +
          (if Touches G u ppo then ppo.θ.1 else 0))
        (1 - (if Touches G u sft then 1 - sft.θ.2 else 1) *
          (if Touches G u rm then 1 - rm.θ.2 else 1) *
          (if Touches G u ppo then 1 - ppo.θ.2 else 1)))
      (runPipeline P [sft, rm, ppo] D) (runPipeline P [sft, rm, ppo] D') := by
  constructor
  · have h := pipeline_touched G r _ hstage P u hr hD
    rw [touched_sum_cons, touched_sum_cons, touched_sum_cons, touched_nil, touched_sum_cons,
      touched_sum_cons, touched_sum_cons, touched_nil] at h
    simpa only [List.map_nil, List.sum_nil, add_zero, add_assoc] using h
  · have h := pipeline_touched_sharp G r _ hstage P u hr hD
    rw [touched_sum_cons, touched_sum_cons, touched_sum_cons, touched_nil, touched_prod_cons,
      touched_prod_cons, touched_prod_cons, touched_nil] at h
    simpa only [List.map_nil, List.sum_nil, List.prod_nil, add_zero, mul_one, add_assoc,
      mul_assoc] using h

/-- **Equal stages, sharp `δ`.** Each stage is `(ε, δ)`-DP for the grouping. If group `u`
touches exactly `k` stages, then for two data sets that differ in group `u` the final
states are `(k ε, 1 - (1 - δ)^k)`-close. (From `pipeline_touched_sharp`.) -/
theorem pipeline_uniform_sharp (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) {ε : ℝ} {δ : ℝ≥0∞}
    (hθ : ∀ s ∈ stages, s.θ = (ε, δ))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] (u : U) {k : ℕ}
    (hk : (touchedStages G u stages).length = k) {D D' : ∀ i, α i}
    (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    Indist (Curve.approx (k * ε) (1 - (1 - δ) ^ k))
      (runPipeline P stages D) (runPipeline P stages D') := by
  have h := pipeline_touched_sharp G r stages hstage P u hr hD
  rwa [sum_map_const _ ε _ fun s hs => by rw [hθ s (mem_of_mem_touched hs)],
    prod_map_const _ (1 - δ) _ fun s hs => by rw [hθ s (mem_of_mem_touched hs)], hk,
    nsmul_eq_mul] at h

/-- **Wu et al. (ICLR 2024), equal stages, a user in `k` of the three stages.** The three
stages `sft`, `rm`, `ppo` are each `(ε, δ)`-DP for the grouping. A group that touches
exactly `k` of the three stages pays `(k ε, 1 - (1 - δ)^k)`, and `k ≤ 3`.
For `k = 1` this is the case of the paper. For `k = 2` the cost is
`(2 ε, 1 - (1 - δ)²)` (this is `2 δ - δ²` for `δ ≤ 1`), and for `k = 3` (a user in all
three data sets) it is `(3 ε, 1 - (1 - δ)^3)`. This is an upper bound. It ASSUMES that
every stage has the group-level guarantee from every state (`hstage`). -/
theorem wu_three_stage_uniform (G : Grouping ι U) (r : RecRel α)
    (sft rm ppo : DataStage α Ω (ℝ × ℝ≥0∞)) {ε : ℝ} {δ : ℝ≥0∞}
    (hθ : ∀ s ∈ [sft, rm, ppo], s.θ = (ε, δ))
    (hstage : ∀ s ∈ [sft, rm, ppo], ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] (u : U) {k : ℕ}
    (hk : (touchedStages G u [sft, rm, ppo]).length = k) {D D' : ∀ i, α i}
    (hr : ∀ i, r i (D i) (D' i)) (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    k ≤ 3 ∧ Indist (Curve.approx (k * ε) (1 - (1 - δ) ^ k))
      (runPipeline P [sft, rm, ppo] D) (runPipeline P [sft, rm, ppo] D') := by
  refine ⟨?_, pipeline_uniform_sharp G r _ hθ hstage P u hk hr hD⟩
  rw [← hk]
  unfold touchedStages
  exact (List.length_filter_le _ _).trans (by simp)

/-- **Wu et al. (ICLR 2024), a user in all three stages.** With `ε_s ≥ 0`, the three-stage
pipeline is `(ε₁ + ε₂ + ε₃, 1 - (1 - δ₁)(1 - δ₂)(1 - δ₃))`-DP for the grouping, with no
assumption on the users. (From `pipeline_full_sharp`.) This is an upper bound. It ASSUMES
that every stage has the group-level guarantee from every state (`hstage`). -/
theorem wu_three_stage_all (G : Grouping ι U) (r : RecRel α)
    (sft rm ppo : DataStage α Ω (ℝ × ℝ≥0∞)) (h₁ : 0 ≤ sft.θ.1) (h₂ : 0 ≤ rm.θ.1)
    (h₃ : 0 ≤ ppo.θ.1)
    (hstage : ∀ s ∈ [sft, rm, ppo], ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj r)
      (Curve.approx (sft.θ.1 + rm.θ.1 + ppo.θ.1)
        (1 - (1 - sft.θ.2) * (1 - rm.θ.2) * (1 - ppo.θ.2)))
      (runPipeline P [sft, rm, ppo]) := by
  have h := pipeline_full_sharp G r _ (by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> assumption) hstage P
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, add_zero, mul_one, add_assoc, mul_assoc] using h

/-! #### F1 (c). The cost of a user in the stages `R` is exact

The three witnesses below are separate (pure, GDP, reveal). Each one shows that one bound
is sharp. They use Boolean replacement adjacency on `Fin 3`, the group `R`, one record per
stage and separate retained output coordinates. Together they do not characterize the
whole optimal `(ε, δ)` trade-off at every target `ε'`. -/

/-- **Three stages, pure DP, exact cost.** The three-stage randomized-response pipeline
(`rrPipelineN` with `n = 3`; stage `s` reads only record `s`) is `ε'`-pure DP for the group
`R` of records if and only if `Σ_{s ∈ R} ε s ≤ ε'`, for `ε s ≥ 0`. The group `R` touches
exactly the stages in `R`. So the `ε` of `wu_three_stage_touched` cannot be improved in
general for pure DP. (This is `pipelineN_pure_exact` with `n = 3`.) -/
theorem wu_three_stage_pure_exact {ε : Fin 3 → ℝ} (hε : ∀ s, 0 ≤ ε s) (R : Finset (Fin 3))
    (ε' : ℝ) :
    DP ((Grouping.ofSets fun i : Fin 3 => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin 3 => Bool))) (Curve.pureDP ε')
        (runPipeline (Measure.dirac fun _ => false) (rrPipelineN ε)) ↔
      ∑ s ∈ R, ε s ≤ ε' :=
  pipelineN_pure_exact hε R ε'

/-- **Three stages, pure DP, a group in all three stages.** The group of all three records
pays exactly `ε 0 + ε 1 + ε 2`. This is more than `max ε s` when at least two `ε s` are
positive. When at most one `ε s` is positive, the sum equals the maximum. -/
theorem wu_three_stage_pure_exact_all {ε : Fin 3 → ℝ} (hε : ∀ s, 0 ≤ ε s) (ε' : ℝ) :
    DP ((Grouping.ofSets fun i : Fin 3 => {_u : Unit | i ∈ (Finset.univ : Finset (Fin 3))}).Adj
        (RecRel.replace (α := fun _ : Fin 3 => Bool))) (Curve.pureDP ε')
        (runPipeline (Measure.dirac fun _ => false) (rrPipelineN ε)) ↔
      ε 0 + ε 1 + ε 2 ≤ ε' := by
  rw [wu_three_stage_pure_exact hε, Fin.sum_univ_three]

/-- **Three stages, `(ε, δ)`-DP, exact sharp `δ`.** In the three-stage disclosure pipeline
(`revealPipelineN` with `n = 3`; stage `s` shows record `s` with probability `δ s ≤ 1`),
for `ε' ≥ 0`, the pipeline is `(ε', δ')`-DP for the group `R` if and only if
`1 - ∏_{s ∈ R} (1 - δ s) ≤ δ'`. (This is `pipelineN_reveal_exact` with `n = 3`.) This
witness shows that the sharp `δ` is reached. It is a separate instance from the pure and
the GDP witnesses. -/
theorem wu_three_stage_reveal_exact {δ : Fin 3 → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1)
    (R : Finset (Fin 3)) {ε' : ℝ} (hε' : 0 ≤ ε') (δ' : ℝ≥0∞) :
    DP ((Grouping.ofSets fun i : Fin 3 => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin 3 => Bool))) (Curve.approx ε' δ')
        (runPipeline (Measure.dirac fun _ => (false, false)) (revealPipelineN hδ)) ↔
      1 - ∏ s ∈ R, (1 - δ s) ≤ δ' :=
  pipelineN_reveal_exact hδ R hε' δ'

/-- **Three stages, `(ε, δ)`-DP, a group in all three stages.** The group of all three
records pays exactly `δ = 1 - (1 - δ 0)(1 - δ 1)(1 - δ 2)`. -/
theorem wu_three_stage_reveal_exact_all {δ : Fin 3 → ℝ≥0∞} (hδ : ∀ s, δ s ≤ 1) {ε' : ℝ}
    (hε' : 0 ≤ ε') (δ' : ℝ≥0∞) :
    DP ((Grouping.ofSets fun i : Fin 3 => {_u : Unit | i ∈ (Finset.univ : Finset (Fin 3))}).Adj
        (RecRel.replace (α := fun _ : Fin 3 => Bool))) (Curve.approx ε' δ')
        (runPipeline (Measure.dirac fun _ => (false, false)) (revealPipelineN hδ)) ↔
      1 - (1 - δ 0) * (1 - δ 1) * (1 - δ 2) ≤ δ' := by
  rw [wu_three_stage_reveal_exact hδ _ hε', Fin.prod_univ_three]

/-- **Three stages, Gaussian DP, exact cost.** In the three-stage Gaussian pipeline
(`gaussPipelineN` with `n = 3`), for `μ' ≥ 0`, the pipeline is `μ'`-GDP for the group `R`
if and only if `sqrt (Σ_{s ∈ R} (μ s)²) ≤ μ'`. (This is `pipelineN_gdp_exact_of_nonneg`
with `n = 3`.) -/
theorem wu_three_stage_gdp_exact (μ : Fin 3 → ℝ≥0) (R : Finset (Fin 3)) {μ' : ℝ}
    (hμ' : 0 ≤ μ') :
    DP ((Grouping.ofSets fun i : Fin 3 => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : Fin 3 => Bool))) (Curve.gdp μ')
        (runPipeline (Measure.dirac 0) (gaussPipelineN μ)) ↔
      Real.sqrt (∑ s ∈ R, (μ s : ℝ) ^ 2) ≤ μ' :=
  pipelineN_gdp_exact_of_nonneg μ R hμ'

/-- **Three stages, Gaussian DP, a group in all three stages.** The group of all three
records pays exactly `sqrt (μ 0² + μ 1² + μ 2²)`. -/
theorem wu_three_stage_gdp_exact_all (μ : Fin 3 → ℝ≥0) {μ' : ℝ} (hμ' : 0 ≤ μ') :
    DP ((Grouping.ofSets fun i : Fin 3 => {_u : Unit | i ∈ (Finset.univ : Finset (Fin 3))}).Adj
        (RecRel.replace (α := fun _ : Fin 3 => Bool))) (Curve.gdp μ')
        (runPipeline (Measure.dirac 0) (gaussPipelineN μ)) ↔
      Real.sqrt ((μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2 + (μ 2 : ℝ) ^ 2) ≤ μ' := by
  rw [wu_three_stage_gdp_exact μ _ hμ', Fin.sum_univ_three]

/-! ### F2. Composition over edited layers (PSA, ICLR 2025) -/

/-- The sharp `δ` of `n` equal stages is at most `n δ`. -/
theorem one_sub_one_sub_pow_le (δ : ℝ≥0∞) (n : ℕ) : 1 - (1 - δ) ^ n ≤ n * δ := by
  have h := one_sub_mul_prod_le_add_sum 0 (List.replicate n δ)
  simpa [List.map_replicate, List.prod_replicate, List.sum_replicate, nsmul_eq_mul] using h

/-- **The sharp `δ` is strictly smaller.** For `n ≥ 2` and `0 < δ ≤ 1`,
`1 - (1 - δ)^n < n δ`. -/
theorem one_sub_one_sub_pow_lt {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ}
    (hn : 2 ≤ n) : 1 - (1 - δ) ^ n < n * δ := by
  have hδt : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ1
  set d := δ.toReal with hd
  have hd0 : 0 < d := ENNReal.toReal_pos hδ0.ne' hδt
  have hd1 : d ≤ 1 := by simpa using (ENNReal.toReal_le_toReal hδt ENNReal.one_ne_top).2 hδ1
  have hpow : (1 - δ) ^ n ≤ 1 := pow_le_one₀ zero_le tsub_le_self
  have hL : (1 - (1 - δ) ^ n).toReal = 1 - (1 - d) ^ n := by
    rw [ENNReal.toReal_sub_of_le hpow ENNReal.one_ne_top, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hδ1 ENNReal.one_ne_top, ENNReal.toReal_one]
  have hR : ((n : ℝ≥0∞) * δ).toReal = n * d := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [← ENNReal.toReal_lt_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hδt), hL, hR]
  -- strict Bernoulli inequality: `1 - n d < (1 - d)^n`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hb := one_add_mul_le_pow (a := -d) (by linarith) (m + 1)
  have h1d : 0 ≤ 1 - d := by linarith
  have hstep : (1 + ((m + 1 : ℕ) : ℝ) * -d) * (1 - d) ≤ (1 - d) ^ (m + 1) * (1 - d) := by
    have : 1 + -d = 1 - d := by ring
    rw [this] at hb
    exact mul_le_mul_of_nonneg_right hb h1d
  rw [pow_succ]
  push_cast at hstep ⊢
  nlinarith [mul_pos hd0 hd0, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **PSA (ICLR 2025), composition over the edited layers.**
Source: Goel, Hu, Gurevych, Sanyal, "PSA: Differentially Private Steering for Large Language
Model Alignment", ICLR 2025.

The pipeline has `n` stages (one for each edited layer). Each stage is `(ε, δ)`-DP for the
grouping, from each state, with `ε ≥ 0`. Then the pipeline is `(n ε, 1 - (1 - δ)^n)`-DP for
the grouping.

Difference from the paper: the notes report that PSA uses basic composition of the
released steering vectors over the `|S|` edited layers and states `(|S| ε, |S| δ)`. That
value follows from this one by `one_sub_one_sub_pow_le`, and for `|S| ≥ 2` and
`0 < δ ≤ 1` the `δ` here is strictly smaller (`one_sub_one_sub_pow_lt`). Lean ASSUMES the
same per-stage guarantee at every state, `ε ≥ 0`, a fixed initial law and `n` stages. The
layer stages are modelled as a sequential adaptive pipeline on one state; the guarantee
is for the final state. To keep all steering vectors, the state must store them. The layer
mechanism, the sensitivity calculation and the noise calibration are not modelled. -/
theorem psa_layers (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) {n : ℕ} (hn : stages.length = n) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hθ : ∀ s ∈ stages, s.θ = (ε, δ))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj r) (Curve.approx (n * ε) (1 - (1 - δ) ^ n)) (runPipeline P stages) := by
  have h := pipeline_full_sharp G r stages (fun s hs => by rw [hθ s hs]; exact hε) hstage P
  rwa [sum_map_const _ ε _ fun s hs => by rw [hθ s hs],
    prod_map_const _ (1 - δ) _ fun s hs => by rw [hθ s hs], hn, nsmul_eq_mul] at h

/-- **PSA, the value of the paper.** Under the hypotheses of `psa_layers`, the pipeline is
`(n ε, n δ)`-DP for the grouping. -/
theorem psa_layers_basic (G : Grouping ι U) (r : RecRel α)
    (stages : List (DataStage α Ω (ℝ × ℝ≥0∞))) {n : ℕ} (hn : stages.length = n) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hθ : ∀ s ∈ stages, s.θ = (ε, δ))
    (hstage : ∀ s ∈ stages, ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj r) (Curve.approx (n * ε) (n * δ)) (runPipeline P stages) := fun _ _ h =>
  (psa_layers G r stages hn hε hθ hstage P h).mono
    (Curve.approx_mono le_rfl (one_sub_one_sub_pow_le δ n))

/-! ### F3. Two stages that read the same data (Yu et al., ICML 2024) -/

/-- **Yu et al. (ICML 2024), a DP generator and a DP filter on the same data.**
Source: Yu et al., "Privacy-Preserving Instructions for Aligning Large Language Models",
ICML 2024.

Stage `gen` (the DP generator) is `(ε₁, δ₁)`-DP and stage `filt` (the DP histogram filter)
is `(ε₂, δ₂)`-DP for the grouping, from each state, with `ε₁, ε₂ ≥ 0`. Both stages can read
the same private records. Then the pipeline is `(ε₁ + ε₂, 1 - (1 - δ₁)(1 - δ₂))`-DP for the
grouping. When every group touches both stages, these are the values of
`pipeline_touched_sharp`.

Difference from the paper: the paper runs the generation and the filter stages on the
same data and composes them with a PRV accountant. The notes report no numbered
end-to-end theorem of the form `ε₁ + ε₂`. (The cited example gives `5.94` for the first
stage and `5.98` overall; this alone does not give a strict comparison with the sum.) Here
Lean ASSUMES the two stage guarantees and gives the composition upper bound
`(ε₁ + ε₂, 1 - (1 - δ₁)(1 - δ₂))`. The library theorem `approx_composes_sharp_iff` shows
that this law is necessary at the summed `ε` for black-box stages with `ε_i ≥ 0`,
`δ_i ≤ 1` (under `Composes`). The theorem does not use the privacy curves of the two
mechanisms. -/
theorem yu_two_stage (G : Grouping ι U) (r : RecRel α) (gen filt : DataStage α Ω (ℝ × ℝ≥0∞))
    (h₁ : 0 ≤ gen.θ.1) (h₂ : 0 ≤ filt.θ.1)
    (hstage : ∀ s ∈ [gen, filt], ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj r) (Curve.approx (gen.θ.1 + filt.θ.1) (1 - (1 - gen.θ.2) * (1 - filt.θ.2)))
      (runPipeline P [gen, filt]) := by
  have h := pipeline_full_sharp G r _ (by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> assumption) hstage P
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, add_zero, mul_one] using h

/-- **Yu et al. (ICML 2024), Gaussian DP form.** Stage `gen` is `μ₁`-GDP and stage `filt` is
`μ₂`-GDP for the grouping, from each state. Then the pipeline is `sqrt (μ₁² + μ₂²)`-GDP for
the grouping. This is an upper bound under assumed stage guarantees. -/
theorem yu_two_stage_gdp (G : Grouping ι U) (r : RecRel α) (gen filt : DataStage α Ω ℝ≥0)
    (hstage : ∀ s ∈ [gen, filt], ∀ D D', G.Adj r D D' → ∀ ω,
      Indist (Curve.gdp s.θ) (s.kernel D ω) (s.kernel D' ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj r) (Curve.gdp (Real.sqrt ((gen.θ : ℝ) ^ 2 + (filt.θ : ℝ) ^ 2)))
      (runPipeline P [gen, filt]) := by
  have h := pipeline_full_gdp G r _ hstage P
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h

/-! ### F4. Partition-based private prediction is `pateAgg` -/

section Partition

variable {K : Type*} [Fintype K]

omit [Fintype K] in
/-- **The record-level grouping has spread `1`.** Each record lies in one part. This is
the case of the papers below (example-level guarantees). -/
theorem record_spread_one (π : ι → K) :
    ∀ u, ∃ S : Finset K, S.card ≤ 1 ∧ ∀ i, (Grouping.record ι).mem i u → π i ∈ S :=
  fun u => ⟨{π u}, by simp, fun i hi => by rw [show i = u from hi]; exact mem_singleton_self _⟩

/-! #### F4 (a). Vote histograms (PromptPATE, DP-ICL) -/

section VoteHist

variable {Cls : Type*} [Fintype Cls] [DecidableEq Cls]

/-- **Vote histogram, sensitivity.** Sources: Duan, Dziedzic, Papernot, Boenisch, "Flocks
of Stochastic Parrots: Differentially Private Prompt Learning for Large Language Models"
(PromptPATE), NeurIPS 2023; Wu, Panda, Wang, Mittal, "Privacy-Preserving In-Context
Learning for Large Language Models" (DP-ICL, classification), ICLR 2024.

The private data is split into parts by `π` (a fixed partition). The model with the
prompt of part `k` votes for a class `vote k D` (a deterministic local vote), and reads
only part `k`. The aggregate is the histogram of the votes (the sum of one-hot vectors).
If each group has records in at most `τ` parts, the histogram has sensitivity at most
`τ sqrt 2` for the grouping (in the Euclidean norm). One changed one-hot vote moves the
histogram by at most `sqrt 2`. The bound multiplies this change of ONE PARTITION's vote by
the spread `τ`. It does not multiply the record-level sensitivity.

Difference from the papers: they state example-level guarantees, which are the case
`τ = 1` of the record-level grouping (`record_spread_one`). The adjacency here is any
record relation `r`. The notes give `sqrt 2` for the Gaussian vote histogram of DP-ICL.
Not modelled: the noisy threshold, the abstention and the noisy argmax of PromptPATE; the
sampling, the partition construction, the noisy selection and the multi-query accounting
of DP-ICL; data-dependent accounting. The Lean Gaussian theorem releases the histogram
itself. -/
theorem voteHist_sens {U : Type*} (G : Grouping ι U) (r : RecRel α) (π : ι → K)
    (vote : K → (∀ i, α i) → Cls) (hread : ∀ k, ReadsOnly (block π k) (vote k)) {τ : ℕ}
    (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S) :
    Sens (G.Adj r) (τ * Real.sqrt 2)
      (pateAgg vote fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls)) :=
  pate_sens G r π vote hread _ (Real.sqrt_nonneg 2) norm_oneHot_sub_le hτ

/-- **Vote histogram with Gaussian noise.** Under the hypotheses of `voteHist_sens`, the
histogram plus `N(0, σ² I)` is `(τ sqrt 2 / σ)`-GDP for the grouping. -/
theorem voteHist_gdp {U : Type*} (G : Grouping ι U) (r : RecRel α) (π : ι → K)
    (vote : K → (∀ i, α i) → Cls) (hread : ∀ k, ReadsOnly (block π k) (vote k)) {τ : ℕ}
    (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S) {σ : ℝ} (hσ : 0 < σ) :
    DP (G.Adj r) (Curve.gdp (τ * Real.sqrt 2 / σ))
      ((ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ Cls) σ) σ hσ
        (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg vote fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls))) :=
  pate_gdp G r π vote hread _ (Real.sqrt_nonneg 2) norm_oneHot_sub_le hτ hσ

/-- **Vote histogram, split by hashing the user.** Each record `i` has the user `user i`,
and the part of record `i` is `hash (user i)`. Then the user-level sensitivity of the vote
histogram is at most `sqrt 2`: hashing gives spread at most `1` (equality for a nonempty
user). This is an upper bound. (From `pate_sens_aligned`.) -/
theorem voteHist_sens_hash (r : RecRel α) (user : ι → U) (hash : U → K)
    (vote : K → (∀ i, α i) → Cls)
    (hread : ∀ k, ReadsOnly (block (fun i => hash (user i)) k) (vote k)) :
    Sens ((Grouping.ofFun user).Adj r) (Real.sqrt 2)
      (pateAgg vote fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls)) :=
  pate_sens_aligned (Grouping.ofFun user) r (fun i => hash (user i))
    (fun u i i' hi hi' => by
      simp only [Grouping.ofFun_mem] at hi hi'
      show hash (user i) = hash (user i')
      rw [hi, hi'])
    vote hread _ (Real.sqrt_nonneg 2) norm_oneHot_sub_le

/-- **Vote histogram, the factor `τ` is reached.** There are `τ` singleton parts, one
record in each part, each record is a class (`Bool`), and the model of part `k` votes the
record of part `k` (the identity vote). The two data sets "all `false`" and "all `true`"
differ only in the group of all records, which has spread `τ`; with replacement adjacency
they are adjacent for that group. Their vote histograms are at distance exactly
`τ sqrt 2`. So the bound of `voteHist_sens` is reached for this pair. The statement itself
is only the distance equality. It contains no adjacency, `ReadsOnly` or spread claim. -/
theorem voteHist_spread_exact (τ : ℕ) :
    dist
      (pateAgg (K := Fin τ) (α := fun _ : Fin τ => Bool) (fun k D => D k)
        (fun c : Bool => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Bool))
        (fun _ => false))
      (pateAgg (K := Fin τ) (α := fun _ : Fin τ => Bool) (fun k D => D k)
        (fun c : Bool => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Bool))
        (fun _ => true)) = τ * Real.sqrt 2 := by
  have hn : ‖(EuclideanSpace.single false (1 : ℝ) : EuclideanSpace ℝ Bool) -
      EuclideanSpace.single true 1‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp
    norm_num
  simp only [pateAgg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, dist_eq_norm]
  rw [← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, hn, Real.norm_natCast]

end VoteHist

/-! #### F4 (b). Averages of clipped vectors (private prediction) -/

section ClipAvg

/-- The change of one clipped and scaled vector: `‖(1/s) clip c v - (1/s) clip c w‖ ≤ 2c/s`. -/
theorem clipAvg_enc_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s c : ℝ}
    (hs : 0 < s) (hc : 0 ≤ c) (v w : E) :
    ‖(1 / s) • clip c v - (1 / s) • clip c w‖ ≤ 2 * c / s := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_clip_sub_clip_le_two hc v w) hs.le

/-- **Average of clipped vectors, sensitivity.** Sources: Amin, Bie, Kong, Kurakin,
Ponomareva, Syed, Terzis, Vassilvitskii, "Private prediction for large-scale synthetic text
generation", Findings of EMNLP 2024 (average of clipped logits over `s` parts); the
embedding-mean variant of DP-ICL (Wu, Panda, Wang, Mittal, ICLR 2024).

The private data is split into parts by `π`. The model on part `k` outputs the vector
`out k D` (logits or an embedding), and reads only part `k`. The aggregate is
`Σ_k (1/s) clip c (out k D)`; with `s = |K| > 0` the number of parts this is the average
of the clipped vectors. If each group has records in at most `τ` parts, the aggregate has
sensitivity at most `τ (2 c / s)` for the grouping. The bound multiplies the change of ONE
PARTITION's clipped output (at most `2 c / s`) by the spread `τ`. It does not multiply the
record-level sensitivity (see `spread_bound_is_per_partition`).

Difference from the papers: `clip` is the norm clipping of the library, with `s > 0` and
`c ≥ 0`. The notes report that Amin et al. clip each logit relative to the largest logit
and get the sensitivity `c / s` for add/remove of one example, for their specific
statistic; here a changed part moves its clipped vector by at most `2 c` in norm. Not
modelled: the relative-logit clipping, the softmax sampling, the sparse-vector step and
the concentrated-DP accounting of Amin et al. The papers state example-level guarantees:
the case `τ = 1`. -/
theorem clipAvg_sens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Type*} (G : Grouping ι U) (r : RecRel α) (π : ι → K)
    (out : K → (∀ i, α i) → E) (hread : ∀ k, ReadsOnly (block π k) (out k)) {s c : ℝ}
    (hs : 0 < s) (hc : 0 ≤ c) {τ : ℕ}
    (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S) :
    Sens (G.Adj r) (τ * (2 * c / s)) (pateAgg out fun v : E => (1 / s) • clip c v) :=
  pate_sens G r π out hread _ (by positivity) (clipAvg_enc_sub_le hs hc) hτ

/-- **Average of clipped vectors with Gaussian noise.** Under the hypotheses of
`clipAvg_sens`, in a finite-dimensional inner product space, the aggregate plus
isotropic Gaussian noise `N(0, σ² I)` with `σ > 0` is `(τ (2 c / s) / σ)`-GDP for the
grouping. This is an upper bound. -/
theorem clipAvg_gdp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Type*} (G : Grouping ι U) (r : RecRel α) (π : ι → K)
    (out : K → (∀ i, α i) → E) (hread : ∀ k, ReadsOnly (block π k) (out k)) {s c : ℝ}
    (hs : 0 < s) (hc : 0 ≤ c) {τ : ℕ}
    (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S) {σ : ℝ} (hσ : 0 < σ) :
    DP (G.Adj r) (Curve.gdp (τ * (2 * c / s) / σ))
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg out fun v : E => (1 / s) • clip c v)) :=
  pate_gdp G r π out hread _ (by positivity) (clipAvg_enc_sub_le hs hc) hτ hσ

/-- **The spread bound is per partition, not per record** (review finding 1). Take one
user with two Boolean records, one partition (`Unit`) that holds both records, and the
output "number of `true` records" of that partition, clipped with `c = 2` and scaled with
`s = 1` (clipping changes nothing here). Then:

* the user has spread `1` (both records lie in the one partition);
* `clipAvg_sens` gives the user-level bound `1 · (2 · 2 / 1)`;
* the record-level sensitivity is at most `1`, and a record-adjacent pair attains `1`;
* a user-adjacent pair (replacement of both records) attains the distance `2`.

So the user-level sensitivity is NOT at most `τ` times the record-level sensitivity: here
`τ = 1`, the record-level sensitivity is `1`, and the user-level distance is `2`. The `τ`
bounds of this file multiply the change of ONE PARTITION's output by the spread. They do
not multiply the record-level sensitivity. -/
theorem spread_bound_is_per_partition :
    (∀ u : Unit, ∃ S : Finset Unit, S.card ≤ 1 ∧
      ∀ i, (Grouping.ofFun fun _ : Fin 2 => ()).mem i u → (fun _ : Fin 2 => ()) i ∈ S) ∧
    Sens (UserRecord.userAdj 2) ((↑(1 : ℕ) : ℝ) * (2 * 2 / 1))
      (pateAgg (α := fun _ : Fin 2 => Bool) (fun _ : Unit => UserRecord.countTrue)
        (fun v : ℝ => ((1 : ℝ) / 1) • clip 2 v)) ∧
    Sens (UserRecord.recordAdj 2) 1
      (pateAgg (α := fun _ : Fin 2 => Bool) (fun _ : Unit => UserRecord.countTrue)
        (fun v : ℝ => ((1 : ℝ) / 1) • clip 2 v)) ∧
    (∃ D D', UserRecord.recordAdj 2 D D' ∧
      dist (pateAgg (α := fun _ : Fin 2 => Bool) (fun _ : Unit => UserRecord.countTrue)
          (fun v : ℝ => ((1 : ℝ) / 1) • clip 2 v) D)
        (pateAgg (α := fun _ : Fin 2 => Bool) (fun _ : Unit => UserRecord.countTrue)
          (fun v : ℝ => ((1 : ℝ) / 1) • clip 2 v) D') = 1) ∧
    (∃ D D', UserRecord.userAdj 2 D D' ∧
      dist (pateAgg (α := fun _ : Fin 2 => Bool) (fun _ : Unit => UserRecord.countTrue)
          (fun v : ℝ => ((1 : ℝ) / 1) • clip 2 v) D)
        (pateAgg (α := fun _ : Fin 2 => Bool) (fun _ : Unit => UserRecord.countTrue)
          (fun v : ℝ => ((1 : ℝ) / 1) • clip 2 v) D') = 2) := by
  -- the spread of the user is `1`
  have hτ : ∀ u : Unit, ∃ S : Finset Unit, S.card ≤ 1 ∧
      ∀ i, (Grouping.ofFun fun _ : Fin 2 => ()).mem i u → (fun _ : Fin 2 => ()) i ∈ S :=
    fun u => ⟨{()}, by simp, fun i _ => by simp⟩
  -- clipping does not change the count
  have havg : pateAgg (α := fun _ : Fin 2 => Bool) (fun _ : Unit => UserRecord.countTrue)
      (fun v : ℝ => ((1 : ℝ) / 1) • clip 2 v) = UserRecord.countTrue := by
    funext D
    have hd : ‖UserRecord.countTrue D‖ ≤ 2 := by
      simp only [UserRecord.countTrue, Fin.sum_univ_two, Real.norm_eq_abs]
      split_ifs <;> norm_num
    simp [pateAgg, clip_of_norm_le hd]
  -- the bound of `clipAvg_sens` with `τ = 1`, `s = 1`, `c = 2`
  have hclip : Sens (UserRecord.userAdj 2) ((↑(1 : ℕ) : ℝ) * (2 * 2 / 1))
      (pateAgg (α := fun _ : Fin 2 => Bool) (fun _ : Unit => UserRecord.countTrue)
        (fun v : ℝ => ((1 : ℝ) / 1) • clip 2 v)) := by
    refine clipAvg_sens (α := fun _ : Fin 2 => Bool)
      (Grouping.ofFun fun _ : Fin 2 => ()) RecRel.replace (fun _ => ())
      (fun _ => UserRecord.countTrue) ?_ (τ := 1) (s := 1) (c := 2)
      (by norm_num) (by norm_num) hτ
    intro k D D' h
    exact congrArg UserRecord.countTrue (funext fun i => h i (Subsingleton.elim _ _))
  refine ⟨hτ, hclip, ?_⟩
  rw [havg]
  exact ⟨UserRecord.sens_record 2, UserRecord.record_attained (by decide),
    by simpa using UserRecord.user_attained 2⟩

end ClipAvg

end Partition

/-! #### F4 (c). Nearest-neighbour histograms (Private Evolution, Aug-PE) -/

section NNHist

variable [Fintype ι] {Cls : Type*} [Fintype Cls] [DecidableEq Cls]

omit [Fintype ι] [Fintype Cls] [DecidableEq Cls] in
/-- The vote of record `i` reads only record `i` (the block of `i` for the split `id`). -/
private theorem nn_readsOnly (nn : ∀ i, α i → Cls) (k : ι) :
    ReadsOnly (block id k) (fun D : ∀ i, α i => nn k (D k)) :=
  fun D D' h => by
    show nn k (D k) = nn k (D' k)
    rw [h k rfl]

/-- **Nearest-neighbour histogram, sensitivity.** Sources: Lin, Gopi, Kulkarni, Nori,
Yekhanin, "Differentially Private Synthetic Data via Foundation Model APIs 1: Images"
(Private Evolution), ICLR 2024; Xie et al., "... 2: Text" (Aug-PE).

Each private record `i` votes for its nearest synthetic sample `nn i (D i)`. The aggregate
is the histogram of the votes. The parts are the single records (`π = id`). If each group
has at most `k` records, the histogram has sensitivity at most `k sqrt 2` for the
grouping. Lean fixes the synthetic candidate set and assumes that each record votes through
one fixed function. The bound is for one histogram.

Difference from the papers: the notes for Aug-PE use add/remove adjacency, the change `1`
of one record, and `T` iterations; the record-level case here is `k = 1` with replace
adjacency, with the change `sqrt 2`. Not formalized: the nearest-neighbour search, the
update of the candidate set and the multi-round accounting. The notes leave the original
Private Evolution privacy theorem unverified. -/
theorem nnHist_sens {U : Type*} (G : Grouping ι U) (r : RecRel α) (nn : ∀ i, α i → Cls)
    {k : ℕ} (hk : ∀ u, ∃ S : Finset ι, S.card ≤ k ∧ ∀ i, G.mem i u → i ∈ S) :
    Sens (G.Adj r) (k * Real.sqrt 2)
      (pateAgg (K := ι) (fun j D => nn j (D j))
        fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls)) :=
  pate_sens G r id _ (nn_readsOnly nn) _ (Real.sqrt_nonneg 2) norm_oneHot_sub_le hk

/-- **Nearest-neighbour histogram with Gaussian noise.** Under the hypotheses of
`nnHist_sens`, the histogram plus `N(0, σ² I)` is `(k sqrt 2 / σ)`-GDP for the grouping.
This is an upper bound for one step. -/
theorem nnHist_gdp {U : Type*} (G : Grouping ι U) (r : RecRel α) (nn : ∀ i, α i → Cls)
    {k : ℕ} (hk : ∀ u, ∃ S : Finset ι, S.card ≤ k ∧ ∀ i, G.mem i u → i ∈ S) {σ : ℝ}
    (hσ : 0 < σ) :
    DP (G.Adj r) (Curve.gdp (k * Real.sqrt 2 / σ))
      ((ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ Cls) σ) σ hσ
        (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg (K := ι) (fun j D => nn j (D j))
          fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls))) :=
  pate_gdp G r id _ (nn_readsOnly nn) _ (Real.sqrt_nonneg 2) norm_oneHot_sub_le hk hσ

end NNHist

/-! #### F4 (d), (e). The papers' case, and one noise for several groupings -/

section Multi

variable {K : Type*} [Fintype K] {Cls : Type*} [Fintype Cls] [DecidableEq Cls]

/-- **The papers' case: record level.** The noisy vote histogram is
`(sqrt 2 / σ)`-GDP for the record-level grouping: the case `τ = 1` of `voteHist_gdp`. -/
theorem voteHist_gdp_record (r : RecRel α) (π : ι → K) (vote : K → (∀ i, α i) → Cls)
    (hread : ∀ k, ReadsOnly (block π k) (vote k)) {σ : ℝ} (hσ : 0 < σ) :
    DP ((Grouping.record ι).Adj r) (Curve.gdp (Real.sqrt 2 / σ))
      ((ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ Cls) σ) σ hσ
        (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg vote fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls))) := by
  have h := voteHist_gdp (Grouping.record ι) r π vote hread (record_spread_one π) hσ
  simpa using h

/-- **One noise, several groupings.** One noisy vote histogram is `(τ_j sqrt 2 / σ)`-GDP for
each grouping `j` of the family, where `τ_j` is the spread of grouping `j`. (This is
`pate_gdp_multi` with the one-hot encoding.) -/
theorem voteHist_gdp_multi {J : Type*} (𝒢 : MultiGrouping ι J) (r : RecRel α) (π : ι → K)
    (vote : K → (∀ i, α i) → Cls) (hread : ∀ k, ReadsOnly (block π k) (vote k)) (τ : J → ℕ)
    (hτ : ∀ j u, ∃ S : Finset K, S.card ≤ τ j ∧ ∀ i, (𝒢.grouping j).mem i u → π i ∈ S)
    {σ : ℝ} (hσ : 0 < σ) (j : J) :
    DP ((𝒢.grouping j).Adj r) (Curve.gdp (τ j * Real.sqrt 2 / σ))
      ((ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ Cls) σ) σ hσ
        (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg vote fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls))) :=
  pate_gdp_multi 𝒢 r π vote hread _ (Real.sqrt_nonneg 2) norm_oneHot_sub_le τ hτ hσ j

/-- **One noise, record level and user level.** The same noisy vote histogram is
`(sqrt 2 / σ)`-GDP for the record level, and `(τ sqrt 2 / σ)`-GDP for the user grouping
`G`, where `τ` bounds the number of parts that hold the records of one user. -/
theorem voteHist_gdp_record_and_user {U : Type*} (G : Grouping ι U) (r : RecRel α)
    (π : ι → K) (vote : K → (∀ i, α i) → Cls) (hread : ∀ k, ReadsOnly (block π k) (vote k))
    {τ : ℕ} (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S) {σ : ℝ}
    (hσ : 0 < σ) :
    DP ((Grouping.record ι).Adj r) (Curve.gdp (Real.sqrt 2 / σ))
      ((ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ Cls) σ) σ hσ
        (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg vote fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls))) ∧
    DP (G.Adj r) (Curve.gdp (τ * Real.sqrt 2 / σ))
      ((ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ Cls) σ) σ hσ
        (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg vote fun c : Cls => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls))) :=
  ⟨voteHist_gdp_record r π vote hread hσ, voteHist_gdp G r π vote hread hτ hσ⟩

end Multi

/-! ### F5. Split by user or split at random -/

section Split

variable {K : Type*} [DecidableEq K]

/-- **A user's records lie in at least `⌈n / L⌉` parts.** A user has the records `R`
(`n = |R|`). If each part holds at most `L` of them (for example a random split with a
cap on the load), the records lie in at least `⌈n / L⌉` parts, written
`(n + L - 1) / L`. So the user's spread `τ` is at least `⌈n / L⌉`. A split by user (hash of
the user) has spread `1` instead, but then one part holds all `n` records. The theorem
needs `L > 0`. It is a deterministic counting fact (the pigeonhole principle).
(This is `spread_ge_ceil` of `Tradeoff.lean`.) -/
theorem user_parts_ge (R : Finset ι) (π : ι → K) {L : ℕ} (hL0 : 0 < L)
    (hL : ∀ k, (R.filter fun i => π i = k).card ≤ L) :
    (R.card + L - 1) / L ≤ (R.image π).card :=
  spread_ge_ceil R π hL0 hL

/-- **A load cap costs user-level sensitivity.** Let `L > 0`. If each part holds at most
`L` records of the user `R`, there is a teacher ensemble (part `k` reads only part `k`)
with record-level sensitivity at most `1` whose aggregate changes by at least
`⌈|R| / L⌉` when the records of the user change. The ensemble is constructed: it outputs a
scalar Boolean count. This is not a lower bound for every ensemble. If `R` is empty, the
lower bound is `0`. (This is `capped_split_sens_lower` of `Tradeoff.lean`.) -/
theorem user_parts_sens_lower [Fintype K] (π : ι → K) (R : Finset ι) {L : ℕ} (hL0 : 0 < L)
    (hL : ∀ k, (R.filter fun i => π i = k).card ≤ L) :
    ∃ vote : K → (ι → Bool) → Bool,
      (∀ k, ReadsOnly (α := fun _ : ι => Bool) (block π k) (vote k)) ∧
        Sens ((Grouping.record ι).Adj (RecRel.replace (α := fun _ : ι => Bool))) 1
          (pateAgg (α := fun _ : ι => Bool) vote fun b : Bool => if b then (1 : ℝ) else 0) ∧
        ∃ D D' : ι → Bool, (∀ i, i ∉ R → D i = D' i) ∧
          (((R.card + L - 1) / L : ℕ) : ℝ) ≤ dist
            (pateAgg (α := fun _ : ι => Bool) vote (fun b : Bool => if b then (1 : ℝ) else 0) D)
            (pateAgg (α := fun _ : ι => Bool) vote (fun b : Bool => if b then (1 : ℝ) else 0) D') :=
  capped_split_sens_lower π R hL0 hL

end Split

end DPLean.Literature
