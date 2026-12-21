import DPLean.Core.GaussianComposition

/-!
# Paper, Result 2: one noise, many sensitivities

Source: "多重分组差分隐私", section "结果 2：一份噪声，多个灵敏度".

The mechanism of one step is `M(D) = Σ_i w_i clip_C(g_i) + N(0, σ² C² I)`.

* Proposition 2 (one step): the mechanism is `(max_u W_u / σ)`-GDP for each grouping
  at the same time.
* The needed noise is a common upper bound of the single-target noise levels (their
  maximum when there are finitely many targets), not the sum. The exact statement is
  `prop2_min_noise` in `Paper/Tight2.lean`.
* `T` steps: the per-group formula `μ = (1/σ) max_u sqrt (Σ_t W_u(t)²)`, in a
  non-adaptive form (one Gaussian mechanism on the stacked output) and in an adaptive
  form (by the GDP composition theorem `gdp_composes`).
* "Compose for each group, then take the worst group" is never worse than "take the
  worst group in each step, then compose".
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.Paper

section OneStep

variable {ι : Type*} [Fintype ι] {J : Type*} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableAdd E]

/-- **Proposition 2 (one step, zero-out adjacency).** Let the noise be of Gaussian type
with scale `σ * C`. If each group of grouping `j` has weight at most `W j`, then the
same mechanism is `(W j / σ)`-GDP for each grouping `j`. -/
theorem prop2_one_step (𝒢 : MultiGrouping ι J) (ν : Measure E) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 < C) (hν : IsGDPNoise ν (σ * C)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W : J → ℝ}
    (hW : ∀ j u, (𝒢.grouping j).weight w u ≤ W j) (j : J) :
    DP ((𝒢.grouping j).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp (W j / σ))
      ((ShiftNoise.ofGDP ν (σ * C) (mul_pos hσ hC) hν).mech (clipSum w C)) := by
  have h := gaussian_mechanism_gdp ν (σ * C) (mul_pos hσ hC) hν
    (sens_clipSum_zeroOut (𝒢.grouping j) hw hC.le (hW j))
  have e : C * W j / (σ * C) = W j / σ := by field_simp
  rw [e] at h
  exact h

/-- **Proposition 2 (one step, replace adjacency).** The same with the factor 2 of
replace adjacency. -/
theorem prop2_one_step_replace (𝒢 : MultiGrouping ι J) (ν : Measure E) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 < C) (hν : IsGDPNoise ν (σ * C)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W : J → ℝ}
    (hW : ∀ j u, (𝒢.grouping j).weight w u ≤ W j) (j : J) :
    DP ((𝒢.grouping j).Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp (2 * W j / σ))
      ((ShiftNoise.ofGDP ν (σ * C) (mul_pos hσ hC) hν).mech (clipSum w C)) := by
  have h := gaussian_mechanism_gdp ν (σ * C) (mul_pos hσ hC) hν
    (sens_clipSum_replace (E := E) (𝒢.grouping j) hw hC.le (hW j))
  have e : 2 * C * W j / (σ * C) = 2 * W j / σ := by field_simp
  rw [e] at h
  exact h

/-- **One noise level serves all targets: a common upper bound, not the sum.** Let the
targets be `μ j > 0`. If `σ ≥ W j / μ j` for each `j` (so `σ` is a common upper bound of
the single-target noise levels; the index type `J` can be infinite, and then a largest
level need not exist), then each target holds. The guarantees for different groupings
are properties of one mechanism. They do not compose with each other.

This is a sufficient calibration for the given weight bounds. The theorem does not say
that a smaller `σ` fails. That is `prop2_max_noise_iff` (`Paper/Tight.lean`) and
`prop2_min_noise` (`Paper/Tight2.lean`), for isotropic Gaussian noise, positive weight
maxima that groups reach, and (for the least value) finitely many targets. -/
theorem prop2_max_noise (𝒢 : MultiGrouping ι J) (ν : Measure E) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 < C) (hν : IsGDPNoise ν (σ * C)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W μ : J → ℝ}
    (hW : ∀ j u, (𝒢.grouping j).weight w u ≤ W j) (hμ : ∀ j, 0 < μ j)
    (hσμ : ∀ j, W j / μ j ≤ σ) (j : J) :
    DP ((𝒢.grouping j).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp (μ j))
      ((ShiftNoise.ofGDP ν (σ * C) (mul_pos hσ hC) hν).mech (clipSum w C)) := by
  refine DP.mono (prop2_one_step 𝒢 ν hσ hC hν hw hW j) (Curve.gdp_mono ?_)
  rw [div_le_iff₀ hσ]
  have := hσμ j
  rw [div_le_iff₀ (hμ j)] at this
  linarith [mul_comm (μ j) σ]

/-- **Balance condition.** If the weight bound of grouping `j` is below `σ * μ j`, the
guarantee of grouping `j` has slack: the group weights can grow by the factor
`σ * μ j / W j` with no more noise.

This is a statement about one grouping. A larger weight must still satisfy the weight
bounds of the other groupings. -/
theorem prop2_slack {W μ σ : ℝ} (hW : 0 < W) (hσ : 0 < σ) (h : W / μ < σ) (hμ : 0 < μ) :
    1 < σ * μ / W ∧ (σ * μ / W * W) / σ = μ := by
  have hWμ : W < σ * μ := by rwa [div_lt_iff₀ hμ] at h
  refine ⟨by rw [lt_div_iff₀ hW]; linarith, ?_⟩
  field_simp

end OneStep

section ManySteps

variable {ι : Type*} [Fintype ι] {U : Type*} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {T : ℕ}

/-- The stacked query of `T` steps, as one vector in the `ℓ²` product. Record `i` holds
one vector for each step. Step `t` uses the weights `w t`. -/
noncomputable def stackedClipSum (w : Fin T → ι → ℝ) (C : ℝ) (x : ι → Fin T → E) :
    PiLp 2 (fun _ : Fin T => E) :=
  WithLp.toLp 2 fun t => clipSum (w t) C (fun i => x i t)

/-- **Proposition 2 (`T` steps, sensitivity for each group).** For zero-out adjacency,
the stacked query changes by at most `C * sqrt (Σ_t W_u(t)²)` when the records of group
`u` change. If this quantity is at most `C * B` for each group, the stacked query has
sensitivity `C * B`. This is "compose for each group first". -/
theorem prop2_T_steps_sens (G : Grouping ι U) {w : Fin T → ι → ℝ} (hw : ∀ t i, 0 ≤ w t i)
    {C : ℝ} (hC : 0 ≤ C) {B : ℝ}
    (hB : ∀ u, Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) ≤ B) :
    Sens (G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E))) (C * B)
      (stackedClipSum w C) := by
  intro x x' hadj
  obtain ⟨u, hz, h⟩ := hadj
  rw [PiLp.dist_eq_of_L2]
  -- bound of each step
  have hstep : ∀ t, dist (stackedClipSum w C x t) (stackedClipSum w C x' t) ≤
      C * G.weight (w t) u := by
    intro t
    rw [dist_eq_norm]
    refine norm_clipSum_sub_le_zeroOut G (hw t) hC u (fun i => ?_) (fun i hi => ?_)
    · rcases hz i with e | e | e
      · exact Or.inl (congrFun e t)
      · exact Or.inr (Or.inl (congrFun e t))
      · exact Or.inr (Or.inr (congrFun e t))
    · exact congrFun (h i hi) t
  have hWnn : ∀ t, 0 ≤ G.weight (w t) u := fun t =>
    Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun i _ => hw t i) i
  calc Real.sqrt (∑ t, dist (stackedClipSum w C x t) (stackedClipSum w C x' t) ^ 2)
      ≤ Real.sqrt (∑ t, (C * G.weight (w t) u) ^ 2) := by
        gcongr with t
        exact hstep t
    _ = C * Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) := by
        simp_rw [mul_pow]
        rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
    _ ≤ C * B := by gcongr; exact hB u

/-- **Proposition 2 (`T` steps, GDP).** With Gaussian-type noise of scale `σ * C` on the
stacked output, the `T`-step mechanism is `(B / σ)`-GDP, where `B` bounds
`sqrt (Σ_t W_u(t)²)` over the groups `u`. -/
theorem prop2_T_steps [MeasurableSpace (PiLp 2 (fun _ : Fin T => E))]
    [MeasurableAdd (PiLp 2 (fun _ : Fin T => E))] (G : Grouping ι U)
    (ν : Measure (PiLp 2 (fun _ : Fin T => E))) {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C)
    (hν : IsGDPNoise ν (σ * C)) {w : Fin T → ι → ℝ} (hw : ∀ t i, 0 ≤ w t i) {B : ℝ}
    (hB : ∀ u, Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) ≤ B) :
    DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E))) (Curve.gdp (B / σ))
      ((ShiftNoise.ofGDP ν (σ * C) (mul_pos hσ hC) hν).mech (stackedClipSum w C)) := by
  have h := gaussian_mechanism_gdp ν (σ * C) (mul_pos hσ hC) hν
    (prop2_T_steps_sens G hw hC.le hB)
  have e : C * B / (σ * C) = B / σ := by field_simp
  rw [e] at h
  exact h

/-- **Per-group accounting is tighter.** "First compose for each group, then take the
worst group" is at most "take the worst group in each step, then compose". -/
theorem per_group_le_per_step {U : Type*} {T : ℕ} (W : Fin T → U → ℝ) (Wmax : Fin T → ℝ)
    (h0 : ∀ t u, 0 ≤ W t u) (hmax : ∀ t u, W t u ≤ Wmax t) (u : U) :
    Real.sqrt (∑ t, (W t u) ^ 2) ≤ Real.sqrt (∑ t, (Wmax t) ^ 2) := by
  gcongr with t
  · exact h0 t u
  · exact hmax t u

/-- The scale `1/σ` moves out of the root of the sum of squares. -/
theorem sqrt_sum_div_sq {T : ℕ} (W : Fin T → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (∑ t, (W t / σ) ^ 2) = Real.sqrt (∑ t, (W t) ^ 2) / σ := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]

end ManySteps

section Adaptive

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- **Proposition 2 (`T` adaptive steps, for one pair of data sets).** Let the stages
of a pipeline be GDP-close for a fixed pair of data sets that differ in group `u`:
stage `t` with parameter `W_u(t) / σ`. By the GDP composition theorem
(`gdp_composes`), the final outputs
are GDP-close with parameter `(1/σ) * sqrt (Σ_t W_u(t)²)`.
Here the stages can depend on earlier outputs (as the gradient of DP-SGD does).

This theorem is the composition step for given stages. The concrete mechanism (DP-SGD
with clipping, weights and Gaussian noise) is `prop2_dpsgd` in `Result2Adaptive.lean`. -/
theorem prop2_adaptive (stages : List (Stage Ω gdpFam))
    {P : Measure Ω} [IsProbabilityMeasure P] :
    Indist (Curve.gdp (Real.sqrt ((stages.map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum)))
      (runStages P (stages.map (·.κ))) (runStages P (stages.map (·.η))) := by
  have h0 : Indist (Curve.gdp ((0 : ℝ≥0) : ℝ)) P P := by
    simpa using (Indist.refl P).mono Curve.one_le_gdp_zero
  have := runStages_indist_gdp stages h0
  simpa using this

end Adaptive

end DPLean.Paper
