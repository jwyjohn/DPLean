import DPLean.Core.Training
import DPLean.Core.GaussianMulti
import DPLean.Core.Sensitivity
import DPLean.Paper.Result2

/-!
# Result 2, adaptive form: DP-SGD for arbitrary groupings

`DPLean.Paper.prop2_adaptive` is the composition step for given stages. This file
gives the concrete mechanism: `T` steps of DP-SGD, where the gradients of step `t`
depend on the model after step `t - 1`.

* `dpsgd`: the mechanism.
* `dpsgd_step_indist`: one step, for one group, from each state.
* `prop2_dpsgd`: the whole run is `(B / σ)`-GDP for the grouping, where `B` bounds
  `sqrt (Σ_t W_u(t)²)` over the groups `u`. The proof uses the GDP composition theorem (`gdp_composes`).
* `prop2_dpsgd_multi`: one noise, several groupings.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Paper

universe u

variable {ι : Type*} [Fintype ι] {U : Type*} {α : ι → Type*} {Ω : Type u} [MeasurableSpace Ω]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The query of one step at the state `ω`: the weighted sum of the clipped gradients.
`grad ω i d` is the gradient of record `i` with the value `d` at the model `ω`. -/
noncomputable def sgdQuery (w : ι → ℝ) (C : ℝ) (grad : Ω → (i : ι) → α i → E) (ω : Ω)
    (D : ∀ i, α i) : E :=
  clipSum w C fun i => grad ω i (D i)

/-- DP-SGD with `T` adaptive steps. Step `t` uses the weights `w t`, the clip radius
`C`, Gaussian noise with standard deviation `σ C`, and the update `upd t` of the
state. The output is the final state.

This reading needs `0 < σ`, `0 < C`, a probability measure `P` for the first state and
measurable transitions. `prop2_dpsgd` takes these as hypotheses. -/
noncomputable def dpsgd (T : ℕ) (w : Fin T → ι → ℝ) (C σ : ℝ)
    (grad : Fin T → Ω → (i : ι) → α i → E) (upd : Fin T → Ω × E → Ω) (P : Measure Ω)
    (D : ∀ i, α i) : Measure Ω :=
  runStages P ((List.finRange T).map fun t =>
    noisyStep (isoGaussian E (σ * C)) (sgdQuery (w t) C (grad t)) (upd t) D)

/-- The weight of a group is nonnegative when the weights are nonnegative. -/
theorem weight_nonneg (G : Grouping ι U) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (u : U) :
    0 ≤ G.weight w u := by
  classical
  unfold Grouping.weight
  exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun j _ => hw j) i

omit [MeasurableSpace Ω] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The query changes by at most `C * W_u` when the records of group `u` change
(zero-out adjacency). The null record has the gradient zero. -/
theorem sgdQuery_sub_le (G : Grouping ι U) (z : ∀ i, α i) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hC : 0 ≤ C) (grad : Ω → (i : ι) → α i → E) (hz : ∀ ω i, grad ω i (z i) = 0)
    (ω : Ω) (u : U) {D D' : ∀ i, α i} (hr : ∀ i, RecRel.zeroOut z i (D i) (D' i))
    (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    ‖sgdQuery w C grad ω D - sgdQuery w C grad ω D'‖ ≤ C * G.weight w u := by
  unfold sgdQuery
  refine norm_clipSum_sub_le_zeroOut G hw hC u (fun i => ?_) (fun i hi => by rw [hD i hi])
  rcases hr i with h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h, hz]))
  · exact Or.inr (Or.inr (by rw [h, hz]))

/-- **One step of DP-SGD, for one group, from each state.** The step is
`(W_u / σ)`-GDP close for two data sets that differ in group `u` by coordinatewise
zero-out. (A replacement of records in the group can cost `2 W_u / σ`.) -/
theorem dpsgd_step_indist (G : Grouping ι U) (z : ∀ i, α i) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (grad : Ω → (i : ι) → α i → E)
    (hz : ∀ ω i, grad ω i (z i) = 0) (upd : Ω × E → Ω)
    (hm : ∀ D, Measurable fun p : Ω × E => upd (p.1, sgdQuery w C grad p.1 D + p.2))
    (ω : Ω) (u : U) {D D' : ∀ i, α i} (hr : ∀ i, RecRel.zeroOut z i (D i) (D' i))
    (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    Indist (Curve.gdp (G.weight w u / σ))
      (noisyStep (isoGaussian E (σ * C)) (sgdQuery w C grad) upd D ω)
      (noisyStep (isoGaussian E (σ * C)) (sgdQuery w C grad) upd D' ω) := by
  let N := ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
    (isoGaussian_isGDPNoise (mul_pos hσ hC))
  have : SFinite N.ν := (inferInstance : SFinite (isoGaussian E (σ * C)))
  have h := noisyStep_indist N (sgdQuery w C grad) upd (hm D) (hm D')
    (ω := ω) (sgdQuery_sub_le G z hw hC.le grad hz ω u hr hD)
  rw [ShiftNoise.ofGDP_curve] at h
  have he : C * G.weight w u / (σ * C) = G.weight w u / σ := by
    field_simp
  rw [he] at h
  exact h

/-- **Proposition 2, adaptive DP-SGD.** `T` adaptive
steps of DP-SGD are `(B / σ)`-GDP for the grouping `G` (zero-out adjacency), where `B`
bounds `sqrt (Σ_t W_u(t)²)` over the groups `u`. The gradients of each step can depend
on the model of the steps before it. The guarantee is for the final model. -/
theorem prop2_dpsgd (G : Grouping ι U) (z : ∀ i, α i) (T : ℕ)
    (w : Fin T → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (grad : Fin T → Ω → (i : ι) → α i → E) (hz : ∀ t ω i, grad t ω i (z i) = 0)
    (upd : Fin T → Ω × E → Ω)
    (hm : ∀ t D, Measurable fun p : Ω × E =>
      upd t (p.1, sgdQuery (w t) C (grad t) p.1 D + p.2))
    {B : ℝ} (hB : ∀ u, Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) ≤ B)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj (RecRel.zeroOut z)) (Curve.gdp (B / σ)) (dpsgd T w C σ grad upd P) := by
  intro D D' ⟨u, hr, hD⟩
  -- the kernels and the parameter of step `t`
  let κ : Fin T → (∀ i, α i) → Kernel Ω Ω := fun t D =>
    noisyStep (isoGaussian E (σ * C)) (sgdQuery (w t) C (grad t)) (upd t) D
  let θ : Fin T → ℝ≥0 := fun t => ⟨G.weight (w t) u / σ, div_nonneg (weight_nonneg G (hw t) u) hσ.le⟩
  let mk : Fin T → Stage Ω gdpFam := fun t =>
    @Stage.mk Ω _ ℝ≥0 gdpFam (κ t D) (κ t D') (θ t)
      (noisyStep_isMarkovKernel _ _ _ _ (hm t D))
      (noisyStep_isMarkovKernel _ _ _ _ (hm t D'))
      (fun ω => dpsgd_step_indist G z (hw t) hC hσ (grad t) (hz t) (upd t) (hm t) ω u hr hD)
  let stages := (List.finRange T).map mk
  have h0 : Indist (Curve.gdp ((0 : ℝ≥0) : ℝ)) P P := by
    simpa using (Indist.refl P).mono Curve.one_le_gdp_zero
  have h := runStages_indist_gdp stages h0
  have hκ : stages.map (·.κ) = (List.finRange T).map fun t => κ t D := by
    simp [stages, mk, List.map_map, Function.comp_def]
  have hη : stages.map (·.η) = (List.finRange T).map fun t => κ t D' := by
    simp [stages, mk, List.map_map, Function.comp_def]
  have hsum : (stages.map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum
      = ∑ t, (G.weight (w t) u / σ) ^ 2 := by
    rw [Fin.sum_univ_def]
    simp [stages, mk, θ, List.map_map, Function.comp_def]
    rfl
  rw [hκ, hη, hsum] at h
  refine h.mono (Curve.gdp_mono ?_)
  rw [NNReal.coe_zero, sq, zero_mul, zero_add, sqrt_sum_div_sq _ hσ]
  exact div_le_div_of_nonneg_right (hB u) hσ.le

/-- **Proposition 2, adaptive DP-SGD, several groupings.** One training run with one
noise level `σ`. For each grouping `j` the run is `(B j / σ)`-GDP, where `B j` bounds
`sqrt (Σ_t W_u(t)²)` over the groups of grouping `j`. -/
theorem prop2_dpsgd_multi {J : Type*} (𝒢 : MultiGrouping ι J)
    (z : ∀ i, α i) (T : ℕ) (w : Fin T → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) (grad : Fin T → Ω → (i : ι) → α i → E)
    (hz : ∀ t ω i, grad t ω i (z i) = 0) (upd : Fin T → Ω × E → Ω)
    (hm : ∀ t D, Measurable fun p : Ω × E =>
      upd t (p.1, sgdQuery (w t) C (grad t) p.1 D + p.2))
    (B : J → ℝ) (hB : ∀ j u, Real.sqrt (∑ t, ((𝒢.grouping j).weight (w t) u) ^ 2) ≤ B j)
    (P : Measure Ω) [IsProbabilityMeasure P] (j : J) :
    DP ((𝒢.grouping j).Adj (RecRel.zeroOut z)) (Curve.gdp (B j / σ))
      (dpsgd T w C σ grad upd P) :=
  prop2_dpsgd (𝒢.grouping j) z T w hw hC hσ grad hz upd hm (hB j) P

end DPLean.Paper
