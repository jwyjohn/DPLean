import DPLean.Core.Curve
import DPLean.Core.Indist
import DPLean.Core.Grouping
import DPLean.Core.Sensitivity
import DPLean.Core.Hierarchy
import DPLean.Core.Noise
import DPLean.Core.GaussianMulti
import DPLean.Core.Composition
import DPLean.Core.GaussianComposition
import DPLean.Core.GaussianTight

/-!
# Examples: how to use the framework

Each example is a short, complete proof. The examples follow the usual steps of a
privacy proof:

1. Say what a group is (`Grouping`) and what a change of the data is (`RecRel`).
2. Bound the change of the query (`Sens`).
3. Add noise (`ShiftNoise.mech`) and get a guarantee (`DP`).
4. Combine guarantees: composition, transfer between groupings, post-processing.

The document `docs/框架说明.md` explains these examples.
-/

open MeasureTheory
open scoped ENNReal

namespace DPLean.Examples

/-! ## Example 1: a counting query with Laplace noise (record level) -/

section Count

variable {n : ℕ}

/-- The number of records with the value `true`. -/
def count (D : Fin n → Bool) : ℝ := ∑ i, if D i then 1 else 0

/-- Step 2: one record changes the count by at most `1`. -/
theorem count_sens :
    Sens ((Grouping.record (Fin n)).Adj (RecRel.replace (α := fun _ : Fin n => Bool))) 1
      (count (n := n)) := by
  rintro D D' ⟨u, -, hout⟩
  have hsum : count D - count D' =
      (if D u then (1 : ℝ) else 0) - (if D' u then 1 else 0) := by
    unfold count
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single u (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ u) h)
    rw [hout i (fun h : i = u => hi h), sub_self]
  rw [Real.dist_eq, hsum]
  cases D u <;> cases D' u <;> norm_num

/-- Step 3: the count with Laplace noise of scale `b` is `(1 / b)`-pure DP. -/
example {b : ℝ} (hb : 0 < b) :
    DP ((Grouping.record (Fin n)).Adj (RecRel.replace (α := fun _ : Fin n => Bool)))
      (Curve.pureDP (1 / b)) ((laplaceNoise b hb).mech (count (n := n))) :=
  laplace_mechanism hb count_sens

end Count

/-! ## Example 2: one DP-SGD step for an arbitrary grouping -/

section DPSGD

variable {ι U : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The weighted sum of the clipped gradients with Gaussian noise `σ C`. If each group
has weight at most `W`, the step is `(W / σ)`-GDP for the grouping (zero-out
adjacency). The grouping can be users, patients, hospitals or topics. -/
example (G : Grouping ι U) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {C σ W : ℝ} (hC : 0 < C)
    (hσ : 0 < σ) (hW : ∀ u, G.weight w u ≤ W) :
    DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp (W / σ))
      ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
        (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum w C)) := by
  -- step 2: the sensitivity of the clipped sum is `C * W`
  have hsens := sens_clipSum_zeroOut (E := E) G hw hC.le hW
  -- step 3: the Gaussian mechanism gives `(C * W) / (σ * C)`
  have h := gaussian_mechanism_gdp_iso (mul_pos hσ hC) hsens
  have e : C * W / (σ * C) = W / σ := by field_simp
  rwa [e] at h

end DPSGD

/-! ## Example 3: from record level to group level (transfer) -/

section Transfer

variable {ι U : Type*} {α : ι → Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- If each group is covered by `k` records, an `ε`-pure DP guarantee at record level
gives a `(k ε)`-pure DP guarantee at group level. -/
example (G : Grouping ι U) {k : ℕ} (hk : G.CoveredBy (Grouping.record ι) k) {ε : ℝ}
    {M : (∀ i, α i) → Measure Ω}
    (h : DP ((Grouping.record ι).Adj RecRel.replace) (Curve.pureDP ε) M) :
    DP (G.Adj RecRel.replace) (Curve.pureDP (k * ε)) M := by
  have h' := Grouping.private_of_coveredBy hk RecRel.replace_isRefl h
  rwa [Curve.pureDP_pow] at h'

/-- The same for Gaussian DP: `μ` at record level gives `k μ` at group level. -/
example (G : Grouping ι U) {k : ℕ} (hk : G.CoveredBy (Grouping.record ι) k) {μ : ℝ}
    {M : (∀ i, α i) → Measure Ω}
    (h : DP ((Grouping.record ι).Adj RecRel.replace) (Curve.gdp μ) M) :
    DP (G.Adj RecRel.replace) (Curve.gdp (k * μ)) M := by
  have h' := Grouping.private_of_coveredBy hk RecRel.replace_isRefl h
  exact fun D D' hadj => (h' hadj).mono (Curve.gdp_pow_le μ k)

end Transfer

/-! ## Example 4: composition of an adaptive pipeline -/

section Compose

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A pipeline of adaptive stages. Stage `s` is `(ε_s, δ_s)`-close for the two data
sets. Then the final states are `(Σ ε_s, Σ δ_s)`-close. -/
example (stages : List (Stage Ω approxFam)) (P : Measure Ω) [IsProbabilityMeasure P] :
    Indist (Curve.approx ((stages.map (·.θ.1)).sum) ((stages.map (·.θ.2)).sum))
      (runStages P (stages.map (·.κ))) (runStages P (stages.map (·.η))) := by
  have h0 : Indist (Curve.approx 0 0) P P := by
    rw [Curve.approx_zero_zero]; exact Indist.refl P
  simpa using runStages_indist_approx stages h0

end Compose

/-! ## Example 5: post-processing -/

section Post

variable {D : Type*} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Each measurable function of a DP output is DP with the same curve. For example:
the evaluation score of a DP model, or text that the DP model generates. -/
example {Adj : D → D → Prop} {c : Curve} {M : D → Measure Ω} (h : DP Adj c M) {f : Ω → Ω'}
    (hf : Measurable f) : DP Adj c (fun a => (M a).map f) :=
  h.postprocess hf

end Post

/-! ## Example 6: a clipping tree (hierarchical clipping) -/

section Tree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tree for one user with the records `0` and `1`: clip each record to `1`, add,
then clip the user to `C`. -/
def userTree (C : ℝ) : ClipTree (Fin 2) :=
  .clip C (.add (.clip 1 (.leaf 0)) (.clip 1 (.leaf 1)))

/-- The output of the tree has norm at most `C`. -/
example {C : ℝ} (hC : 0 ≤ C) (x : Fin 2 → E) : ‖ClipTree.eval x (userTree C)‖ ≤ C :=
  ClipTree.norm_eval_clip_le hC x _

end Tree

/-! ## Example 7: a new noise distribution

To add a new mechanism, give a noise measure `ν` and prove one fact about it:
`IsGDPNoise ν σ` (a shift by `v` costs `‖v‖ / σ`). The framework then gives the
mechanism and its guarantee for each query and each adjacency relation. -/

section NewNoise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {D : Type*}

example (ν : Measure E) {σ : ℝ} (hσ : 0 < σ) (hν : IsGDPNoise ν σ) {Adj : D → D → Prop}
    {Δ : ℝ} {f : D → E} (hf : Sens Adj Δ f) :
    DP Adj (Curve.gdp (Δ / σ)) ((ShiftNoise.ofGDP ν σ hσ hν).mech f) :=
  gaussian_mechanism_gdp ν σ hσ hν hf

end NewNoise

/-! ## Example 8: two GDP mechanisms, one after the other

The composition theorem of Gaussian DP is a proved theorem (`gdp_composes`). The second
mechanism can read the output of the first one. The squares of the parameters add. -/

section GDPCompose

variable {D Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

example {Adj : D → D → Prop} {M₁ : D → Measure Ω₁} {M₂ : D → ProbabilityTheory.Kernel Ω₁ Ω₂}
    [∀ a, IsProbabilityMeasure (M₁ a)] [∀ a, ProbabilityTheory.IsMarkovKernel (M₂ a)]
    {μ₁ μ₂ : ℝ} (h₁ : DP Adj (Curve.gdp μ₁) M₁)
    (h₂ : ∀ a b, Adj a b → ∀ ω, Indist (Curve.gdp μ₂) (M₂ a ω) (M₂ b ω)) :
    DP Adj (Curve.gdp (Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2))) (compMech M₁ M₂) :=
  gdp_compMech h₁ h₂

end GDPCompose

/-! ## Example 9: a bound that cannot be made better

The Gaussian mechanism is `(Δ / σ)`-GDP. If one adjacent pair reaches the sensitivity
`Δ`, no smaller parameter is correct. So a mechanism that is `μ`-GDP has `Δ / σ ≤ μ`. -/

section Tight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {D : Type*}

example {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {Δ : ℝ} (hΔ : 0 < Δ) {f : D → E}
    (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) {μ : ℝ}
    (h : DP Adj (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f)) :
    Δ / σ ≤ μ :=
  (gaussian_mechanism_gdp_iff hσ hΔ hf hatt).mp h

end Tight

end DPLean.Examples
