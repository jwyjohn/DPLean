import DPLean.Core.Composition
import DPLean.Core.GaussianMulti
import DPLean.Core.NormalCDF

/-!
# The composition theorem of Gaussian DP

This module proves the composition law of Gaussian DP (Dong, Roth and Su 2022,
Corollary 3.3): a `μ₁`-GDP first output, followed by a `μ₂`-GDP second output that can
depend on the first output, is `sqrt (μ₁² + μ₂²)`-GDP as a pair (`gdp_composes`).
The law is a theorem here. It is not a hypothesis.

## The proof

Let `Φ` be the standard normal CDF and `γ` the standard normal distribution.

1. A probability `x` has the representation `gdp μ x = γ {z | Φ (z - μ) ≤ x}`
   (`Curve.gdp_eq_measure`).
2. With this representation and the theorem of Fubini (two times), the integral
   `∫ gdp μ₂ (g ω) dQ` is at most the measure of a set `B` in the plane under a shifted
   product `γ ⊗ γ`. The shift is `(-μ₂, -μ₁)`. This step is an inequality, because it
   uses the hypothesis on `P` and `Q`. The integral `∫ g dP` is equal to the measure of
   the same set `B` under `γ ⊗ γ` (`lintegral_gdp_le`).
3. The Gaussian mechanism in dimension 2 (`isoGaussian_isGDPNoise`) bounds the first
   measure by `gdp (sqrt (μ₁² + μ₂²))` of the second (`gaussianReal_prod_shift_indist`).

The law is also the best possible: two Gaussian mechanisms reach it
(`gdp_composes_tight`).

## The sign of the parameters

The theorems `lintegral_gdp_le` and `gdp_composes` hold for all real `μ₁` and `μ₂`. The
usual reading of `μ`-GDP (a bound on the power of each test) needs `0 ≤ μ`; see
`Core/GDPTest.lean`. For a negative parameter the bound `sqrt (μ₁² + μ₂²)` is correct
but not the best one.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

universe u v

/-! ### The standard normal distribution in the plane -/

/-- The standard Gaussian on `EuclideanSpace ℝ (Fin 2)`, read in coordinates, is `γ ⊗ γ`. -/
private theorem stdGaussian_fin2_map :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun x => (x 0, x 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq]
  congr 1
  funext x
  simp [MeasurableEquiv.finTwoArrow, Fin.sum_univ_two]

/-- A unit linear form of `γ ⊗ γ` has the law `γ`. -/
private theorem gaussianReal_prod_map_lin {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => c₁ * p.1 + c₂ * p.2) =
      gaussianReal 0 1 := by
  have h : (fun p : ℝ × ℝ => c₁ * p.1 + c₂ * p.2) =
      (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (c₁ * ·) (c₂ * ·) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  change Measure.conv _ _ = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext; simp [hc]

/-- **A shift of the standard normal distribution in the plane.** The shift by `(a, b)`
is `sqrt (a² + b²)`-GDP. -/
theorem gaussianReal_prod_shift_indist (a b : ℝ) :
    Indist (Curve.gdp (Real.sqrt (a ^ 2 + b ^ 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ => (p.1 + a, p.2 + b)) := by
  set e : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x => (x 0, x 1) with he_def
  have he : Measurable e := by fun_prop
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have h := ((isoGaussian_isGDPNoise (E := EuclideanSpace ℝ (Fin 2)) one_pos).shift v).map he
  have hiso : isoGaussian (EuclideanSpace ℝ (Fin 2)) 1 = stdGaussian _ := by
    simp [isoGaussian, one_smul, Measure.map_id']
  have hnorm : ‖v‖ / 1 = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [div_one, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v, Real.norm_eq_abs, sq_abs]
  rw [hiso, hnorm, stdGaussian_fin2_map, Measure.map_map he (by fun_prop)] at h
  convert h using 1
  rw [← stdGaussian_fin2_map, Measure.map_map (by fun_prop) he]
  congr 1

/-- **A half-plane reaches the curve.** For each `t` there is a set with measure `Φ t`
before the shift by `(a, b)` and measure `Φ (t + sqrt (a² + b²))` after the shift. -/
theorem gaussianReal_prod_shift_halfplane (a b t : ℝ) :
    ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) S = Curve.stdNormalCDF t ∧
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          fun p : ℝ × ℝ => (p.1 + a, p.2 + b)) S =
        Curve.stdNormalCDF (t + Real.sqrt (a ^ 2 + b ^ 2)) := by
  set r := Real.sqrt (a ^ 2 + b ^ 2) with hr
  obtain ⟨c₁, c₂, hc, hcab⟩ : ∃ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 = 1 ∧ c₁ * a + c₂ * b = -r := by
    rcases eq_or_ne r 0 with h0 | h0
    · have hab : a ^ 2 + b ^ 2 = 0 := by
        have := Real.sq_sqrt (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2)
        rw [← hr, h0] at this; linarith
      have ha : a = 0 := by nlinarith
      have hb : b = 0 := by nlinarith
      exact ⟨1, 0, by norm_num, by simp [ha, hb, h0]⟩
    · have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      refine ⟨-a / r, -b / r, ?_, ?_⟩
      · field_simp; linarith
      · field_simp; linarith
  set L : ℝ × ℝ → ℝ := fun p => c₁ * p.1 + c₂ * p.2 with hL
  have hLm : Measurable L := by fun_prop
  have hlaw := gaussianReal_prod_map_lin hc
  refine ⟨L ⁻¹' Set.Iic t, hLm measurableSet_Iic, ?_, ?_⟩
  · rw [← Measure.map_apply hLm measurableSet_Iic, hlaw]; rfl
  · rw [Measure.map_apply (by fun_prop) (hLm measurableSet_Iic)]
    have hpre : (fun p : ℝ × ℝ => (p.1 + a, p.2 + b)) ⁻¹' (L ⁻¹' Set.Iic t) =
        L ⁻¹' Set.Iic (t + r) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Iic, hL]
      constructor <;> intro <;> nlinarith
    rw [hpre, ← Measure.map_apply hLm measurableSet_Iic, hlaw]; rfl

/-! ### The key inequality -/

/-- `γ {w | Φ w ≤ x} = x` for a probability `x`. -/
private theorem gaussianReal_stdNormalCDF_le {x : ℝ≥0∞} (hx : x ≤ 1) :
    gaussianReal 0 1 {w : ℝ | Curve.stdNormalCDF w ≤ x} = x := by
  have h := Curve.gdp_eq_measure 0 hx
  simp only [sub_zero, Curve.gdp_zero, Curve.one_apply] at h
  exact h.symm

/-- **The key inequality of GDP composition.** Let `P` and `Q` be `μ₁`-GDP close and
let `g` be a measurable function with values in `[0, 1]`. Then the `Q`-integral of
`gdp μ₂ ∘ g` is at most `gdp (sqrt (μ₁² + μ₂²))` of the `P`-integral of `g`. -/
theorem lintegral_gdp_le {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {μ₁ : ℝ}
    (h : Indist (Curve.gdp μ₁) P Q) (μ₂ : ℝ) {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hg1 : ∀ ω, g ω ≤ 1) :
    ∫⁻ ω, Curve.gdp μ₂ (g ω) ∂Q ≤
      Curve.gdp (Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2)) (∫⁻ ω, g ω ∂P) := by
  set γ := gaussianReal 0 1 with hγ
  set Φ := Curve.stdNormalCDF with hΦ
  have hΦm : Measurable Φ := Curve.measurable_stdNormalCDF
  -- The set `A c` in `Ω × ℝ`.
  have hA : ∀ c : ℝ, MeasurableSet {p : Ω × ℝ | Φ (p.2 - c) ≤ g p.1} := fun c =>
    measurableSet_le (hΦm.comp (measurable_snd.sub_const c)) (hg.comp measurable_fst)
  -- `F s = P {ω | Φ s ≤ g ω}` is measurable.
  set F : ℝ → ℝ≥0∞ := fun s => P {ω | Φ s ≤ g ω} with hF_def
  have hF : Measurable F := by
    have := measurable_measure_prodMk_right (μ := P) (hA 0)
    simpa [Set.preimage, sub_zero] using this
  have hF1 : ∀ s, F s ≤ 1 := fun s => prob_le_one
  -- Steps 1 and 2.
  have step12 : ∫⁻ ω, Curve.gdp μ₂ (g ω) ∂Q = ∫⁻ z, Q {ω | Φ (z - μ₂) ≤ g ω} ∂γ := by
    calc ∫⁻ ω, Curve.gdp μ₂ (g ω) ∂Q = ∫⁻ ω, γ {z | Φ (z - μ₂) ≤ g ω} ∂Q := by
          congr 1; funext ω; exact Curve.gdp_eq_measure μ₂ (hg1 ω)
      _ = (Q.prod γ) {p : Ω × ℝ | Φ (p.2 - μ₂) ≤ g p.1} := (Measure.prod_apply (hA μ₂)).symm
      _ = ∫⁻ z, Q {ω | Φ (z - μ₂) ≤ g ω} ∂γ := Measure.prod_apply_symm (hA μ₂)
  -- Step 3.
  have step3 : ∀ z, Q {ω | Φ (z - μ₂) ≤ g ω} ≤ Curve.gdp μ₁ (F (z - μ₂)) := fun z =>
    h (measurableSet_le measurable_const hg)
  -- Step 4.
  set B' : Set (ℝ × ℝ) := {p | Φ (p.2 - μ₁) ≤ F (p.1 - μ₂)} with hB'_def
  have hB' : MeasurableSet B' :=
    measurableSet_le (hΦm.comp (measurable_snd.sub_const _)) (hF.comp (measurable_fst.sub_const _))
  have step4 : ∫⁻ z, Curve.gdp μ₁ (F (z - μ₂)) ∂γ = (γ.prod γ) B' := by
    rw [Measure.prod_apply hB']
    congr 1; funext z; exact Curve.gdp_eq_measure μ₁ (hF1 _)
  -- Step 5.
  set B : Set (ℝ × ℝ) := {p | Φ p.2 ≤ F p.1} with hB_def
  have hB : MeasurableSet B := measurableSet_le (hΦm.comp measurable_snd) (hF.comp measurable_fst)
  have hsh : Measurable fun p : ℝ × ℝ => (p.1 + -μ₂, p.2 + -μ₁) := by fun_prop
  have step5 : (γ.prod γ) B' ≤ Curve.gdp (Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2)) ((γ.prod γ) B) := by
    have h5 := gaussianReal_prod_shift_indist (-μ₂) (-μ₁) hB
    rw [Measure.map_apply hsh hB, neg_sq, neg_sq, add_comm (μ₂ ^ 2)] at h5
    convert h5 using 2
    ext p
    simp only [hB'_def, hB_def, Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
  -- Step 6.
  have step6 : (γ.prod γ) B = ∫⁻ ω, g ω ∂P := by
    calc (γ.prod γ) B = ∫⁻ z, γ {w | Φ w ≤ F z} ∂γ := Measure.prod_apply hB
      _ = ∫⁻ z, F z ∂γ := by
          congr 1; funext z; exact gaussianReal_stdNormalCDF_le (hF1 z)
      _ = (P.prod γ) {p : Ω × ℝ | Φ (p.2 - 0) ≤ g p.1} := by
          rw [Measure.prod_apply_symm (hA 0)]; simp [F, sub_zero]
      _ = ∫⁻ ω, γ {z | Φ (z - 0) ≤ g ω} ∂P := Measure.prod_apply (hA 0)
      _ = ∫⁻ ω, g ω ∂P := by
          congr 1; funext ω; simp only [sub_zero]; exact gaussianReal_stdNormalCDF_le (hg1 ω)
  calc ∫⁻ ω, Curve.gdp μ₂ (g ω) ∂Q = ∫⁻ z, Q {ω | Φ (z - μ₂) ≤ g ω} ∂γ := step12
    _ ≤ ∫⁻ z, Curve.gdp μ₁ (F (z - μ₂)) ∂γ := lintegral_mono step3
    _ = (γ.prod γ) B' := step4
    _ ≤ _ := step5
    _ = _ := by rw [step6]

/-! ### The composition theorem -/

/-- **The composition theorem of Gaussian DP.** If the first outputs are `μ₁`-GDP
close and, from each first output, the second outputs are `μ₂`-GDP close, then the
joint outputs are `sqrt (μ₁² + μ₂²)`-GDP close. -/
theorem gdp_composes (μ₁ μ₂ : ℝ) :
    Composes.{u, v} (Curve.gdp μ₁) (Curve.gdp μ₂)
      (Curve.gdp (Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2))) := by
  refine ⟨fun {Ω₁ Ω₂} _ _ P Q _ _ κ η _ _ h₁ h₂ => ?_⟩
  intro S hS
  set g : Ω₁ → ℝ≥0∞ := fun ω => κ ω (Prod.mk ω ⁻¹' S) with hg_def
  have hg : Measurable g := Kernel.measurable_kernel_prodMk_left hS
  have hpt : ∀ ω, η ω (Prod.mk ω ⁻¹' S) ≤ Curve.gdp μ₂ (g ω) := fun ω =>
    h₂ ω (measurable_prodMk_left hS)
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
  exact (lintegral_mono hpt).trans
    (lintegral_gdp_le h₁ μ₂ hg fun ω => prob_le_one)

/-- **The composition theorem is the best possible.** There are two stages, the first
`μ₁`-GDP and the second `μ₂`-GDP, such that each curve `c` for the joint outputs is at
least `gdp (sqrt (μ₁² + μ₂²))` on the probabilities. The stages are two Gaussian
mechanisms. -/
theorem gdp_composes_tight {μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) :
    ∃ (P Q : Measure ℝ) (κ η : Kernel ℝ ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      Indist (Curve.gdp μ₁) P Q ∧ (∀ ω, Indist (Curve.gdp μ₂) (κ ω) (η ω)) ∧
      ∀ c : Curve, Indist c (P ⊗ₘ κ) (Q ⊗ₘ η) →
        ∀ p ≤ 1, Curve.gdp (Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2)) p ≤ c p := by
  set γ := gaussianReal 0 1 with hγ
  have hshift : ∀ μ : ℝ, 0 ≤ μ → Indist (Curve.gdp μ) γ (γ.map (· + μ)) := by
    intro μ hμ
    have := (gaussianReal_isGDPNoise 1 one_ne_zero).shift μ
    simpa [Real.norm_eq_abs, abs_of_nonneg hμ] using this
  refine ⟨γ, γ.map (· + μ₁), Kernel.const ℝ γ, Kernel.const ℝ (γ.map (· + μ₂)),
    inferInstance, inferInstance, inferInstance, ?_, hshift μ₁ h₁,
    fun ω => by simpa using hshift μ₂ h₂, ?_⟩
  · have : IsProbabilityMeasure (γ.map (· + μ₂)) := inferInstance
    infer_instance
  intro c hc
  have hP : γ ⊗ₘ Kernel.const ℝ γ = γ.prod γ := Measure.compProd_const
  have hQ : γ.map (· + μ₁) ⊗ₘ Kernel.const ℝ (γ.map (· + μ₂)) =
      (γ.prod γ).map fun p : ℝ × ℝ => (p.1 + μ₁, p.2 + μ₂) := by
    rw [Measure.compProd_const, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  rw [hP, hQ] at hc
  refine Curve.gdp_le_of_forall_stdNormalCDF ?_ ?_
  · have h1 := hc MeasurableSet.univ
    have : IsProbabilityMeasure ((γ.prod γ).map fun p : ℝ × ℝ => (p.1 + μ₁, p.2 + μ₂)) :=
      inferInstance
    simpa using h1
  · intro t
    obtain ⟨S, hS, hPS, hQS⟩ := gaussianReal_prod_shift_halfplane μ₁ μ₂ t
    have := hc hS
    rw [hPS, hQS] at this
    exact this

/-- Adaptive composition of two GDP mechanisms. -/
theorem gdp_compMech {D : Type*} {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {Adj : D → D → Prop} {M₁ : D → Measure Ω₁} {M₂ : D → Kernel Ω₁ Ω₂}
    [∀ a, IsProbabilityMeasure (M₁ a)] [∀ a, IsMarkovKernel (M₂ a)] {μ₁ μ₂ : ℝ}
    (h₁ : DP Adj (Curve.gdp μ₁) M₁)
    (h₂ : ∀ a b, Adj a b → ∀ ω, Indist (Curve.gdp μ₂) (M₂ a ω) (M₂ b ω)) :
    DP Adj (Curve.gdp (Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2))) (compMech M₁ M₂) :=
  (gdp_composes.{u, v} μ₁ μ₂).dp h₁ h₂

/-! ### Pipelines of GDP stages -/

section Stages

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The GDP family with a nonnegative parameter `μ`. -/
noncomputable def gdpFam (μ : ℝ≥0) : Curve := Curve.gdp μ

/-- The GDP composition law on nonnegative parameters. -/
private noncomputable def gdpOp (a b : ℝ≥0) : ℝ≥0 :=
  ⟨Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2), Real.sqrt_nonneg _⟩

/-- The fold of the GDP law over a list of stages is the root of the sum of squares. -/
private theorem foldl_gdp_eq (stages : List (Stage Ω gdpFam)) (μ₀ : ℝ≥0) :
    ((stages.foldl (fun acc s => gdpOp acc s.θ) μ₀ : ℝ≥0) : ℝ) =
      Real.sqrt ((μ₀ : ℝ) ^ 2 + (stages.map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum) := by
  induction stages generalizing μ₀ with
  | nil => simp
  | cons s ss ih =>
    have hop : ((gdpOp μ₀ s.θ : ℝ≥0) : ℝ) = Real.sqrt ((μ₀ : ℝ) ^ 2 + ((s.θ : ℝ≥0) : ℝ) ^ 2) :=
      rfl
    rw [List.foldl_cons, ih, hop, List.map_cons, List.sum_cons,
      Real.sq_sqrt (by positivity), add_assoc]

/-- **Composition of a GDP pipeline for a fixed pair of data sets.** The squares of the
`μ` values add. The stages can be adaptive. -/
theorem runStages_indist_gdp (stages : List (Stage Ω gdpFam))
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {μ₀ : ℝ≥0}
    (h0 : Indist (Curve.gdp μ₀) P Q) :
    Indist (Curve.gdp (Real.sqrt ((μ₀ : ℝ) ^ 2 + (stages.map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum)))
      (runStages P (stages.map (·.κ))) (runStages Q (stages.map (·.η))) := by
  have := runStages_indist (fam := gdpFam) (op := gdpOp)
    (fun a b => gdp_composes.{u, u} (a : ℝ) (b : ℝ)) stages (θ₀ := μ₀) h0
  simp only [gdpFam] at this
  rw [foldl_gdp_eq] at this
  exact this

end Stages

end DPLean
