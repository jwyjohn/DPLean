import DPLean.OneDirection.RandomShift
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Dominating pairs and adaptive composition

`Dominates P Q A B`: the hockey-stick divergence of `(A, B)` is at most that of `(P, Q)` for each
real `ε`. (Zhu, Dong and Wang call `(P, Q)` a dominating pair.) The main result is that
domination is stable under adaptive composition.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- `(P, Q)` dominates `(A, B)`: for each real `ε`, `H_ε(A ‖ B) ≤ H_ε(P ‖ Q)`. -/
def Dominates {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P Q : Measure Ω)
    (A B : Measure Ω') : Prop :=
  ∀ ε : ℝ, hockeyStick ε A B ≤ hockeyStick ε P Q

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Neyman–Pearson: the set `{β q < α p}` maximises `α P T - β Q T`. The statement has no
subtraction. -/
lemma neymanPearson_optimal {μ : Measure Ω} {p q : Ω → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (α β : ℝ≥0∞) {T : Set Ω} (hT : MeasurableSet T) :
    α * μ.withDensity p T + β * μ.withDensity q {y | β * q y < α * p y}
      ≤ β * μ.withDensity q T + α * μ.withDensity p {y | β * q y < α * p y} := by
  have hS : MeasurableSet {y | β * q y < α * p y} :=
    measurableSet_lt (hq.const_mul β) (hp.const_mul α)
  have key : ∀ (γ : ℝ≥0∞) {r : Ω → ℝ≥0∞}, Measurable r → ∀ {U : Set Ω}, MeasurableSet U →
      γ * μ.withDensity r U = ∫⁻ y, U.indicator (fun y => γ * r y) y ∂μ := by
    intro γ r hr U hU
    rw [withDensity_apply _ hU, ← lintegral_const_mul _ hr, lintegral_indicator hU]
  rw [key α hp hT, key β hq hS, key β hq hT, key α hp hS,
    ← lintegral_add_left ((hp.const_mul α).indicator hT),
    ← lintegral_add_left ((hq.const_mul β).indicator hT)]
  refine lintegral_mono fun y => ?_
  by_cases h1 : y ∈ T <;> by_cases h2 : β * q y < α * p y
  · simp [indicator, h1, h2, add_comm]
  · simpa [indicator, h1, h2] using not_lt.1 h2
  · simpa [indicator, h1, h2] using h2.le
  · simp [indicator, h1, h2]

/-- Domination with weights: if `(P, Q)` dominates `(A, B)`, then `α A S - β B S` is at most the
Neyman–Pearson value of `(P, Q)` with the same weights. -/
lemma Dominates.weighted {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} {p q : Ω → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q) [IsProbabilityMeasure (μ.withDensity p)]
    [IsProbabilityMeasure (μ.withDensity q)] {A B : Measure Ω'} [IsProbabilityMeasure A]
    (h : Dominates (μ.withDensity p) (μ.withDensity q) A B) {α β : ℝ≥0∞} (hα : α ≠ ∞)
    (hβ : β ≠ ∞) {S : Set Ω'} (hS : MeasurableSet S) :
    α * A S + β * μ.withDensity q {y | β * q y < α * p y}
      ≤ β * B S + α * μ.withDensity p {y | β * q y < α * p y} := by
  have hopt := fun {T : Set Ω} (hT : MeasurableSet T) =>
    neymanPearson_optimal (μ := μ) hp hq α β hT
  set T₀ : Set Ω := {y | β * q y < α * p y}
  set P := μ.withDensity p
  set Q := μ.withDensity q
  -- the empty event: the value is nonnegative
  have h0 : β * Q T₀ ≤ α * P T₀ := by simpa using hopt MeasurableSet.empty
  rcases eq_or_ne α 0 with rfl | hα0
  · simp only [zero_mul, zero_add, add_zero] at h0 ⊢
    exact h0.trans zero_le
  rcases eq_or_ne β 0 with rfl | hβ0
  · have h1 := hopt MeasurableSet.univ
    simp only [zero_mul, zero_add, add_zero, measure_univ, mul_one] at h1 ⊢
    exact (mul_le_of_le_one_right' prob_le_one).trans h1
  -- both weights are positive: use the level `log (β / α)`
  have hr0 : β / α ≠ 0 := (ENNReal.div_pos hβ0 hα).ne'
  have hrt : β / α ≠ ∞ := ENNReal.div_ne_top hβ hα0
  have hexp : ENNReal.ofReal (Real.exp (Real.log (β / α).toReal)) = β / α := by
    rw [Real.exp_log (ENNReal.toReal_pos hr0 hrt), ENNReal.ofReal_toReal hrt]
  have hQfin : β * Q T₀ ≠ ∞ := ENNReal.mul_ne_top hβ (measure_ne_top _ _)
  have hαr : ∀ z, α * (β / α * z) = β * z := fun z => by
    rw [← mul_assoc, ENNReal.mul_div_cancel hα0 hα]
  have hαd : α * ((α * P T₀ - β * Q T₀) / α) = α * P T₀ - β * Q T₀ :=
    ENNReal.mul_div_cancel hα0 hα
  have hPQ : hockeyStick (Real.log (β / α).toReal) P Q ≤ (α * P T₀ - β * Q T₀) / α := by
    rw [hockeyStick_le_iff, indist_approx_iff]
    intro T hT
    rw [hexp, ← ENNReal.mul_le_mul_iff_right hα0 hα, mul_add, hαr, hαd]
    refine (ENNReal.add_le_add_iff_right hQfin).1 ?_
    rw [add_assoc, tsub_add_cancel_of_le h0]
    exact hopt hT
  have hAB := indist_approx_iff.1 (hockeyStick_le_iff.1 ((h _).trans hPQ)) S hS
  rw [hexp, ← ENNReal.mul_le_mul_iff_right hα0 hα, mul_add, hαr, hαd] at hAB
  calc α * A S + β * Q T₀ ≤ β * B S + (α * P T₀ - β * Q T₀) + β * Q T₀ := by gcongr
    _ = _ := by rw [add_assoc, tsub_add_cancel_of_le h0]

/-- The order of the factors does not change the divergence of product measures. -/
lemma hockeyStick_prod_comm {U V : Type*} [MeasurableSpace U] [MeasurableSpace V] (ε : ℝ)
    (M N : Measure U) (M' N' : Measure V) [SFinite M] [SFinite N] [SFinite M'] [SFinite N'] :
    hockeyStick ε (M.prod M') (N.prod N') = hockeyStick ε (M'.prod M) (N'.prod N) := by
  rw [← Measure.prod_swap (μ := M) (ν := M'), ← Measure.prod_swap (μ := N) (ν := N')]
  exact (hockeyStick_map_equiv ε _ _ MeasurableEquiv.prodComm).symm

end Helpers

section Two

variable {Ω₁ Ω₂ X Y : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace X]
  [MeasurableSpace Y]

/-- Replace the second step by a dominating pair. -/
theorem hockeyStick_compProd_le {A B : Measure X} [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] {K L : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel L]
    {P₂ Q₂ : Measure Ω₂} [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (h : ∀ x, Dominates P₂ Q₂ (K x) (L x)) (ε : ℝ) :
    hockeyStick ε (A ⊗ₘ K) (B ⊗ₘ L) ≤ hockeyStick ε (A.prod P₂) (B.prod Q₂) := by
  -- densities of the first step with respect to `A + B`
  have hAl : A ≪ A + B := Measure.AbsolutelyContinuous.rfl.add_right _
  have hBl : B ≪ A + B := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  set a := A.rnDeriv (A + B)
  set b := B.rnDeriv (A + B)
  have ha : Measurable a := Measure.measurable_rnDeriv _ _
  have hb : Measurable b := Measure.measurable_rnDeriv _ _
  -- densities of the dominating pair with respect to `P₂ + Q₂`
  obtain ⟨μ, p, q, hp, hq, rfl, rfl⟩ : ∃ (μ : Measure Ω₂) (p q : Ω₂ → ℝ≥0∞), Measurable p ∧
      Measurable q ∧ P₂ = μ.withDensity p ∧ Q₂ = μ.withDensity q := by
    refine ⟨P₂ + Q₂, P₂.rnDeriv (P₂ + Q₂), Q₂.rnDeriv (P₂ + Q₂), Measure.measurable_rnDeriv _ _,
      Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ ?_).symm,
      (Measure.withDensity_rnDeriv_eq _ _ ?_).symm⟩
    · exact Measure.AbsolutelyContinuous.rfl.add_right _
    · rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  set c := ENNReal.ofReal (Real.exp ε)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  -- the Neyman–Pearson set of the product pair
  let T : Set (X × Ω₂) := {z | c * b z.1 * q z.2 < a z.1 * p z.2}
  have hT : MeasurableSet T :=
    measurableSet_lt (((hb.comp measurable_fst).const_mul c).mul (hq.comp measurable_snd))
      ((ha.comp measurable_fst).mul (hp.comp measurable_snd))
  have hH := apply_le_hockeyStick ε (A.prod (μ.withDensity p)) (B.prod (μ.withDensity q)) hT
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  have hfin : c * (B.prod (μ.withDensity q)) T ≠ ∞ := ENNReal.mul_ne_top hc (measure_ne_top _ _)
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  -- integrals against `A` and `B` become integrals against `A + B`
  have mK : Measurable fun x => K x (Prod.mk x ⁻¹' S) := Kernel.measurable_kernel_prodMk_left hS
  have mL : Measurable fun x => L x (Prod.mk x ⁻¹' S) := Kernel.measurable_kernel_prodMk_left hS
  have mP : Measurable fun x => (μ.withDensity p) (Prod.mk x ⁻¹' T) :=
    measurable_measure_prodMk_left hT
  have mQ : Measurable fun x => (μ.withDensity q) (Prod.mk x ⁻¹' T) :=
    measurable_measure_prodMk_left hT
  have main : (A ⊗ₘ K) S + c * (B.prod (μ.withDensity q)) T
      ≤ c * (B ⊗ₘ L) S + (A.prod (μ.withDensity p)) T := by
    rw [Measure.compProd_apply hS, Measure.compProd_apply hS, Measure.prod_apply hT,
      Measure.prod_apply hT, ← lintegral_rnDeriv_mul hAl mK.aemeasurable,
      ← lintegral_rnDeriv_mul hAl mP.aemeasurable, ← lintegral_rnDeriv_mul hBl mL.aemeasurable,
      ← lintegral_rnDeriv_mul hBl mQ.aemeasurable, ← lintegral_const_mul c (by exact hb.mul mQ),
      ← lintegral_const_mul c (by exact hb.mul mL), ← lintegral_add_left (by exact ha.mul mK),
      ← lintegral_add_left (by exact (hb.mul mL).const_mul c)]
    refine lintegral_mono_ae ?_
    filter_upwards [A.rnDeriv_lt_top (A + B), B.rnDeriv_lt_top (A + B)] with x hax hbx
    have := (h x).weighted hp hq (α := a x) (β := c * b x) hax.ne
      (ENNReal.mul_ne_top hc hbx.ne) (hS.preimage (measurable_prodMk_left (x := x)))
    rw [mul_assoc c, mul_assoc c] at this
    exact this
  calc _ ≤ _ := main
    _ ≤ c * (B ⊗ₘ L) S + (c * (B.prod (μ.withDensity q)) T + _) := by gcongr
    _ = _ := by ring

/-- **Adaptive composition of dominating pairs** (two steps). -/
theorem Dominates.compProd {A B : Measure X} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    {K L : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel L] {P₁ Q₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] {P₂ Q₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] (h₁ : Dominates P₁ Q₁ A B)
    (h₂ : ∀ x, Dominates P₂ Q₂ (K x) (L x)) :
    Dominates (P₁.prod P₂) (Q₁.prod Q₂) (A ⊗ₘ K) (B ⊗ₘ L) := by
  intro ε
  -- the second step
  refine (hockeyStick_compProd_le h₂ ε).trans ?_
  -- the first step: swap the coordinates and use constant kernels
  rw [hockeyStick_prod_comm ε A B, hockeyStick_prod_comm ε P₁ Q₁, ← Measure.compProd_const,
    ← Measure.compProd_const]
  exact hockeyStick_compProd_le (fun _ => by simpa using h₁) ε

end Two

section Run

variable {Y : Type*} [MeasurableSpace Y]

/-- The transcript of `T` adaptive steps. Step `t` sees the outputs of the steps before it. -/
noncomputable def adaptiveRun (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) : ∀ T : ℕ, Measure (Fin T → Y)
  | 0 => Measure.dirac Fin.elim0
  | T + 1 => ((adaptiveRun κ T) ⊗ₘ (κ T)).map (fun p => (Fin.snoc p.1 p.2 : Fin (T + 1) → Y))

/-- Appending the last output is measurable. -/
lemma measurable_snoc {T : ℕ} :
    Measurable fun p : (Fin T → Y) × Y => (Fin.snoc p.1 p.2 : Fin (T + 1) → Y) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using measurable_snd
  · simpa [Function.comp_def] using
      (measurable_pi_apply j).comp (measurable_fst (α := Fin T → Y) (β := Y))

/-- A product measure on `Fin (T + 1)`: split off the last coordinate. -/
lemma pi_map_piFinSuccAbove_last {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    [∀ t, IsProbabilityMeasure (P t)] (T : ℕ) :
    (Measure.pi fun t : Fin (T + 1) => P t).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => Ω) (Fin.last T))
      = (P T).prod (Measure.pi fun t : Fin T => P t) := by
  simpa using (measurePreserving_piFinSuccAbove (fun t : Fin (T + 1) => P t) (Fin.last T)).map_eq

instance adaptiveRun_isProbabilityMeasure (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y)
    [∀ t, IsMarkovKernel (κ t)] (T : ℕ) : IsProbabilityMeasure (adaptiveRun κ T) := by
  induction T with
  | zero => rw [adaptiveRun]; infer_instance
  | succ T ih =>
    rw [adaptiveRun]
    infer_instance

/-- **Adaptive composition of `T` steps.** If for each step and each history the pair of the
step is dominated by `(P t, Q t)`, then the two transcripts are dominated by the products. -/
theorem dominates_adaptiveRun {κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y}
    [∀ t, IsMarkovKernel (κ t)] [∀ t, IsMarkovKernel (κ' t)] {Ω : Type*} [MeasurableSpace Ω]
    {P Q : ℕ → Measure Ω} [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Q t)]
    (h : ∀ t hist, Dominates (P t) (Q t) (κ t hist) (κ' t hist)) (T : ℕ) :
    Dominates (Measure.pi fun t : Fin T => P t) (Measure.pi fun t : Fin T => Q t)
      (adaptiveRun κ T) (adaptiveRun κ' T) := by
  induction T with
  | zero =>
    intro ε
    -- both transcripts are the same point mass
    have h0 : ∀ R : ℕ → Measure Ω, (Measure.pi fun t : Fin 0 => R t).map
        (fun _ => (Fin.elim0 : Fin 0 → Y)) = Measure.dirac Fin.elim0 := fun R => by
      rw [Measure.pi_of_empty _ Fin.elim0, Measure.map_const, measure_univ, one_smul]
    rw [adaptiveRun, adaptiveRun]
    nth_rw 1 [← h0 P]
    rw [← h0 Q]
    exact hockeyStick_map_le ε _ _ measurable_const
  | succ T ih =>
    intro ε
    rw [adaptiveRun, adaptiveRun]
    refine (hockeyStick_map_le ε _ _ measurable_snoc).trans ?_
    refine ((ih.compProd (h T)) ε).trans (le_of_eq ?_)
    rw [hockeyStick_prod_comm, ← pi_map_piFinSuccAbove_last P T, ← pi_map_piFinSuccAbove_last Q T,
      hockeyStick_map_equiv]

end Run

end DPLean
