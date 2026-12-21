import DPLean.Paper.Result6Sandwich
import DPLean.Core.GaussianTight

/-!
# Result 6: the exact `T`-step formula for the homogeneous Gaussian instance

Proposition 6 of the paper gives the `T`-step closed form
`δ_T(ε) = E_{K ~ Bin(T, q)} [δ_Gauss(ε; a sqrt K / s)]` for a fine unit inside a coarse
unit with a visible carrier. `prop6_T_steps` (`Paper/Result6.lean`) is the upper bound for
given per-pattern bounds `δ k`. This file proves the Gaussian instance exactly.

The instance. It is a product experiment with `T` independent steps. In each step the
coarse unit is sampled with probability `q`, independently. If it is not sampled, both
sides give the same mark (`Sum.inr ()`). If it is sampled, the output is a real number:
an independent sample of `N(0, s²)` without the fine unit and of `N(a, s²)` with it. So
the output type of a step is `ℝ ⊕ Unit`, and the sampling pattern is visible
(`visibleSteps`). Here `a > 0`, `s > 0`, `ε ≥ 0`, and the closeness is one-sided.

This is the dominating pair of the paper for the visible-carrier case, with the real
coordinate in units of the noise. The theorem is about this experiment. It does not
give exact accounting for adaptive sampled training, for steps with different shifts,
or for a carrier that is not visible.

* `onSteps_gauss_iff`: for each pattern `A` of `k = |A|` sampled steps, the pattern pair is
  `(ε, δ)`-close if and only if `δ_Gauss(ε; a sqrt k / s) ≤ δ`. This includes `k = 0`
  (equal laws, and `δ_Gauss(ε; 0) = 0`).
* `prop6_T_steps_gauss_iff`: the `T`-step pair is `(ε, δ')`-close if and only if
  `Σ_k C(T, k) q^k (1 - q)^(T - k) δ_Gauss(ε; a sqrt k / s) ≤ δ'`. So the binomial
  closed form of the paper is the exact best `δ` of this instance.
* `prop6_union_iff`: the bound `Σ_k w_k δ_k` of `prop6_union` is exact when one measurable
  set `S` gives equality for each component at once: `Q_k S = e^ε R S + δ_k` (also for
  the components with `δ_k = 0`). This condition is strong. For `ε > 0` and a component
  equal to `R` with `δ_k = 0` it forces `R S = 0`, so shifted Gaussian components do not
  satisfy it. The theorem shows that `prop6_union` cannot be improved in general; it
  does not give the exact value of a Gaussian mixture.

Method. A pattern output is the image of `N(0, s² I)` (or its shift by `a` in each sampled
coordinate) on `EuclideanSpace ℝ A` under a measurable map with a measurable left
inverse. So the pattern pair is exactly as close as the Gaussian shift pair, whose exact
profile is `isoGaussian_approx_iff`, with shift norm `a sqrt k`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Paper

/-- Restriction of a measure on a full product to the coordinates in `A`. -/
private theorem pi_map_restrict_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : ι => ν).map (fun x (i : A) => x i) = Measure.pi fun _ : A => ν := by
  have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) (· ∈ A)).map_eq
  have hf : (fun x (i : A) => x i) = Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : ι => ℝ) (· ∈ A)) := rfl
  rw [hf, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), h,
    Measure.map_fst_prod, measure_univ, one_smul]
  congr; exact Subsingleton.elim _ _

/-- The embedding of the coordinates in `A` into the visible-carrier outputs. -/
private noncomputable def embA {T : ℕ} (A : Finset (Fin T)) (z : EuclideanSpace ℝ A) :
    Fin T → ℝ ⊕ Unit :=
  fun t => if h : t ∈ A then Sum.inl (z.ofLp ⟨t, h⟩) else Sum.inr ()

/-- The left inverse of `embA`. -/
private noncomputable def retA {T : ℕ} (A : Finset (Fin T)) (y : Fin T → ℝ ⊕ Unit) :
    EuclideanSpace ℝ A :=
  WithLp.toLp 2 fun i : A => Sum.elim id (fun _ => 0) (y i)

private theorem measurable_embA {T : ℕ} (A : Finset (Fin T)) : Measurable (embA A) := by
  refine measurable_pi_iff.2 fun t => ?_
  unfold embA
  by_cases h : t ∈ A
  · simp only [h, dite_true]
    exact measurable_inl.comp ((measurable_pi_apply _).comp (WithLp.measurable_ofLp _ _))
  · simp only [h, dite_false]; exact measurable_const

private theorem measurable_retA {T : ℕ} (A : Finset (Fin T)) : Measurable (retA A) := by
  refine (WithLp.measurable_toLp _ _).comp (measurable_pi_iff.2 fun i => ?_)
  exact (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)

private theorem retA_embA {T : ℕ} (A : Finset (Fin T)) : retA A ∘ embA A = id := by
  funext z
  simp [retA, embA]

/-- The affine image `s y + m` of `N(0, 1)` is `N(m, s²)`. -/
private theorem gaussianReal_affine (s : ℝ≥0) (m : ℝ) :
    (gaussianReal 0 1).map (fun y => (s : ℝ) * y + m) = gaussianReal m (s ^ 2) := by
  have : (fun y => (s : ℝ) * y + m) = (· + m) ∘ ((s : ℝ) * ·) := rfl
  rw [this, ← Measure.map_map (measurable_add_const m) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · simp
  · ext; simp

/-- The constant vector `m` on the coordinates in `A`. -/
private noncomputable def constA {T : ℕ} (A : Finset (Fin T)) (m : ℝ) : EuclideanSpace ℝ A :=
  WithLp.toLp 2 fun _ => m

/-- The product of `N(m, s²)` over `A` is the shift of `N(0, s² I)` by the constant `m`. -/
private theorem pi_gauss_eq_iso {T : ℕ} (A : Finset (Fin T)) (s : ℝ≥0) (m : ℝ) :
    (Measure.pi fun _ : A => gaussianReal m (s ^ 2)).map (WithLp.toLp 2) =
      (isoGaussian (EuclideanSpace ℝ A) s).map (· + constA A m) := by
  have h1 : (Measure.pi fun _ : A => gaussianReal m (s ^ 2)) =
      (Measure.pi fun _ : A => gaussianReal 0 1).map (fun x i => (s : ℝ) * x i + m) := by
    rw [Measure.pi_map_pi (f := fun _ y => (s : ℝ) * y + m)
      (fun _ => (measurable_id.const_mul _ |>.add_const _).aemeasurable)]
    simp_rw [gaussianReal_affine]
  rw [h1, isoGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_toLp _ _)
      (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp _ _)]
  congr 1

/-- The pattern output as an image of the product over all steps. -/
private theorem onSteps_eq_map {T : ℕ} (A : Finset (Fin T)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    onSteps A (fun _ => ν) =
      ((Measure.pi fun _ : A => ν).map (WithLp.toLp 2)).map (embA A) := by
  classical
  let f : Fin T → ℝ → ℝ ⊕ Unit := fun t =>
    if t ∈ A then Sum.inl else fun _ => Sum.inr ()
  have hf : ∀ t, Measurable (f t) := fun t => by
    simp only [f]; split_ifs
    · exact measurable_inl
    · exact measurable_const
  have hmap : ∀ t, ν.map (f t) =
      (if t ∈ A then ν.map Sum.inl else Measure.dirac (Sum.inr ()) : Measure (ℝ ⊕ Unit)) :=
    fun t => by
      simp only [f]; split_ifs
      · rfl
      · rw [Measure.map_const, measure_univ, one_smul]
  have : ∀ t, SigmaFinite (ν.map (f t)) := fun t => by rw [hmap t]; split_ifs <;> infer_instance
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin T => ν) (fun t => (hf t).aemeasurable)
  simp_rw [hmap] at h1
  rw [onSteps, ← h1, Measure.map_map (measurable_embA A) (WithLp.measurable_toLp _ _),
    ← pi_map_restrict_sub A ν, Measure.map_map
      ((measurable_embA A).comp (WithLp.measurable_toLp _ _)) (by fun_prop)]
  congr 1
  funext x
  funext t
  simp only [Function.comp, embA, f]
  split_ifs with h <;> rfl

/-- A measurable map with a measurable left inverse keeps closeness in both directions. -/
private theorem indist_map_iff_of_leftInverse {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y]
    {c : Curve} {μ ν : Measure X} {f : X → Y} {r : Y → X} (hf : Measurable f)
    (hr : Measurable r) (hrf : r ∘ f = id) :
    Indist c (μ.map f) (ν.map f) ↔ Indist c μ ν := by
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  have := h.map hr
  rwa [Measure.map_map hr hf, Measure.map_map hr hf, hrf, Measure.map_id, Measure.map_id] at this

/-- The norm of the constant vector `a` on `A` is `a sqrt |A|`. -/
private theorem norm_constA {T : ℕ} (A : Finset (Fin T)) {a : ℝ} (ha : 0 ≤ a) :
    ‖constA A a‖ = a * Real.sqrt A.card := by
  rw [EuclideanSpace.norm_eq]
  simp only [constA, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha, mul_comm]

/-- The Gaussian profile at `μ = 0` is zero for `ε ≥ 0`. -/
theorem deltaGauss_zero {ε : ℝ} (hε : 0 ≤ ε) : deltaGauss ε 0 = 0 := by
  simp only [deltaGauss, div_zero, zero_div, add_zero, sub_zero]
  refine tsub_eq_zero_of_le (le_mul_of_one_le_left zero_le ?_)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)

/-- **Pattern profile of the homogeneous Gaussian instance.** Let `a > 0`, `s > 0`,
`ε ≥ 0`. For each set `A` of sampled steps, with `k = |A|`, the pattern outputs of the step
laws `N(0, s²)` and `N(a, s²)` are `(ε, δ)`-close if and only if
`δ_Gauss(ε; a sqrt k / s) ≤ δ`. For `k = 0` both sides always hold. -/
theorem onSteps_gauss_iff {T : ℕ} (A : Finset (Fin T)) {a : ℝ} (ha : 0 < a) {s : ℝ≥0}
    (hs : 0 < s) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    Indist (Curve.approx ε δ) (onSteps A fun _ => gaussianReal 0 (s ^ 2))
        (onSteps A fun _ => gaussianReal a (s ^ 2)) ↔
      deltaGauss ε (a * Real.sqrt A.card / s) ≤ δ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · -- no sampled step: the two outputs are equal
    have he : (onSteps (∅ : Finset (Fin T)) fun _ => gaussianReal 0 (s ^ 2)) =
        onSteps ∅ fun _ => gaussianReal a (s ^ 2) := by simp [onSteps]
    rw [he, Finset.card_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_div,
      deltaGauss_zero hε]
    refine ⟨fun _ => zero_le, fun _ S _ => ?_⟩
    rw [Curve.approx_apply]
    refine le_add_right (le_mul_of_one_le_left zero_le ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  · rw [onSteps_eq_map, onSteps_eq_map, pi_gauss_eq_iso, pi_gauss_eq_iso,
      indist_map_iff_of_leftInverse (measurable_embA A) (measurable_retA A) (retA_embA A)]
    have h0 : constA A 0 = 0 := by ext; simp [constA]
    have hne : constA A a ≠ 0 := by
      intro h
      obtain ⟨t, ht⟩ := hA
      have := congrArg (fun z : EuclideanSpace ℝ A => z ⟨t, ht⟩) h
      simp [constA] at this
      exact ha.ne' this
    simp_rw [h0, add_zero, Measure.map_id']
    rw [isoGaussian_approx_iff (NNReal.coe_pos.2 hs) hne hε, norm_constA A ha.le]

/-- **Proposition 6, `T` steps, exact for the Gaussian instance.** Let `q ≤ 1`, `ε ≥ 0`,
`a > 0`, `s > 0`. The `T` steps are independent; each one is sampled with probability
`q`, shows a common mark if it is not sampled, and gives an independent sample of
`N(0, s²)` (without the fine unit) or `N(a, s²)` (with it) if it is sampled. The
`T`-step pair is `(ε, δ')`-close (one-sided) if and only if
`Σ_{k ≤ T} C(T, k) q^k (1 - q)^(T - k) δ_Gauss(ε; a sqrt k / s) ≤ δ'`. So the best `δ` is
`E_{K ~ Bin(T, q)} [δ_Gauss(ε; a sqrt K / s)]`. -/
theorem prop6_T_steps_gauss_iff {T : ℕ} {q : ℝ≥0∞} (hq : q ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) {a : ℝ} (ha : 0 < a) {s : ℝ≥0} (hs : 0 < s) {δ' : ℝ≥0∞} :
    Indist (Curve.approx ε δ') (visibleSteps q fun _ : Fin T => gaussianReal 0 (s ^ 2))
        (visibleSteps q fun _ : Fin T => gaussianReal a (s ^ 2)) ↔
      ∑ k ∈ range (T + 1), (T.choose k : ℝ≥0∞) * q ^ k * (1 - q) ^ (T - k) *
        deltaGauss ε (a * Real.sqrt k / s) ≤ δ' := by
  -- regroup the sum over patterns by their size
  have hreg : ∑ A : Finset (Fin T), q ^ A.card * (1 - q) ^ (T - A.card) *
      deltaGauss ε (a * Real.sqrt A.card / s) =
      ∑ k ∈ range (T + 1), (T.choose k : ℝ≥0∞) * q ^ k * (1 - q) ^ (T - k) *
        deltaGauss ε (a * Real.sqrt k / s) := by
    rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
      (fun k => q ^ k * (1 - q) ^ (T - k) * deltaGauss ε (a * Real.sqrt k / s))]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  constructor
  · intro h
    obtain ⟨δA, hA, hsum⟩ := prop6_T_steps_converse hq _ _ h
    rw [← hreg]
    refine le_trans (Finset.sum_le_sum fun A _ => ?_) hsum
    gcongr
    exact (onSteps_gauss_iff A ha hs hε).1 (hA A)
  · intro h
    exact (prop6_T_steps hq (fun k => deltaGauss ε (a * Real.sqrt k / s)) _ _
      fun A => (onSteps_gauss_iff A ha hs hε).2 le_rfl).mono (Curve.approx_mono le_rfl h)

/-- **Proposition 6, case 1, exact under a common test set.** In the setting of
`prop6_union` (weights `w` with sum `1` on `s`, each component `(ε, δ k)`-close to `R`), let
`R` be finite and let one measurable set `S` give equality for each component:
`Q k S = e^ε R S + δ k` for each `k ∈ s` (also when `δ k = 0`). Then the mixture is `(ε, δ')`-close to `R` if and
only if `Σ_k w k δ k ≤ δ'`. -/
theorem prop6_union_iff {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} {ε : ℝ} (s : Finset κ)
    (w δ : κ → ℝ≥0∞) (R : Measure Ω) [IsFiniteMeasure R] (Q : κ → Measure Ω)
    (hw : ∑ k ∈ s, w k = 1) (h : ∀ k ∈ s, Indist (Curve.approx ε (δ k)) R (Q k))
    {S : Set Ω} (hS : MeasurableSet S)
    (hbest : ∀ k ∈ s, Q k S = ENNReal.ofReal (Real.exp ε) * R S + δ k) {δ' : ℝ≥0∞} :
    Indist (Curve.approx ε δ') R (∑ k ∈ s, w k • Q k) ↔
      ∑ k ∈ s, w k * δ k ≤ δ' := by
  refine ⟨fun h' => ?_, fun hle =>
    (prop6_union s w δ R Q hw h).mono (Curve.approx_mono le_rfl hle)⟩
  have h1 := h' hS
  rw [Curve.approx_apply] at h1
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul] at h1
  rw [Finset.sum_congr rfl fun k hk => by rw [hbest k hk], Finset.sum_congr rfl
    fun k _ => mul_add (w k) _ _, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul] at h1
  exact (ENNReal.add_le_add_iff_left
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R S))).1 h1

end DPLean.Paper
