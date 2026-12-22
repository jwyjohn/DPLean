import Mathlib

/-!
# Shuffling: the one-step inequality

Notation. `A` and `B` are the output laws of the differing user (data `a` and data `b`), `R u` is
the output law of another user `u`. The pair satisfies

* `(p, β)`-variation: `A ≤ p B`, `B ≤ p A`, and the total variation distance is at most `β`;
* `q`-ratio: `A ≤ q R u` and `B ≤ q R u`.

For a local randomizer that is `ε₀`-DP, `p = q = e^ε₀` and `β = (p - 1) / (p + 1)`.

The idea: the measure `M = max(A, B) / q` is a common part of all laws `R u`. The rest `R u - M`
is not visible in the difference `A - γ B`. A chord of a convex function then gives the worst case.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DPLean

/-- `(p, β)`-variation of `(A, B)` and `q`-ratio with respect to the family `R`. -/
structure VariationRatio {Z ι : Type*} [MeasurableSpace Z] (p q β : ℝ) (A B : Measure Z)
    (R : ι → Measure Z) : Prop where
  ab : ∀ S, MeasurableSet S → A S ≤ ENNReal.ofReal p * B S
  ba : ∀ S, MeasurableSet S → B S ≤ ENNReal.ofReal p * A S
  tv : ∀ S, MeasurableSet S → A S ≤ B S + ENNReal.ofReal β
  qa : ∀ u S, MeasurableSet S → A S ≤ ENNReal.ofReal q * R u S
  qb : ∀ u S, MeasurableSet S → B S ≤ ENNReal.ofReal q * R u S

/-- The range of the parameters. `β ≤ (p - 1) / (p + 1)` is the largest total variation that a
ratio `p` allows. `1 + β ≤ q` says that the common part has mass at most `1`. -/
structure CloneParams (p q β : ℝ) : Prop where
  one_lt_p : 1 < p
  beta_nonneg : 0 ≤ β
  beta_le : β * (p + 1) ≤ p - 1
  one_add_beta_le : 1 + β ≤ q

/-- Probability of the symbol `A` (and of the symbol `B`) for the other users. -/
noncomputable def cloneR (p q β : ℝ) : ℝ := β * p / ((p - 1) * q)

/-- Probability of the symbol `C` (the common part) for the other users. -/
noncomputable def cloneS (p q β : ℝ) : ℝ := (1 - β * (p + 1) / (p - 1)) / q

/-- One step of the worst-case value: the mean of `V (c + X)`, where the score `X` has the four
values `q - γ q / p`, `q / p - γ q`, `q (1 - γ)`, `0`. -/
noncomputable def cloneStep (p q β γ : ℝ) (V : ℝ → ℝ) (c : ℝ) : ℝ :=
  cloneR p q β * V (c + (q - γ * (q / p))) + cloneR p q β * V (c + (q / p - γ * q))
    + cloneS p q β * V (c + q * (1 - γ)) + (1 - 2 * cloneR p q β - cloneS p q β) * V c

/-- The worst-case value after `k` steps: `E (c + X₁ + ⋯ + X_k)₊`. -/
noncomputable def cloneValue (p q β γ : ℝ) : ℕ → ℝ → ℝ
  | 0, c => max c 0
  | k + 1, c => cloneStep p q β γ (cloneValue p q β γ k) c

lemma CloneParams.cloneR_nonneg {p q β : ℝ} (h : CloneParams p q β) : 0 ≤ cloneR p q β := by
  have h1 := h.one_lt_p
  have h2 := h.beta_nonneg
  have h3 := h.one_add_beta_le
  unfold cloneR
  exact div_nonneg (mul_nonneg h2 (by linarith)) (mul_nonneg (by linarith) (by linarith))

lemma CloneParams.cloneS_nonneg {p q β : ℝ} (h : CloneParams p q β) : 0 ≤ cloneS p q β := by
  have h1 := h.one_lt_p
  have h2 := h.beta_nonneg
  have h3 := h.one_add_beta_le
  have h4 : β * (p + 1) / (p - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h.beta_le
  unfold cloneS
  exact div_nonneg (by linarith) (by linarith)

lemma CloneParams.two_mul_cloneR_add_cloneS {p q β : ℝ} (h : CloneParams p q β) :
    2 * cloneR p q β + cloneS p q β = (1 + β) / q := by
  have h1 : p - 1 ≠ 0 := by linarith [h.one_lt_p]
  have h2 : q ≠ 0 := by linarith [h.beta_nonneg, h.one_add_beta_le]
  unfold cloneR cloneS
  field_simp
  ring

private lemma Clone.rest_nonneg {p q β : ℝ} (h : CloneParams p q β) :
    0 ≤ 1 - 2 * cloneR p q β - cloneS p q β := by
  have h1 := h.two_mul_cloneR_add_cloneS
  have h2 : (1 + β) / q ≤ 1 := by
    rw [div_le_one (by linarith [h.beta_nonneg, h.one_add_beta_le])]
    exact h.one_add_beta_le
  linarith

private lemma Clone.convexOn_shift {V : ℝ → ℝ} (hV : ConvexOn ℝ univ V) (d : ℝ) :
    ConvexOn ℝ univ (fun c => V (c + d)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hV.2 (mem_univ (x + d)) (mem_univ (y + d)) ha hb hab
  have e : a • x + b • y + d = a • (x + d) + b • (y + d) := by
    simp only [smul_eq_mul]
    linear_combination (-d) * hab
  simpa only [e] using h

lemma convexOn_cloneStep {p q β γ : ℝ} (h : CloneParams p q β) {V : ℝ → ℝ}
    (hV : ConvexOn ℝ univ V) : ConvexOn ℝ univ (cloneStep p q β γ V) := by
  have h1 := (Clone.convexOn_shift hV (q - γ * (q / p))).smul h.cloneR_nonneg
  have h2 := (Clone.convexOn_shift hV (q / p - γ * q)).smul h.cloneR_nonneg
  have h3 := (Clone.convexOn_shift hV (q * (1 - γ))).smul h.cloneS_nonneg
  have h4 := hV.smul (Clone.rest_nonneg h)
  exact ((h1.add h2).add h3).add h4

lemma convexOn_cloneValue {p q β γ : ℝ} (h : CloneParams p q β) (k : ℕ) :
    ConvexOn ℝ univ (cloneValue p q β γ k) := by
  induction k with
  | zero => exact (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  | succ k ih => exact convexOn_cloneStep h ih

lemma cloneValue_nonneg {p q β γ : ℝ} (h : CloneParams p q β) (k : ℕ) (c : ℝ) :
    0 ≤ cloneValue p q β γ k c := by
  induction k generalizing c with
  | zero => exact le_max_right _ _
  | succ k ih =>
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h.cloneR_nonneg (ih _))
      (mul_nonneg h.cloneR_nonneg (ih _))) (mul_nonneg h.cloneS_nonneg (ih _)))
      (mul_nonneg (Clone.rest_nonneg h) (ih _))

/-! ### Convexity: the two inequalities for real numbers -/

private lemma Clone.jensen {V : ℝ → ℝ} (hV : ConvexOn ℝ univ V) (x y : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : V (s * x + t * y) ≤ s * V x + t * V y :=
  hV.2 (mem_univ x) (mem_univ y) hs ht hst

/-- The chord inequality: the total weight `2p` on the two end points against the weights `p + 1`
on the centre and `p - 1` on `0`. -/
private lemma Clone.chord {p q γ : ℝ} (hp : 1 < p) (hγ1 : 1 ≤ γ * p) (hγ2 : γ ≤ p)
    {V : ℝ → ℝ} (hV : ConvexOn ℝ univ V) (c : ℝ) :
    (p + 1) * V (c + q * (1 - γ)) + (p - 1) * V c
      ≤ p * (V (c + (q - γ * (q / p))) + V (c + (q / p - γ * q))) := by
  have hp0 : 0 < p := by linarith
  have hγ : 0 < γ := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hp0.le
    linarith
  have hγ' : 0 < 1 + γ := by linarith
  have hp1 : 0 < p - 1 := by linarith
  -- the centre is a convex combination of the end points
  have h1 := Clone.jensen hV (c + (q - γ * (q / p))) (c + (q / p - γ * q))
    (s := 1 / (1 + γ)) (t := γ / (1 + γ)) (by positivity) (by positivity) (by field_simp)
  -- the point `0` is a convex combination of the end points
  have h2 := Clone.jensen hV (c + (q - γ * (q / p))) (c + (q / p - γ * q))
    (s := (γ * p - 1) / ((1 + γ) * (p - 1))) (t := (p - γ) / ((1 + γ) * (p - 1)))
    (div_nonneg (by linarith) (by positivity)) (div_nonneg (by linarith) (by positivity))
    (by field_simp; ring)
  have e1 : 1 / (1 + γ) * (c + (q - γ * (q / p))) + γ / (1 + γ) * (c + (q / p - γ * q))
      = c + q * (1 - γ) := by
    field_simp
    ring
  have e2 : (γ * p - 1) / ((1 + γ) * (p - 1)) * (c + (q - γ * (q / p)))
      + (p - γ) / ((1 + γ) * (p - 1)) * (c + (q / p - γ * q)) = c := by
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ p + 1)
  have h4 := mul_le_mul_of_nonneg_left h2 hp1.le
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  field_simp
  ring

/-- For a convex `V` and `1 / p ≤ γ ≤ p`, `cloneStep` is monotone in the total variation parameter. -/
private lemma Clone.cloneStep_mono {p q γ τ β : ℝ} (hp : 1 < p) (hq : 0 < q) (hγ1 : 1 ≤ γ * p)
    (hγ2 : γ ≤ p) {V : ℝ → ℝ} (hV : ConvexOn ℝ univ V) (c : ℝ) (hτ : τ ≤ β) :
    cloneStep p q τ γ V c ≤ cloneStep p q β γ V c := by
  have h := Clone.chord (q := q) hp hγ1 hγ2 hV c
  have hp1 : 0 < p - 1 := by linarith
  have key : cloneStep p q β γ V c - cloneStep p q τ γ V c = (β - τ) / (q * (p - 1)) *
      (p * (V (c + (q - γ * (q / p))) + V (c + (q / p - γ * q)))
        - ((p + 1) * V (c + q * (1 - γ)) + (p - 1) * V c)) := by
    unfold cloneStep cloneR cloneS
    field_simp
    ring
  have : 0 ≤ cloneStep p q β γ V c - cloneStep p q τ γ V c := by
    rw [key]
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (by linarith)
  linarith

/-- The pointwise bound. `a` and `b` are the densities of the two laws of the differing user. -/
private lemma Clone.pointwise {p q γ : ℝ} (hp : 1 < p) (hq : 0 < q) {V : ℝ → ℝ}
    (hV : ConvexOn ℝ univ V) {c f g a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ p * b)
    (hba : b ≤ p * a) (hfg : ∀ x, f + x * g ≤ V (c + x)) :
    a * g - γ * (b * g) + q⁻¹ * max a b * f
      ≤ p / (q * (p - 1)) * (max (a - b) 0 * V (c + (q - γ * (q / p)))
          + max (b - a) 0 * V (c + (q / p - γ * q)))
        + (q⁻¹ * max a b - p / (q * (p - 1)) * (max (a - b) 0 + max (b - a) 0))
          * V (c + q * (1 - γ)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases le_total b a with h | h
  · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ a - b),
      max_eq_right (by linarith : b - a ≤ 0)]
    rcases ha.eq_or_lt with h0 | h0
    · obtain rfl : b = 0 := by linarith
      simp [← h0]
    have h1 := Clone.jensen hV (c + (q - γ * (q / p))) (c + q * (1 - γ))
      (s := (a - b) * p / (a * (p - 1))) (t := (p * b - a) / (a * (p - 1)))
      (div_nonneg (mul_nonneg (by linarith) hp0.le) (by positivity))
      (div_nonneg (by linarith) (by positivity)) (by field_simp; ring)
    have e1 : (a - b) * p / (a * (p - 1)) * (c + (q - γ * (q / p)))
        + (p * b - a) / (a * (p - 1)) * (c + q * (1 - γ)) = c + q * (a - γ * b) / a := by
      field_simp
      ring
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left ((hfg _).trans h1) (by positivity : 0 ≤ q⁻¹ * a)
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · field_simp
      ring
    · field_simp
      ring
  · rw [max_eq_right h, max_eq_right (by linarith : a - b ≤ 0),
      max_eq_left (by linarith : 0 ≤ b - a)]
    rcases hb.eq_or_lt with h0 | h0
    · obtain rfl : a = 0 := by linarith
      simp [← h0]
    have h1 := Clone.jensen hV (c + (q / p - γ * q)) (c + q * (1 - γ))
      (s := (b - a) * p / (b * (p - 1))) (t := (p * a - b) / (b * (p - 1)))
      (div_nonneg (mul_nonneg (by linarith) hp0.le) (by positivity))
      (div_nonneg (by linarith) (by positivity)) (by field_simp; ring)
    have e1 : (b - a) * p / (b * (p - 1)) * (c + (q / p - γ * q))
        + (p * a - b) / (b * (p - 1)) * (c + q * (1 - γ)) = c + q * (a - γ * b) / b := by
      field_simp
      ring
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left ((hfg _).trans h1) (by positivity : 0 ≤ q⁻¹ * b)
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · field_simp
      ring
    · field_simp
      ring

/-! ### The common part `max(A, B) / q` -/

/-- The density of `max(A, B) / q` with respect to `A + B`. -/
private noncomputable def Clone.dens {Z : Type*} [MeasurableSpace Z] (q : ℝ) (A B : Measure Z)
    (z : Z) : ℝ≥0∞ :=
  (ENNReal.ofReal q)⁻¹ * max (A.rnDeriv (A + B) z) (B.rnDeriv (A + B) z)

/-- The measure `max(A, B) / q`. -/
private noncomputable def Clone.common {Z : Type*} [MeasurableSpace Z] (q : ℝ)
    (A B : Measure Z) : Measure Z :=
  (A + B).withDensity (Clone.dens q A B)

private lemma Clone.measurable_dens {Z : Type*} [MeasurableSpace Z] (q : ℝ) (A B : Measure Z) :
    Measurable (Clone.dens q A B) :=
  ((Measure.measurable_rnDeriv _ _).max (Measure.measurable_rnDeriv _ _)).const_mul _

private lemma Clone.ac_left {Z : Type*} [MeasurableSpace Z] (A B : Measure Z) : A ≪ A + B :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)

private lemma Clone.ac_right {Z : Type*} [MeasurableSpace Z] (A B : Measure Z) : B ≪ A + B :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)

/-- `max(A, B) / q` is a part of each law `R` with `A ≤ q R` and `B ≤ q R`. -/
private lemma Clone.common_le {Z : Type*} [MeasurableSpace Z] {q : ℝ} (hq : 0 < q)
    {A B R : Measure Z} [IsFiniteMeasure A] [IsFiniteMeasure B]
    (hA : ∀ S, MeasurableSet S → A S ≤ ENNReal.ofReal q * R S)
    (hB : ∀ S, MeasurableSet S → B S ≤ ENNReal.ofReal q * R S) : Clone.common q A B ≤ R := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hma := Measure.measurable_rnDeriv A (A + B)
  have hmb := Measure.measurable_rnDeriv B (A + B)
  have hT : MeasurableSet {z | B.rnDeriv (A + B) z ≤ A.rnDeriv (A + B) z} :=
    measurableSet_le hmb hma
  set T := {z | B.rnDeriv (A + B) z ≤ A.rnDeriv (A + B) z} with hTdef
  -- a part of `S` on which one of the densities is the maximum
  have aux : ∀ (C : Measure Z) [IsFiniteMeasure C] (S : Set Z), MeasurableSet S → C ≪ A + B →
      C S ≤ ENNReal.ofReal q * R S →
      (∀ z ∈ S, max (A.rnDeriv (A + B) z) (B.rnDeriv (A + B) z) = C.rnDeriv (A + B) z) →
      Clone.common q A B S ≤ R S := by
    intro C _ S hS hC hCS hmax
    have h1 : Clone.common q A B S = (ENNReal.ofReal q)⁻¹ * C S := by
      rw [Clone.common, withDensity_apply _ hS, ← Measure.setLIntegral_rnDeriv hC S,
        ← lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)]
      refine setLIntegral_congr_fun hS fun z hz => ?_
      simp only [Clone.dens, hmax z hz]
    rw [h1, ENNReal.inv_mul_le_iff hq0 ENNReal.ofReal_ne_top]
    exact hCS
  refine Measure.le_iff.2 fun S hS => ?_
  rw [← measure_inter_add_sdiff S hT, ← measure_inter_add_sdiff (μ := R) S hT]
  refine add_le_add ?_ ?_
  · exact aux A _ (hS.inter hT) (Clone.ac_left A B) (hA _ (hS.inter hT))
      fun z hz => max_eq_left hz.2
  · exact aux B _ (hS.diff hT) (Clone.ac_right A B) (hB _ (hS.diff hT))
      fun z hz => max_eq_right (not_le.mp hz.2).le

/-- A setwise ratio gives a ratio of the densities. -/
private lemma Clone.rnDeriv_le {Z : Type*} [MeasurableSpace Z] {p : ℝ} (hp : 0 ≤ p)
    {A B μ : Measure Z} [IsFiniteMeasure A] [IsFiniteMeasure B] [IsFiniteMeasure μ]
    (hA : A ≪ μ) (hB : B ≪ μ) (h : ∀ S, MeasurableSet S → A S ≤ ENNReal.ofReal p * B S) :
    ∀ᵐ z ∂μ, (A.rnDeriv μ z).toReal ≤ p * (B.rnDeriv μ z).toReal := by
  have h1 : A.rnDeriv μ ≤ᵐ[μ] fun z => ENNReal.ofReal p * B.rnDeriv μ z := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun S hS _ => ?_
    rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv hA,
      Measure.setLIntegral_rnDeriv hB]
    exact h S hS
  filter_upwards [h1, Measure.rnDeriv_lt_top B μ] with z hz hB
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne) hz
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] at h2

private lemma Clone.integrable_of_bound {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {f : Z → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ z, |f z| ≤ K) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K (Filter.Eventually.of_forall hK)

/-- The one-step inequality without the other users: they are represented by the common part `M`
and by the mass `1 - M(Z)`. -/
private lemma Clone.core {Z : Type*} [MeasurableSpace Z] {p q β γ : ℝ}
    (hpar : CloneParams p q β) (hγ1 : 1 ≤ γ * p) (hγ2 : γ ≤ p) {A B : Measure Z}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (hab : ∀ S, MeasurableSet S → A S ≤ ENNReal.ofReal p * B S)
    (hba : ∀ S, MeasurableSet S → B S ≤ ENNReal.ofReal p * A S)
    (htv : ∀ S, MeasurableSet S → A S ≤ B S + ENNReal.ofReal β) {V : ℝ → ℝ}
    (hV : ConvexOn ℝ univ V) (c : ℝ) {f g : Z → ℝ} (hf : Measurable f)
    (hg : Measurable g) {K : ℝ} (hfK : ∀ z, |f z| ≤ K) (hgK : ∀ z, |g z| ≤ K)
    (hfg : ∀ x z, f z + x * g z ≤ V (c + x)) :
    ∫ z, g z ∂A - γ * ∫ z, g z ∂B + (∫ z, f z ∂(Clone.common q A B)
      + (1 - (Clone.common q A B).real univ) * V c) ≤ cloneStep p q β γ V c := by
  have hp := hpar.one_lt_p
  have hp1 : 0 < p - 1 := by linarith
  have hq : 0 < q := by linarith [hpar.beta_nonneg, hpar.one_add_beta_le]
  have hA := Clone.ac_left A B
  have hB := Clone.ac_right A B
  -- the real densities
  set a : Z → ℝ := fun z => (A.rnDeriv (A + B) z).toReal with ha_def
  set b : Z → ℝ := fun z => (B.rnDeriv (A + B) z).toReal with hb_def
  have hia : Integrable a (A + B) := Measure.integrable_toReal_rnDeriv
  have hib : Integrable b (A + B) := Measure.integrable_toReal_rnDeriv
  have ha1 : ∫ z, a z ∂(A + B) = 1 := by
    rw [ha_def, Measure.integral_toReal_rnDeriv hA]; simp
  have hb1 : ∫ z, b z ∂(A + B) = 1 := by
    rw [hb_def, Measure.integral_toReal_rnDeriv hB]; simp
  have hma : Measurable a := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hmb : Measurable b := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hlt : ∀ᵐ z ∂(A + B), Clone.dens q A B z < ∞ ∧
      (Clone.dens q A B z).toReal = q⁻¹ * max (a z) (b z) := by
    filter_upwards [Measure.rnDeriv_lt_top A (A + B), Measure.rnDeriv_lt_top B (A + B)]
      with z h1 h2
    refine ⟨ENNReal.mul_lt_top (by simpa using hq) (max_lt h1 h2), ?_⟩
    rw [Clone.dens, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_max h1.ne h2.ne]
  have hint : ∀ h : Z → ℝ, ∫ z, h z ∂(Clone.common q A B)
      = ∫ z, q⁻¹ * max (a z) (b z) * h z ∂(A + B) := by
    intro h
    rw [Clone.common, integral_withDensity_eq_integral_toReal_smul (Clone.measurable_dens q A B)
      (hlt.mono fun z hz => hz.1)]
    refine integral_congr_ae (hlt.mono fun z hz => ?_)
    simp only [hz.2, smul_eq_mul]
  -- the total variation
  set τ : ℝ := ∫ z, max (a z - b z) 0 ∂(A + B) with hτ_def
  have hiab : Integrable (fun z => max (a z - b z) 0) (A + B) := (hia.sub hib).pos_part
  have hiba : Integrable (fun z => max (b z - a z) 0) (A + B) := (hib.sub hia).pos_part
  have hτ' : ∫ z, max (b z - a z) 0 ∂(A + B) = τ := by
    have h1 : ∫ z, (max (b z - a z) 0 + a z) ∂(A + B)
        = ∫ z, (max (a z - b z) 0 + b z) ∂(A + B) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      rcases le_total (a z) (b z) with h | h
      · simp [h]
      · simp [h]
    rw [integral_add hiba hia, integral_add hiab hib, ha1, hb1] at h1
    linarith
  have hmaxint : Integrable (fun z => q⁻¹ * max (a z) (b z)) (A + B) := (hia.sup hib).const_mul _
  have hmass : ∫ z, q⁻¹ * max (a z) (b z) ∂(A + B) = (1 + τ) / q := by
    have h1 : ∀ z, q⁻¹ * max (a z) (b z) = q⁻¹ * (max (a z - b z) 0 + b z) := by
      intro z
      rw [← max_add_add_right, sub_add_cancel, zero_add]
    simp_rw [h1]
    rw [integral_const_mul, integral_add hiab hib, hb1]
    ring
  have hreal : (Clone.common q A B).real univ = (1 + τ) / q := by
    have h1 := hint fun _ => 1
    simp only [mul_one] at h1
    rw [hmass] at h1
    simpa using h1
  have hτβ : τ ≤ β := by
    have hS : MeasurableSet {z | b z ≤ a z} := measurableSet_le hmb hma
    have h1 : τ = A.real {z | b z ≤ a z} - B.real {z | b z ≤ a z} := by
      rw [← Measure.setIntegral_toReal_rnDeriv hA, ← Measure.setIntegral_toReal_rnDeriv hB,
        ← integral_sub hia.integrableOn hib.integrableOn, ← integral_indicator hS]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases h : b z ≤ a z
      · rw [indicator_of_mem (by exact h)]
        exact max_eq_left (by linarith)
      · rw [indicator_of_notMem (by exact h)]
        exact max_eq_right (by linarith)
    have h2 := ENNReal.toReal_mono (by finiteness) (htv _ hS)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_ofReal hpar.beta_nonneg] at h2
    simp only [Measure.real] at h1
    linarith
  -- integrate the pointwise bound
  have hig : ∀ {d : Z → ℝ}, Integrable d (A + B) → ∀ {h : Z → ℝ}, Measurable h →
      (∀ z, |h z| ≤ K) → Integrable (fun z => d z * h z) (A + B) := by
    intro d hd h hh hK
    exact hd.mul_bdd (c := K) hh.aestronglyMeasurable (Filter.Eventually.of_forall hK)
  have hL1 := hig hia hg hgK
  have hL2 := (hig hib hg hgK).const_mul γ
  have hL3 := hig hmaxint hf hfK
  have hL12 : Integrable (fun z => a z * g z - γ * (b z * g z)) (A + B) := hL1.sub hL2
  have hS : Integrable (fun z => max (a z - b z) 0 + max (b z - a z) 0) (A + B) := hiab.add hiba
  have hR11 : Integrable (fun z => max (a z - b z) 0 * V (c + (q - γ * (q / p)))
      + max (b z - a z) 0 * V (c + (q / p - γ * q))) (A + B) :=
    (hiab.mul_const _).add (hiba.mul_const _)
  have hR1 := hR11.const_mul (p / (q * (p - 1)))
  have hR21 : Integrable (fun z => q⁻¹ * max (a z) (b z)
      - p / (q * (p - 1)) * (max (a z - b z) 0 + max (b z - a z) 0)) (A + B) :=
    hmaxint.sub (hS.const_mul _)
  have hR2 := hR21.mul_const (V (c + q * (1 - γ)))
  have hmain := integral_mono_ae (hL12.add hL3) (hR1.add hR2) (by
    filter_upwards [Clone.rnDeriv_le (by linarith : 0 ≤ p) hA hB hab,
      Clone.rnDeriv_le (by linarith : 0 ≤ p) hB hA hba] with z h1 h2
    exact Clone.pointwise (γ := γ) hp hq hV ENNReal.toReal_nonneg ENNReal.toReal_nonneg h1 h2
      fun x => hfg x z)
  have hLeq : ∫ z, g z ∂A - γ * ∫ z, g z ∂B + ∫ z, f z ∂(Clone.common q A B)
      = ∫ z, (a z * g z - γ * (b z * g z) + q⁻¹ * max (a z) (b z) * f z) ∂(A + B) := by
    rw [integral_add hL12 hL3, integral_sub hL1 hL2, integral_const_mul, hint f]
    simp only [ha_def, hb_def]
    rw [integral_toReal_rnDeriv_mul hA, integral_toReal_rnDeriv_mul hB]
  have hReq : ∫ z, (p / (q * (p - 1)) * (max (a z - b z) 0 * V (c + (q - γ * (q / p)))
          + max (b z - a z) 0 * V (c + (q / p - γ * q)))
        + (q⁻¹ * max (a z) (b z)
          - p / (q * (p - 1)) * (max (a z - b z) 0 + max (b z - a z) 0))
          * V (c + q * (1 - γ))) ∂(A + B)
      = p / (q * (p - 1)) * (τ * V (c + (q - γ * (q / p))) + τ * V (c + (q / p - γ * q)))
        + ((1 + τ) / q - p / (q * (p - 1)) * (τ + τ)) * V (c + q * (1 - γ)) := by
    rw [integral_add hR1 hR2, integral_const_mul,
      integral_add (hiab.mul_const _) (hiba.mul_const _), integral_mul_const, integral_mul_const,
      integral_mul_const, integral_sub hmaxint (hS.const_mul _), hmass, integral_const_mul,
      integral_add hiab hiba, hτ']
  have hfin : ∫ z, g z ∂A - γ * ∫ z, g z ∂B + ∫ z, f z ∂(Clone.common q A B)
      ≤ p / (q * (p - 1)) * (τ * V (c + (q - γ * (q / p))) + τ * V (c + (q / p - γ * q)))
        + ((1 + τ) / q - p / (q * (p - 1)) * (τ + τ)) * V (c + q * (1 - γ)) := by
    rw [hLeq, ← hReq]
    exact hmain
  refine le_trans ?_ (Clone.cloneStep_mono hp hq hγ1 hγ2 hV c hτβ)
  rw [hreal, ← add_assoc]
  refine (add_le_add hfin le_rfl).trans (le_of_eq ?_)
  unfold cloneStep cloneR cloneS
  field_simp
  ring

/-- **One-step inequality.** `f + x g ≤ V (c + x)` for all `x`, `f` is the mean of the `F u`, and
`F u ≤ V c`. Then one step of the shuffled protocol gains at most `cloneStep`. -/
theorem clone_one_step {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [Nonempty ι] {p q β γ : ℝ}
    (hpar : CloneParams p q β) (hγ1 : 1 ≤ γ * p) (hγ2 : γ ≤ p) {A B : Measure Z}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {R : ι → Measure Z}
    [∀ u, IsProbabilityMeasure (R u)] (hR : VariationRatio p q β A B R) {V : ℝ → ℝ}
    (hV : ConvexOn ℝ univ V) (c : ℝ) {f g : Z → ℝ} {F : ι → Z → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hF : ∀ u, Measurable (F u)) {K : ℝ} (hfK : ∀ z, |f z| ≤ K)
    (hgK : ∀ z, |g z| ≤ K) (hFK : ∀ u z, |F u z| ≤ K)
    (hfg : ∀ x z, f z + x * g z ≤ V (c + x))
    (hmean : ∀ z, f z = (Fintype.card ι : ℝ)⁻¹ * ∑ u, F u z) (hFV : ∀ u z, F u z ≤ V c) :
    ∫ z, g z ∂A - γ * ∫ z, g z ∂B + (Fintype.card ι : ℝ)⁻¹ * ∑ u, ∫ z, F u z ∂(R u)
      ≤ cloneStep p q β γ V c := by
  have hq : 0 < q := by linarith [hpar.beta_nonneg, hpar.one_add_beta_le]
  refine le_trans ?_ (Clone.core hpar hγ1 hγ2 hR.ab hR.ba hR.tv hV c hf hg hfK hgK hfg)
  have hle : ∀ u, Clone.common q A B ≤ R u := fun u =>
    Clone.common_le hq (hR.qa u) (hR.qb u)
  have hfin : IsFiniteMeasure (Clone.common q A B) :=
    isFiniteMeasure_of_le _ (hle (Classical.arbitrary ι))
  -- split each law `R u` into the common part and the rest
  have hu : ∀ u, ∫ z, F u z ∂(R u) ≤ ∫ z, F u z ∂(Clone.common q A B)
      + (1 - (Clone.common q A B).real univ) * V c := by
    intro u
    have hfin' : IsFiniteMeasure (R u - Clone.common q A B) :=
      isFiniteMeasure_of_le _ Measure.sub_le
    have hsum := Measure.sub_add_cancel_of_le (hle u)
    have hmass : (R u - Clone.common q A B).real univ = 1 - (Clone.common q A B).real univ := by
      have h1 : (R u - Clone.common q A B + Clone.common q A B).real univ = 1 := by
        rw [hsum]; simp
      rw [measureReal_add_apply] at h1
      linarith
    have h2 : ∫ z, F u z ∂(R u - Clone.common q A B)
        ≤ (1 - (Clone.common q A B).real univ) * V c := by
      have h3 := integral_mono (μ := R u - Clone.common q A B)
        (Clone.integrable_of_bound (hF u) (hFK u)) (integrable_const (V c)) (hFV u)
      rwa [integral_const, hmass, smul_eq_mul] at h3
    calc ∫ z, F u z ∂(R u)
        = ∫ z, F u z ∂(R u - Clone.common q A B + Clone.common q A B) := by rw [hsum]
      _ = ∫ z, F u z ∂(R u - Clone.common q A B) + ∫ z, F u z ∂(Clone.common q A B) :=
          integral_add_measure (Clone.integrable_of_bound (hF u) (hFK u))
            (Clone.integrable_of_bound (hF u) (hFK u))
      _ ≤ _ := by linarith
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hfint : ∫ z, f z ∂(Clone.common q A B)
      = (Fintype.card ι : ℝ)⁻¹ * ∑ u, ∫ z, F u z ∂(Clone.common q A B) := by
    simp_rw [hmean]
    rw [integral_const_mul, integral_finsetSum _ fun u _ =>
      Clone.integrable_of_bound (hF u) (hFK u)]
  have havg : (Fintype.card ι : ℝ)⁻¹ * ∑ u, ∫ z, F u z ∂(R u)
      ≤ ∫ z, f z ∂(Clone.common q A B) + (1 - (Clone.common q A B).real univ) * V c := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hu u)
      (inv_nonneg.2 hcard.le)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
      inv_mul_cancel_left₀ hcard.ne', hfint]
  linarith

/-- The last step when no other user is left (`n = 1`). -/
theorem clone_one_step_last {Z ι : Type*} [MeasurableSpace Z] {p q β γ : ℝ}
    (hpar : CloneParams p q β) (hγ1 : 1 ≤ γ * p) (hγ2 : γ ≤ p) {A B : Measure Z}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {R : ι → Measure Z}
    (hR : VariationRatio p q β A B R) {g : Z → ℝ} (hg : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1) :
    ∫ z, g z ∂A - γ * ∫ z, g z ∂B ≤ cloneValue p q β γ 1 0 := by
  have h := Clone.core (V := cloneValue p q β γ 0) (f := fun _ => 0) (K := 1) hpar hγ1 hγ2
    hR.ab hR.ba hR.tv (convexOn_cloneValue hpar 0) 0 measurable_const hg (by simp)
    (fun z => by rw [abs_of_nonneg (hg0 z)]; exact hg1 z) (fun x z => by
      simp only [cloneValue, zero_add]
      rcases le_total 0 x with hx | hx
      · exact (mul_le_of_le_one_right hx (hg1 z)).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hx (hg0 z)).trans (le_max_right _ _))
  have h0 : cloneValue p q β γ 0 0 = 0 := by simp [cloneValue]
  rw [h0] at h
  simpa [cloneValue] using h

end DPLean
