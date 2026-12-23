import DPLean.Core.GDPTest
import DPLean.Core.GaussianTight
import DPLean.Core.Noise

/-!
# When does Gaussian noise minimize an exponential moment?

Consider additive noise `ξ` with the law `ν` for a real statistic with the sensitivity `Δ`. The noise is symmetric about `0`, has a
log-concave density, and gives `μ`-GDP for each shift of size at most `Δ` (`GDPNoise`). Gaussian noise with the standard deviation `Δ / μ`
is in this class.

`gaussian_optimal_iff`: let `Δ, μ, L > 0`. In this class, Gaussian noise with the standard deviation `Δ / μ` minimizes the exponential
moment `𝔼 e^(L ξ)` **if and only if** `2 L Δ / μ²` is an integer.

**This theorem is about the exponential moment (the expected log-growth), not about statistical power.** Kuang, Gang and Xia (arXiv
2605.29388 v2, Section 7) ask a different question: does Gaussian noise strictly maximize the *statistical power* of a private e-value in
the class of the symmetric log-concave `μ`-GDP noises? This file does not answer that question. It contains no test, no alternative law and
no power function. The two criteria can prefer different noises.

The relation to the expected log-growth is as follows. Let `E` be an e-value such that `log E` has the sensitivity `Δ`, and let `ξ` be
independent of the data. Then `E e^(-ξ) / 𝔼 e^ξ` is a private e-value, and it has the same mean as `E`. If the expectations are finite,
its expected log-growth is the expected log-growth of `E` minus `log 𝔼 e^ξ`. So the case `L = 1` compares the expected log-growth.

Method:

* Integer case (`exp_moment_ge_of_nat`): a reflection about `L Δ / μ` and the inequality between the arithmetic and the geometric mean.
* Other case (`exists_better_noise`): a small odd perturbation of the *inverse* `k = g⁻¹` of the transport `g z = F⁻¹ (Φ z)`. Here `F` is
  the distribution function of the noise, and `Φ` is the standard normal distribution function. The new inverse is
  `k x = x / s + θ (c sin (2 π x / Δ) / (1 + (ε x)²) - arctan (ε x))` with `s = Δ / μ`. The decay of the weight keeps the density
  `φ(k x) k'(x)` log-concave, and the arctangent keeps the `μ`-GDP bound.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

/-- The noise law is symmetric about `0`. -/
def SymmetricNoise (ν : Measure ℝ) : Prop := ν.map (fun x => -x) = ν

/-- Additive noise `ν` gives `μ`-GDP for each shift `t` with `|t| ≤ Δ`. -/
def GDPNoise (Δ μ : ℝ) (ν : Measure ℝ) : Prop := ∀ t : ℝ, |t| ≤ Δ → SymIndist (Curve.gdp μ) ν (ν.map fun x => x + t)

/-- The law has the density `e^(-V)` on the whole real line, for a finite convex function `V`. So the density is log-concave and positive
at each point. -/
def LogConcaveLaw (ν : Measure ℝ) : Prop :=
  ∃ V : ℝ → ℝ, ConvexOn ℝ Set.univ V ∧ ν = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x))

/-! ### The integer case -/

/-- The transport `g z = F⁻¹ (Φ z)`: the quantile function of `ν` at the level `Φ z`. -/
private noncomputable def quant (ν : Measure ℝ) (z : ℝ) : ℝ :=
  sInf {x | Curve.stdNormalCDF z ≤ ν (Set.Iic x)}

private lemma quant_le_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] (z x : ℝ) :
    quant ν z ≤ x ↔ Curve.stdNormalCDF z ≤ ν (Set.Iic x) := by
  set S : Set ℝ := {x | Curve.stdNormalCDF z ≤ ν (Set.Iic x)} with hS
  have hF : ∀ y, ν (Set.Iic y) = ENNReal.ofReal (cdf ν y) := fun y => (ofReal_cdf ν y).symm
  have hup : ∀ {a b}, a ∈ S → a ≤ b → b ∈ S := fun {a b} ha hab =>
    le_trans (show Curve.stdNormalCDF z ≤ ν (Set.Iic a) from ha)
      (measure_mono (Set.Iic_subset_Iic.mpr hab))
  have hne : S.Nonempty := by
    have h1 : Filter.Tendsto (fun y => ν (Set.Iic y)) Filter.atTop (nhds 1) := by
      simp_rw [hF]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.tendsto_ofReal (tendsto_cdf_atTop ν)
    obtain ⟨y, hy⟩ := (h1.eventually (lt_mem_nhds (Curve.stdNormalCDF_lt_one z))).exists
    exact ⟨y, hy.le⟩
  have hbdd : BddBelow S := by
    have h0 : Filter.Tendsto (fun y => ν (Set.Iic y)) Filter.atBot (nhds 0) := by
      simp_rw [hF]
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_cdf_atBot ν)
    obtain ⟨y, hy⟩ := (h0.eventually (gt_mem_nhds (Curve.stdNormalCDF_pos z))).exists
    refine ⟨y, fun a ha => ?_⟩
    by_contra hlt
    exact absurd (hup ha (not_le.mp hlt).le) (not_le.mpr hy)
  have hmem : quant ν z ∈ S := by
    have hr : Filter.Tendsto (fun y => ν (Set.Iic y)) (nhdsWithin (quant ν z) (Set.Ioi (quant ν z)))
        (nhds (ν (Set.Iic (quant ν z)))) := by
      simp_rw [hF]
      exact ENNReal.tendsto_ofReal
        (((cdf ν).right_continuous (quant ν z)).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
    refine ge_of_tendsto hr ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne (show sInf S < y from hy)
    exact hup ha hay.le
  exact ⟨fun h => hup hmem h, fun h => csInf_le hbdd h⟩

private lemma quant_mono (ν : Measure ℝ) [IsProbabilityMeasure ν] : Monotone (quant ν) := by
  intro a b hab
  rw [quant_le_iff]
  exact (Curve.stdNormalCDF_mono hab).trans ((quant_le_iff ν b _).mp le_rfl)

private lemma quant_map (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (gaussianReal 0 1).map (quant ν) = ν := by
  have hm : Measurable (quant ν) := (quant_mono ν).measurable
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (quant ν)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hm measurableSet_Iic]
  have h : quant ν ⁻¹' Set.Iic x = {z | Curve.stdNormalCDF (z - 0) ≤ ν (Set.Iic x)} := by
    ext z
    simp [quant_le_iff]
  rw [h, ← Curve.gdp_eq_measure 0 prob_le_one, Curve.gdp_zero, Curve.one_apply]

/-- One GDP step for the quantile function. -/
private lemma quant_add {Δ μ : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Indist (Curve.gdp μ) (ν.map fun x => x + Δ) ν) (z : ℝ) :
    quant ν z + Δ ≤ quant ν (z + μ) := by
  set x := quant ν (z + μ)
  have h1 : Curve.stdNormalCDF (z + μ) ≤ ν (Set.Iic x) := (quant_le_iff ν _ _).mp le_rfl
  have h2 := h1.trans (h (measurableSet_Iic (a := x)))
  have hpre : (fun y : ℝ => y + Δ) ⁻¹' Set.Iic x = Set.Iic (x - Δ) := by
    ext y; simp [le_sub_iff_add_le]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hpre] at h2
  have h3 := (Curve.gdp (-μ)).mono h2
  rw [Curve.gdp_stdNormalCDF, ← Curve.mul_apply, Curve.gdp_mul, neg_add_cancel, Curve.gdp_zero,
    Curve.one_apply, add_neg_cancel_right] at h3
  linarith [(quant_le_iff ν z (x - Δ)).mpr h3]

private lemma quant_add_nat {Δ μ : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Indist (Curve.gdp μ) (ν.map fun x => x + Δ) ν) (n : ℕ) (z : ℝ) :
    quant ν z + n * Δ ≤ quant ν (z + n * μ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := quant_add ν h (z + n * μ)
    have e : z + ((n + 1 : ℕ) : ℝ) * μ = z + n * μ + μ := by push_cast; ring
    rw [e]
    push_cast
    linarith

/-- **Integer case.** Only the shift `Δ` is necessary, and no density is necessary. -/
theorem exp_moment_ge_of_nat {Δ μ L : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) (hL : 0 < L) {n : ℕ} (hn : 2 * L * Δ / μ ^ 2 = n)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hs : SymmetricNoise ν) (hν : SymIndist (Curve.gdp μ) ν (ν.map fun x => x + Δ)) :
    ENNReal.ofReal (Real.exp (L ^ 2 * (Δ / μ) ^ 2 / 2)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (L * x)) ∂ν := by
  set M := ∫⁻ x, ENNReal.ofReal (Real.exp (L * x)) ∂ν with hM
  set g := quant ν with hg
  have hgm : Measurable g := (quant_mono ν).measurable
  set d := L * Δ / μ with hd
  have hnμ : (n : ℝ) * μ = 2 * d := by rw [← hn, hd]; field_simp
  have hnΔ : L * (n * Δ) = 2 * d ^ 2 := by rw [← hn, hd]; field_simp
  -- an integral for `ν` is an integral for the normal density
  have key : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂ν = ∫⁻ z, gaussianPDF 0 1 z * f (g z) := by
    intro f hf
    conv_lhs => rw [← quant_map ν]
    rw [lintegral_map hf hgm, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
        (show Measurable fun z => f (g z) from hf.comp hgm)]
    rfl
  -- first form of the moment: the reflection of `ν`
  have h1 : M = ∫⁻ z, gaussianPDF 0 1 z * ENNReal.ofReal (Real.exp (-(L * g z))) := by
    rw [hM]
    conv_lhs => rw [← hs]
    rw [lintegral_map (by fun_prop) (by fun_prop), key _ (by fun_prop)]
    simp
  -- second form of the moment: a translation by `2 d`
  have h2 : ∫⁻ z, gaussianPDF 0 1 (z + 2 * d) *
      ENNReal.ofReal (Real.exp (2 * d ^ 2 + L * g z)) ≤ M := by
    rw [hM, key _ (by fun_prop), ← lintegral_add_right_eq_self
      (fun z => gaussianPDF 0 1 z * ENNReal.ofReal (Real.exp (L * g z))) (2 * d)]
    refine lintegral_mono fun z => ?_
    dsimp only
    gcongr
    have := quant_add_nat ν hν.2 n z
    rw [hnμ] at this
    nlinarith [mul_le_mul_of_nonneg_left this hL.le]
  -- the inequality between the arithmetic and the geometric mean
  have h3 : ∀ z, 2 * (ENNReal.ofReal (Real.exp (d ^ 2 / 2)) * gaussianPDF 0 1 (z + d)) ≤
      gaussianPDF 0 1 z * ENNReal.ofReal (Real.exp (-(L * g z))) +
      gaussianPDF 0 1 (z + 2 * d) * ENNReal.ofReal (Real.exp (2 * d ^ 2 + L * g z)) := by
    intro z
    have hc : 0 ≤ (√(2 * Real.pi * 1))⁻¹ := by positivity
    simp only [gaussianPDF, gaussianPDFReal]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [NNReal.coe_one, sub_zero, mul_one] at hc ⊢
    set A := Real.exp ((-z ^ 2 / 2 - L * g z) / 2) with hA
    set B := Real.exp ((-(z + 2 * d) ^ 2 / 2 + 2 * d ^ 2 + L * g z) / 2) with hB
    have e1 : Real.exp (-z ^ 2 / 2) * Real.exp (-(L * g z)) = A ^ 2 := by
      rw [← Real.exp_add, hA, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-(z + 2 * d) ^ 2 / 2) * Real.exp (2 * d ^ 2 + L * g z) = B ^ 2 := by
      rw [← Real.exp_add, hB, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (d ^ 2 / 2) * Real.exp (-(z + d) ^ 2 / 2) = A * B := by
      rw [← Real.exp_add, hA, hB, ← Real.exp_add]; congr 1; ring
    calc 2 * (Real.exp (d ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(z + d) ^ 2 / 2)))
        = (√(2 * Real.pi))⁻¹ * (2 * (A * B)) := by rw [← e3]; ring
      _ ≤ (√(2 * Real.pi))⁻¹ * (A ^ 2 + B ^ 2) := by
          gcongr; nlinarith [sq_nonneg (A - B)]
      _ = _ := by rw [← e1, ← e2]; ring
  have h4 : 2 * ENNReal.ofReal (Real.exp (d ^ 2 / 2)) ≤ 2 * M := by
    calc 2 * ENNReal.ofReal (Real.exp (d ^ 2 / 2))
        = ∫⁻ z, 2 * (ENNReal.ofReal (Real.exp (d ^ 2 / 2)) * gaussianPDF 0 1 (z + d)) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
            lintegral_add_right_eq_self (gaussianPDF 0 1) d,
            lintegral_gaussianPDF_eq_one 0 one_ne_zero, mul_one]
      _ ≤ _ := lintegral_mono h3
      _ = M + _ := by
          rw [lintegral_add_left (show Measurable fun z => gaussianPDF 0 1 z *
            ENNReal.ofReal (Real.exp (-(L * g z))) from
              (measurable_gaussianPDF 0 1).mul (by fun_prop)), ← h1]
      _ ≤ M + M := by gcongr
      _ = 2 * M := (two_mul M).symm
  have h5 := (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp h4
  convert h5 using 3
  rw [hd]; ring

/-! ### The other case -/

/-- The Neyman–Pearson lemma for a set `H` that separates the two sides of a likelihood ratio. -/
private lemma np_le {P Q : Measure ℝ} [IsFiniteMeasure P] {S H : Set ℝ}
    (hS : MeasurableSet S) (hH : MeasurableSet H) (c : ℝ≥0∞)
    (h1 : ∀ T ⊆ H, MeasurableSet T → c * P T ≤ Q T)
    (h2 : ∀ T ⊆ Hᶜ, MeasurableSet T → Q T ≤ c * P T) (h : P S ≤ P H) : Q S ≤ Q H := by
  have e1 := measure_inter_add_sdiff (μ := P) S hH
  have e2 := measure_inter_add_sdiff (μ := P) H hS
  have e3 := measure_inter_add_sdiff (μ := Q) S hH
  have e4 := measure_inter_add_sdiff (μ := Q) H hS
  rw [Set.inter_comm H S] at e2 e4
  have h3 : P (S \ H) ≤ P (H \ S) := by
    rw [← e1, ← e2] at h
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).mp h
  calc Q S = Q (S ∩ H) + Q (S \ H) := e3.symm
    _ ≤ Q (S ∩ H) + c * P (S \ H) := by
        gcongr; exact h2 _ (fun x hx => hx.2) (hS.diff hH)
    _ ≤ Q (S ∩ H) + c * P (H \ S) := by gcongr
    _ ≤ Q (S ∩ H) + Q (H \ S) := by
        gcongr; exact h1 _ (fun x hx => hx.1) (hH.diff hS)
    _ = Q H := e4

/-- The increments of a convex function are nondecreasing. -/
private lemma convex_incr {V : ℝ → ℝ} (hV : ConvexOn ℝ Set.univ V) {t x y : ℝ} (ht : 0 ≤ t)
    (hxy : x ≤ y) : V x - V (x - t) ≤ V y - V (y - t) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  have hD : 0 < t + (y - x) := by linarith
  have h1 := hV.2 (Set.mem_univ (x - t)) (Set.mem_univ y)
    (show 0 ≤ (y - x) / (t + (y - x)) from div_nonneg (by linarith) hD.le)
    (show 0 ≤ t / (t + (y - x)) from div_nonneg ht.le hD.le) (by field_simp; ring)
  have h2 := hV.2 (Set.mem_univ (x - t)) (Set.mem_univ y)
    (show 0 ≤ t / (t + (y - x)) from div_nonneg ht.le hD.le)
    (show 0 ≤ (y - x) / (t + (y - x)) from div_nonneg (by linarith) hD.le) (by field_simp)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (y - x) / (t + (y - x)) * (x - t) + t / (t + (y - x)) * y = x := by
    field_simp; ring
  have e2 : t / (t + (y - x)) * (x - t) + (y - x) / (t + (y - x)) * y = y - t := by
    field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have e3 : (y - x) / (t + (y - x)) + t / (t + (y - x)) = 1 := by field_simp; ring
  have := add_le_add h1 h2
  have e4 : (y - x) / (t + (y - x)) * V (x - t) + t / (t + (y - x)) * V y +
      (t / (t + (y - x)) * V (x - t) + (y - x) / (t + (y - x)) * V y) =
      ((y - x) / (t + (y - x)) + t / (t + (y - x))) * (V (x - t) + V y) := by ring
  rw [e4, e3] at this
  linarith

/-- Change of variables: the law of `g Z`, where `g` is the inverse of `k`, has the density
`φ(k x) k'(x)`. -/
private lemma law_inverse {k k1 g : ℝ → ℝ} (hk : ∀ x, HasDerivAt k (k1 x) x)
    (hk1 : ∀ x, 0 < k1 x) (hkg : ∀ y, k (g y) = y) (hgk : ∀ x, g (k x) = x) (hg : Measurable g) :
    (gaussianReal 0 1).map g = volume.withDensity fun x => ENNReal.ofReal
      (Real.exp (-(k x ^ 2 / 2 - Real.log (k1 x) + Real.log (√(2 * Real.pi))))) := by
  ext S hS
  have himg : g ⁻¹' S = k '' S := by
    ext y
    constructor
    · intro hy; exact ⟨g y, hy, hkg y⟩
    · rintro ⟨x, hx, rfl⟩; simpa [hgk] using hx
  rw [Measure.map_apply hg hS, himg, gaussianReal_apply 0 one_ne_zero,
    lintegral_image_eq_lintegral_abs_deriv_mul hS (fun x _ => (hk x).hasDerivWithinAt)
      (fun x _ y _ hxy => by rw [← hgk x, ← hgk y, hxy]), withDensity_apply _ hS]
  refine lintegral_congr fun x => ?_
  rw [gaussianPDF, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (hk1 x), gaussianPDFReal]
  congr 1
  have hp : 0 < √(2 * Real.pi) := by positivity
  have e : -(k x ^ 2 / 2 - Real.log (k1 x) + Real.log (√(2 * Real.pi))) =
      Real.log (k1 x) + (-Real.log (√(2 * Real.pi)) + -k x ^ 2 / 2) := by ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (hk1 x), Real.exp_log hp]
  simp

/-- The noise `g Z` with a log-concave density gives `μ`-GDP if `k = g⁻¹` grows by at most `μ` on
each interval of the length `Δ`. -/
private lemma gdp_of_inverse {Δ μ : ℝ} {k g V : ℝ → ℝ} (hkm : StrictMono k)
    (hkg : ∀ y, k (g y) = y) (hg : Measurable g)
    (hV : ConvexOn ℝ Set.univ V)
    (hνV : (gaussianReal 0 1).map g = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x)))
    (hsym : SymmetricNoise ((gaussianReal 0 1).map g)) (hΔ : ∀ x, k x - k (x - Δ) ≤ μ) :
    GDPNoise Δ μ ((gaussianReal 0 1).map g) := by
  set ν := (gaussianReal 0 1).map g with hν
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [hν, Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob' : ∀ t : ℝ, IsProbabilityMeasure (ν.map fun x => x + t) := fun t =>
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- half-lines
  have hhalf : ∀ x, ν (Set.Ici x) = Curve.stdNormalCDF (-(k x)) := by
    intro x
    have e : g ⁻¹' Set.Ici x = (fun z : ℝ => -z) ⁻¹' Set.Iic (-(k x)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, neg_le_neg_iff]
      rw [← hkm.le_iff_le, hkg]
    rw [hν, Measure.map_apply hg measurableSet_Ici, e, Curve.stdNormalCDF,
      ← Measure.map_apply (by fun_prop) measurableSet_Iic, gaussianReal_map_neg, neg_zero]
  -- the shift by `t ≥ 0`
  have hpos : ∀ t, 0 ≤ t → t ≤ Δ → Indist (Curve.gdp μ) ν (ν.map fun x => x + t) := by
    intro t ht0 htΔ
    have := hprob' t
    refine Indist.gdp_of_shift fun S hS => ?_
    refine Curve.le_shift_iff.mpr fun a ha => ?_
    set x₀ := g (-a) with hx₀
    have hQ : ν.map (fun x => x + t) =
        volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V (x - t))) := by
      ext T hT
      rw [Measure.map_apply (by fun_prop) hT, hνV,
        withDensity_apply _ (hT.preimage (by fun_prop)), withDensity_apply _ hT,
        ← lintegral_indicator (hT.preimage (by fun_prop)), ← lintegral_indicator hT,
        ← lintegral_add_right_eq_self
          (T.indicator fun x => ENNReal.ofReal (Real.exp (-V (x - t)))) t]
      refine lintegral_congr fun x => ?_
      by_cases hx : x + t ∈ T
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ (fun x => x + t) ⁻¹' T from hx)]
        simp
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (show x ∉ (fun x => x + t) ⁻¹' T from hx)]
    have hcmp : ∀ (T : Set ℝ), MeasurableSet T →
        ENNReal.ofReal (Real.exp (V x₀ - V (x₀ - t))) * ν T =
        ∫⁻ x in T, ENNReal.ofReal (Real.exp (V x₀ - V (x₀ - t) - V x)) := by
      intro T hT
      rw [hνV, withDensity_apply _ hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
    have hnp : (ν.map fun x => x + t) S ≤ (ν.map fun x => x + t) (Set.Ici x₀) := by
      refine np_le (P := ν) hS measurableSet_Ici
        (ENNReal.ofReal (Real.exp (V x₀ - V (x₀ - t)))) ?_ ?_ ?_
      · intro T hTH hT
        rw [hcmp T hT, hQ, withDensity_apply _ hT]
        refine setLIntegral_mono' hT fun x hx => ?_
        gcongr
        have := convex_incr hV ht0 (show x₀ ≤ x from hTH hx)
        linarith
      · intro T hTH hT
        rw [hcmp T hT, hQ, withDensity_apply _ hT]
        refine setLIntegral_mono' hT fun x hx => ?_
        gcongr
        have hx' : x < x₀ := by simpa using hTH hx
        have := convex_incr hV ht0 hx'.le
        linarith
      · rw [hhalf, hx₀, hkg, neg_neg]; exact ha
    refine hnp.trans ?_
    have e : (fun x => x + t) ⁻¹' Set.Ici x₀ = Set.Ici (x₀ - t) := by
      ext x; simp
    rw [Measure.map_apply (by fun_prop) measurableSet_Ici, e, hhalf]
    refine Curve.stdNormalCDF_mono ?_
    have h1 := hΔ x₀
    have h2 : k (x₀ - Δ) ≤ k (x₀ - t) := hkm.monotone (by linarith)
    have h3 : k x₀ = -a := hkg _
    linarith
  intro t ht
  have := hprob' t
  have hone : Indist (Curve.gdp μ) ν (ν.map fun x => x + t) := by
    rcases le_total 0 t with h0 | h0
    · exact hpos t h0 (le_trans (le_abs_self t) ht)
    · have h := (hpos (-t) (by linarith) (le_trans (neg_le_abs t) ht)).map
        (f := fun x : ℝ => -x) (by fun_prop)
      have e : ((fun x : ℝ => -x) ∘ fun x => x + -t) = (fun x => x + t) ∘ fun x => -x := by
        ext x; simp [add_comm]
      have hsym' : ν.map (fun x => -x) = ν := hsym
      rw [Measure.map_map (μ := ν) (by fun_prop) (by fun_prop), e,
        ← Measure.map_map (by fun_prop) (by fun_prop), hsym'] at h
      exact h
  exact ⟨hone, Indist.gdp_symm hone⟩

/-- Convexity of the potential of the noise `g Z`, where `g⁻¹ x = x / s + θ p x`. -/
private lemma convex_potential {s θ M C : ℝ} (hs : 0 < s) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {p p1 p2 p3 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt p (p1 x) x) (h2 : ∀ x, HasDerivAt p1 (p2 x) x)
    (h3 : ∀ x, HasDerivAt p2 (p3 x) x) (b0 : ∀ x, |p x| ≤ M) (b1 : ∀ x, |p1 x| ≤ M)
    (b2 : ∀ x, |p2 x| ≤ M) (b2' : ∀ x, |x * p2 x| ≤ M) (b3 : ∀ x, |p3 x| ≤ M)
    (hθ2 : θ * M ≤ 1 / (2 * s)) (hθ3 : θ * (M / s + M ^ 2 + 2 * s * M) ≤ 1 / (4 * s ^ 2)) :
    ConvexOn ℝ Set.univ fun x =>
      (x / s + θ * p x) ^ 2 / 2 - Real.log (1 / s + θ * p1 x) + C := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (b0 0)
  have hk1 : ∀ x, 1 / (2 * s) ≤ 1 / s + θ * p1 x := by
    intro x
    have := abs_le.mp (b1 x)
    have h4 : -(θ * M) ≤ θ * p1 x := by nlinarith
    have h5 : 1 / s = 1 / (2 * s) + 1 / (2 * s) := by field_simp; ring
    linarith
  have hhalf : 0 < 1 / (2 * s) := by positivity
  have hk1p : ∀ x, 0 < 1 / s + θ * p1 x := fun x => hhalf.trans_le (hk1 x)
  have dk : ∀ x, HasDerivAt (fun x => x / s + θ * p x) (1 / s + θ * p1 x) x := fun x =>
    ((hasDerivAt_id x).div_const s).add ((h1 x).const_mul θ)
  have dk1 : ∀ x, HasDerivAt (fun x => 1 / s + θ * p1 x) (θ * p2 x) x := fun x =>
    ((h2 x).const_mul θ).const_add _
  have dk2 : ∀ x, HasDerivAt (fun x => θ * p2 x) (θ * p3 x) x := fun x => (h3 x).const_mul θ
  have dV : ∀ x, HasDerivAt (fun x =>
      (x / s + θ * p x) ^ 2 / 2 - Real.log (1 / s + θ * p1 x) + C)
      ((x / s + θ * p x) * (1 / s + θ * p1 x) - θ * p2 x / (1 / s + θ * p1 x)) x := by
    intro x
    have := ((((dk x).pow 2).div_const 2).sub ((dk1 x).log (hk1p x).ne')).add_const C
    convert this using 1
    push_cast; ring
  have dV' : ∀ x, HasDerivAt (fun x =>
      (x / s + θ * p x) * (1 / s + θ * p1 x) - θ * p2 x / (1 / s + θ * p1 x))
      ((1 / s + θ * p1 x) * (1 / s + θ * p1 x) + (x / s + θ * p x) * (θ * p2 x) -
        (θ * p3 x * (1 / s + θ * p1 x) - θ * p2 x * (θ * p2 x)) / (1 / s + θ * p1 x) ^ 2) x :=
    fun x => ((dk x).mul (dk1 x)).sub ((dk2 x).div (dk1 x) (hk1p x).ne')
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun x _ => (dV x).continuousAt.continuousWithinAt) (fun x _ => (dV x).hasDerivWithinAt)
    (fun x _ => (dV' x).hasDerivWithinAt) fun x _ => ?_
  -- the sign of the second derivative
  set K := 1 / s + θ * p1 x with hK
  have hKp : 0 < K := hk1p x
  have e : (θ * p3 x * K - θ * p2 x * (θ * p2 x)) / K ^ 2 =
      θ * p3 x / K - (θ * p2 x / K) ^ 2 := by field_simp
  rw [e]
  have i1 : 1 / (4 * s ^ 2) ≤ K * K := by
    have := mul_self_le_mul_self hhalf.le (hk1 x)
    calc 1 / (4 * s ^ 2) = 1 / (2 * s) * (1 / (2 * s)) := by field_simp; ring
      _ ≤ K * K := this
  have i2 : -(θ * (M / s + M ^ 2)) ≤ (x / s + θ * p x) * (θ * p2 x) := by
    have e2 : (x / s + θ * p x) * (θ * p2 x) = θ * (x * p2 x / s + θ * (p x * p2 x)) := by ring
    have j1 : -(M / s) ≤ x * p2 x / s := by
      rw [← neg_div]; gcongr; exact (abs_le.mp (b2' x)).1
    have j2 : |p x * p2 x| ≤ M ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (b0 x) (b2 x) (abs_nonneg _) hM
    have j3 : -(M ^ 2) ≤ θ * (p x * p2 x) := by
      have := (abs_le.mp j2).1
      nlinarith [sq_nonneg M]
    rw [e2, ← mul_neg]
    gcongr
    linarith
  have i3 : θ * p3 x / K ≤ θ * (2 * s * M) := by
    rw [div_le_iff₀ hKp]
    have j1 : p3 x ≤ M := (abs_le.mp (b3 x)).2
    have j2 : 1 ≤ 2 * s * K := by
      have := mul_le_mul_of_nonneg_left (hk1 x) (show 0 ≤ 2 * s by positivity)
      rwa [mul_one_div_cancel (by positivity)] at this
    calc θ * p3 x ≤ θ * M := by gcongr
      _ = θ * M * 1 := (mul_one _).symm
      _ ≤ θ * M * (2 * s * K) := by gcongr
      _ = _ := by ring
  have i4 := sq_nonneg (θ * p2 x / K)
  nlinarith

/-- The noise from an odd perturbation `p` of the inverse of the transport `g z = F⁻¹ (Φ z)`. The last
hypothesis gives the sign of the first-order change of the moment. -/
private lemma better_of_direction {Δ μ L s d M : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hd : d = L * s) (hΔs : Δ = s * μ) (hM : 0 < M) {p p1 p2 p3 : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt p (p1 x) x) (h2 : ∀ x, HasDerivAt p1 (p2 x) x)
    (h3 : ∀ x, HasDerivAt p2 (p3 x) x) (b0 : ∀ x, |p x| ≤ M) (b1 : ∀ x, |p1 x| ≤ M)
    (b2 : ∀ x, |p2 x| ≤ M) (b2' : ∀ x, |x * p2 x| ≤ M) (b3 : ∀ x, |p3 x| ≤ M)
    (hodd : ∀ x, p (-x) = -p x) (hshift : ∀ x, p x ≤ p (x - Δ))
    (hI : 0 < ∫ z, Real.exp (d * z) * p (s * z) ∂(gaussianReal 0 1)) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ SymmetricNoise ν ∧ LogConcaveLaw ν ∧ GDPNoise Δ μ ν ∧
      ∫⁻ x, ENNReal.ofReal (Real.exp (L * x)) ∂ν < ENNReal.ofReal (Real.exp (d ^ 2 / 2)) := by
  have hd0 : 0 < d := by rw [hd]; positivity
  set I := ∫ z, Real.exp (d * z) * p (s * z) ∂(gaussianReal 0 1) with hIdef
  set K := d * s * M ^ 2 + d ^ 2 * M ^ 2 with hK
  -- the choice of a small `θ`
  have small : ∀ a b : ℝ, 0 < b → ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), θ * a < b := by
    intro a b hb
    have : Filter.Tendsto (fun θ : ℝ => θ * a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h : Continuous fun θ : ℝ => θ * a := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds hb)
  have hmem : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), θ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨θ, hθ0, c1, c2, c3, c4, c5⟩ := (hmem.and ((small 1 1 one_pos).and
    ((small M (1 / (2 * s)) (by positivity)).and
    ((small (M / s + M ^ 2 + 2 * s * M) (1 / (4 * s ^ 2)) (by positivity)).and
    ((small (d * M) 1 one_pos).and
    (small (Real.exp (d ^ 2 / 2) * K) (d * I) (by positivity))))))).exists
  have hθ0 : 0 < θ := hθ0
  rw [mul_one] at c1
  -- the function `k` and its inverse `g`
  set k : ℝ → ℝ := fun x => x / s + θ * p x with hk
  set k1 : ℝ → ℝ := fun x => 1 / s + θ * p1 x with hk1
  have dk : ∀ x, HasDerivAt k (k1 x) x := fun x =>
    ((hasDerivAt_id x).div_const s).add ((h1 x).const_mul θ)
  have hk1p : ∀ x, 0 < k1 x := by
    intro x
    have h4 : -(θ * M) ≤ θ * p1 x := by nlinarith [(abs_le.mp (b1 x)).1]
    have h5 : 1 / s = 1 / (2 * s) + 1 / (2 * s) := by field_simp; ring
    have h6 : 0 < 1 / (2 * s) := by positivity
    simp only [hk1]
    linarith
  have hkm : StrictMono k := strictMono_of_deriv_pos fun x => by rw [(dk x).deriv]; exact hk1p x
  have hkc : Continuous k := continuous_iff_continuousAt.mpr fun x => (dk x).continuousAt
  have hbd : ∀ x, x / s - θ * M ≤ k x ∧ k x ≤ x / s + θ * M := by
    intro x
    have := abs_le.mp (b0 x)
    constructor <;> simp only [hk] <;> nlinarith
  have hksurj : Function.Surjective k := by
    refine hkc.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono (fun x => (hbd x).1) ?_
      exact Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_id.atTop_div_const hs)
    · refine Filter.tendsto_atBot_mono (fun x => (hbd x).2) ?_
      exact Filter.tendsto_atBot_add_const_right _ _ (Filter.tendsto_id.atBot_div_const hs)
  set e := StrictMono.orderIsoOfSurjective k hkm hksurj with he
  set g : ℝ → ℝ := fun y => e.symm y
  have hkg : ∀ y, k (g y) = y := fun y => e.apply_symm_apply y
  have hgk : ∀ x, g (k x) = x := fun x => e.symm_apply_apply x
  have hgm : Measurable g := e.symm.monotone.measurable
  have hkodd : ∀ x, k (-x) = -k x := fun x => by simp only [hk, hodd]; ring
  have hgodd : ∀ z, g (-z) = -g z := fun z => hkm.injective (by rw [hkg, hkodd, hkg])
  -- the four properties
  have hsym : SymmetricNoise ((gaussianReal 0 1).map g) := by
    unfold SymmetricNoise
    rw [Measure.map_map (by fun_prop) hgm]
    have e1 : (fun x => -x) ∘ g = g ∘ fun x => -x := by ext z; simp [hgodd]
    rw [e1, ← Measure.map_map hgm (by fun_prop), gaussianReal_map_neg, neg_zero]
  have hdens := law_inverse dk hk1p hkg hgk hgm
  have hconv : ConvexOn ℝ Set.univ fun x =>
      k x ^ 2 / 2 - Real.log (k1 x) + Real.log (√(2 * Real.pi)) :=
    convex_potential hs hθ0 c1.le h1 h2 h3 b0 b1 b2 b2' b3 c2.le c3.le
  refine ⟨(gaussianReal 0 1).map g,
    ⟨by rw [Measure.map_apply hgm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, hsym,
    ⟨_, hconv, hdens⟩, gdp_of_inverse hkm hkg hgm hconv hdens hsym fun x => ?_, ?_⟩
  · have e1 : k x - k (x - Δ) = μ + θ * (p x - p (x - Δ)) := by
      simp only [hk]; rw [hΔs]; field_simp; ring
    rw [e1]
    nlinarith [hshift x]
  -- the moment
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
  have hlip : ∀ x y, |p x - p y| ≤ M * |x - y| := by
    intro x y
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := p) (f' := p1) (C := M)
      (s := Set.univ) (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => b1 x) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using this
  have hpt : ∀ z, Real.exp (L * g z) ≤
      Real.exp (d * z) * (1 + θ ^ 2 * K) - d * θ * (Real.exp (d * z) * p (s * z)) := by
    intro z
    have f1 : g z / s + θ * p (g z) = z := hkg z
    have f2 : g z = s * z - s * θ * p (g z) := by
      have : s * (g z / s) = g z := by field_simp
      linear_combination s * f1 - this
    have f3 : L * g z = d * z + -(d * θ * p (g z)) := by
      conv_lhs => rw [f2]
      rw [hd]; ring
    have f4 : |-(d * θ * p (g z))| ≤ θ * (d * M) := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < d * θ)]
      calc d * θ * |p (g z)| ≤ d * θ * M := by gcongr; exact b0 _
        _ = _ := by ring
    have f5 := Real.abs_exp_sub_one_sub_id_le (f4.trans c4.le)
    have f6 : (-(d * θ * p (g z))) ^ 2 ≤ θ ^ 2 * (d ^ 2 * M ^ 2) := by
      calc (-(d * θ * p (g z))) ^ 2 = |-(d * θ * p (g z))| ^ 2 := (sq_abs _).symm
        _ ≤ (θ * (d * M)) ^ 2 := by gcongr
        _ = _ := by ring
    have f7 : p (s * z) - p (g z) ≤ s * θ * M ^ 2 := by
      refine (le_abs_self _).trans ((hlip _ _).trans ?_)
      have : s * z - g z = s * θ * p (g z) := by linarith [f2]
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < s * θ)]
      calc M * (s * θ * |p (g z)|) ≤ M * (s * θ * M) := by gcongr; exact b0 _
        _ = _ := by ring
    have f8 : Real.exp (-(d * θ * p (g z))) ≤ 1 + θ ^ 2 * K - d * θ * p (s * z) := by
      have a1 := (abs_le.mp f5).2
      have a2 := mul_le_mul_of_nonneg_left f7 (by positivity : 0 ≤ d * θ)
      have a3 : d * θ * (s * θ * M ^ 2) + θ ^ 2 * (d ^ 2 * M ^ 2) = θ ^ 2 * K := by
        rw [hK]; ring
      nlinarith
    rw [f3, Real.exp_add]
    calc Real.exp (d * z) * Real.exp (-(d * θ * p (g z)))
        ≤ Real.exp (d * z) * (1 + θ ^ 2 * K - d * θ * p (s * z)) := by gcongr
      _ = _ := by ring
  have hint1 : Integrable (fun z => Real.exp (d * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal d
  have hint2 : Integrable (fun z => Real.exp (d * z) * p (s * z)) (gaussianReal 0 1) :=
    hint1.mul_bdd (c := M) (by fun_prop) (Filter.Eventually.of_forall fun z => b0 _)
  have hmgf : ∫ z, Real.exp (d * z) ∂(gaussianReal 0 1) = Real.exp (d ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) d
    simpa [mgf] using h
  rw [lintegral_map (by fun_prop) hgm]
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (L * g z)) ∂(gaussianReal 0 1)
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (d * z) * (1 + θ ^ 2 * K) -
          d * θ * (Real.exp (d * z) * p (s * z))) ∂(gaussianReal 0 1) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (∫ z, (Real.exp (d * z) * (1 + θ ^ 2 * K) -
          d * θ * (Real.exp (d * z) * p (s * z))) ∂(gaussianReal 0 1)) :=
        (ofReal_integral_eq_lintegral_ofReal ((hint1.mul_const _).sub (hint2.const_mul _))
          (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le.trans (hpt z))).symm
    _ < _ := by
        rw [integral_sub (hint1.mul_const _) (hint2.const_mul _), integral_mul_const,
          integral_const_mul, hmgf]
        refine (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr ?_
        have := mul_lt_mul_of_pos_left c5 hθ0
        change Real.exp (d ^ 2 / 2) * (1 + θ ^ 2 * K) - d * θ * I < _
        nlinarith

private lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rwa [one_mul])

/-- `f` is bounded on the real line. -/
private def Bd (f : ℝ → ℝ) : Prop := ∃ M, ∀ x, |f x| ≤ M

private lemma Bd.add {f g : ℝ → ℝ} (hf : Bd f) (hg : Bd g) : Bd fun x => f x + g x := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun x => (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

private lemma Bd.mul {f g : ℝ → ℝ} (hf : Bd f) (hg : Bd g) : Bd fun x => f x * g x := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A * B, fun x => by
    rw [abs_mul]
    exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))⟩

private lemma Bd.const (c : ℝ) : Bd fun _ => c := ⟨|c|, fun _ => le_rfl⟩

private lemma Bd.sin (w : ℝ) : Bd fun x => Real.sin (w * x) := ⟨1, fun _ => Real.abs_sin_le_one _⟩

private lemma Bd.cos (w : ℝ) : Bd fun x => Real.cos (w * x) := ⟨1, fun _ => Real.abs_cos_le_one _⟩

/-- The weight `a_ε(x) = 1 / (1 + (ε x)²)`. It is the derivative of the arctangent at `ε x`, so the derivative of `arctan (ε x)` with
respect to `x` is `ε * a_ε(x)`. -/
private noncomputable def wt (ε x : ℝ) : ℝ := (1 + (ε * x) ^ 2)⁻¹

private lemma wt_pos (ε x : ℝ) : 0 < wt ε x := by unfold wt; positivity

private lemma wt_le_one (ε x : ℝ) : wt ε x ≤ 1 :=
  inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (ε * x)])

private lemma Bd.wt (ε : ℝ) : Bd (wt ε) :=
  ⟨1, fun x => by rw [abs_of_pos (wt_pos ε x)]; exact wt_le_one ε x⟩

private lemma Bd.id_mul_wt {ε : ℝ} (hε : 0 < ε) : Bd fun x => x * DPLean.wt ε x := by
  refine ⟨1 / ε, fun x => ?_⟩
  have h : 0 < 1 + (ε * x) ^ 2 := by positivity
  rw [abs_mul, abs_of_pos (wt_pos ε x), DPLean.wt, ← div_eq_mul_inv, div_le_div_iff₀ h hε]
  have e : |x| * ε = |ε * x| := by rw [abs_mul, abs_of_pos hε, mul_comm]
  rw [e, one_mul, ← sq_abs (ε * x)]
  nlinarith [sq_nonneg (|ε * x| - 1)]

private lemma wt_deriv (ε x : ℝ) : HasDerivAt (wt ε) (-2 * ε ^ 2 * (x * wt ε x) * wt ε x) x := by
  have h : 1 + (ε * x) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x => 1 + (ε * x) ^ 2) (2 * (ε * x) * ε) x := by
    have := (((hasDerivAt_id' x).const_mul ε).pow 2).const_add 1
    refine this.congr_deriv ?_
    push_cast; ring
  have := h1.inv h
  refine HasDerivAt.congr_deriv (f := wt ε) this ?_
  unfold wt
  field_simp

/-- Monotonicity of `arctan ± 1 / (1 + u²)`: the weight changes less than the arctangent. -/
private lemma abs_wt_sub_le {ε : ℝ} (hε : 0 < ε) {x y : ℝ} (hxy : x ≤ y) :
    |wt ε y - wt ε x| ≤ Real.arctan (ε * y) - Real.arctan (ε * x) := by
  have hd : ∀ (σ : ℝ), σ ^ 2 = 1 → Monotone fun x => Real.arctan (ε * x) + σ * wt ε x := by
    intro σ hσ
    have h1 : ∀ x, HasDerivAt (fun x => Real.arctan (ε * x) + σ * wt ε x)
        (ε * wt ε x + σ * (-2 * ε ^ 2 * (x * wt ε x) * wt ε x)) x := by
      intro x
      have h2 := ((hasDerivAt_id' x).const_mul ε).arctan.add ((wt_deriv ε x).const_mul σ)
      refine h2.congr_deriv ?_
      simp only [wt]; ring
    refine monotone_of_deriv_nonneg (fun x => (h1 x).differentiableAt) fun x => ?_
    rw [(h1 x).deriv]
    have h3 : wt ε x * (1 + (ε * x) ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
    have h4 : ε * wt ε x + σ * (-2 * ε ^ 2 * (x * wt ε x) * wt ε x) =
        ε * wt ε x ^ 2 * (σ - ε * x) ^ 2 := by
      calc _ = ε * wt ε x * (wt ε x * (1 + (ε * x) ^ 2)) +
            σ * (-2 * ε ^ 2 * (x * wt ε x) * wt ε x) := by rw [h3, mul_one]
        _ = ε * wt ε x ^ 2 * (1 - 2 * σ * (ε * x) + (ε * x) ^ 2) := by ring
        _ = _ := by rw [← hσ]; ring
    rw [h4]
    positivity
  have a1 := hd 1 (by norm_num) hxy
  have a2 := hd (-1) (by norm_num) hxy
  simp only at a1 a2
  rw [abs_le]
  constructor <;> linarith

private lemma abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ Real.pi / 2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

/-- The perturbation: a sine with the weight `a_ε`, minus an arctangent. -/
private noncomputable def dir (c w ε x : ℝ) : ℝ :=
  c * (Real.sin (w * x) * wt ε x) - Real.arctan (ε * x)

private lemma sin_deriv (w x : ℝ) :
    HasDerivAt (fun x => Real.sin (w * x)) (w * Real.cos (w * x)) x := by
  have := ((hasDerivAt_id' x).const_mul w).sin
  exact this.congr_deriv (by ring)

private lemma cos_deriv (w x : ℝ) :
    HasDerivAt (fun x => Real.cos (w * x)) (-(w * Real.sin (w * x))) x := by
  have := ((hasDerivAt_id' x).const_mul w).cos
  exact this.congr_deriv (by ring)

private lemma dir_props (c w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p1 p2 p3 : ℝ → ℝ) (M : ℝ), 0 < M ∧ (∀ x, HasDerivAt (dir c w ε) (p1 x) x) ∧
      (∀ x, HasDerivAt p1 (p2 x) x) ∧ (∀ x, HasDerivAt p2 (p3 x) x) ∧
      (∀ x, |dir c w ε x| ≤ M) ∧ (∀ x, |p1 x| ≤ M) ∧ (∀ x, |p2 x| ≤ M) ∧
      (∀ x, |x * p2 x| ≤ M) ∧ (∀ x, |p3 x| ≤ M) := by
  -- the derivatives of the weight
  set a := wt ε with ha
  set a1 : ℝ → ℝ := fun x => -2 * ε ^ 2 * (x * a x) * a x with ha1
  set a2 : ℝ → ℝ := fun x => -2 * ε ^ 2 * (a x * a x) + 8 * ε ^ 4 * ((x * a x) * (x * a x) * a x)
    with ha2
  set a3 : ℝ → ℝ := fun x => 24 * ε ^ 4 * ((x * a x) * (a x * a x)) +
    -48 * ε ^ 6 * ((x * a x) * (x * a x) * ((x * a x) * a x)) with ha3
  have d0 : ∀ x, HasDerivAt a (a1 x) x := wt_deriv ε
  have dx : ∀ x, HasDerivAt (fun x => x * a x) (a x + x * a1 x) x := fun x => by
    have := (hasDerivAt_id' x).mul (d0 x)
    exact this.congr_deriv (by ring)
  have d1 : ∀ x, HasDerivAt a1 (a2 x) x := fun x => by
    have := ((dx x).const_mul (-2 * ε ^ 2)).mul (d0 x)
    refine this.congr_deriv ?_
    simp only [ha1, ha2]; ring
  have d2 : ∀ x, HasDerivAt a2 (a3 x) x := fun x => by
    have := (((d0 x).mul (d0 x)).const_mul (-2 * ε ^ 2)).add
      ((((dx x).mul (dx x)).mul (d0 x)).const_mul (8 * ε ^ 4))
    refine this.congr_deriv ?_
    simp only [ha1, ha3, Pi.mul_apply]; ring
  have dat : ∀ x, HasDerivAt (fun x => Real.arctan (ε * x)) (ε * a x) x := fun x => by
    have := ((hasDerivAt_id' x).const_mul ε).arctan
    refine this.congr_deriv ?_
    simp only [ha, wt]; ring
  have dS := sin_deriv w
  have dC := cos_deriv w
  -- bounds
  have B0 : Bd a := Bd.wt ε
  have Bx : Bd fun x => x * a x := Bd.id_mul_wt hε
  have B1 : Bd a1 := ((Bd.const _).mul Bx).mul B0
  have B2 : Bd a2 := ((Bd.const _).mul (B0.mul B0)).add ((Bd.const _).mul ((Bx.mul Bx).mul B0))
  have B3 : Bd a3 := ((Bd.const _).mul (Bx.mul (B0.mul B0))).add
    ((Bd.const _).mul ((Bx.mul Bx).mul (Bx.mul B0)))
  have Bx1 : Bd fun x => x * a1 x := by
    have := (Bd.const (-2 * ε ^ 2)).mul (Bx.mul Bx)
    convert this using 2
    simp only [ha1]; ring
  have Bx2 : Bd fun x => x * a2 x := by
    have := ((Bd.const (-2 * ε ^ 2)).mul (Bx.mul B0)).add
      ((Bd.const (8 * ε ^ 4)).mul ((Bx.mul Bx).mul Bx))
    convert this using 2
    simp only [ha2]; ring
  have Bat : Bd fun x => Real.arctan (ε * x) :=
    ⟨Real.pi / 2, fun x => abs_arctan_le _⟩
  have BS := Bd.sin w
  have BC := Bd.cos w
  set p1 : ℝ → ℝ := fun x => c * (w * (Real.cos (w * x) * a x) + Real.sin (w * x) * a1 x) +
    -ε * a x with hp1
  set p2 : ℝ → ℝ := fun x => c * (-w ^ 2 * (Real.sin (w * x) * a x) +
    2 * w * (Real.cos (w * x) * a1 x) + Real.sin (w * x) * a2 x) + -ε * a1 x with hp2
  set p3 : ℝ → ℝ := fun x => c * (-w ^ 3 * (Real.cos (w * x) * a x) +
    -3 * w ^ 2 * (Real.sin (w * x) * a1 x) + 3 * w * (Real.cos (w * x) * a2 x) +
    Real.sin (w * x) * a3 x) + -ε * a2 x with hp3
  have P0 : Bd (dir c w ε) := by
    have := ((Bd.const c).mul (BS.mul B0)).add ((Bd.const (-1)).mul Bat)
    convert this using 2
    simp only [dir, ha]; ring
  have P1 : Bd p1 := ((Bd.const _).mul (((Bd.const _).mul (BC.mul B0)).add (BS.mul B1))).add
    ((Bd.const _).mul B0)
  have P2 : Bd p2 := ((Bd.const _).mul ((((Bd.const _).mul (BS.mul B0)).add
    ((Bd.const _).mul (BC.mul B1))).add (BS.mul B2))).add ((Bd.const _).mul B1)
  have P3 : Bd p3 := ((Bd.const _).mul (((((Bd.const _).mul (BC.mul B0)).add
    ((Bd.const _).mul (BS.mul B1))).add ((Bd.const _).mul (BC.mul B2))).add (BS.mul B3))).add
    ((Bd.const _).mul B2)
  have Px2 : Bd fun x => x * p2 x := by
    have := ((Bd.const c).mul ((((Bd.const (-w ^ 2)).mul (BS.mul Bx)).add
      ((Bd.const (2 * w)).mul (BC.mul Bx1))).add (BS.mul Bx2))).add ((Bd.const (-ε)).mul Bx1)
    convert this using 2
    simp only [hp2]; ring
  obtain ⟨M0, m0⟩ := P0
  obtain ⟨M1, m1⟩ := P1
  obtain ⟨M2, m2⟩ := P2
  obtain ⟨M3, m3⟩ := P3
  obtain ⟨M4, m4⟩ := Px2
  have n0 := (abs_nonneg _).trans (m0 0)
  have n1 := (abs_nonneg _).trans (m1 0)
  have n2 := (abs_nonneg _).trans (m2 0)
  have n3 := (abs_nonneg _).trans (m3 0)
  have n4 := (abs_nonneg _).trans (m4 0)
  refine ⟨p1, p2, p3, M0 + M1 + M2 + M3 + M4 + 1, by linarith, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => (m0 x).trans (by linarith), fun x => (m1 x).trans (by linarith),
    fun x => (m2 x).trans (by linarith), fun x => (m4 x).trans (by linarith),
    fun x => (m3 x).trans (by linarith)⟩
  · have := (((dS x).mul (d0 x)).const_mul c).sub (dat x)
    refine this.congr_deriv ?_
    simp only [hp1]; ring
  · have := ((((((dC x).mul (d0 x)).const_mul w).add ((dS x).mul (d1 x))).const_mul c)).add
      ((d0 x).const_mul (-ε))
    refine this.congr_deriv ?_
    simp only [hp2]; ring
  · have := ((((((dS x).mul (d0 x)).const_mul (-w ^ 2)).add
      (((dC x).mul (d1 x)).const_mul (2 * w))).add ((dS x).mul (d2 x))).const_mul c).add
      ((d1 x).const_mul (-ε))
    refine this.congr_deriv ?_
    simp only [hp3]; ring

private lemma dir_odd (c w ε x : ℝ) : dir c w ε (-x) = -dir c w ε x := by
  simp only [dir, wt, mul_neg, Real.sin_neg, Real.arctan_neg, neg_sq]; ring

private lemma dir_shift {c w ε Δ : ℝ} (hc : |c| ≤ 1) (hε : 0 < ε) (hΔ : 0 < Δ)
    (hw : w * Δ = 2 * Real.pi) (x : ℝ) : dir c w ε x ≤ dir c w ε (x - Δ) := by
  have h1 : Real.sin (w * (x - Δ)) = Real.sin (w * x) := by
    rw [mul_sub, hw, Real.sin_sub_two_pi]
  have h2 := abs_wt_sub_le hε (show x - Δ ≤ x by linarith)
  have h3 : c * Real.sin (w * x) * (wt ε x - wt ε (x - Δ)) ≤ |wt ε x - wt ε (x - Δ)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have : |c| * |Real.sin (w * x)| ≤ 1 :=
      mul_le_one_aux hc (abs_nonneg _) (Real.abs_sin_le_one _)
    exact mul_le_of_le_one_left (abs_nonneg _) this
  simp only [dir, h1]
  linarith

/-- The Gaussian integral `𝔼 (e^(d Z) sin (r Z))` for a standard normal variable `Z`. -/
private lemma integral_exp_sin (d r : ℝ) :
    ∫ z, Real.exp (d * z) * Real.sin (r * z) ∂(gaussianReal 0 1) =
      Real.exp ((d ^ 2 - r ^ 2) / 2) * Real.sin (d * r) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) ((d : ℂ) + r * Complex.I)
  simp only [complexMGF, id] at h
  have him := congrArg Complex.im h
  have hint : Integrable (fun z : ℝ => Complex.exp (((d : ℂ) + r * Complex.I) * z))
      (gaussianReal 0 1) := by
    refine (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) d).mono' (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Complex.norm_exp]
    simp
  have e1 : (∫ z : ℝ, Complex.exp (((d : ℂ) + r * Complex.I) * z) ∂(gaussianReal 0 1)).im =
      ∫ z : ℝ, (Complex.exp (((d : ℂ) + r * Complex.I) * z)).im ∂(gaussianReal 0 1) :=
    (integral_im hint).symm
  rw [e1] at him
  have e2 : ∀ z : ℝ, (Complex.exp (((d : ℂ) + r * Complex.I) * z)).im =
      Real.exp (d * z) * Real.sin (r * z) := by
    intro z; rw [Complex.exp_im]; simp
  simp_rw [e2] at him
  rw [him, Complex.exp_im]
  have e3 : (((d : ℂ) + r * Complex.I) * (0 : ℝ) + ((1 : ℝ≥0) : ℝ) *
      ((d : ℂ) + r * Complex.I) ^ 2 / 2) = (((d ^ 2 - r ^ 2) / 2 : ℝ) : ℂ) +
      ((d * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (r ^ 2 / 2 : ℂ) * Complex.I_sq
  rw [e3]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  congr 2 <;> ring

private lemma exists_dir_pos {c w s d : ℝ} (hc : |c| ≤ 1)
    (hpos : 0 < c * Real.sin (d * (w * s))) :
    ∃ ε, 0 < ε ∧ 0 < ∫ z, Real.exp (d * z) * dir c w ε (s * z) ∂(gaussianReal 0 1) := by
  have hlim : Filter.Tendsto
      (fun ε => ∫ z, Real.exp (d * z) * dir c w ε (s * z) ∂(gaussianReal 0 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ z, Real.exp (d * z) * dir c w 0 (s * z) ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => Real.exp (d * z) * (1 + Real.pi / 2)) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun ε => ?_
      refine Measurable.aestronglyMeasurable ?_
      unfold dir wt
      fun_prop
    · refine Filter.Eventually.of_forall fun ε => Filter.Eventually.of_forall fun z => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
      gcongr
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_arctan_le _))
      rw [abs_mul, abs_mul, abs_of_pos (wt_pos _ _)]
      exact mul_le_one_aux hc (by have := wt_pos ε (s * z); positivity)
        (mul_le_one_aux (Real.abs_sin_le_one _) (wt_pos _ _).le (wt_le_one _ _))
    · exact (integrable_exp_mul_gaussianReal d).mul_const _
    · refine Filter.Eventually.of_forall fun z => ?_
      have hcont : Continuous fun ε => Real.exp (d * z) * dir c w ε (s * z) := by
        unfold dir wt
        have : ∀ ε : ℝ, 1 + (ε * (s * z)) ^ 2 ≠ 0 := fun ε => by positivity
        fun_prop (disch := assumption)
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hval : ∫ z, Real.exp (d * z) * dir c w 0 (s * z) ∂(gaussianReal 0 1) =
      Real.exp ((d ^ 2 - (w * s) ^ 2) / 2) * (c * Real.sin (d * (w * s))) := by
    have e : ∀ z, Real.exp (d * z) * dir c w 0 (s * z) =
        c * (Real.exp (d * z) * Real.sin (w * s * z)) := by
      intro z; simp [dir, wt]; ring_nf
    simp_rw [e]
    rw [integral_const_mul, integral_exp_sin]; ring
  rw [hval] at hlim
  obtain ⟨ε, h1, h2⟩ := ((hlim.eventually (lt_mem_nhds (mul_pos (Real.exp_pos _) hpos))).and
    self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- **Other case.** If `2 L Δ / μ²` is not an integer, there is a symmetric log-concave `μ`-GDP noise with a strictly smaller exponential
moment than Gaussian noise. -/
theorem exists_better_noise {Δ μ L : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) (hL : 0 < L) (hn : ∀ n : ℤ, 2 * L * Δ / μ ^ 2 ≠ n) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ SymmetricNoise ν ∧ LogConcaveLaw ν ∧ GDPNoise Δ μ ν ∧
      ∫⁻ x, ENNReal.ofReal (Real.exp (L * x)) ∂ν < ENNReal.ofReal (Real.exp (L ^ 2 * (Δ / μ) ^ 2 / 2)) := by
  set s := Δ / μ with hs
  have hs0 : 0 < s := div_pos hΔ hμ
  set w := 2 * Real.pi / Δ with hw
  set c := Real.sin (L * s * (w * s)) with hc
  -- the sine is not zero, because `2 L Δ / μ²` is not an integer
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨n, hn'⟩ := Real.sin_eq_zero_iff.mp h0
    refine hn n ?_
    have e : L * s * (w * s) = 2 * L * Δ / μ ^ 2 * Real.pi := by rw [hw, hs]; field_simp
    rw [e] at hn'
    exact (mul_right_cancel₀ Real.pi_ne_zero hn').symm
  have hc1 : |c| ≤ 1 := Real.abs_sin_le_one _
  obtain ⟨ε, hε, hI⟩ := exists_dir_pos (c := c) (w := w) (s := s) (d := L * s) hc1
    (by rw [← hc]; exact mul_self_pos.mpr hc0)
  obtain ⟨p1, p2, p3, M, hM, h1, h2, h3, b0, b1, b2, b2', b3⟩ := dir_props c w hε
  obtain ⟨ν, r1, r2, r3, r4, r5⟩ := better_of_direction (Δ := Δ) (μ := μ) hL hs0 rfl
    (by rw [hs]; field_simp) hM h1 h2 h3 b0 b1 b2 b2' b3 (dir_odd c w ε)
    (dir_shift hc1 hε hΔ (by rw [hw]; field_simp)) hI
  exact ⟨ν, r1, r2, r3, r4, by rwa [mul_pow] at r5⟩

/-! ### Gaussian noise -/

/-- Gaussian noise with the standard deviation `Δ / μ` is in the class, and its moment is `e^(L² (Δ/μ)² / 2)`. -/
theorem gaussian_in_class {Δ μ L : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) :
    SymmetricNoise (gaussianReal 0 (Real.toNNReal ((Δ / μ) ^ 2))) ∧ LogConcaveLaw (gaussianReal 0 (Real.toNNReal ((Δ / μ) ^ 2))) ∧
      GDPNoise Δ μ (gaussianReal 0 (Real.toNNReal ((Δ / μ) ^ 2))) ∧
      ∫⁻ x, ENNReal.ofReal (Real.exp (L * x)) ∂(gaussianReal 0 (Real.toNNReal ((Δ / μ) ^ 2)))
        = ENNReal.ofReal (Real.exp (L ^ 2 * (Δ / μ) ^ 2 / 2)) := by
  have hs : 0 < Δ / μ := div_pos hΔ hμ
  set v : ℝ≥0 := Real.toNNReal ((Δ / μ) ^ 2) with hv
  have hvr : (v : ℝ) = (Δ / μ) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hvpos : (0 : ℝ) < v := by rw [hvr]; positivity
  have hv0 : v ≠ 0 := by rintro h; simp [h] at hvpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SymmetricNoise; rw [gaussianReal_map_neg, neg_zero]
  · refine ⟨fun x => (2 * v : ℝ)⁻¹ * x ^ 2 + Real.log (√(2 * Real.pi * v)), ?_, ?_⟩
    · exact ((even_two.convexOn_pow (𝕜 := ℝ)).smul (by positivity)).add_const _
    · rw [gaussianReal_of_var_ne_zero 0 hv0]
      congr 1
      funext x
      rw [gaussianPDF, gaussianPDFReal]
      congr 1
      have hp : 0 < √(2 * Real.pi * v) := by positivity
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hp, mul_comm]
      congr 2
      field_simp
      ring
  · intro t ht
    have hsq : Real.sqrt v = Δ / μ := by rw [hvr]; exact Real.sqrt_sq hs.le
    have hle : |t| / (Δ / μ) ≤ μ := by
      rw [div_le_iff₀ hs]
      calc |t| ≤ Δ := ht
        _ = μ * (Δ / μ) := by field_simp
    rw [gaussianReal_map_add_const, zero_add]
    exact ⟨(gaussianReal_gdp_iff hv0).mpr (by rwa [hsq, sub_zero]),
      (gaussianReal_gdp_iff hv0).mpr (by rwa [hsq, zero_sub, abs_neg])⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal L)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) L
    simp only [mgf, id, zero_mul, zero_add] at h
    rw [h, hvr]
    congr 2
    ring

/-- **Gaussian noise minimizes the exponential moment in the class if and only if `2 L Δ / μ²` is an integer.** The theorem does not say
that Gaussian noise is the only minimizer. It is not about statistical power. -/
theorem gaussian_optimal_iff {Δ μ L : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) (hL : 0 < L) :
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν → SymmetricNoise ν → LogConcaveLaw ν → GDPNoise Δ μ ν →
      ∫⁻ x, ENNReal.ofReal (Real.exp (L * x)) ∂(gaussianReal 0 (Real.toNNReal ((Δ / μ) ^ 2)))
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (L * x)) ∂ν) ↔
    ∃ n : ℤ, 2 * L * Δ / μ ^ 2 = n := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    obtain ⟨ν, h1, h2, h3, h4, h5⟩ := exists_better_noise hΔ hμ hL hno
    have h6 := h ν h1 h2 h3 h4
    rw [(gaussian_in_class (L := L) hΔ hμ).2.2.2] at h6
    exact absurd h5 (not_lt.mpr h6)
  · rintro ⟨n, hn⟩ ν h1 h2 _ h4
    rw [(gaussian_in_class (L := L) hΔ hμ).2.2.2]
    -- the integer is not negative
    have hpos : (0 : ℝ) ≤ n := by rw [← hn]; positivity
    have hn0 : 0 ≤ n := by exact_mod_cast hpos
    refine exp_moment_ge_of_nat hΔ hμ hL (n := n.toNat) ?_ ν h2 (h4 Δ (abs_of_pos hΔ).le)
    rw [hn]
    exact_mod_cast (Int.toNat_of_nonneg hn0).symm

end DPLean
