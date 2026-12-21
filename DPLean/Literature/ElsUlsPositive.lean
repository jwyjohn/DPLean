import DPLean.Literature.ElsUlsDefs

/-!
# Example-level sampling against user-level sampling: what holds

This file works with the objects of `DPLean.Literature.ElsUlsDefs` (Conjecture 1 of
Charles et al., arXiv:2407.07737v1, Section 3: `σ_ELS ≤ K σ_ULS`). It proves three groups of facts.

* **Consistency of the definitions.** The binomial weights are a probability vector with
  mean `K p` (`binomW_nonneg`, `sum_binomW`, `sum_binomW_mul`); the ELS output is a
  probability measure (`elsOut_isProbabilityMeasure`); with group size `1` it is the ULS
  output (`elsOut_one`); and it is the output of the library step `groupSampledStep` on a
  real data set whose group has `K` records (`elsOut_eq_groupSampledStep`).
* **Scaling.** For `K ≥ 1`, division by `K` turns the ELS pair with noise `K σ` into a
  pair with noise `σ` and means `j / K` in `[0, 1]` (`elsScaled`, `indist_els_scale_iff`,
  `indist_els_scale_iff'`).
* **One step, large `ε`.** Let `σ > 0`, `K ≥ 1`, `0 ≤ p < 1`, and let `ε` satisfy
  `1 / (2 σ²) + 1 / σ ≤ ε` and `-K log (1 - p) ≤ ε`. Then the one-step inequality of the
  conjecture holds for every `δ`: if ULS with noise `σ` is `(ε, δ)`-DP, then ELS with
  noise `K σ` is (`conjecture_one_holds_large_eps`). The add direction is
  `els_add_le_uls`; the remove direction is even pure (`els_remove_pure`).
* **More noise.** One step of ELS or ULS stays private when the noise grows
  (`elsDP_mono_noise`, `ulsDP_mono_noise`).

Limits. The two conditions on `ε` are sufficient conditions (for `σ = 1` the first one
asks for `ε ≥ 1.5`). The file does not find the best threshold for the two-sided
`(ε, δ)` comparison. The theorem is pointwise in `σ`; the file has no unconditional
theorem on the infimum form. This file does not decide the conjecture for small `ε` with small `δ`, and it does not
treat `T ≥ 2` steps. The file `DPLean.Literature.ElsUlsRefute` treats the cases where the
literal one-step statement fails.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Literature

/-- The binomial weights are nonnegative for `0 ≤ p ≤ 1`. -/
theorem binomW_nonneg (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomW K p j := by
  unfold binomW
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- The binomial weights sum to `1` (binomial theorem for `(p + (1 - p))^K`). -/
theorem sum_binomW (K : ℕ) (p : ℝ) : ∑ j ∈ range (K + 1), binomW K p j = 1 := by
  have h := (add_pow p (1 - p) K).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  unfold binomW; ring

/-- The mass of a set under the ELS output is the binomial mixture of the Gaussian
masses. -/
theorem elsOut_apply (K : ℕ) (p s : ℝ) (S : Set ℝ) :
    elsOut K p s S = ∑ j ∈ range (K + 1), ENNReal.ofReal (binomW K p j) * gaussR j s S := by
  simp [elsOut, Measure.finsetSum_apply]

/-- For `0 ≤ p ≤ 1` the ELS output is a probability measure. -/
theorem elsOut_isProbabilityMeasure (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    IsProbabilityMeasure (elsOut K p s) := by
  constructor
  rw [elsOut_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => binomW_nonneg K hp0 hp1 j), sum_binomW,
    ENNReal.ofReal_one]

/-- **Group size one.** With one record per user, the ELS output is the ULS output. This
is the remark of the paper that its Theorem 2 is its Theorem 1 with group size 1. -/
theorem elsOut_one {p : ℝ} (hp0 : 0 ≤ p) (s : ℝ) : elsOut 1 p s = ulsOut p s := by
  ext S _
  rw [elsOut_apply, ulsOut, mix_apply]
  simp [Finset.sum_range_succ, binomW, ENNReal.ofReal_sub _ hp0]

/-- **The pair is the output of a real sampled step.** Take the library step
`groupSampledStep` on `ℝ` with sampling rate `p`, noise scale `s` and clip radius `1`.
On the zero data set its output is `N(0, s²)`. On the data set where the `K` records of
the group `A` hold `1` and all other records hold `0`, its output is `elsOut K p s`. So
the pair of this file is the pair of a record-sampled step in which the group has `K`
records. -/
theorem elsOut_eq_groupSampledStep {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) {A : Finset ι} {K : ℕ} (hK : A.card = K) :
    groupSampledStep (ENNReal.ofReal p) s 1 (0 : ι → ℝ) = gaussR 0 s ∧
      groupSampledStep (ENNReal.ofReal p) s 1 (ganeshData A 1 (1 : ℝ)) = elsOut K p s := by
  have hq : ENNReal.ofReal p ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  obtain ⟨h1, h2⟩ := groupSampledStep_ganesh_real hq s zero_le_one hK
  refine ⟨h1, ?_⟩
  rw [h2, elsOut]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_one]
  congr 1
  rw [binomW, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow (by linarith),
    ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]

/-- The ELS output after division by `K`: the mixture of `N(j / K, σ²)` with binomial
weights. -/
noncomputable def elsScaled (K : ℕ) (p σ : ℝ) : Measure ℝ :=
  ∑ j ∈ range (K + 1), ENNReal.ofReal (binomW K p j) • gaussR ((j : ℝ) / K) σ

private lemma var_scale {K : ℕ} (hK : 1 ≤ K) (σ : ℝ) :
    ((K * σ) ^ 2).toNNReal / (.mk ((K : ℝ) ^ 2) (sq_nonneg _) : ℝ≥0) = (σ ^ 2).toNNReal := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  apply NNReal.eq
  rw [NNReal.coe_div, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _)]
  simp only [NNReal.coe_mk]
  field_simp

/-- Division by `K` sends `N(m, (K σ)²)` to `N(m / K, σ²)`. -/
theorem gaussR_map_div {K : ℕ} (hK : 1 ≤ K) (m σ : ℝ) :
    (gaussR m (K * σ)).map (fun x : ℝ => x / K) = gaussR (m / K) σ := by
  rw [gaussR, gaussianReal_map_div_const, var_scale hK]

/-- Division by `K` sends the ELS output with noise `K σ` to `elsScaled K p σ`. -/
theorem elsOut_map_div {K : ℕ} (hK : 1 ≤ K) (p σ : ℝ) :
    (elsOut K p (K * σ)).map (fun x : ℝ => x / K) = elsScaled K p σ := by
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS, elsOut_apply, elsScaled, Measure.finsetSum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, ← Measure.map_apply (by fun_prop) hS, gaussR_map_div hK]

/-- Division by `K` sends `N(0, (K σ)²)` to `N(0, σ²)`. -/
theorem gaussR_zero_map_div {K : ℕ} (hK : 1 ≤ K) (σ : ℝ) :
    (gaussR 0 (K * σ)).map (fun x : ℝ => x / K) = gaussR 0 σ := by
  rw [gaussR_map_div hK, zero_div]

private lemma indist_map_iff {c : Curve} {P Q : Measure ℝ} {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hgf : ∀ x, g (f x) = x) :
    Indist c P Q ↔ Indist c (P.map f) (Q.map f) := by
  refine ⟨fun h => h.map hf, fun h => ?_⟩
  have h' := h.map hg
  have e : ∀ μ : Measure ℝ, (μ.map f).map g = μ := fun μ => by
    rw [Measure.map_map hg hf]
    have : g ∘ f = id := funext hgf
    rw [this, Measure.map_id]
  rwa [e, e] at h'

/-- **Scaling (add direction).** For `K ≥ 1`, division by `K` is a measurable bijection. So the ELS
pair with noise `K σ` satisfies a curve `c` if and only if the scaled pair with noise `σ`
satisfies it. -/
theorem indist_els_scale_iff {K : ℕ} (hK : 1 ≤ K) (p σ : ℝ) (c : Curve) :
    Indist c (gaussR 0 (K * σ)) (elsOut K p (K * σ)) ↔
      Indist c (gaussR 0 σ) (elsScaled K p σ) := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  rw [indist_map_iff (f := fun x : ℝ => x / K) (g := fun x : ℝ => K * x) (by fun_prop) (by fun_prop)
    (fun x => by field_simp), gaussR_zero_map_div hK, elsOut_map_div hK]

/-- **Scaling (remove direction).** The statement of `indist_els_scale_iff` with the
two measures exchanged. -/
theorem indist_els_scale_iff' {K : ℕ} (hK : 1 ≤ K) (p σ : ℝ) (c : Curve) :
    Indist c (elsOut K p (K * σ)) (gaussR 0 (K * σ)) ↔
      Indist c (elsScaled K p σ) (gaussR 0 σ) := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  rw [indist_map_iff (f := fun x : ℝ => x / K) (g := fun x : ℝ => K * x) (by fun_prop) (by fun_prop)
    (fun x => by field_simp), gaussR_zero_map_div hK, elsOut_map_div hK]

/-- **Remove direction, pure bound.** Let `p < 1` and `-K log (1 - p) ≤ ε`. Then
`N(0, s²)` is `ε`-pure-DP bounded by the ELS output, for each noise scale `s`. The reason:
the ELS output is at least `(1 - p)^K N(0, s²)` (the term `j = 0`), and
`e^ε (1 - p)^K ≥ 1`. -/
theorem els_remove_pure {K : ℕ} {p : ℝ} (hp1 : p < 1) {ε : ℝ}
    (hε : -(K : ℝ) * Real.log (1 - p) ≤ ε) (s : ℝ) :
    Indist (Curve.pureDP ε) (elsOut K p s) (gaussR 0 s) := by
  intro S _
  rw [Curve.pureDP_apply, elsOut_apply]
  have h0 : ENNReal.ofReal (binomW K p 0) * gaussR ((0 : ℕ) : ℝ) s S ≤
      ∑ j ∈ range (K + 1), ENNReal.ofReal (binomW K p j) * gaussR j s S :=
    single_le_sum (f := fun j => ENNReal.ofReal (binomW K p j) * gaussR j s S)
      (fun _ _ => zero_le) (by simp)
  have hb : binomW K p 0 = (1 - p) ^ K := by simp [binomW]
  have hpos : 0 < 1 - p := by linarith
  have hone : 1 ≤ Real.exp ε * (1 - p) ^ K := by
    have e1 : (1 - p) ^ K = Real.exp (K * Real.log (1 - p)) := by
      rw [Real.exp_nat_mul, Real.exp_log hpos]
    rw [e1, ← Real.exp_add, Real.one_le_exp_iff]
    linarith
  calc gaussR 0 s S = 1 * gaussR 0 s S := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp ε * (1 - p) ^ K) * gaussR 0 s S := by
        gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hone
    _ = ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (binomW K p 0) * gaussR ((0 : ℕ) : ℝ) s S) := by
        rw [hb, ENNReal.ofReal_mul (Real.exp_pos ε).le, Nat.cast_zero, mul_assoc]
    _ ≤ _ := by gcongr

private lemma convex_chord {x s : ℝ} (hs : 0 < s) (hx : 1 + s ≤ x) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp (-(x - θ) ^ 2 / (2 * s ^ 2)) ≤
      (1 - θ) * Real.exp (-(x - 0) ^ 2 / (2 * s ^ 2)) +
        θ * Real.exp (-(x - 1) ^ 2 / (2 * s ^ 2)) := by
  set v := s ^ 2 with hv
  have hv0 : 0 < v := by positivity
  let f : ℝ → ℝ := fun t => Real.exp (-(x - t) ^ 2 / (2 * v))
  let f' : ℝ → ℝ := fun t => f t * ((x - t) / v)
  let f'' : ℝ → ℝ := fun t => f t * ((x - t) / v) * ((x - t) / v) + f t * (-1 / v)
  have hd : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun t => x - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have := ((h1.fun_pow 2).fun_neg.div_const (2 * v)).exp
    convert this using 1
    simp only [f', f]
    congr 1
    field_simp
    norm_num
    ring
  have hd' : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have h1 : HasDerivAt (fun t => (x - t) / v) (-1 / v) t := by
      simpa using ((hasDerivAt_id t).const_sub x).div_const v
    exact (hd t).mul h1
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) ?_
      (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => (hd' t).hasDerivWithinAt) ?_
    · exact (Continuous.continuousOn (by fun_prop))
    · intro t ht
      rw [interior_Icc] at ht
      have hft : 0 < f t := Real.exp_pos _
      have hxt : s ≤ x - t := by linarith [ht.2]
      have hq : 1 / v ≤ ((x - t) / v) * ((x - t) / v) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hv0 (by positivity)]
        have : v ≤ (x - t) * (x - t) := by rw [hv]; nlinarith
        nlinarith
      simp only [f'']
      have : f t * ((x - t) / v) * ((x - t) / v) + f t * (-1 / v) =
          f t * (((x - t) / v) * ((x - t) / v) - 1 / v) := by ring
      rw [this]
      exact mul_nonneg hft.le (by linarith)
  have := hconv.2 (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by linarith : (0 : ℝ) ≤ 1 - θ) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, f] at this
  exact this
/-- The mean of the binomial weights: `∑ j, C(K, j) p^j (1 - p)^(K - j) j = K p`. -/
theorem sum_binomW_mul (K : ℕ) (p : ℝ) :
    ∑ j ∈ range (K + 1), binomW K p j * j = K * p := by
  cases K with
  | zero => simp [binomW]
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
    have h := sum_binomW n p
    have : ∀ j ∈ range (n + 1), binomW (n + 1) p (j + 1) * ((j + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * p * binomW n p j := by
      intro j _
      unfold binomW
      have hc : (((n + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
      have he : n + 1 - (j + 1) = n - j := by omega
      rw [he, pow_succ]
      linear_combination (p ^ j * p * (1 - p) ^ (n - j)) * hc
    rw [sum_congr rfl this, ← mul_sum, h, mul_one]

open Real in
private lemma pdf_eq (σ m x : ℝ) :
    gaussianPDFReal m (σ ^ 2).toNNReal x =
      (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg σ)]

private lemma gaussR_apply' {σ : ℝ} (hσ : 0 < σ) (m : ℝ) (T : Set ℝ) :
    gaussR m σ T = ∫⁻ x in T, ENNReal.ofReal (gaussianPDFReal m (σ ^ 2).toNNReal x) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  rw [gaussR, gaussianReal_apply _ hv]
  rfl

private lemma elsScaled_apply' (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) (T : Set ℝ) :
    elsScaled K p σ T = ∫⁻ x in T, ENNReal.ofReal
      (∑ j ∈ range (K + 1), binomW K p j * gaussianPDFReal ((j : ℝ) / K) (σ ^ 2).toNNReal x) := by
  rw [elsScaled, Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul, gaussR_apply' hσ]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_finsetSum _ fun j _ =>
    ((measurable_gaussianPDFReal _ _).ennreal_ofReal.const_mul _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
    mul_nonneg (binomW_nonneg K hp0 hp1 j) (gaussianPDFReal_nonneg _ _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (binomW_nonneg K hp0 hp1 j)]

private lemma theta_mem {K : ℕ} (hK : 1 ≤ K) {j : ℕ} (hj : j ∈ range (K + 1)) :
    0 ≤ (j : ℝ) / K ∧ (j : ℝ) / K ≤ 1 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨by positivity, (div_le_one hK0).mpr ?_⟩
  have := mem_range.mp hj
  exact_mod_cast (by omega : j ≤ K)

private lemma pdf_le_left {σ ε θ x : ℝ} (hσ : 0 < σ) (hε : 1 / (2 * σ ^ 2) + 1 / σ ≤ ε)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hx : x ≤ 1 + σ) :
    gaussianPDFReal θ (σ ^ 2).toNNReal x ≤
      Real.exp ε * gaussianPDFReal 0 (σ ^ 2).toNNReal x := by
  rw [pdf_eq, pdf_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hs : 0 < 2 * σ ^ 2 := by positivity
  have key : 2 * θ * x - θ ^ 2 ≤ 1 + 2 * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hx h0, sq_nonneg (1 - θ),
      mul_nonneg hσ.le (by linarith : (0 : ℝ) ≤ 1 - θ)]
  have e1 : (1 + 2 * σ) / (2 * σ ^ 2) = 1 / (2 * σ ^ 2) + 1 / σ := by
    field_simp
  have h2 : (2 * θ * x - θ ^ 2) / (2 * σ ^ 2) ≤ ε :=
    (div_le_div_of_nonneg_right key hs.le).trans (e1 ▸ hε)
  have e2 : -(x - θ) ^ 2 / (2 * σ ^ 2) =
      (2 * θ * x - θ ^ 2) / (2 * σ ^ 2) + -(x - 0) ^ 2 / (2 * σ ^ 2) := by
    field_simp; ring
  rw [e2]; linarith

private lemma pdf_le_right {σ θ x : ℝ} (hσ : 0 < σ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hx : 1 + σ ≤ x) :
    gaussianPDFReal θ (σ ^ 2).toNNReal x ≤
      (1 - θ) * gaussianPDFReal 0 (σ ^ 2).toNNReal x +
        θ * gaussianPDFReal 1 (σ ^ 2).toNNReal x := by
  rw [pdf_eq, pdf_eq, pdf_eq]
  have hc : 0 ≤ (√(2 * Real.pi * σ ^ 2))⁻¹ := by positivity
  calc _ ≤ (√(2 * Real.pi * σ ^ 2))⁻¹ * ((1 - θ) * Real.exp (-(x - 0) ^ 2 / (2 * σ ^ 2)) +
          θ * Real.exp (-(x - 1) ^ 2 / (2 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left (convex_chord hσ hx h0 h1) hc
    _ = _ := by ring

private lemma dens_le_left {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {σ ε x : ℝ} (hσ : 0 < σ) (hε : 1 / (2 * σ ^ 2) + 1 / σ ≤ ε) (hx : x ≤ 1 + σ) :
    ∑ j ∈ range (K + 1), binomW K p j * gaussianPDFReal ((j : ℝ) / K) (σ ^ 2).toNNReal x ≤
      Real.exp ε * gaussianPDFReal 0 (σ ^ 2).toNNReal x := by
  calc _ ≤ ∑ j ∈ range (K + 1), binomW K p j *
          (Real.exp ε * gaussianPDFReal 0 (σ ^ 2).toNNReal x) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (pdf_le_left hσ hε (theta_mem hK hj).1 (theta_mem hK hj).2 hx)
          (binomW_nonneg K hp0 hp1 j)
    _ = _ := by rw [← sum_mul, sum_binomW, one_mul]

private lemma sum_binomW_theta {K : ℕ} (hK : 1 ≤ K) (p : ℝ) :
    ∑ j ∈ range (K + 1), binomW K p j * ((j : ℝ) / K) = p := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  simp_rw [← mul_div_assoc]
  rw [← sum_div, sum_binomW_mul]
  field_simp

private lemma dens_le_right {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {σ x : ℝ} (hσ : 0 < σ) (hx : 1 + σ ≤ x) :
    ∑ j ∈ range (K + 1), binomW K p j * gaussianPDFReal ((j : ℝ) / K) (σ ^ 2).toNNReal x ≤
      (1 - p) * gaussianPDFReal 0 (σ ^ 2).toNNReal x +
        p * gaussianPDFReal 1 (σ ^ 2).toNNReal x := by
  set a := gaussianPDFReal 0 (σ ^ 2).toNNReal x
  set b := gaussianPDFReal 1 (σ ^ 2).toNNReal x
  calc _ ≤ ∑ j ∈ range (K + 1), binomW K p j * ((1 - (j : ℝ) / K) * a + (j : ℝ) / K * b) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (pdf_le_right hσ (theta_mem hK hj).1 (theta_mem hK hj).2 hx)
          (binomW_nonneg K hp0 hp1 j)
    _ = (∑ j ∈ range (K + 1), binomW K p j) * a -
          (∑ j ∈ range (K + 1), binomW K p j * ((j : ℝ) / K)) * a +
          (∑ j ∈ range (K + 1), binomW K p j * ((j : ℝ) / K)) * b := by
        rw [sum_mul, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => by ring
    _ = _ := by rw [sum_binomW, sum_binomW_theta hK]; ring

/-- **Add direction in the scaled picture.** Let `σ > 0`, `K ≥ 1`, `0 ≤ p ≤ 1` and
`1 / (2 σ²) + 1 / σ ≤ ε`. If the ULS output with noise `σ` is `(ε, δ)`-bounded by
`N(0, σ²)`, then so is the scaled ELS output `elsScaled K p σ`.

Proof. Split each set at `1 + σ`. Below `1 + σ` the density ratio of `elsScaled` to
`N(0, σ²)` is at most `e^ε`. Above `1 + σ` the density of `elsScaled` is at most the
density of the ULS output, because `θ ↦ φ_σ(x - θ)` is convex on `[0, 1]` there and the
mean of `j / K` is `p`. -/
theorem elsScaled_add_le {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) {ε : ℝ} (hε : 1 / (2 * σ ^ 2) + 1 / σ ≤ ε) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ) (gaussR 0 σ) (ulsOut p σ)) :
    Indist (Curve.approx ε δ) (gaussR 0 σ) (elsScaled K p σ) := by
  intro S hS
  have hI : MeasurableSet (Set.Iic (1 + σ)) := measurableSet_Iic
  have hT₁ := hS.inter hI
  have hT₂ := hS.diff hI
  have hm : ∀ m : ℝ, Measurable fun x => ENNReal.ofReal (gaussianPDFReal m (σ ^ 2).toNNReal x) :=
    fun m => (measurable_gaussianPDFReal _ _).ennreal_ofReal
  -- Part 1: below `1 + σ` the likelihood ratio is at most `e^ε`.
  have e1 : elsScaled K p σ (S ∩ Set.Iic (1 + σ)) ≤
      ENNReal.ofReal (Real.exp ε) * gaussR 0 σ (S ∩ Set.Iic (1 + σ)) := by
    rw [elsScaled_apply' K hp0 hp1 hσ, gaussR_apply' hσ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hT₁ fun x hx => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    exact ENNReal.ofReal_le_ofReal (dens_le_left hK hp0 hp1 hσ hε hx.2)
  -- Part 2: above `1 + σ` the ELS density is below the ULS density.
  have e2 : elsScaled K p σ (S \ Set.Iic (1 + σ)) ≤ ulsOut p σ (S \ Set.Iic (1 + σ)) := by
    rw [elsScaled_apply' K hp0 hp1 hσ, ulsOut, mix_apply, gaussR_apply' hσ, gaussR_apply' hσ,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left ((hm 0).const_mul _)]
    refine setLIntegral_mono' hT₂ fun x hx => ?_
    have hx' : 1 + σ ≤ x := le_of_lt (not_le.mp hx.2)
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (gaussianPDFReal_nonneg _ _ _))
        (mul_nonneg hp0 (gaussianPDFReal_nonneg _ _ _))]
    exact ENNReal.ofReal_le_ofReal (dens_le_right hK hp0 hp1 hσ hx')
  have e3 := h hT₂
  rw [Curve.approx_apply] at e3 ⊢
  rw [← measure_inter_add_sdiff S hI (μ := elsScaled K p σ),
    ← measure_inter_add_sdiff S hI (μ := gaussR 0 σ)]
  calc _ ≤ ENNReal.ofReal (Real.exp ε) * gaussR 0 σ (S ∩ Set.Iic (1 + σ)) +
        (ENNReal.ofReal (Real.exp ε) * gaussR 0 σ (S \ Set.Iic (1 + σ)) + δ) :=
        add_le_add e1 (e2.trans e3)
    _ = _ := by ring


private lemma conv_apply_eq (μ N : Measure ℝ) [SFinite N] {S : Set ℝ} (hS : MeasurableSet S) :
    (μ ∗ N) S = ∫⁻ x, N ((x + ·) ⁻¹' S) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add hS, Measure.prod_apply (measurable_add hS)]
  rfl

/-- More noise is post-processing: convolution with a probability measure `N` keeps an
`(ε, δ)` bound. -/
theorem indist_conv {ε : ℝ} {δ : ℝ≥0∞} {P Q : Measure ℝ}
    (h : Indist (Curve.approx ε δ) P Q) (N : Measure ℝ) [IsProbabilityMeasure N] :
    Indist (Curve.approx ε δ) (P ∗ N) (Q ∗ N) := by
  intro S hS
  rw [conv_apply_eq _ _ hS, conv_apply_eq _ _ hS]
  exact h.approx_lintegral_le (measurable_measure_prodMk_left (measurable_add hS))
    (fun _ => prob_le_one)

private lemma var_add {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') :
    (s ^ 2).toNNReal + (s' ^ 2 - s ^ 2).toNNReal = (s' ^ 2).toNNReal := by
  have : s ^ 2 ≤ s' ^ 2 := by nlinarith
  rw [← Real.toNNReal_add (sq_nonneg _) (by linarith)]
  congr 1; ring

/-- `N(m, s²) ∗ N(0, s'² - s²) = N(m, s'²)` for `0 ≤ s ≤ s'`. -/
theorem gaussR_conv {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (m : ℝ) :
    gaussR m s ∗ gaussianReal 0 (s' ^ 2 - s ^ 2).toNNReal = gaussR m s' := by
  rw [gaussR, gaussianReal_conv_gaussianReal, add_zero, var_add hs hss]

/-- The ELS output with noise `s`, convolved with `N(0, s'² - s²)`, is the ELS output
with noise `s'`. -/
theorem elsOut_conv {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (K : ℕ) (p : ℝ) :
    elsOut K p s ∗ gaussianReal 0 (s' ^ 2 - s ^ 2).toNNReal = elsOut K p s' := by
  ext S hS
  rw [conv_apply_eq _ _ hS, elsOut, lintegral_finsetSum_measure, elsOut_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, ← conv_apply_eq _ _ hS, gaussR_conv hs hss]

/-- The ULS output with noise `s`, convolved with `N(0, s'² - s²)`, is the ULS output
with noise `s'`. -/
theorem ulsOut_conv {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (p : ℝ) :
    ulsOut p s ∗ gaussianReal 0 (s' ^ 2 - s ^ 2).toNNReal = ulsOut p s' := by
  ext S hS
  rw [conv_apply_eq _ _ hS, ulsOut, mix, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, ← conv_apply_eq _ _ hS, ← conv_apply_eq _ _ hS,
    gaussR_conv hs hss, gaussR_conv hs hss, ulsOut, mix_apply]
  rfl

/-- **More noise keeps ELS private.** For `0 ≤ s ≤ s'`, if one ELS step with noise
`s` is `(ε, δ)`-indistinguishable in both directions, then so is the step with noise
`s'`. -/
theorem elsDP_mono_noise {K : ℕ} {p ε : ℝ} {δ : ℝ≥0∞} {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (h : ElsDP K p ε δ s) : ElsDP K p ε δ s' := by
  have h1 := indist_conv h.1 (gaussianReal 0 (s' ^ 2 - s ^ 2).toNNReal)
  have h2 := indist_conv h.2 (gaussianReal 0 (s' ^ 2 - s ^ 2).toNNReal)
  rw [gaussR_conv hs hss, elsOut_conv hs hss] at h1 h2
  exact ⟨h1, h2⟩

/-- **More noise keeps ULS private.** For `0 ≤ s ≤ s'`, if one ULS step with noise
`s` is `(ε, δ)`-indistinguishable in both directions, then so is the step with noise
`s'`. -/
theorem ulsDP_mono_noise {p ε : ℝ} {δ : ℝ≥0∞} {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (h : UlsDP p ε δ s) : UlsDP p ε δ s' := by
  have h1 := indist_conv h.1 (gaussianReal 0 (s' ^ 2 - s ^ 2).toNNReal)
  have h2 := indist_conv h.2 (gaussianReal 0 (s' ^ 2 - s ^ 2).toNNReal)
  rw [gaussR_conv hs hss, ulsOut_conv hs hss] at h1 h2
  exact ⟨h1, h2⟩


/-- **Add direction.** Let `σ > 0`, `K ≥ 1`, `0 ≤ p ≤ 1` and `1 / (2 σ²) + 1 / σ ≤ ε`.
If the ULS output with noise `σ` is `(ε, δ)`-bounded by `N(0, σ²)`, then the ELS output
with noise `K σ` is `(ε, δ)`-bounded by `N(0, (K σ)²)`. -/
theorem els_add_le_uls {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) {ε : ℝ} (hε : 1 / (2 * σ ^ 2) + 1 / σ ≤ ε) (δ : ℝ≥0∞) :
    Indist (Curve.approx ε δ) (gaussR 0 σ) (ulsOut p σ) →
      Indist (Curve.approx ε δ) (gaussR 0 (K * σ)) (elsOut K p (K * σ)) := fun h =>
  (indist_els_scale_iff hK p σ _).mpr (elsScaled_add_le hK hp0 hp1 hσ hε h)

/-- **Conjecture 1, one step, large `ε`.** Let `σ > 0`, `K ≥ 1`, `0 ≤ p < 1`,
`1 / (2 σ²) + 1 / σ ≤ ε` and `-K log (1 - p) ≤ ε`. Then for every `δ`: if one ULS step
with noise `σ` is `(ε, δ)`-DP in both directions, then one ELS step with noise `K σ` is
`(ε, δ)`-DP in both directions. The two conditions on `ε` are sufficient. This
theorem does not determine the optimal threshold for the two-sided approximate-DP
comparison. The statement is pointwise in `σ`. -/
theorem conjecture_one_holds_large_eps {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε₁ : 1 / (2 * σ ^ 2) + 1 / σ ≤ ε)
    (hε₂ : -(K : ℝ) * Real.log (1 - p) ≤ ε) (δ : ℝ≥0∞) : ElsLeUls K p ε δ σ := by
  intro h
  refine ⟨els_add_le_uls hK hp0 hp1.le hσ hε₁ δ h.1, fun S hS => ?_⟩
  have h2 := els_remove_pure (K := K) hp1 hε₂ (K * σ) hS
  rw [Curve.pureDP_apply] at h2
  rw [Curve.approx_apply]
  exact h2.trans le_self_add

end DPLean.Literature
