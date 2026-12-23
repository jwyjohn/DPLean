import DPLean.Renyi.Basic

/-!
# Algorithm 1 of the open problem on larger groups

Pujol and Desfontaines, *Open problem: Better privacy guarantees for larger groups*, differentialprivacy.org, June 2023. For one
number `n`, Algorithm 1 draws `X ~ N(n, σ²)` and then `Y ~ N(X, (r X)²)`. It releases only `Y`, not `X`. The question is whether the
budget for the change of one member, in the sense of zero-concentrated differential privacy, decreases for large counts `n`.

`algOne_budget_lower`: let `n ≥ 0` be real and `σ, r > 0`. If `D_α (M (n + 1) ‖ M n) ≤ α v` for each `α > 1`, then
`v ≥ 1 / (4 σ²) = ρ / 2`. Here `ρ = 1 / (2 σ²)` is the budget of `X` alone. A budget for both directions has the same lower bound.
So the second noise gains at most a factor of `2`.

This is a lower bound for the budget of this algorithm. It says nothing about other algorithms.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

/-- The law of the output `Y` of Algorithm 1 for the count `n`. The draw `X` is not a part of the output. -/
noncomputable def algOne (n : ℝ) (σ r : ℝ≥0) : Measure ℝ :=
  (gaussianReal n (σ ^ 2)).bind fun x => gaussianReal x (Real.toNNReal ((r * x) ^ 2))

/-- The second step of the algorithm as an image of the standard Gaussian. -/
private lemma gaussianReal_eq_map_mul (x : ℝ) (r : ℝ≥0) :
    gaussianReal x (Real.toNNReal ((r * x) ^ 2)) =
      (gaussianReal 0 1).map fun z : ℝ => x * (1 + (r : ℝ) * z) := by
  have h1 : (fun z : ℝ => x * (1 + (r : ℝ) * z)) = (fun y => x + y) ∘ fun z => (r * x) * z := by
    funext z
    simp only [Function.comp_apply]
    ring
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]

/-- The output is the product of two independent Gaussian variables. -/
theorem algOne_eq_map (n : ℝ) (σ r : ℝ≥0) :
    algOne n σ r = ((gaussianReal n (σ ^ 2)).prod (gaussianReal 0 1)).map
      fun p : ℝ × ℝ => p.1 * (1 + (r : ℝ) * p.2) := by
  have hf : Measurable fun p : ℝ × ℝ => p.1 * (1 + (r : ℝ) * p.2) := by fun_prop
  have hk : Measurable fun x : ℝ => gaussianReal x (Real.toNNReal ((r * x) ^ 2)) := by
    have : Measurable fun x : ℝ => (x, Real.toNNReal ((r * x) ^ 2)) := by fun_prop
    exact measurable_gaussianReal.comp this
  ext s hs
  rw [algOne, Measure.bind_apply hs hk.aemeasurable, Measure.map_apply hf hs,
    Measure.prod_apply (hf hs)]
  refine lintegral_congr fun x => ?_
  rw [gaussianReal_eq_map_mul, Measure.map_apply (by fun_prop) hs]
  rfl

/-- The output in terms of two independent standard Gaussian variables. -/
private lemma algOne_eq_map_std (n : ℝ) (σ r : ℝ≥0) :
    algOne n σ r = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      fun p : ℝ × ℝ => (n + σ * p.1) * (1 + (r : ℝ) * p.2) := by
  have h1 : gaussianReal n (σ ^ 2) = (gaussianReal 0 1).map fun z : ℝ => n + σ * z := by
    have h2 : (fun z : ℝ => n + σ * z) = (fun y => n + y) ∘ fun z => (σ : ℝ) * z := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext
      simp
  have h3 : ((gaussianReal 0 1).map fun z : ℝ => n + σ * z).prod (gaussianReal 0 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (Prod.map (fun z : ℝ => n + σ * z) id) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  rw [algOne_eq_map, h1, h3, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance isProbabilityMeasure_algOne (n : ℝ) (σ r : ℝ≥0) : IsProbabilityMeasure (algOne n σ r) := by
  rw [algOne_eq_map_std]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Lower tail bound, from the interval `[k, k + η]`. -/
private lemma std_tail_lower {k η : ℝ} (hk : 0 ≤ k) :
    ENNReal.ofReal (η * (√(2 * Real.pi))⁻¹ * Real.exp (-(k + η) ^ 2 / 2)) ≤
      gaussianReal 0 1 (Set.Ici k) := by
  have h1 : ∀ x ∈ Set.Icc k (k + η),
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(k + η) ^ 2 / 2)) ≤ gaussianPDF 0 1 x := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : x ^ 2 ≤ (k + η) ^ 2 := pow_le_pow_left₀ (hk.trans hx.1) hx.2 2
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    gcongr
  calc _ = ∫⁻ _ in Set.Icc k (k + η),
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(k + η) ^ 2 / 2)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ∫⁻ x in Set.Icc k (k + η), gaussianPDF 0 1 x :=
        setLIntegral_mono (measurable_gaussianPDF _ _) h1
    _ = gaussianReal 0 1 (Set.Icc k (k + η)) := (gaussianReal_apply _ one_ne_zero _).symm
    _ ≤ _ := measure_mono Set.Icc_subset_Ici_self

/-- Upper tail bound for the sum of two independent standard Gaussian variables. -/
private lemma sum_tail_upper {t : ℝ} (ht : 0 ≤ t) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | t ≤ |p.1 + p.2|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 4)) := by
  have hlaw : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      gaussianReal 0 2 := by
    have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 1)
    rw [Measure.conv] at this
    rw [this]
    norm_num
  have hsub : HasSubgaussianMGF (fun x : ℝ => x) 2 (gaussianReal 0 2) :=
    ⟨fun s => integrable_exp_mul_gaussianReal s, fun s => by
      rw [mgf_fun_id_gaussianReal]
      simp⟩
  have h1 : gaussianReal 0 2 {x | t ≤ x} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 4)) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hsub.measure_ge_le ht).trans_eq ?_)
    norm_num
  have h2 : gaussianReal 0 2 {x | t ≤ -x} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 4)) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hsub.neg.measure_ge_le ht).trans_eq ?_)
    norm_num
  have h3 : {p : ℝ × ℝ | t ≤ |p.1 + p.2|} =
      (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' ({x | t ≤ x} ∪ {x | t ≤ -x}) := by
    ext p
    simp [le_abs]
  have hm : MeasurableSet ({x : ℝ | t ≤ x} ∪ {x | t ≤ -x}) :=
    (measurableSet_le measurable_const measurable_id).union
      (measurableSet_le measurable_const measurable_neg)
  rw [h3, ← Measure.map_apply (by fun_prop) hm, hlaw, two_mul,
    ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

/-- The event `{a b ≥ s²}` contains `{a ≥ s} ∩ {b ≥ s}`. -/
private lemma algOne_event_lower {n : ℝ} {σ r : ℝ≥0} (hσ : σ ≠ 0) (hr : r ≠ 0) {s η : ℝ}
    (hs : 0 ≤ s) (hsa : n / σ ≤ s) (hsb : 1 / (r : ℝ) ≤ s) (hη : 0 < η) :
    ENNReal.ofReal (Real.exp (2 * Real.log (η * (√(2 * Real.pi))⁻¹)
        - (s - n / σ + η) ^ 2 / 2 - (s - 1 / r + η) ^ 2 / 2)) ≤
      algOne n σ r (Set.Ici (σ * r * s ^ 2)) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hr' : (0 : ℝ) < r := by positivity
  have hc : 0 < η * (√(2 * Real.pi))⁻¹ := by positivity
  rw [algOne_eq_map_std, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have hsubset : Set.Ici (s - n / σ) ×ˢ Set.Ici (s - 1 / (r : ℝ)) ⊆
      (fun p : ℝ × ℝ => (n + σ * p.1) * (1 + (r : ℝ) * p.2)) ⁻¹' Set.Ici (σ * r * s ^ 2) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    simp only [Set.mem_Ici, Set.mem_preimage] at hz hw ⊢
    have h1 : σ * s ≤ n + σ * z := by
      have := mul_le_mul_of_nonneg_left hz hσ'.le
      have h2 : (σ : ℝ) * (s - n / σ) = σ * s - n := by field_simp
      linarith
    have h2 : r * s ≤ 1 + r * w := by
      have := mul_le_mul_of_nonneg_left hw hr'.le
      have h2 : (r : ℝ) * (s - 1 / r) = r * s - 1 := by field_simp
      linarith
    calc σ * r * s ^ 2 = (σ * s) * (r * s) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) ((by positivity : 0 ≤ σ * s).trans h1)
  refine le_trans ?_ (measure_mono hsubset)
  rw [Measure.prod_prod]
  refine le_trans (le_of_eq ?_) (mul_le_mul' (std_tail_lower (η := η) (sub_nonneg.2 hsa))
    (std_tail_lower (η := η) (sub_nonneg.2 hsb)))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h4 : 2 * Real.log (η * (√(2 * Real.pi))⁻¹)
      - (s - n / σ + η) ^ 2 / 2 - (s - 1 / r + η) ^ 2 / 2 =
      Real.log (η * (√(2 * Real.pi))⁻¹) + (-(s - n / σ + η) ^ 2 / 2) +
      (Real.log (η * (√(2 * Real.pi))⁻¹) + (-(s - 1 / r + η) ^ 2 / 2)) := by ring
  rw [h4, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hc]

/-- On the event `{a b ≥ s²}` the sum satisfies `|a + b| ≥ 2 s`. -/
private lemma algOne_event_upper {n : ℝ} {σ r : ℝ≥0} (hσ : σ ≠ 0) (hr : r ≠ 0) {s : ℝ}
    (hn : 0 ≤ n / σ + 1 / r) (hs : n / σ + 1 / r ≤ 2 * s) :
    algOne n σ r (Set.Ici (σ * r * s ^ 2)) ≤
      ENNReal.ofReal (Real.exp (Real.log 2 - (2 * s - (n / σ + 1 / r)) ^ 2 / 4)) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hr' : (0 : ℝ) < r := by positivity
  rw [algOne_eq_map_std, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have hsubset : (fun p : ℝ × ℝ => (n + σ * p.1) * (1 + (r : ℝ) * p.2)) ⁻¹'
      Set.Ici (σ * r * s ^ 2) ⊆ {p : ℝ × ℝ | 2 * s - (n / σ + 1 / r) ≤ |p.1 + p.2|} := by
    rintro ⟨z, w⟩ h
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq] at h ⊢
    have h1 : (n + σ * z) * (1 + (r : ℝ) * w) = σ * r * ((n / σ + z) * (1 / r + w)) := by
      field_simp
    rw [h1] at h
    have h2 : s ^ 2 ≤ (n / σ + z) * (1 / r + w) := le_of_mul_le_mul_left h (by positivity)
    have h3 : (2 * s) ^ 2 ≤ ((n / σ + z) + (1 / r + w)) ^ 2 := by
      nlinarith [sq_nonneg ((n / σ + z) - (1 / r + w))]
    have h4 : 2 * s ≤ |(n / σ + z) + (1 / r + w)| := le_trans (le_abs_self _) (sq_le_sq.1 h3)
    have h5 : |(n / σ + z) + (1 / r + w)| ≤ |n / σ + 1 / r| + |z + w| := by
      rw [show (n / σ + z) + (1 / r + w) = (n / σ + 1 / r) + (z + w) by ring]
      exact abs_add_le _ _
    rw [abs_of_nonneg hn] at h5
    linarith
  refine (measure_mono hsubset).trans ((sum_tail_upper (sub_nonneg.2 hs)).trans_eq ?_)
  rw [sub_eq_add_neg (Real.log 2), Real.exp_add, Real.exp_log two_pos, neg_div]

/-- The limit `α → ∞` for a quadratic lower bound. -/
private lemma le_of_quadratic {D K v α₀ : ℝ}
    (h : ∀ α : ℝ, 1 < α → α₀ ≤ α → α ^ 2 * D - α * K ≤ α * (α - 1) * v) : D ≤ v := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < D - v := sub_pos.2 hlt
  set α := max (max 2 α₀) ((K - v) / (D - v) + 1) with hα
  have h1 : 2 ≤ α := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : α₀ ≤ α := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : (K - v) / (D - v) < α := (lt_add_one _).trans_le (le_max_right _ _)
  have h4 : K - v < α * (D - v) := (div_lt_iff₀ hpos).1 h3
  have h5 := h α (by linarith) h2
  nlinarith [mul_pos (by linarith : 0 < α) (sub_pos.2 h4)]

/-- **The budget does not decrease below `ρ / 2`.** Let `n ≥ 0` be real and `σ, r > 0`. If `D_α (M (n + 1) ‖ M n) ≤ α v` for each
`α > 1`, then `v ≥ 1 / (4 σ²)`. The guarantee of the open problem needs both directions of the change, so a lower bound for one
direction is sufficient. The hypothesis `0 ≤ n` is for counts; numerical tests show a smaller budget in this direction for a very
negative `n` (not proved here). -/
theorem algOne_budget_lower {n : ℝ} (hn : 0 ≤ n) {σ r : ℝ≥0} (hσ : σ ≠ 0) (hr : r ≠ 0) {v : ℝ}
    (h : ∀ α : ℝ, 1 < α → RenyiLE α (α * v) (algOne (n + 1) σ r) (algOne n σ r)) :
    1 / (4 * (σ : ℝ) ^ 2) ≤ v := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hr' : (0 : ℝ) < r := by positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 / σ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = n / σ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / r := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have ha1 : (n + 1) / σ = a + d := by rw [ha, hd]; ring
  -- the bound with a loss `η d`, from the event with `s = α d / 2`
  have key : ∀ η : ℝ, 0 < η → d ^ 2 / 4 - η * d ≤ v := by
    intro η hη
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (η * (√(2 * Real.pi))⁻¹) := ⟨_, rfl⟩
    refine le_of_quadratic (α₀ := 2 * (a + d + β) / d)
      (K := (a + d - η) ^ 2 / 2 + (β - η) ^ 2 / 2 - 2 * L + Real.log 2 + d * (a + β) / 2
        + (a + β) ^ 2 / 4) ?_
    intro α hα hα0
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = α * d / 2 := ⟨_, rfl⟩
    have hs1 : a + d + β ≤ s := by
      rw [div_le_iff₀ hd0] at hα0
      linarith
    have hP := algOne_event_lower (n := n + 1) (σ := σ) (r := r) hσ hr (s := s) (η := η)
      (by linarith) (by rw [ha1]; linarith) (by rw [← hβ]; linarith) hη
    have hQ := algOne_event_upper (n := n) (σ := σ) (r := r) hσ hr (s := s)
      (by rw [← ha, ← hβ]; linarith) (by rw [← ha, ← hβ]; linarith)
    rw [ha1, ← hβ, ← hL] at hP
    rw [← ha, ← hβ] at hQ
    have hD := (h α hα).measure_rpow_le hα (measurableSet_Ici (a := σ * r * s ^ 2))
    have h1 := (ENNReal.rpow_le_rpow hP (by linarith : 0 ≤ α)).trans (hD.trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow hQ (by linarith : 0 ≤ α - 1)) _))
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp] at h1
    subst hs
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    nlinarith [sq_nonneg (a + β)]
  -- let `η → 0`
  have h2 : d ^ 2 / 4 ≤ v := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / d) (by positivity)
    rw [div_mul_cancel₀ _ hd0.ne'] at this
    linarith
  calc 1 / (4 * (σ : ℝ) ^ 2) = d ^ 2 / 4 := by rw [hd]; field_simp
    _ ≤ v := h2

end DPLean
