import DPLean.Allocation.GaussianDominance
import DPLean.OneDirection.Dominate

/-!
# The Rényi bound for random allocation in both directions

Che and Xu (arXiv 2609.01944) prove for `k = 1`, a fixed integer order `α ≥ 2` and `T → ∞` that the Poisson value of the remove direction is
also an upper bound for the add direction of random allocation (Proposition 7.1). They ask for a version with finite parameters and for
`k > 1` (problem O5). Here it holds for each `T`, `k`, `σ`, each number of epochs and each real order `α ≥ 2`. The bound is the **remove**
direction of Poisson sampling. If only the add directions are compared, the order is the reverse (`AddMoment.lean`).

* `mixLR_neg_rpow_le`: for each mixture of Gaussian shifts and each order `α ≥ 1`, the add direction is at most the remove direction.
* `allocation_renyi_two_sided`: both directions of random allocation are at most the remove direction of Poisson sampling at the
  same rate.

The Rényi divergence of the order `α` is `log E L ^ α / (α - 1)` in the remove direction and `log E L ^ (1 - α) / (α - 1)` in the add
direction. Here `L` is the likelihood ratio, and the mean is for the noise law.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

/-! ### A power function as a mixture of call payoffs -/

/-- The weight of the strike `c`: the second derivative of `x ^ α - x ^ (1 - α)`. -/
private noncomputable def strikeWeight (α c : ℝ) : ℝ := α * (α - 1) * (c ^ (α - 2) - c ^ (-α - 1))

private lemma strikeWeight_nonneg {α c : ℝ} (hα : 1 ≤ α) (hc : 1 ≤ c) : 0 ≤ strikeWeight α c :=
  mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le hc (by linarith)))

private lemma measurable_strikeWeight (α : ℝ) : Measurable (strikeWeight α) := by
  unfold strikeWeight; fun_prop

/-- The difference of the two powers without its tangent at `1`. -/
private noncomputable def powDiff (α x : ℝ) : ℝ := x ^ α - x ^ (1 - α) - (2 * α - 1) * (x - 1)

/-- The reflection `x ↦ 1 / x`. -/
private lemma mul_powDiff_inv (α : ℝ) {x : ℝ} (hx : 0 < x) : x * powDiff α x⁻¹ = -powDiff α x := by
  have h1 : x * x⁻¹ ^ α = x ^ (1 - α) := by
    rw [Real.inv_rpow hx.le, Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
  have h2 : x * x⁻¹ ^ (1 - α) = x ^ α := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1; ring
  have h3 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  unfold powDiff
  linear_combination h1 - h2 - (2 * α - 1) * h3

/-- For `x ≥ 1`, `powDiff α x = ∫_1^∞ w(c) (x - c)₊ dc`. -/
private lemma lintegral_strike_call {α x : ℝ} (hα : 1 ≤ α) (hx : 1 ≤ x) :
    ∫⁻ c in Set.Ioi 1, ENNReal.ofReal (strikeWeight α c * max (x - c) 0) = ENNReal.ofReal (powDiff α x)
      ∧ 0 ≤ powDiff α x := by
  have hsplit : ∫⁻ c in Set.Ioi 1, ENNReal.ofReal (strikeWeight α c * max (x - c) 0)
      = ∫⁻ c in Set.Ioc 1 x, ENNReal.ofReal (strikeWeight α c * (x - c)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
      setLIntegral_congr_fun (s := Set.Ioi x) (g := fun _ => 0) measurableSet_Ioi fun t ht => ?_]
    · rw [lintegral_zero, add_zero]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [max_eq_left (sub_nonneg.2 ht.2)]
    · have : x - t ≤ 0 := by have := Set.mem_Ioi.1 ht; linarith
      simp only [max_eq_right this, mul_zero, ENNReal.ofReal_zero]
  have hcont : ContinuousOn (fun c => strikeWeight α c * (x - c)) (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]
    unfold strikeWeight
    have h0 : ∀ c ∈ Set.Icc 1 x, c ≠ 0 := fun c hc => by linarith [hc.1]
    exact (continuousOn_const.mul ((continuousOn_id.rpow_const fun c hc => Or.inl (h0 c hc)).sub
      (continuousOn_id.rpow_const fun c hc => Or.inl (h0 c hc)))).mul (by fun_prop)
  -- the antiderivative is the tangent at `c`, read at `x`
  have hderiv : ∀ c ∈ Set.uIcc 1 x, HasDerivAt
      (fun c => powDiff α c + (x - c) * (α * c ^ (α - 1) - (1 - α) * c ^ (-α) - (2 * α - 1)))
      (strikeWeight α c * (x - c)) c := by
    intro c hc
    rw [Set.uIcc_of_le hx] at hc
    have hc0 : c ≠ 0 := by linarith [hc.1]
    have d1 := Real.hasDerivAt_rpow_const (x := c) (p := α) (Or.inl hc0)
    have d2 := Real.hasDerivAt_rpow_const (x := c) (p := 1 - α) (Or.inl hc0)
    have d3 := Real.hasDerivAt_rpow_const (x := c) (p := α - 1) (Or.inl hc0)
    have d4 := Real.hasDerivAt_rpow_const (x := c) (p := -α) (Or.inl hc0)
    have d5 := (hasDerivAt_id c).const_sub x
    have d6 := (((hasDerivAt_id c).sub_const 1).const_mul (2 * α - 1))
    have h := ((d1.sub d2).sub d6).add (d5.mul (((d3.const_mul α).sub (d4.const_mul (1 - α))).sub_const (2 * α - 1)))
    refine h.congr_deriv ?_
    have e1 : (1 - α - 1 : ℝ) = -α := by ring
    have e2 : (α - 1 - 1 : ℝ) = α - 2 := by ring
    simp only [id, e1, e2, strikeWeight, Pi.sub_apply]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hval : ∫ c in (1 : ℝ)..x, strikeWeight α c * (x - c) = powDiff α x := by
    rw [hint]
    simp only [powDiff, Real.one_rpow]
    ring
  have hnn : ∀ c ∈ Set.Ioc 1 x, 0 ≤ strikeWeight α c * (x - c) := fun c hc =>
    mul_nonneg (strikeWeight_nonneg hα hc.1.le) (sub_nonneg.2 hc.2)
  rw [intervalIntegral.integral_of_le hx] at hval
  refine ⟨?_, hval ▸ setIntegral_nonneg measurableSet_Ioc hnn⟩
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 hcont.intervalIntegrable)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hnn)), hval]

/-- The remove side gives the positive part of `powDiff α x`. -/
private lemma lintegral_strike_remove {α x : ℝ} (hα : 1 ≤ α) (hx : 0 < x) :
    ∫⁻ c in Set.Ioi 1, ENNReal.ofReal (strikeWeight α c * max (x - c) 0) = ENNReal.ofReal (powDiff α x) := by
  rcases le_total 1 x with h | h
  · exact (lintegral_strike_call hα h).1
  · have h1 : powDiff α x ≤ 0 := by
      have h2 := (lintegral_strike_call hα ((one_le_inv₀ hx).2 h)).2
      have h3 := mul_powDiff_inv α hx
      linarith [mul_nonneg hx.le h2]
    rw [ENNReal.ofReal_of_nonpos h1, setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun c hc => ?_, lintegral_zero]
    have : x - c ≤ 0 := by have := Set.mem_Ioi.1 hc; linarith
    simp only [max_eq_right this, mul_zero, ENNReal.ofReal_zero]

/-- The add side gives the negative part of `powDiff α x`. -/
private lemma lintegral_strike_add {α x : ℝ} (hα : 1 ≤ α) (hx : 0 < x) :
    ∫⁻ c in Set.Ioi 1, ENNReal.ofReal (strikeWeight α c * max (1 - c * x) 0) = ENNReal.ofReal (-powDiff α x) := by
  have h : ∀ c, ENNReal.ofReal (strikeWeight α c * max (1 - c * x) 0)
      = ENNReal.ofReal x * ENNReal.ofReal (strikeWeight α c * max (x⁻¹ - c) 0) := by
    intro c
    have h1 : max (1 - c * x) 0 = x * max (x⁻¹ - c) 0 := by
      rw [mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub, mul_inv_cancel₀ hx.ne', mul_comm x c]
    rw [← ENNReal.ofReal_mul hx.le, h1]
    congr 1; ring
  simp only [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_strike_remove hα (inv_pos.2 hx), ← ENNReal.ofReal_mul hx.le,
    mul_powDiff_inv α hx]

/-! ### The likelihood ratio -/

section Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Fintype J] {p : J → ℝ}

private lemma measurable_mixLR (p : J → ℝ) (v : J → E) : Measurable (mixLR p v) := by
  unfold mixLR; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mixLR_pos (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (v : J → E) (x : E) : 0 < mixLR p v x := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp1.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le)
    ⟨j, Finset.mem_univ j, mul_pos ((hp j).lt_of_ne' hj) (Real.exp_pos _)⟩

private lemma integrable_exp_inner (a : E) (c : ℝ) : Integrable (fun x => Real.exp (⟪a, x⟫ + c)) (stdGaussian E) := by
  refine ((integrable_mixLR (fun _ : Unit => Real.exp (c + ‖a‖ ^ 2 / 2)) fun _ => a)).congr (ae_of_all _ fun x => ?_)
  simp only [mixLR, Finset.univ_unique, Finset.sum_singleton, ← Real.exp_add]
  congr 1; ring

/-- The powers of order at least `1` are integrable, by the convexity of the power. -/
private lemma integrable_mixLR_rpow (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (v : J → E) {α : ℝ} (hα : 1 ≤ α) :
    Integrable (fun x => mixLR p v x ^ α) (stdGaussian E) := by
  refine Integrable.mono' (g := fun x => ∑ j, p j * Real.exp (⟪α • v j, x⟫ + -(α * (‖v j‖ ^ 2 / 2))))
    (integrable_finsetSum _ fun j _ => (integrable_exp_inner _ _).const_mul _)
    ((measurable_mixLR p v).pow_const α).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mixLR_pos hp hp1 v x).le _)]
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ p (fun j => Real.exp (⟪v j, x⟫ - ‖v j‖ ^ 2 / 2))
    (fun j _ => hp j) hp1 (fun j _ => (Real.exp_pos _).le) hα
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [← Real.exp_mul, real_inner_smul_left]
  congr 2; ring

/-- The nonpositive powers are integrable, because the mixture is at least the geometric mean. -/
private lemma integrable_mixLR_rpow_nonpos (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (v : J → E) {r : ℝ} (hr : r ≤ 0) :
    Integrable (fun x => mixLR p v x ^ r) (stdGaussian E) := by
  refine Integrable.mono' (integrable_exp_inner (r • ∑ j, p j • v j) (-(r * ∑ j, p j * (‖v j‖ ^ 2 / 2))))
    ((measurable_mixLR p v).pow_const r).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mixLR_pos hp hp1 v x).le _)]
  have h : Real.exp (∑ j, p j * (⟪v j, x⟫ - ‖v j‖ ^ 2 / 2)) ≤ mixLR p v x :=
    convexOn_exp.map_sum_le (fun j _ => hp j) hp1 fun j _ => Set.mem_univ _
  refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h hr).trans (le_of_eq ?_)
  rw [← Real.exp_mul]
  congr 1
  simp only [real_inner_smul_left, sum_inner, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **One direction for the call payoff** (`convex_llr_one_direction` for a finite mixture in a Euclidean space). -/
private lemma mixLR_one_direction (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (v : J → E) {c : ℝ} (hc : 1 ≤ c) :
    ∫ x, max (1 - c * mixLR p v x) 0 ∂(stdGaussian E) ≤ ∫ x, max (mixLR p v x - c) 0 ∂(stdGaussian E) := by
  set b := stdOrthonormalBasis ℝ E
  set w : J → Fin (Module.finrank ℝ E) → ℝ := fun j i => ⟪b i, v j⟫ with hw
  set T : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x => ∑ i, x i • b i with hT
  have hTm : Measurable T := by fun_prop
  have hstd : stdGaussian E = (stdPi _).map T := rfl
  -- the law of the shift in coordinates
  set π : Measure (Fin (Module.finrank ℝ E) → ℝ) := ∑ j, ENNReal.ofReal (p j) • Measure.dirac (w j) with hπ
  have hπp : IsProbabilityMeasure π := by
    constructor
    simp only [hπ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hp j, hp1, ENNReal.ofReal_one]
  have hR : ∀ᵐ z ∂π, ∀ i, |z i| ≤ ∑ j, ∑ i, |w j i| := by
    rw [hπ, ae_finsetSum_measure_iff]
    refine fun j _ => Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq, Filter.eventually_pure]
    intro i
    exact (Finset.single_le_sum (f := fun i => |w j i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, |w j i|) (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
        (Finset.mem_univ j))
  have hlr : ∀ x, lr π x = mixLR p v (T x) := by
    intro x
    rw [lr, hπ, integral_finsetSum_measure fun j _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ⟪v j, T x⟫ = ∑ i, w j i * x i := by
      rw [hT]; simp only [inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => by rw [hw, real_inner_comm, mul_comm]
    have h2 : ‖v j‖ ^ 2 = ∑ i, w j i ^ 2 := (b.sum_sq_inner_right (v j)).symm
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp j), smul_eq_mul, h1, h2, expo,
      Finset.sum_sub_distrib, Finset.sum_div]
  have hexp : ∀ x, Real.exp (Real.log (lr π x)) = mixLR p v (T x) := fun x => by rw [Real.exp_log (lr_pos hR x), hlr]
  have hLm := measurable_mixLR p v
  have hmap : ∀ {f : ℝ → ℝ}, Measurable f → ∫ x, f (mixLR p v x) ∂(stdGaussian E) = ∫ x, f (mixLR p v (T x)) ∂(stdPi _) :=
    fun hf => by rw [hstd]; exact integral_map hTm.aemeasurable (hf.comp hLm).aestronglyMeasurable
  have h := convex_llr_one_direction (convexOn_log_lr hR) (lipschitz_log_lr hR) (by
    simp only [hexp]
    have h1 := integrable_mixLR p v
    rw [hstd] at h1
    exact (integrable_map_measure hLm.aestronglyMeasurable hTm.aemeasurable).1 h1) (by
    simp only [hexp]
    rw [← hmap (f := fun z => z) measurable_id, integral_mixLR, hp1]) hc
  simp only [hexp] at h
  rwa [hmap (f := fun z => max (1 - c * z) 0) (by fun_prop), hmap (f := fun z => max (z - c) 0) (by fun_prop)]

end Gauss

/-- **The add direction is at most the remove direction**, for each mixture of Gaussian shifts and each Rényi order `α ≥ 1`. -/
theorem mixLR_neg_rpow_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (v : J → E) {α : ℝ} (hα : 1 ≤ α) :
    ∫ x, mixLR p v x ^ (1 - α) ∂(stdGaussian E) ≤ ∫ x, mixLR p v x ^ α ∂(stdGaussian E) := by
  set L := mixLR p v with hL
  have hLm : Measurable L := measurable_mixLR p v
  have hpos : ∀ x, 0 < L x := mixLR_pos hp hp1 v
  have hi := integrable_mixLR p v
  have hi1 := integrable_mixLR_rpow hp hp1 v hα
  have hi2 := integrable_mixLR_rpow_nonpos hp hp1 v (r := 1 - α) (by linarith)
  have hwm := measurable_strikeWeight α
  -- a mean of payoffs, with the integral over the strikes outside
  have hswap : ∀ {g : ℝ → ℝ → ℝ}, Measurable (Function.uncurry g) → (∀ c x, 0 ≤ g c x) →
      (∀ c, Integrable (fun x => g c (L x)) (stdGaussian E)) →
      ∫⁻ x, (∫⁻ c in Set.Ioi 1, ENNReal.ofReal (strikeWeight α c * g c (L x))) ∂(stdGaussian E)
        = ∫⁻ c in Set.Ioi 1, ENNReal.ofReal (strikeWeight α c * ∫ x, g c (L x) ∂(stdGaussian E)) := by
    intro g hg hg0 hgi
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun c hc => ?_
      have hw0 := strikeWeight_nonneg hα (Set.mem_Ioi.1 hc).le
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hgi c).const_mul _)
        (ae_of_all _ fun x => mul_nonneg hw0 (hg0 _ _))]
    · have h1 : Measurable fun q : E × ℝ => g q.2 (L q.1) := hg.comp (measurable_snd.prodMk (hLm.comp measurable_fst))
      exact ((hwm.comp measurable_snd).mul h1).ennreal_ofReal.aemeasurable
  -- the negative part of `powDiff α L` has the smaller mean
  have hle : ∫⁻ x, ENNReal.ofReal (-powDiff α (L x)) ∂(stdGaussian E) ≤ ∫⁻ x, ENNReal.ofReal (powDiff α (L x)) ∂(stdGaussian E) := by
    simp only [← lintegral_strike_remove hα (hpos _), ← lintegral_strike_add hα (hpos _)]
    rw [hswap (g := fun c x => max (1 - c * x) 0) (by unfold Function.uncurry; fun_prop) (fun _ _ => le_max_right _ _)
        fun c => ((integrable_const 1).sub (hi.const_mul c)).pos_part,
      hswap (g := fun c x => max (x - c) 0) (by unfold Function.uncurry; fun_prop) (fun _ _ => le_max_right _ _)
        fun c => (hi.sub (integrable_const c)).pos_part]
    refine setLIntegral_mono' measurableSet_Ioi fun c hc => ENNReal.ofReal_le_ofReal ?_
    have hc1 := (Set.mem_Ioi.1 hc).le
    exact mul_le_mul_of_nonneg_left (mixLR_one_direction hp hp1 v hc1) (strikeWeight_nonneg hα hc1)
  have hlin : Integrable (fun x => (2 * α - 1) * (L x - 1)) (stdGaussian E) := (hi.sub (integrable_const 1)).const_mul _
  have hd : Integrable (fun x => powDiff α (L x)) (stdGaussian E) := (hi1.sub hi2).sub hlin
  have h0 : 0 ≤ ∫ x, powDiff α (L x) ∂(stdGaussian E) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hd, sub_nonneg]
    refine ENNReal.toReal_mono ?_ hle
    exact ((lintegral_mono fun x => Real.ofReal_le_enorm _).trans_lt hd.2).ne
  have h1 : ∫ x, powDiff α (L x) ∂(stdGaussian E) = ∫ x, L x ^ α ∂(stdGaussian E) - ∫ x, L x ^ (1 - α) ∂(stdGaussian E) := by
    have e1 : ∫ x, (L x - 1) ∂(stdGaussian E) = 0 := by
      rw [integral_sub hi (integrable_const 1), integral_mixLR, hp1]; simp
    have e2 := integral_sub (hi1.sub hi2) hlin
    rw [integral_const_mul, e1, mul_zero, sub_zero] at e2
    exact e2.trans (integral_sub hi1 hi2)
  linarith

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- **Both directions of random allocation**, for each real order `α ≥ 2`. The vector `a (e, i)` is the mean of the output for a
participation in the step `i` of the epoch `e`, in units of the noise. In each epoch the example takes part in a uniform set of `k` steps. -/
theorem allocation_renyi_two_sided [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {a : κ × ι → E} (ha : ∀ i j, 0 ≤ ⟪a i, a j⟫) {k : ℕ}
    (hk : k ≤ Fintype.card ι) {α : ℝ} (hα : 2 ≤ α) :
    max (∫ x, mixLR (blockSampler fun _ : κ => uniformSampler ι k) (fun S => ∑ i ∈ S, a i) x ^ α ∂(stdGaussian E))
        (∫ x, mixLR (blockSampler fun _ : κ => uniformSampler ι k) (fun S => ∑ i ∈ S, a i) x ^ (1 - α) ∂(stdGaussian E))
      ≤ ∫ x, mixLR (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) (fun S => ∑ i ∈ S, a i) x ^ α ∂(stdGaussian E) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hU : IsSampler (blockSampler fun _ : κ => uniformSampler ι k) := isSampler_block fun _ => isSampler_uniform hk
  have hP : IsSampler (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) :=
    isSampler_poisson (fun _ => by positivity) fun _ => (div_le_one hcard).2 (by exact_mod_cast hk)
  have h1 := mixLR_rpow_le ha hU.1 hP.1 (blocks_le_poisson hk) hα
  exact max_le h1 ((mixLR_neg_rpow_le hU.1 hU.2 _ (by linarith)).trans h1)

end DPLean
