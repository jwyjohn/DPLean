import DPLean.Shuffle.MutualInformation

/-!
# Lower bounds for the mutual information of the shuffle model

`blankRR k ε₀`, for `k ≥ 1`: `k`-ary randomized response with one more input `0`, the blank input,
which gives a uniform report. All other users have the blank input, and the input of user `i₀` is
uniform on the `k` symbols. Let `τ = (e^ε₀ - 1) / (e^ε₀ + k - 1)`.

* `le_mutualInfo_blankRR`: the mutual information is at least
  `(k - 1) τ² / (2 n) * (1 - (k - 2) τ / (3 n))`, for each number `n = m + 1` of users. For large
  `k` and small `n` this number can be negative; then the theorem gives the trivial bound `0`.
* `shuffleInfo_constant_sharp`: a bound of the form `c (e^(ε₀/2) - 1)² / n` for all `ε₀` and all
  randomizers needs `c ≥ 1 / 2`, for each `n`. So the leading constant `1 / 2` in the second part of
  `shuffleInfoBound` is the best absolute constant. The proof uses `k = 2` and a small `ε₀`. It says
  nothing about the best constant for one fixed `ε₀`.
-/

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal Nat

namespace DPLean

/-- The probability of the report `y` for the input `x`. The input `0` is the blank input. The input
`a.succ` is the symbol `a`. -/
noncomputable def blankRRProb (k : ℕ) (ε₀ : ℝ) (x : Fin (k + 1)) (y : Fin k) : ℝ :=
  Fin.cases (1 / (k : ℝ))
    (fun a => if y = a then Real.exp ε₀ / (Real.exp ε₀ + k - 1) else 1 / (Real.exp ε₀ + k - 1)) x

/-- `k`-ary randomized response with a blank input, for `k ≥ 1`. For `k = 0` it is the zero kernel. -/
noncomputable def blankRR (k : ℕ) (ε₀ : ℝ) : Kernel (Fin (k + 1)) (Fin k) where
  toFun x := ∑ y, ENNReal.ofReal (blankRRProb k ε₀ x y) • Measure.dirac y
  measurable' := measurable_of_countable _

/-- The uniform law on the `k ≥ 1` symbols, as inputs. -/
noncomputable def symbolLaw (k : ℕ) : Measure (Fin (k + 1)) :=
  ∑ a : Fin k, (k : ℝ≥0∞)⁻¹ • Measure.dirac a.succ

/-! ### The point masses of the randomizer -/

private lemma BlankRR.prob_zero (k : ℕ) (ε₀ : ℝ) (y : Fin k) :
    blankRRProb k ε₀ 0 y = 1 / (k : ℝ) := rfl

private lemma BlankRR.prob_succ (k : ℕ) (ε₀ : ℝ) (a y : Fin k) :
    blankRRProb k ε₀ a.succ y
      = if y = a then Real.exp ε₀ / (Real.exp ε₀ + k - 1) else 1 / (Real.exp ε₀ + k - 1) := rfl

private lemma BlankRR.den_pos {k : ℕ} (hk : 1 ≤ k) (ε₀ : ℝ) : 0 < Real.exp ε₀ + k - 1 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [Real.exp_pos ε₀]

private lemma BlankRR.prob_nonneg {k : ℕ} (hk : 1 ≤ k) (ε₀ : ℝ) (x : Fin (k + 1)) (y : Fin k) :
    0 ≤ blankRRProb k ε₀ x y := by
  have hD := BlankRR.den_pos hk ε₀
  refine Fin.cases ?_ (fun a => ?_) x
  · rw [BlankRR.prob_zero]; positivity
  · rw [BlankRR.prob_succ]
    split_ifs
    · exact div_nonneg (Real.exp_pos _).le hD.le
    · exact div_nonneg zero_le_one hD.le

/-- A sum with one special term. -/
private lemma BlankRR.sum_ite {k : ℕ} (a : Fin k) (A B : ℝ) :
    ∑ y : Fin k, (if y = a then A else B) = A + (k - 1) * B := by
  have h : ∀ y : Fin k, (if y = a then A else B) = B + if y = a then A - B else 0 := fun y => by
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma BlankRR.sum_prob {k : ℕ} (hk : 1 ≤ k) (ε₀ : ℝ) (x : Fin (k + 1)) :
    ∑ y, blankRRProb k ε₀ x y = 1 := by
  have hD := BlankRR.den_pos hk ε₀
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  refine Fin.cases ?_ (fun a => ?_) x
  · simp only [BlankRR.prob_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · simp only [BlankRR.prob_succ]
    rw [BlankRR.sum_ite]
    field_simp
    ring

private lemma BlankRR.apply (k : ℕ) (ε₀ : ℝ) (x : Fin (k + 1)) :
    blankRR k ε₀ x = ∑ y, ENNReal.ofReal (blankRRProb k ε₀ x y) • Measure.dirac y := rfl

private lemma BlankRR.apply_singleton (k : ℕ) (ε₀ : ℝ) (x : Fin (k + 1)) (y : Fin k) :
    blankRR k ε₀ x {y} = ENNReal.ofReal (blankRRProb k ε₀ x y) := by
  rw [BlankRR.apply, Measure.finsetSum_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- The pointwise form of the privacy condition. -/
private lemma BlankRR.prob_le {k : ℕ} (hk : 1 ≤ k) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (d d' : Fin (k + 1))
    (y : Fin k) : blankRRProb k ε₀ d y ≤ Real.exp ε₀ * blankRRProb k ε₀ d' y := by
  have hD := BlankRR.den_pos hk ε₀
  have he : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set E := Real.exp ε₀ with hE
  -- each point mass is between `1 / D` and `E / D`
  have h1 : 1 / (E + k - 1) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk0 (by linarith)
  have h2 : 1 / (k : ℝ) ≤ E / (E + k - 1) := by
    rw [div_le_div_iff₀ hk0 hD]; nlinarith
  have hbd : ∀ x, 1 / (E + k - 1) ≤ blankRRProb k ε₀ x y ∧
      blankRRProb k ε₀ x y ≤ E / (E + k - 1) := by
    intro x
    refine Fin.cases ?_ (fun a => ?_) x
    · rw [BlankRR.prob_zero]; exact ⟨h1, h2⟩
    · rw [BlankRR.prob_succ]
      split_ifs
      · exact ⟨h1.trans h2, le_rfl⟩
      · exact ⟨le_rfl, h1.trans h2⟩
  calc _ ≤ E / (E + k - 1) := (hbd d).2
    _ = E * (1 / (E + k - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbd d').1 (by linarith)

lemma isMarkovKernel_blankRR {k : ℕ} (hk : 1 ≤ k) (ε₀ : ℝ) :
    IsMarkovKernel (blankRR k ε₀) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [BlankRR.apply, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => BlankRR.prob_nonneg hk ε₀ x y,
    BlankRR.sum_prob hk, ENNReal.ofReal_one]

lemma isProbabilityMeasure_symbolLaw {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (symbolLaw k) := by
  refine ⟨?_⟩
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [symbolLaw, Measure.finsetSum_apply]
  simp [ENNReal.mul_inv_cancel hk0 (ENNReal.natCast_ne_top k)]

/-- The randomizer is `ε₀`-DP. -/
theorem blankRR_dp {k : ℕ} (hk : 1 ≤ k) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (d d' : Fin (k + 1))
    (S : Set (Fin k)) :
    blankRR k ε₀ d S ≤ ENNReal.ofReal (Real.exp ε₀) * blankRR k ε₀ d' S := by
  rw [BlankRR.apply, BlankRR.apply, Measure.finsetSum_apply, Measure.finsetSum_apply,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  exact BlankRR.prob_le hk hε₀ d d' y

/-! ### The shuffled run as a density -/

/-- The density of the report of `x` with respect to the uniform law. -/
private noncomputable def BlankRR.ratio (k : ℕ) (ε₀ : ℝ) (x : Fin (k + 1)) (y : Fin k) : ℝ :=
  k * blankRRProb k ε₀ x y

private lemma BlankRR.ratio_nonneg {k : ℕ} (hk : 1 ≤ k) (ε₀ : ℝ) (x : Fin (k + 1)) (y : Fin k) :
    0 ≤ BlankRR.ratio k ε₀ x y :=
  mul_nonneg (Nat.cast_nonneg _) (BlankRR.prob_nonneg hk ε₀ x y)

private lemma BlankRR.eq_withDensity {k : ℕ} (hk : 1 ≤ k) (ε₀ : ℝ) (x : Fin (k + 1)) :
    blankRR k ε₀ x
      = (blankRR k ε₀ 0).withDensity fun y => ENNReal.ofReal (BlankRR.ratio k ε₀ x y) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine Measure.ext_of_singleton fun y => ?_
  rw [withDensity_apply _ (measurableSet_singleton y), lintegral_singleton,
    BlankRR.apply_singleton, BlankRR.apply_singleton,
    ← ENNReal.ofReal_mul (BlankRR.ratio_nonneg hk ε₀ x y), BlankRR.prob_zero, BlankRR.ratio]
  congr 1
  field_simp

/-- The integral with respect to the uniform law. -/
private lemma BlankRR.integral_blank (k : ℕ) (ε₀ : ℝ) (f : Fin k → ℝ) :
    ∫ y, f y ∂(blankRR k ε₀ 0) = 1 / k * ∑ y, f y := by
  rw [BlankRR.apply, integral_finsetSum_measure fun y _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_smul_measure, integral_dirac, BlankRR.prob_zero,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Each position is the image of `i₀` for the same number of permutations. -/
private lemma sum_perm_apply {m : ℕ} (g : Fin (m + 1) → ℝ≥0∞) (i₀ : Fin (m + 1)) :
    ((m + 1)! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin (m + 1)), g (π.symm i₀)
      = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j, g j := by
  have h0 : ((m + 1)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  have h1 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  -- the sum does not depend on the position
  have h2 : ∀ i, ∑ π : Equiv.Perm (Fin (m + 1)), g (π.symm i)
      = ∑ π : Equiv.Perm (Fin (m + 1)), g (π.symm i₀) := by
    intro i
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i i₀)) _ _ fun π => ?_
    congr 1
    rw [Equiv.coe_mulLeft, eq_comm, Equiv.symm_apply_eq]
    simp [Equiv.Perm.mul_apply]
  have h3 : ((m + 1 : ℕ) : ℝ≥0∞) * ∑ π : Equiv.Perm (Fin (m + 1)), g (π.symm i₀)
      = ((m + 1)! : ℝ≥0∞) * ∑ j, g j := by
    calc _ = ∑ i : Fin (m + 1), ∑ π : Equiv.Perm (Fin (m + 1)), g (π.symm i) := by
          rw [Finset.sum_congr rfl fun i _ => h2 i]
          simp
      _ = ∑ π : Equiv.Perm (Fin (m + 1)), ∑ j, g j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun π _ => Equiv.sum_comp π.symm g
      _ = _ := by simp [Fintype.card_perm]
  have h4 : ∑ π : Equiv.Perm (Fin (m + 1)), g (π.symm i₀)
      = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((m + 1)! : ℝ≥0∞) * ∑ j, g j) := by
    rw [← h3, ← mul_assoc, ENNReal.inv_mul_cancel h1 (ENNReal.natCast_ne_top _), one_mul]
  rw [h4, mul_left_comm, ← mul_assoc ((m + 1)! : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul]

/-- If only user `i₀` has a density `r` with respect to `Q`, then the shuffled run has the density
`sampleMean r univ`. -/
private lemma shuffleLaw_update_eq {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}
    [IsProbabilityMeasure Q] {r : Z → ℝ} (hr : Measurable r) (hr0 : ∀ z, 0 ≤ r z)
    [IsFiniteMeasure (Q.withDensity fun z => ENNReal.ofReal (r z))] {m : ℕ} (i₀ : Fin (m + 1)) :
    shuffleLaw (Function.update (fun _ => Q) i₀ (Q.withDensity fun z => ENNReal.ofReal (r z)))
      = (Measure.pi fun _ : Fin (m + 1) => Q).withDensity
          fun u => ENNReal.ofReal (sampleMean r Finset.univ u) := by
  have hr' : Measurable fun z => ENNReal.ofReal (r z) := hr.ennreal_ofReal
  have h1 : ∀ π : Equiv.Perm (Fin (m + 1)), (Measure.pi fun t => Function.update (fun _ => Q) i₀
      (Q.withDensity fun z => ENNReal.ofReal (r z)) (π t))
        = (Measure.pi fun _ : Fin (m + 1) => Q).withDensity
            fun u => ENNReal.ofReal (r (u (π.symm i₀))) := by
    intro π
    rw [← pi_update_withDensity (fun _ => Q) (π.symm i₀) hr']
    congr 1
    funext t
    by_cases ht : π t = i₀
    · have : t = π.symm i₀ := by rw [← ht, Equiv.symm_apply_apply]
      rw [ht, Function.update_self, this, Function.update_self]
    · have : t ≠ π.symm i₀ := fun h => ht (by rw [h, Equiv.apply_symm_apply])
      rw [Function.update_of_ne ht, Function.update_of_ne this]
  ext S hS
  rw [shuffleLaw, Measure.smul_apply, Measure.finsetSum_apply, withDensity_apply _ hS]
  simp only [h1, withDensity_apply _ hS]
  rw [← lintegral_finsetSum _ fun π _ => by fun_prop, smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [sum_perm_apply fun j => ENNReal.ofReal (r (u j)), sampleMean, Finset.card_univ,
    Fintype.card_fin, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun j _ => hr0 _, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]

private lemma shuffleKernel_apply' {𝒳 Z : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Z]
    (K : Kernel 𝒳 Z) [IsMarkovKernel K] {m : ℕ} (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (d : 𝒳) :
    shuffleKernel K x i₀ d = shuffleLaw fun i => K (Function.update x i₀ d i) := rfl

/-- The shuffled run with one input `x` and blank inputs of all other users. -/
private lemma BlankRR.shuffleKernel_eq {k : ℕ} (hk : 1 ≤ k) (ε₀ : ℝ)
    [IsMarkovKernel (blankRR k ε₀)] {m : ℕ} (i₀ : Fin (m + 1)) (x : Fin (k + 1)) :
    shuffleKernel (blankRR k ε₀) (fun _ => 0) i₀ x
      = (Measure.pi fun _ : Fin (m + 1) => blankRR k ε₀ 0).withDensity
          fun u => ENNReal.ofReal (sampleMean (BlankRR.ratio k ε₀ x) Finset.univ u) := by
  have hfin : IsFiniteMeasure ((blankRR k ε₀ 0).withDensity
      fun y => ENNReal.ofReal (BlankRR.ratio k ε₀ x y)) := by
    rw [← BlankRR.eq_withDensity hk]; infer_instance
  rw [← shuffleLaw_update_eq (measurable_of_countable _) (BlankRR.ratio_nonneg hk ε₀ x) i₀,
    ← BlankRR.eq_withDensity hk]
  rw [shuffleKernel_apply']
  congr 1
  funext i
  rcases eq_or_ne i i₀ with rfl | hi
  · simp only [Function.update_self]
  · simp only [Function.update_of_ne hi]

/-! ### The lower bound -/

/-- A lower bound of `klFun` near `1`. -/
private lemma le_klFun_one_add {s : ℝ} (hs : -1 ≤ s) :
    s ^ 2 / 2 - s ^ 3 / 6 ≤ klFun (1 + s) := by
  rcases hs.eq_or_lt with rfl | hs
  · norm_num [klFun_apply]
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - (x + x ^ 2 / 2 - x ^ 3 / 6) / (1 + x)
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt g (x ^ 3 / (3 * (1 + x) ^ 2)) x := by
    intro x hx
    have hx' : 1 + x ≠ 0 := by linarith
    have h0 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := h0.log hx'
    have h2 := h1.sub ((((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).sub
      ((hasDerivAt_pow 3 x).div_const 6)).div h0 hx')
    refine h2.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, id]
    field_simp
    push_cast
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hpos : 0 < 1 + s := by linarith
  suffices h : 0 ≤ g s by
    simp only [g] at h
    rw [sub_nonneg, div_le_iff₀ hpos] at h
    rw [klFun_apply]
    linarith
  rw [← hg0]
  rcases le_total 0 s with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_ self_mem_Ici h h
    · exact fun x hx => (hd x (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (by linarith [mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 := mem_Ioi.1 hx
      rw [(hd x (by linarith)).deriv]
      positivity
  · refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0) ?_ ?_ ?_ ⟨hs, h⟩ ⟨by norm_num, le_rfl⟩ h
    · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hd x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hd x hx.1).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) hx.2.le) (by positivity)

/-- The divergence for one symbol `a`. -/
private lemma BlankRR.le_integral_klFun {k : ℕ} (hk : 1 ≤ k) (ε₀ : ℝ)
    [IsMarkovKernel (blankRR k ε₀)] (m : ℕ) (a : Fin k) :
    (k - 1) * ((Real.exp ε₀ - 1) / (Real.exp ε₀ + k - 1)) ^ 2 / (2 * (m + 1))
        * (1 - (k - 2) * ((Real.exp ε₀ - 1) / (Real.exp ε₀ + k - 1)) / (3 * (m + 1)))
      ≤ ∫ u, klFun (sampleMean (BlankRR.ratio k ε₀ a.succ) Finset.univ u)
          ∂(Measure.pi fun _ : Fin (m + 1) => blankRR k ε₀ 0) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hD := BlankRR.den_pos hk ε₀
  set τ := (Real.exp ε₀ - 1) / (Real.exp ε₀ + k - 1) with hτ
  set r := BlankRR.ratio k ε₀ a.succ with hr
  set Q := blankRR k ε₀ 0 with hQ
  have ht : ∀ y, r y - 1 = if y = a then (k - 1) * τ else -τ := by
    intro y
    rw [hr, BlankRR.ratio, BlankRR.prob_succ, hτ]
    split_ifs <;> field_simp <;> ring
  -- the moments of one term
  have hmom : ∀ j : ℕ, ∫ y, (r y - 1) ^ j ∂Q
      = 1 / k * (((k - 1) * τ) ^ j + (k - 1) * (-τ) ^ j) := by
    intro j
    rw [hQ, BlankRR.integral_blank, ← BlankRR.sum_ite a]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ht]
    split_ifs <;> rfl
  have h1 : ∫ y, (r y - 1) ∂Q = 0 := by
    have := hmom 1
    simp only [pow_one] at this
    rw [this]; ring
  have hC : ∀ y, |r y - 1| ≤ ∑ z, |r z - 1| := fun y =>
    Finset.single_le_sum (f := fun z => |r z - 1|) (fun z _ => abs_nonneg _) (Finset.mem_univ y)
  obtain ⟨-, m2, m3, -⟩ := pi_sum_moments (ι := Fin (m + 1)) (Q := Q) (t := fun y => r y - 1)
    (measurable_of_countable _) hC h1 Finset.univ
  rw [hmom] at m2 m3
  have hn : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
  have hr0 := sampleMean_nonneg (r := r) (BlankRR.ratio_nonneg hk ε₀ a.succ)
    (Finset.univ : Finset (Fin (m + 1)))
  set c : ℝ := ((Finset.univ : Finset (Fin (m + 1))).card : ℝ)⁻¹ with hc
  calc _ = ∫ u, (c ^ 2 / 2 * (∑ i, (r (u i) - 1)) ^ 2 - c ^ 3 / 6 * (∑ i, (r (u i) - 1)) ^ 3)
          ∂(Measure.pi fun _ : Fin (m + 1) => Q) := by
        rw [integral_sub .of_finite .of_finite, integral_const_mul, integral_const_mul, m2, m3, hc,
          Finset.card_univ, Fintype.card_fin]
        push_cast
        field_simp
        ring
    _ ≤ _ := by
        refine integral_mono .of_finite .of_finite fun u => ?_
        have h := hr0 u
        simp only
        rw [sampleMean_eq r hn u, ← hc] at h ⊢
        refine le_trans (le_of_eq ?_) (le_klFun_one_add (by linarith))
        ring

/-- A lower bound for each number of users. For `k = 2` it is `τ² / (2 n)`. If the expression is
negative, the bound is `0`. -/
theorem le_mutualInfo_blankRR {k : ℕ} (hk : 1 ≤ k) {ε₀ : ℝ}
    [IsMarkovKernel (blankRR k ε₀)] {m : ℕ} (i₀ : Fin (m + 1)) :
    ENNReal.ofReal ((k - 1) * ((Real.exp ε₀ - 1) / (Real.exp ε₀ + k - 1)) ^ 2 / (2 * (m + 1))
        * (1 - (k - 2) * ((Real.exp ε₀ - 1) / (Real.exp ε₀ + k - 1)) / (3 * (m + 1))))
      ≤ mutualInfo (symbolLaw k) (shuffleKernel (blankRR k ε₀) (fun _ => 0) i₀) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hD := BlankRR.den_pos hk ε₀
  have := isProbabilityMeasure_symbolLaw hk
  set r := BlankRR.ratio k ε₀ with hr
  have hr0 := BlankRR.ratio_nonneg hk ε₀
  set Q := blankRR k ε₀ 0 with hQ
  set R := Measure.pi fun _ : Fin (m + 1) => Q with hR
  set κ := shuffleKernel (blankRR k ε₀) (fun _ => 0) i₀ with hκ
  set f : Fin (k + 1) → (Fin (m + 1) → Fin k) → ℝ := fun x => sampleMean (r x) Finset.univ with hf
  have hf0 : ∀ x u, 0 ≤ f x u := fun x u => sampleMean_nonneg (hr0 x) _ u
  -- the density of the kernel
  have h1 : ∀ x, κ x = R.withDensity fun u => ENNReal.ofReal (f x u) :=
    fun x => BlankRR.shuffleKernel_eq hk ε₀ i₀ x
  have hμ : ∀ g : Fin (k + 1) → ℝ≥0∞,
      ∫⁻ x, g x ∂(symbolLaw k) = ∑ a : Fin k, (k : ℝ≥0∞)⁻¹ * g a.succ := by
    intro g
    simp [symbolLaw, lintegral_finsetSum_measure, lintegral_smul_measure]
  -- the law of the output is `R`
  have h2 : κ ∘ₘ symbolLaw k = R := by
    ext S hS
    rw [Measure.bind_apply hS κ.aemeasurable, hμ]
    simp only [h1, withDensity_apply _ hS]
    rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun a _ => measurable_of_countable _,
      ← lintegral_const_mul _ (measurable_of_countable _), ← setLIntegral_one]
    refine lintegral_congr fun u => ?_
    have h3 : ∑ a : Fin k, f a.succ u = k := by
      have h4 : ∀ y, ∑ a : Fin k, r a.succ y = k := by
        intro y
        simp only [hr, BlankRR.ratio, BlankRR.prob_succ, ← Finset.mul_sum, eq_comm (a := y)]
        rw [BlankRR.sum_ite]
        field_simp
        ring
      simp only [hf, sampleMean]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [h4]
      simp
      field_simp
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hf0 _ _, h3, ENNReal.ofReal_natCast,
      ENNReal.inv_mul_cancel hk1 (ENNReal.natCast_ne_top _)]
  have hfm : Measurable fun p : Fin (k + 1) × (Fin (m + 1) → Fin k) =>
    ENNReal.ofReal (f p.1 p.2) := measurable_of_countable _
  -- the density of the joint law
  have h3 : symbolLaw k ⊗ₘ κ
      = ((symbolLaw k).prod R).withDensity fun p => ENNReal.ofReal (f p.1 p.2) := by
    ext S hS
    rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [h1, withDensity_apply _ (measurable_prodMk_left hS),
      ← lintegral_indicator (measurable_prodMk_left hS)]
    rfl
  have hfin : IsFiniteMeasure
      (((symbolLaw k).prod R).withDensity fun p => ENNReal.ofReal (f p.1 p.2)) := by
    rw [← h3]; infer_instance
  rw [mutualInfo, h2, h3, klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  have h4 := Measure.rnDeriv_withDensity ((symbolLaw k).prod R) hfm
  rw [lintegral_congr_ae (g := fun p : Fin (k + 1) × (Fin (m + 1) → Fin k) =>
      ENNReal.ofReal (klFun (f p.1 p.2)))
    (by filter_upwards [h4] with p hp; rw [hp, ENNReal.toReal_ofReal (hf0 _ _)]),
    lintegral_prod _ (measurable_of_countable _).aemeasurable, hμ]
  -- the bound for each symbol
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ => mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal (BlankRR.le_integral_klFun hk ε₀ m a)).trans_eq
      (ofReal_integral_eq_lintegral_ofReal .of_finite
        (ae_of_all _ fun u => klFun_nonneg (hf0 a.succ u)))) _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hk1 (ENNReal.natCast_ne_top _), one_mul]

/-- The constant `1 / 2` is the best absolute constant. For each `c < 1 / 2` there is a privacy
level `ε₀ > 0` and an `ε₀`-DP randomizer (binary randomized response with a blank input) with a
mutual information larger than `c (e^(ε₀/2) - 1)² / n` for each number `n` of users. -/
theorem shuffleInfo_constant_sharp {c : ℝ} (hc : c < 1 / 2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ _ : IsMarkovKernel (blankRR 2 ε₀), ∀ (m : ℕ) (i₀ : Fin (m + 1)),
      ENNReal.ofReal (c * (Real.exp (ε₀ / 2) - 1) ^ 2 / (m + 1))
        < mutualInfo (symbolLaw 2) (shuffleKernel (blankRR 2 ε₀) (fun _ => 0) i₀) := by
  -- a point `w > 1` near `1`
  have hcont : ContinuousAt (fun w : ℝ => (w + 1) ^ 2 - 2 * c * (w ^ 2 + 1) ^ 2) 1 := by fun_prop
  have h1 : ∀ᶠ w in nhds (1 : ℝ), 0 < (w + 1) ^ 2 - 2 * c * (w ^ 2 + 1) ^ 2 :=
    hcont.eventually (lt_mem_nhds (by norm_num; linarith))
  obtain ⟨w, hw, hw1⟩ :=
    ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have hw1 : 1 < w := hw1
  have hw0 : 0 < w := by linarith
  have hε : 0 < 2 * Real.log w := by linarith [Real.log_pos hw1]
  have hE : Real.exp (2 * Real.log w) = w ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hw0]; ring
  have hE2 : Real.exp (2 * Real.log w / 2) = w := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hw0]
  have hK := isMarkovKernel_blankRR (k := 2) one_le_two (2 * Real.log w)
  refine ⟨2 * Real.log w, hε, hK, fun m i₀ => ?_⟩
  refine lt_of_lt_of_le ?_ (le_mutualInfo_blankRR one_le_two i₀)
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hw2 : 0 < w ^ 2 + 1 := by positivity
  have h2 : ((2 : ℕ) - 1 : ℝ) * ((w ^ 2 - 1) / (w ^ 2 + (2 : ℕ) - 1)) ^ 2 / (2 * (m + 1))
      * (1 - ((2 : ℕ) - 2) * ((w ^ 2 - 1) / (w ^ 2 + (2 : ℕ) - 1)) / (3 * (m + 1)))
      = ((w - 1) ^ 2 * ((w + 1) ^ 2 / (2 * (w ^ 2 + 1) ^ 2))) / (m + 1) := by
    push_cast
    rw [show w ^ 2 + 2 - 1 = w ^ 2 + 1 by ring]
    field_simp
    ring
  have h3 : 0 < (w - 1) ^ 2 := pow_pos (by linarith) 2
  rw [hE, hE2, h2, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rw [mul_comm c]
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ h3) hm
  rw [lt_div_iff₀ (by positivity)]
  linarith

end DPLean
