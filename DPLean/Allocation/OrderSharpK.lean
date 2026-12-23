import DPLean.Allocation.OrderGeneral

/-!
# A necessary order bound for Gaussian random allocation

Fix `1 ≤ k < T`, a positive finite number of independent epochs, and
`1 < p < 1 + (T - k) / (2 k (T - 1))`. For independent Gaussian steps with
common standardized shift `a = 1 / σ`, the allocation remove moment strictly
exceeds the Poisson remove moment at rate `k / T` for all sufficiently large
finite σ. For `k = 1` the threshold is exactly `3/2` by `order_threshold`.

For one epoch, as a tends to zero from above, the Poisson remove moment minus
the allocation remove moment has expansion
`p (p - 1) k ^ 3 (T - k) / (2 T ^ 3) * (p - 1 - (T - k) / (2 k (T - 1))) * a ^ 4 + o (a ^ 4)`.
Independent epochs raise both moments to the same positive integer power,
preserving the strict comparison.
-/

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics
open scoped Topology

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The step ratio and the scalar expansion (as in `OrderSharp.lean`) -/

/-- The fourth order expansion of `(1 + x) ^ p` near `0`. -/
private lemma rpow_taylor_near (p : ℝ) :
    (fun x : ℝ => (1 + x) ^ p - (1 + p * x + p * (p - 1) / 2 * x ^ 2
      + p * (p - 1) * (p - 2) / 6 * x ^ 3 + p * (p - 1) * (p - 2) * (p - 3) / 24 * x ^ 4))
      =O[𝓝 0] fun x => |x| ^ 5 := by
  have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := p)).isBigO_sub_partialSum_pow 5
  refine (h.congr_left fun x => ?_).trans (isBigO_refl _ _)
  simp only [FormalMultilinearSeries.partialSum, sum_range_succ, binomialSeries_apply,
    Ring.choose_eq_smul, zero_add]
  simp [descPochhammer, Polynomial.smeval_sub, Polynomial.smeval_mul, Polynomial.smeval_X,
    Polynomial.smeval_one, Nat.factorial]
  ring

/-- The fourth order expansion of `(1 + x) ^ p` with a remainder that holds for all `x ≥ -1`. -/
private lemma rpow_taylor_bound {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, -1 ≤ x →
      |(1 + x) ^ p - (1 + p * x + p * (p - 1) / 2 * x ^ 2
        + p * (p - 1) * (p - 2) / 6 * x ^ 3 + p * (p - 1) * (p - 2) * (p - 3) / 24 * x ^ 4)|
        ≤ C * |x| ^ 5 := by
  obtain ⟨C₁, hC₁⟩ := (rpow_taylor_near p).bound
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.eventually_nhds_iff.1 hC₁
  generalize p * (p - 1) / 2 = c₂ at *
  generalize p * (p - 1) * (p - 2) / 6 = c₃ at *
  generalize p * (p - 1) * (p - 2) * (p - 3) / 24 = c₄ at *
  set δ := min δ₀ 1 with hδ
  have hδpos : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set A : ℝ := 6 + |p| + |c₂| + |c₃| + |c₄| with hA
  have hApos : 0 ≤ A := by positivity
  refine ⟨max C₁ 0 + A / δ ^ 5, by positivity, fun x hx => ?_⟩
  have h5 : 0 ≤ |x| ^ 5 := by positivity
  rcases lt_or_ge |x| δ with hlt | hge
  · have h1 := hnear (y := x) (by simpa using hlt.trans_le (min_le_left _ _))
    simp only [Real.norm_eq_abs, abs_pow, abs_abs] at h1
    calc _ ≤ C₁ * |x| ^ 5 := h1
      _ ≤ (max C₁ 0 + A / δ ^ 5) * |x| ^ 5 := by
        gcongr
        exact (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  · -- far from `0` every term is at most a constant times `|x| ^ 5`
    have hk : ∀ k : ℕ, k ≤ 5 → |x| ^ k ≤ |x| ^ 5 / δ ^ 5 := by
      intro k hk
      rw [le_div_iff₀ (by positivity)]
      calc |x| ^ k * δ ^ 5 ≤ |x| ^ k * δ ^ (5 - k) := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hδpos.le hδ1 (by omega)) (by positivity)
        _ ≤ |x| ^ k * |x| ^ (5 - k) := by gcongr
        _ = |x| ^ 5 := by rw [← pow_add]; congr 1; omega
    have hx0 : 0 ≤ 1 + x := by linarith
    have hpow : |(1 + x) ^ p| ≤ 3 + 2 * |x| ^ 2 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hx0 p)]
      have h2 : (1 + x) ^ 2 ≤ 2 + 2 * |x| ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg (1 - x)]
      rcases le_total (1 + x) 1 with h | h
      · have := Real.rpow_le_one hx0 h hp0
        nlinarith [sq_nonneg |x|]
      · have h3 := Real.rpow_le_rpow_of_exponent_le h hp2
        rw [Real.rpow_two] at h3
        linarith
    have h0 := hk 0 (by norm_num)
    have h1 := hk 1 (by norm_num)
    have h2 := hk 2 (by norm_num)
    have h3 := hk 3 (by norm_num)
    have h4 := hk 4 (by norm_num)
    set Y := |x| ^ 5 / δ ^ 5 with hY
    rw [pow_zero] at h0
    rw [pow_one] at h1
    calc _ ≤ |(1 + x) ^ p| + (1 + |p| * |x| + |c₂| * |x| ^ 2 + |c₃| * |x| ^ 3
            + |c₄| * |x| ^ 4) := by
          refine (abs_sub _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul c₄, abs_pow]
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul c₃, abs_pow]
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul c₂, abs_pow]
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul p, abs_one]
      _ ≤ (3 * Y + 2 * Y) + (Y + |p| * Y + |c₂| * Y + |c₃| * Y + |c₄| * Y) := by
          gcongr
          linarith
      _ = A / δ ^ 5 * |x| ^ 5 := by rw [hA, hY]; ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (le_max_right _ _)

private lemma measurable_stepRatio (a : ℝ) : Measurable (stepRatio a) := by
  unfold stepRatio; fun_prop

/-- For `0 < a ≤ 1`, the absolute deviation of the Gaussian step ratio from one
is bounded by a times a function of z alone. -/
private lemma abs_stepRatio_sub_one_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (z : ℝ) :
    |stepRatio a z - 1| ≤ a * Real.exp (2 * (|z| + 1)) := by
  have key : ∀ v : ℝ, |Real.exp v - 1| ≤ |v| * Real.exp |v| := by
    intro v
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
      have h1 := Real.add_one_le_exp (-v)
      have h2 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos v]
    · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
      have h1 := Real.add_one_le_exp v
      have h2 := Real.one_le_exp (neg_nonneg.2 h)
      nlinarith
  have hv : |a * z - a ^ 2 / 2| ≤ a * (|z| + 1) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos ha, abs_of_nonneg (show 0 ≤ a ^ 2 / 2 by positivity)]
    nlinarith
  have hz : 0 ≤ |z| := abs_nonneg z
  have hv' : |a * z - a ^ 2 / 2| ≤ |z| + 1 := hv.trans (by nlinarith)
  calc |stepRatio a z - 1| ≤ _ := key _
    _ ≤ (a * (|z| + 1)) * Real.exp (|z| + 1) := by gcongr
    _ ≤ (a * Real.exp (|z| + 1)) * Real.exp (|z| + 1) := by
        gcongr
        linarith [Real.add_one_le_exp (|z| + 1)]
    _ = a * Real.exp (2 * (|z| + 1)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma integrable_envelope (k : ℕ) :
    Integrable (fun z : ℝ => Real.exp (2 * (|z| + 1)) ^ k) (gaussianReal 0 1) := by
  have h := integrable_exp_mul_abs (X := fun z : ℝ => z) (t := 2 * k) (μ := gaussianReal 0 1)
    (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _)
  refine (h.const_mul (Real.exp (2 * k))).congr (.of_forall fun z => ?_)
  simp only
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  ring_nf

private lemma integral_exp_gaussian (t : ℝ) :
    ∫ z, Real.exp (t * z) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using h

private lemma integral_stepRatio (a : ℝ) : ∫ z, (stepRatio a z - 1) ∂(gaussianReal 0 1) = 0 := by
  have e : ∀ z, stepRatio a z = Real.exp (-(a ^ 2 / 2)) * Real.exp (a * z) := fun z => by
    rw [stepRatio, ← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_sub ((integrable_exp_mul_gaussianReal a).const_mul _) (integrable_const _),
    integral_const_mul, integral_exp_gaussian, ← Real.exp_add]
  simp

private lemma sq_le_integral_stepRatio (a : ℝ) :
    a ^ 2 ≤ ∫ z, (stepRatio a z - 1) ^ 2 ∂(gaussianReal 0 1) := by
  have e : ∀ z, (stepRatio a z - 1) ^ 2 = Real.exp (-a ^ 2) * Real.exp (2 * a * z)
      - 1 - 2 * (stepRatio a z - 1) := fun z => by
    have : Real.exp (-a ^ 2) * Real.exp (2 * a * z) = stepRatio a z ^ 2 := by
      rw [stepRatio, ← Real.exp_add, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this]; ring
  have i1 : Integrable (fun z => Real.exp (-a ^ 2) * Real.exp (2 * a * z)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal _).const_mul _
  have i2 : Integrable (fun z => stepRatio a z - 1) (gaussianReal 0 1) := by
    refine Integrable.sub (((integrable_exp_mul_gaussianReal a).const_mul
      (Real.exp (-(a ^ 2 / 2)))).congr (.of_forall fun z => ?_)) (integrable_const _)
    simp only [stepRatio]
    rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  have i3 : Integrable (fun z => Real.exp (-a ^ 2) * Real.exp (2 * a * z) - 1)
    (gaussianReal 0 1) := i1.sub (integrable_const _)
  rw [integral_sub i3 (i2.const_mul 2), integral_sub i1 (integrable_const _), integral_const_mul, integral_const_mul,
    integral_stepRatio, integral_exp_gaussian, ← Real.exp_add]
  have := Real.add_one_le_exp (a ^ 2)
  simp only [integral_const, probReal_univ, one_smul, mul_zero, sub_zero]
  have e2 : -a ^ 2 + (2 * a) ^ 2 / 2 = a ^ 2 := by ring
  rw [e2]; linarith

/-! ### Polynomials in the centred step ratios -/

/-- The multilinear polynomial with the coefficients `w` in the variables `ξ i - 1`. -/
private noncomputable def chaos (a : ℝ) (w : Finset ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ A, w A * ∏ i ∈ A, (stepRatio a (z i) - 1)

/-- The product of the envelopes of all steps. -/
private noncomputable def env (z : ι → ℝ) : ℝ := ∏ i, Real.exp (2 * (|z i| + 1))

omit [DecidableEq ι] in
private lemma one_le_env (z : ι → ℝ) : 1 ≤ env z :=
  Finset.one_le_prod₀ fun i _ => Real.one_le_exp (by positivity)

omit [DecidableEq ι] in
private lemma integrable_env (m : ℕ) :
    Integrable (fun z : ι → ℝ => env z ^ m) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  simp only [env, ← Finset.prod_pow]
  exact Integrable.fintype_prod fun _ => integrable_envelope m

omit [DecidableEq ι] in
private lemma measurable_chaos (a : ℝ) (w : Finset ι → ℝ) : Measurable (chaos a w) := by
  unfold chaos
  exact Finset.measurable_sum _ fun A _ => (Finset.measurable_prod _ fun i _ =>
    ((measurable_stepRatio a).comp (measurable_pi_apply i)).sub_const 1).const_mul _

/-- The range of the noise parameter, for all points `z`. -/
private def smallNoise (ι : Type*) : Set (ℝ × (ι → ℝ)) := {x | 0 < x.1 ∧ x.1 ≤ 1}

omit [DecidableEq ι] in
/-- The size of a polynomial without terms of a degree less than `m`. -/
private lemma chaos_isBigO {w : Finset ι → ℝ} {m : ℕ} (hw : ∀ A, #A < m → w A = 0) (hm : 1 ≤ m) :
    (fun x : ℝ × (ι → ℝ) => chaos x.1 w x.2) =O[𝓟 (smallNoise ι)] fun x => (x.1 * env x.2) ^ m := by
  rw [isBigO_principal]
  refine ⟨∑ A, |w A|, fun x hx => ?_⟩
  obtain ⟨a, z⟩ := x
  obtain ⟨h0, h1⟩ : 0 < a ∧ a ≤ 1 := hx
  have hG := one_le_env z
  simp only
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), chaos, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  rw [abs_mul]
  rcases lt_or_ge #A m with h | h
  · simp [hw A h]
  gcongr
  rw [Finset.abs_prod]
  calc ∏ i ∈ A, |stepRatio a (z i) - 1| ≤ ∏ i ∈ A, a * Real.exp (2 * (|z i| + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_stepRatio_sub_one_le h0 h1 _
    _ = a ^ #A * ∏ i ∈ A, Real.exp (2 * (|z i| + 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ a ^ m * env z := by
        refine mul_le_mul (pow_le_pow_of_le_one h0.le h1 h) ?_
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
        exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ A)
          (fun _ _ => (Real.exp_pos _).le) fun i _ _ => Real.one_le_exp (by positivity)
    _ ≤ a ^ m * env z ^ m := by
        gcongr
        exact le_self_pow₀ hG (by omega)
    _ = (a * env z) ^ m := (mul_pow _ _ _).symm

omit [DecidableEq ι] in
/-- A measurable function that is small in the sense of `chaos_isBigO` is integrable. -/
private lemma integrable_of_isBigO {F : ℝ × (ι → ℝ) → ℝ} {m : ℕ}
    (hF : F =O[𝓟 (smallNoise ι)] fun x => (x.1 * env x.2) ^ m) {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1)
    (hm : Measurable fun z => F (a, z)) :
    Integrable (fun z => F (a, z)) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  obtain ⟨C, hC⟩ := isBigO_principal.1 hF
  refine (((integrable_env m).const_mul (a ^ m)).const_mul C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have h := hC (a, z) ⟨h0, h1⟩
  have hG := one_le_env z
  rwa [Real.norm_of_nonneg (show 0 ≤ ((a, z).1 * env (a, z).2) ^ m by positivity), mul_pow] at h

/-! ### Orthogonality -/

omit [DecidableEq ι] in
private lemma integrable_eta {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) (n : ℕ) :
    Integrable (fun y => (stepRatio a y - 1) ^ n) (gaussianReal 0 1) := by
  refine ((integrable_envelope n).const_mul (a ^ n)).mono'
    (((measurable_stepRatio a).sub_const 1).pow_const n).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  gcongr
  exact abs_stepRatio_sub_one_le h0 h1 y

omit [DecidableEq ι] in
private lemma integrable_monomial {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) (n : ι → ℕ) :
    Integrable (fun z : ι → ℝ => ∏ i, (stepRatio a (z i) - 1) ^ n i) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  Integrable.fintype_prod fun i => integrable_eta h0 h1 (n i)

omit [DecidableEq ι] in
/-- A monomial with an exponent `1` has the mean zero. -/
private lemma integral_monomial_eq_zero (a : ℝ) {n : ι → ℕ} {j : ι} (hj : n j = 1) :
    ∫ z : ι → ℝ, ∏ i, (stepRatio a (z i) - 1) ^ n i ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 := by
  rw [integral_fintype_prod_eq_prod fun i y => (stepRatio a y - 1) ^ n i]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [hj, pow_one]
  exact integral_stepRatio a

/-- The product of two multilinear monomials. -/
private lemma prod_mul_prod_eq (a : ℝ) (A B : Finset ι) (z : ι → ℝ) :
    (∏ i ∈ A, (stepRatio a (z i) - 1)) * ∏ i ∈ B, (stepRatio a (z i) - 1)
      = ∏ i, (stepRatio a (z i) - 1) ^ ((if i ∈ A then 1 else 0) + if i ∈ B then 1 else 0) := by
  simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem, Finset.univ_inter]

private lemma integral_prod_mul_prod (a : ℝ) (A B : Finset ι) :
    ∫ z : ι → ℝ, (∏ i ∈ A, (stepRatio a (z i) - 1)) * ∏ i ∈ B, (stepRatio a (z i) - 1)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = if A = B then (∫ y, (stepRatio a y - 1) ^ 2 ∂(gaussianReal 0 1)) ^ #A else 0 := by
  simp only [prod_mul_prod_eq]
  split_ifs with h
  · subst h
    rw [integral_fintype_prod_eq_prod fun i y =>
      (stepRatio a y - 1) ^ ((if i ∈ A then 1 else 0) + if i ∈ A then 1 else 0),
      ← Finset.prod_const, ← Finset.prod_subset (Finset.subset_univ A)]
    · exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · intro i _ hi; simp [hi]
  · obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ A ↔ j ∈ B) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    refine integral_monomial_eq_zero a (j := j) ?_
    by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp_all

/-- Different monomials are orthogonal. -/
private lemma integral_chaos_mul {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) (w w' : Finset ι → ℝ) :
    ∫ z, chaos a w z * chaos a w' z ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∑ A, w A * w' A * (∫ y, (stepRatio a y - 1) ^ 2 ∂(gaussianReal 0 1)) ^ #A := by
  have hI : ∀ A B : Finset ι, Integrable (fun z : ι → ℝ => w A * w' B *
      ((∏ i ∈ A, (stepRatio a (z i) - 1)) * ∏ i ∈ B, (stepRatio a (z i) - 1)))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := fun A B => by
    simp only [prod_mul_prod_eq]
    exact (integrable_monomial h0 h1 _).const_mul _
  have e : ∀ z, chaos a w z * chaos a w' z = ∑ A, ∑ B, w A * w' B *
      ((∏ i ∈ A, (stepRatio a (z i) - 1)) * ∏ i ∈ B, (stepRatio a (z i) - 1)) := fun z => by
    rw [chaos, chaos, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun A _ => integrable_finsetSum _ fun B _ => hI A B]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_finsetSum _ fun B _ => hI A B]
  simp only [integral_const_mul, integral_prod_mul_prod]
  simp

/-- The indicator of the sets with `m` elements. -/
private def layer (m : ℕ) (A : Finset ι) : ℝ := if #A = m then 1 else 0

omit [DecidableEq ι] in
private lemma chaos_layer_one (a : ℝ) (z : ι → ℝ) : chaos a (layer 1) z = ∑ i, (stepRatio a (z i) - 1) := by
  simp only [chaos, layer, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.univ_filter_card_eq, Finset.powersetCard_one, Finset.sum_map]
  simp

omit [DecidableEq ι] in
private lemma chaos_layer_zero (a : ℝ) (z : ι → ℝ) : chaos a (layer 0) z = 1 := by
  simp only [chaos, layer, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.univ_filter_card_eq, Finset.powersetCard_zero, Finset.sum_singleton]
  simp

omit [DecidableEq ι] in
private lemma sum_layer_two : ∑ A : Finset ι, layer 2 A = (Fintype.card ι : ℝ) * (Fintype.card ι - 1) / 2 := by
  simp only [layer]
  rw [← Finset.sum_filter, Finset.univ_filter_card_eq, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one,
    Finset.card_univ, Nat.cast_choose_two]

/-- The second moment of the quadratic part. -/
private lemma integral_layer_two_sq {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) :
    ∫ z : ι → ℝ, chaos a (layer 2) z ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = (Fintype.card ι : ℝ) * (Fintype.card ι - 1) / 2 * (∫ y, (stepRatio a y - 1) ^ 2 ∂(gaussianReal 0 1)) ^ 2 := by
  simp only [pow_two (chaos a (layer 2) _)]
  rw [integral_chaos_mul h0 h1, ← sum_layer_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : #A = 2 <;> simp [layer, h]

/-- The mixed moment of the linear part and the quadratic part. -/
private lemma integral_linear_sq_mul {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) :
    ∫ z : ι → ℝ, chaos a (layer 1) z ^ 2 * chaos a (layer 2) z ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = (Fintype.card ι : ℝ) * (Fintype.card ι - 1) * (∫ y, (stepRatio a y - 1) ^ 2 ∂(gaussianReal 0 1)) ^ 2 := by
  set c := ∫ y, (stepRatio a y - 1) ^ 2 ∂(gaussianReal 0 1) with hc
  -- one product of three factors
  have e3 : ∀ (i j : ι) (A : Finset ι) (z : ι → ℝ),
      (stepRatio a (z i) - 1) * (stepRatio a (z j) - 1) * ∏ l ∈ A, (stepRatio a (z l) - 1)
        = ∏ l, (stepRatio a (z l) - 1) ^ ((if l = i then 1 else 0) + (if l = j then 1 else 0)
            + if l ∈ A then 1 else 0) := fun i j A z => by
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hI : ∀ (i j : ι) (A : Finset ι), Integrable (fun z : ι → ℝ => layer 2 A *
      ((stepRatio a (z i) - 1) * (stepRatio a (z j) - 1) * ∏ l ∈ A, (stepRatio a (z l) - 1)))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := fun i j A => by
    simp only [e3]
    exact (integrable_monomial h0 h1 _).const_mul _
  have e : ∀ z : ι → ℝ, chaos a (layer 1) z ^ 2 * chaos a (layer 2) z = ∑ i, ∑ j, ∑ A, layer 2 A *
      ((stepRatio a (z i) - 1) * (stepRatio a (z j) - 1) * ∏ l ∈ A, (stepRatio a (z l) - 1)) := fun z => by
    rw [chaos_layer_one, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chaos, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring
  have hv : ∀ i j : ι, ∑ A, layer 2 A * ∫ z : ι → ℝ, (stepRatio a (z i) - 1) * (stepRatio a (z j) - 1)
      * ∏ l ∈ A, (stepRatio a (z l) - 1) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = if i = j then 0 else c ^ 2 := by
    intro i j
    split_ifs with hij
    · subst hij
      refine Finset.sum_eq_zero fun A _ => ?_
      by_cases hA : #A = 2
      · obtain ⟨l, hl, hli⟩ : ∃ l ∈ A, l ≠ i := Finset.exists_mem_ne (by omega) i
        simp only [e3]
        rw [integral_monomial_eq_zero a (j := l) (by simp [hl, hli]), mul_zero]
      · simp [layer, hA]
    · have h2 : #({i, j} : Finset ι) = 2 := Finset.card_pair hij
      have h : ∀ z : ι → ℝ, (stepRatio a (z i) - 1) * (stepRatio a (z j) - 1)
          = ∏ l ∈ ({i, j} : Finset ι), (stepRatio a (z l) - 1) := fun z => by rw [Finset.prod_pair hij]
      simp only [h, integral_prod_mul_prod]
      simp [layer, h2, hc]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun A _ => hI i j A]
  have h : ∀ i : ι, ∫ z : ι → ℝ, ∑ j, ∑ A, layer 2 A *
      ((stepRatio a (z i) - 1) * (stepRatio a (z j) - 1) * ∏ l ∈ A, (stepRatio a (z l) - 1))
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = ∑ j, if i = j then 0 else c ^ 2 := fun i => by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun A _ => hI i j A]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun A _ => hI i j A, ← hv i j]
    simp only [integral_const_mul]
  simp only [h]
  have h' : ∀ i : ι, (∑ j, if i = j then (0 : ℝ) else c ^ 2) = (Fintype.card ι - 1) * c ^ 2 := fun i => by
    have : ∀ j, (if i = j then (0 : ℝ) else c ^ 2) = c ^ 2 - if i = j then c ^ 2 else 0 := fun j => by
      split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  simp only [h', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### The expansion of the difference of the two moments -/

omit [DecidableEq ι] in
private lemma chaos_sub (a : ℝ) (w w' : Finset ι → ℝ) (z : ι → ℝ) :
    chaos a (fun A => w A - w' A) z = chaos a w z - chaos a w' z := by
  simp only [chaos, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
private lemma chaos_const_mul (a r : ℝ) (w : Finset ι → ℝ) (z : ι → ℝ) :
    chaos a (fun A => r * w A) z = r * chaos a w z := by
  simp only [chaos, Finset.mul_sum, mul_assoc]

private lemma isBigO_pow_mul {α : Type*} {l : Filter α} {f h g : α → ℝ} {i j n : ℕ}
    (hf : f =O[l] fun x => g x ^ i) (hh : h =O[l] fun x => g x ^ j) (hn : i + j = n) :
    (fun x => f x * h x) =O[l] fun x => g x ^ n :=
  (hf.mul hh).congr_right fun x => by rw [← pow_add, hn]

/-- The algebra of the expansion. `U` and `V` are the two centred likelihood ratios, `S` is the linear part (without the factor `q`), and
`e` is the quadratic part. All terms of the order `5` go to the remainder. -/
private lemma poly_remainder {α : Type*} {l : Filter α} {U V S e g : α → ℝ} {q δ : ℝ} (c₂ c₃ c₄ : ℝ)
    (hU : U =O[l] fun x => g x ^ 1) (hV : V =O[l] fun x => g x ^ 1) (hS : S =O[l] fun x => g x ^ 1)
    (he : e =O[l] fun x => g x ^ 2) (hR : (fun x => V x - U x) =O[l] fun x => g x ^ 2)
    (hU2 : (fun x => U x - q * S x) =O[l] fun x => g x ^ 2)
    (hU3 : (fun x => U x - q * S x - q ^ 2 * e x) =O[l] fun x => g x ^ 3)
    (hR3 : (fun x => V x - U x - δ * e x) =O[l] fun x => g x ^ 3) :
    (fun x => (c₂ * V x ^ 2 + c₃ * V x ^ 3 + c₄ * V x ^ 4) - (c₂ * U x ^ 2 + c₃ * U x ^ 3 + c₄ * U x ^ 4)
      - (2 * c₂ * q * (S x * (V x - U x)) + c₂ * (2 * q ^ 2 * δ + δ ^ 2) * e x ^ 2
        + 3 * c₃ * q ^ 2 * δ * (S x ^ 2 * e x))) =O[l] fun x => g x ^ 5 := by
  have t1 := (isBigO_pow_mul hU3 hR (n := 5) rfl).const_mul_left (2 * c₂)
  have t2 := (isBigO_pow_mul he hR3 (n := 5) rfl).const_mul_left (2 * c₂ * q ^ 2)
  have t3 := (isBigO_pow_mul hR3 (hR.add (he.const_mul_left δ)) (n := 5) rfl).const_mul_left c₂
  have t4 := (isBigO_pow_mul (isBigO_pow_mul hU2 (hU.add (hS.const_mul_left q)) (n := 3) rfl) hR (n := 5) rfl).const_mul_left (3 * c₃)
  have t5 := (isBigO_pow_mul (isBigO_pow_mul hS hS (n := 2) rfl) hR3 (n := 5) rfl).const_mul_left (3 * c₃ * q ^ 2)
  have t6 := (isBigO_pow_mul (isBigO_pow_mul hR hR (n := 4) rfl) hU (n := 5) rfl).const_mul_left (3 * c₃)
  have t7 := (isBigO_pow_mul (isBigO_pow_mul hR hR (n := 4) rfl) (hV.sub hU) (n := 5) rfl).const_mul_left c₃
  have t8 := (isBigO_pow_mul (isBigO_pow_mul hR (hV.add hU) (n := 3) rfl)
    ((isBigO_pow_mul hV hV (n := 2) rfl).add (isBigO_pow_mul hU hU (n := 2) rfl)) (n := 5) rfl).const_mul_left c₄
  refine ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7 |>.add t8).congr_left fun x => ?_
  ring

/-- The coefficients of the likelihood ratio of a sampler are the probabilities of the events `A ⊆ S`. -/
private lemma samplerLR_eq_chaos (π : Finset ι → ℝ) (a : ℝ) (z : ι → ℝ) :
    samplerLR π (fun _ : ι => stepRatio a) z = chaos a (fun A => ∑ S, if A ⊆ S then π S else 0) z := by
  have h : ∀ S : Finset ι, ∏ i ∈ S, stepRatio a (z i) = ∑ A, if A ⊆ S then ∏ i ∈ A, (stepRatio a (z i) - 1) else 0 :=
    fun S => by
      have h1 := Finset.prod_one_add (f := fun i => stepRatio a (z i) - 1) S
      simp only [add_sub_cancel] at h1
      rw [h1, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext A; simp) fun _ _ => rfl
  simp only [samplerLR, h, chaos, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun S _ => by split_ifs <;> simp

private lemma samplerLR_poisson (q a : ℝ) (z : ι → ℝ) :
    samplerLR (poissonSampler fun _ : ι => q) (fun _ : ι => stepRatio a) z = chaos a (fun A => q ^ #A) z := by
  have h := Fintype.prod_add (fun i => q * stepRatio a (z i)) fun _ : ι => 1 - q
  have h1 := Finset.prod_one_add (f := fun i => q * (stepRatio a (z i) - 1)) univ
  rw [samplerLR]
  calc _ = ∑ S : Finset ι, (∏ i ∈ S, q * stepRatio a (z i)) * ∏ i ∈ Sᶜ, (1 - q) :=
        Finset.sum_congr rfl fun S _ => by rw [poissonSampler, Finset.prod_mul_distrib]; ring
    _ = ∏ i, (1 + q * (stepRatio a (z i) - 1)) := by
        rw [← h]; exact Finset.prod_congr rfl fun i _ => by ring
    _ = _ := by
        rw [h1, chaos, Finset.powerset_univ]
        exact Finset.sum_congr rfl fun A _ => by rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- The probability that the uniform set contains a given pair. -/
private lemma uniform_pair {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {A : Finset ι} (hA : #A = 2) :
    (∑ S, if A ⊆ S then uniformSampler ι k S else 0)
      = (k : ℝ) * (k - 1) / (Fintype.card ι * (Fintype.card ι - 1)) := by
  have e : (∑ S, if A ⊆ S then uniformSampler ι k S else 0) = ∑ S, uniformSampler ι k S * if A ⊆ S then 1 else 0 := by simp
  have hC : (0 : ℝ) < (Fintype.card ι).choose k := by exact_mod_cast Nat.choose_pos hk.le
  rw [e, sum_uniformSampler_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · have h0 : (powersetCard 1 (univ : Finset ι)).filter (A ⊆ ·) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun S hS h => ?_
      have := Finset.card_le_card h
      rw [(mem_powersetCard.1 hS).2] at this
      omega
    simp [h0]
  · rw [Finset.card_filter_powersetCard_subset A univ k (Finset.subset_univ A) (by omega), hA, Finset.card_univ]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 2 := ⟨Fintype.card ι - 2, by omega⟩
    rw [hn] at hC ⊢
    have h1 : ((n : ℝ) + 2) * (n + 1).choose (m + 1) = (n + 2).choose (m + 2) * (m + 2) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) (m + 1)
    have h2 : ((n : ℝ) + 1) * n.choose m = (n + 1).choose (m + 1) * (m + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n m
    have h3 : ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
      push_cast
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      exact (mul_pos (by linarith) (by linarith)).ne'
    simp only [Nat.add_sub_cancel]
    rw [inv_mul_eq_div, div_eq_div_iff hC.ne' h3]
    push_cast
    linear_combination ((n : ℝ) + 2) * h2 + ((m : ℝ) + 1) * h1

omit [DecidableEq ι] in
/-- For `0 ≤ p ≤ 2` and `0 < a ≤ 1`, the Gaussian envelope bound on W and
`W ≥ -1` imply integrability of the measurable power `(1 + W) ^ p`. -/
private lemma integrable_one_add_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) {W : ℝ × (ι → ℝ) → ℝ} (hW : ∀ x, -1 ≤ W x)
    (oW : W =O[𝓟 (smallNoise ι)] fun x => (x.1 * env x.2) ^ 1) {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1)
    (mW : Measurable fun z => W (a, z)) :
    Integrable (fun z => (1 + W (a, z)) ^ p) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have i2 : Integrable (fun z => W (a, z) ^ 2) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_of_isBigO (F := fun x => W x ^ 2) (m := 2) ((oW.pow 2).congr_right fun x => by ring) h0 h1 (mW.pow_const 2)
  refine ((integrable_const (3 : ℝ)).add (i2.const_mul 2)).mono' ((mW.const_add 1).pow_const p).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply]
  generalize W (a, z) = y, hW (a, z) = hy
  have hx0 : 0 ≤ 1 + y := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 p)]
  rcases le_total (1 + y) 1 with h | h
  · have := Real.rpow_le_one hx0 h hp0
    nlinarith [sq_nonneg y]
  · have h3 := Real.rpow_le_rpow_of_exponent_le h hp2
    rw [Real.rpow_two] at h3
    nlinarith [sq_nonneg (1 - y)]

/-- The condition on the order `p` in terms of the coefficients: `k / T` for one step and `q ^ 2 + δ` for a pair of steps. -/
private lemma order_condition {k T p : ℝ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ T) (hp : p < 1 + (T - k) / (2 * k * (T - 1))) :
    k * (k - 1) / (T * (T - 1)) - (k / T) ^ 2 < 0
      ∧ (p - 1) * (k / T) ^ 2 + (k * (k - 1) / (T * (T - 1)) - (k / T) ^ 2) / 2 < 0 ∧ p ≤ 2 := by
  have hT0 : 0 < T := by linarith
  have hT1 : 0 < T - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have e : k * (k - 1) / (T * (T - 1)) - (k / T) ^ 2 = -(k * (T - k)) / (T ^ 2 * (T - 1)) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  · have h1 : (p - 1) * (2 * k * (T - 1)) < T - k := (lt_div_iff₀ (by positivity)).1 (by linarith)
    have h2 : (p - 1) * (k / T) ^ 2 + -(k * (T - k)) / (T ^ 2 * (T - 1)) / 2
        = k * ((p - 1) * (2 * k * (T - 1)) - (T - k)) / (2 * (T ^ 2 * (T - 1))) := by
      field_simp; ring
    rw [e, h2]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk0 (by linarith)) (by positivity)
  · have h1 : (T - k) / (2 * k * (T - 1)) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    linarith

/-- The main term is larger than the remainder if `a` is small. -/
private lemma main_term_wins {a c D B x y I : ℝ} (h0 : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (ha : a * (2 * (B + 1)) ≤ D)
    (hc : a ^ 2 ≤ c) (hI : I = x - y - D * c ^ 2) (hr : |I| ≤ B * a ^ 5) : y < x := by
  have h3 := (abs_le.1 hr).1
  have h4 : 0 < a ^ 4 := by positivity
  have h5 : D * a ^ 4 ≤ D * c ^ 2 := by
    have : (a ^ 2) ^ 2 ≤ c ^ 2 := by gcongr
    rw [← pow_mul] at this
    gcongr
  have h6 : B * a ^ 5 < D * a ^ 4 := by
    have h8 : 0 ≤ B * a := mul_nonneg hB h0.le
    have h7 : B * a < D := by linarith
    calc B * a ^ 5 = B * a * a ^ 4 := by ring
      _ < D * a ^ 4 := by gcongr
  linarith

/-- **One epoch.** -/
private lemma poisson_lt_uniform_epoch {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {p : ℝ} (hp1 : 1 < p)
    (hp : p < 1 + ((Fintype.card ι : ℝ) - k) / (2 * k * ((Fintype.card ι : ℝ) - 1))) :
    ∃ a₀ > 0, ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∫ z, samplerLR (poissonSampler fun _ : ι => (k : ℝ) / Fintype.card ι) (fun _ : ι => stepRatio a) z ^ p
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        < ∫ z, samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z ^ p
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk' : (k : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hk
  set T : ℝ := (Fintype.card ι : ℝ) with hT
  set q : ℝ := (k : ℝ) / T with hq
  set δ : ℝ := (k : ℝ) * (k - 1) / (T * (T - 1)) - q ^ 2 with hδ
  have hT0 : 0 < T := by linarith
  have hT1 : 0 < T - 1 := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hT0).2 (by linarith)
  obtain ⟨hδ0, hp', hp2⟩ := order_condition hk1' hk' hp
  rw [← hq, ← hδ] at hδ0 hp'
  obtain ⟨C, hC0, hC⟩ := rpow_taylor_bound (p := p) (by linarith) hp2
  set c₂ := p * (p - 1) / 2 with hc₂
  set c₃ := p * (p - 1) * (p - 2) / 6 with hc₃
  set c₄ := p * (p - 1) * (p - 2) * (p - 3) / 24 with hc₄
  -- the coefficients
  set u : Finset ι → ℝ := fun A => ∑ S, if A ⊆ S then uniformSampler ι k S else 0 with hu
  have hs := isSampler_uniform (ι := ι) hk.le
  have hu0 : ∀ A, #A = 0 → u A = 1 := fun A hA => by
    rw [Finset.card_eq_zero] at hA
    simp only [hu, hA, Finset.empty_subset, ite_true]
    exact hs.2
  have hu1 : ∀ A, #A = 1 → u A = q := fun A hA => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hA
    simp only [hu, Finset.singleton_subset_iff]
    exact incl_uniform hk.le i
  have hu2 : ∀ A, #A = 2 → u A = q ^ 2 + δ := fun A hA => by
    simp only [hu]
    rw [uniform_pair hk1 hk hA, hδ]; ring
  set g : ℝ × (ι → ℝ) → ℝ := fun x => x.1 * env x.2 with hg
  set U : ℝ × (ι → ℝ) → ℝ := fun x => chaos x.1 (fun A => q ^ #A - layer 0 A) x.2 with hU
  set V : ℝ × (ι → ℝ) → ℝ := fun x => chaos x.1 (fun A => u A - layer 0 A) x.2 with hV
  set S : ℝ × (ι → ℝ) → ℝ := fun x => chaos x.1 (layer 1) x.2 with hS
  set e : ℝ × (ι → ℝ) → ℝ := fun x => chaos x.1 (layer 2) x.2 with he
  have hY : ∀ a z, samplerLR (poissonSampler fun _ : ι => q) (fun _ : ι => stepRatio a) z = 1 + U (a, z) := fun a z => by
    simp only [hU]; rw [samplerLR_poisson, chaos_sub, chaos_layer_zero]; ring
  have hX : ∀ a z, samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z = 1 + V (a, z) := fun a z => by
    simp only [hV]; rw [samplerLR_eq_chaos, chaos_sub, chaos_layer_zero]; ring
  have hR : ∀ x, V x - U x = chaos x.1 (fun A => u A - q ^ #A) x.2 := fun x => by
    simp only [hV, hU, chaos_sub]; ring
  -- the sizes
  have oU : U =O[𝓟 (smallNoise ι)] fun x => g x ^ 1 := chaos_isBigO (fun A hA => by
    have : #A = 0 := by omega
    simp [layer, this]) le_rfl
  have oV : V =O[𝓟 (smallNoise ι)] fun x => g x ^ 1 := chaos_isBigO (fun A hA => by
    have : #A = 0 := by omega
    rw [hu0 A this]; simp [layer, this]) le_rfl
  have oS : S =O[𝓟 (smallNoise ι)] fun x => g x ^ 1 := chaos_isBigO (fun A hA => by
    simp only [layer]; exact ite_eq_right (by omega)) le_rfl
  have oe : e =O[𝓟 (smallNoise ι)] fun x => g x ^ 2 := chaos_isBigO (fun A hA => by
    simp only [layer]; exact ite_eq_right (by omega)) (by norm_num)
  have oR : (fun x => V x - U x) =O[𝓟 (smallNoise ι)] fun x => g x ^ 2 := by
    simp only [hR]
    refine chaos_isBigO (fun A hA => ?_) (by norm_num)
    obtain h | h : #A = 0 ∨ #A = 1 := by omega
    · rw [hu0 A h, h]; simp
    · rw [hu1 A h, h]; simp
  have oU2 : (fun x => U x - q * S x) =O[𝓟 (smallNoise ι)] fun x => g x ^ 2 := by
    simp only [hU, hS, ← chaos_const_mul, ← chaos_sub]
    refine chaos_isBigO (fun A hA => ?_) (by norm_num)
    obtain h | h : #A = 0 ∨ #A = 1 := by omega
    · simp [layer, h]
    · simp [layer, h]
  have oU3 : (fun x => U x - q * S x - q ^ 2 * e x) =O[𝓟 (smallNoise ι)] fun x => g x ^ 3 := by
    simp only [hU, hS, he, ← chaos_const_mul, ← chaos_sub]
    refine chaos_isBigO (fun A hA => ?_) (by norm_num)
    obtain h | h | h : #A = 0 ∨ #A = 1 ∨ #A = 2 := by omega
    · simp [layer, h]
    · simp [layer, h]
    · simp [layer, h]
  have oR3 : (fun x => V x - U x - δ * e x) =O[𝓟 (smallNoise ι)] fun x => g x ^ 3 := by
    simp only [hR, he, ← chaos_const_mul, ← chaos_sub]
    refine chaos_isBigO (fun A hA => ?_) (by norm_num)
    obtain h | h | h : #A = 0 ∨ #A = 1 ∨ #A = 2 := by omega
    · rw [hu0 A h]; simp [layer, h]
    · rw [hu1 A h]; simp [layer, h]
    · rw [hu2 A h]; simp [layer, h]
  -- both ratios are positive
  have hU1 : ∀ x, -1 ≤ U x := fun x => by
    have h : 0 ≤ samplerLR (poissonSampler fun _ : ι => q) (fun _ : ι => stepRatio x.1) x.2 :=
      Finset.sum_nonneg fun S _ => mul_nonneg ((isSampler_poisson (fun _ => hq0) fun _ => hq1).1 S)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [hY] at h; linarith
  have hV1 : ∀ x, -1 ≤ V x := fun x => by
    have h : 0 ≤ samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio x.1) x.2 :=
      Finset.sum_nonneg fun S _ => mul_nonneg (hs.1 S) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [hX] at h; linarith
  -- the pointwise expansion
  have oT : ∀ W : ℝ × (ι → ℝ) → ℝ, (∀ x, -1 ≤ W x) → W =O[𝓟 (smallNoise ι)] (fun x => g x ^ 1) →
      (fun x => (1 + W x) ^ p - (1 + p * W x + c₂ * W x ^ 2 + c₃ * W x ^ 3 + c₄ * W x ^ 4))
        =O[𝓟 (smallNoise ι)] fun x => g x ^ 5 := by
    intro W hW oW
    have h1 : (fun x => (1 + W x) ^ p - (1 + p * W x + c₂ * W x ^ 2 + c₃ * W x ^ 3 + c₄ * W x ^ 4))
        =O[𝓟 (smallNoise ι)] fun x => W x ^ 5 :=
      IsBigO.of_bound C (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_pow] using hC _ (hW x))
    exact h1.trans ((oW.pow 5).congr_right fun x => by ring)
  set K₁ := c₂ * (2 * q ^ 2 * δ + δ ^ 2) with hK₁
  set K₂ := 3 * c₃ * q ^ 2 * δ with hK₂
  set F : ℝ × (ι → ℝ) → ℝ := fun x => (1 + V x) ^ p - (1 + U x) ^ p
    - (p * (V x - U x) + 2 * c₂ * q * (S x * (V x - U x)) + K₁ * e x ^ 2 + K₂ * (S x ^ 2 * e x)) with hF
  have oF : F =O[𝓟 (smallNoise ι)] fun x => g x ^ 5 := by
    refine (((oT V hV1 oV).sub (oT U hU1 oU)).add (poly_remainder c₂ c₃ c₄ oU oV oS oe oR oU2 oU3 oR3)).congr_left fun x => ?_
    simp only [hF, hK₁, hK₂]; ring
  obtain ⟨B, hB⟩ := isBigO_principal.1 oF
  set M := ∫ z : ι → ℝ, env z ^ 5 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun z => by have := one_le_env z; positivity
  set D := T * (T - 1) / 2 * (K₁ + 2 * K₂) with hD
  have hD0 : 0 < D := by
    have h1 : K₁ + 2 * K₂ = p * (p - 1) * (δ * ((p - 1) * q ^ 2 + δ / 2)) := by
      rw [hK₁, hK₂, hc₂, hc₃]; ring
    rw [hD, h1]
    have h2 := mul_pos_of_neg_of_neg hδ0 hp'
    have h3 : 0 < p * (p - 1) := mul_pos (by linarith) (by linarith)
    positivity
  refine ⟨min 1 (D / (2 * (|B| * M + 1))), by positivity, fun a h0 ha => ?_⟩
  have h1 : a ≤ 1 := ha.trans (min_le_left _ _)
  have h2 : a * (2 * (|B| * M + 1)) ≤ D := (le_div_iff₀ (by positivity)).1 (ha.trans (min_le_right _ _))
  simp only [hY, hX]
  -- measurability and integrability
  have mU : Measurable fun z => U (a, z) := measurable_chaos a _
  have mV : Measurable fun z => V (a, z) := measurable_chaos a _
  have mS : Measurable fun z => S (a, z) := measurable_chaos a _
  have me : Measurable fun z => e (a, z) := measurable_chaos a _
  have iV := integrable_one_add_rpow (by linarith) hp2 hV1 oV h0 h1 mV
  have iU := integrable_one_add_rpow (by linarith) hp2 hU1 oU h0 h1 mU
  have iR : Integrable (fun z => V (a, z) - U (a, z)) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_of_isBigO oR h0 h1 (mV.sub mU)
  have iSR : Integrable (fun z => S (a, z) * (V (a, z) - U (a, z))) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_of_isBigO (isBigO_pow_mul oS oR rfl) h0 h1 (mS.mul (mV.sub mU))
  have ie : Integrable (fun z => e (a, z) ^ 2) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_of_isBigO (F := fun x => e x ^ 2) (m := 4) ((oe.pow 2).congr_right fun x => by ring) h0 h1 (me.pow_const 2)
  have iSe : Integrable (fun z => S (a, z) ^ 2 * e (a, z)) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_of_isBigO (F := fun x => S x ^ 2 * e x) (m := 4)
      (isBigO_pow_mul ((oS.pow 2).congr_right fun x => (pow_mul (g x) 1 2).symm) oe rfl) h0 h1 ((mS.pow_const 2).mul me)
  -- the means
  set c := ∫ y, (stepRatio a y - 1) ^ 2 ∂(gaussianReal 0 1) with hc
  have vR : ∫ z, (V (a, z) - U (a, z)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 := by
    have h := integral_chaos_mul h0 h1 (layer 0) (fun A : Finset ι => u A - q ^ #A)
    simp only [chaos_layer_zero, one_mul] at h
    simp only [hR]
    rw [h]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hA : #A = 0
    · rw [hu0 A hA, hA]; simp
    · simp [layer, hA]
  have vSR : ∫ z, S (a, z) * (V (a, z) - U (a, z)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 := by
    simp only [hR, hS]
    rw [integral_chaos_mul h0 h1]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hA : #A = 1
    · rw [hu1 A hA, hA]; simp
    · simp [layer, hA]
  have ve : ∫ z, e (a, z) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = T * (T - 1) / 2 * c ^ 2 :=
    integral_layer_two_sq h0 h1
  have vSe : ∫ z, S (a, z) ^ 2 * e (a, z) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = T * (T - 1) * c ^ 2 :=
    integral_linear_sq_mul h0 h1
  have j1 := iR.const_mul p
  have j2 := j1.add (iSR.const_mul (2 * c₂ * q))
  have j3 := j2.add (ie.const_mul K₁)
  have j4 := j3.add (iSe.const_mul K₂)
  have hv : ∫ z, F (a, z) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∫ z, (1 + V (a, z)) ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        - ∫ z, (1 + U (a, z)) ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1) - D * c ^ 2 := by
    have e1 := integral_sub (iV.sub iU) j4
    have e2 := integral_sub iV iU
    have e3 := integral_add j3 (iSe.const_mul K₂)
    have e4 := integral_add j2 (ie.const_mul K₁)
    have e5 := integral_add j1 (iSR.const_mul (2 * c₂ * q))
    simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, vR, vSR, ve, vSe] at e1 e2 e3 e4 e5
    simp only [hF]
    rw [e1, e2, e3, e4, e5, hD]
    ring
  -- the remainder
  have hr : |∫ z, F (a, z) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤ |B| * M * a ^ 5 := by
    have h := norm_integral_le_of_norm_le (f := fun z => F (a, z)) (((integrable_env (ι := ι) 5).const_mul (|B| * a ^ 5)))
      (ae_of_all _ fun z => by
        have hG := one_le_env z
        have h3 := hB (a, z) ⟨h0, h1⟩
        rw [Real.norm_of_nonneg (show 0 ≤ g (a, z) ^ 5 by simp only [hg]; positivity)] at h3
        refine h3.trans ?_
        simp only [hg]
        rw [mul_pow, mul_assoc]
        gcongr
        exact le_abs_self B)
    rw [integral_const_mul, Real.norm_eq_abs] at h
    linarith
  exact main_term_wins h0 (by positivity) hD0 h2 (sq_le_integral_stepRatio a) hv hr

/-- Fix `1 ≤ k < T`, at least one independent epoch and a real order
`1 < p < 1 + (T - k) / (2 k (T - 1))`. For all sufficiently small positive common
Gaussian shifts a, the Poisson remove moment at rate `k / T` is strictly below
the uniform allocation remove moment. -/
theorem poisson_lt_uniform_moment [Nonempty κ] {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {p : ℝ} (hp1 : 1 < p)
    (hp : p < 1 + ((Fintype.card ι : ℝ) - k) / (2 * k * ((Fintype.card ι : ℝ) - 1))) :
    ∃ a₀ > 0, ∀ a : ℝ, 0 < a → a ≤ a₀ →
      samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a p
        < samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a p := by
  obtain ⟨a₀, ha₀, h⟩ := poisson_lt_uniform_epoch hk1 hk hp1 hp
  refine ⟨a₀, ha₀, fun a h0 h1 => ?_⟩
  have hT : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
  have hP := (isSampler_poisson (ι := ι) (q := fun _ => (k : ℝ) / Fintype.card ι) (fun _ => by positivity)
    fun _ => (div_le_one hT).2 (Nat.cast_le.2 hk.le)).1
  have e : samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a p
      = samplerMoment (blockSampler fun _ : κ => poissonSampler fun _ : ι => (k : ℝ) / Fintype.card ι) a p := by
    congr 1
    exact (blockSampler_poisson fun (_ : κ) (_ : ι) => (k : ℝ) / Fintype.card ι).symm
  rw [e, samplerMoment_block hP, samplerMoment_block (isSampler_uniform hk.le).1]
  exact pow_lt_pow_left₀ (h a h0 h1) (integral_nonneg fun z => Real.rpow_nonneg (Finset.sum_nonneg fun S _ =>
    mul_nonneg (hP S) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) _) Fintype.card_ne_zero

end DPLean
