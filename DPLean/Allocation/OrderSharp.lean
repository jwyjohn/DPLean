import Mathlib

/-!
# Below the Rényi order `3/2` Poisson sampling does not dominate balls-in-bins

One epoch has `T ≥ 2` steps. The likelihood ratio of balls-in-bins is the mean of the step ratios. The likelihood ratio of Poisson sampling
is the product of the factors `1 + (ξ i - 1) / T`. For each fixed `T` and each order `p` in `(1, 3/2)`, the moment of balls-in-bins is strictly
larger if the noise `σ = 1 / a` is large (`prod_lt_sum_rpow`).

Proof: an expansion for small `a`. The moment of Poisson sampling minus the moment of balls-in-bins is
`p (p - 1) (p - 3/2) a ^ 4 ∑_{i < j} 1 / T ^ 4 + o (a ^ 4)`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The likelihood ratio of one step, `N(a, 1)` against `N(0, 1)`, at the point `z`. -/
noncomputable def stepRatio (a z : ℝ) : ℝ := Real.exp (a * z - a ^ 2 / 2)

variable {ι : Type*} [Fintype ι]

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

/-- The second order binomial expansion with a cubic remainder. -/
private lemma one_add_pow_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ, |m| ≤ 1 →
      |(1 + m) ^ n - (1 + n * m + n * (n - 1) / 2 * m ^ 2)| ≤ C * |m| ^ 3 := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun m _ => by simp⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨2 * C + |(n * (n - 1) / 2 : ℝ)|, by positivity, fun m hm => ?_⟩
    have e : (1 + m) ^ (n + 1) - (1 + ((n + 1 : ℕ) : ℝ) * m
        + ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * m ^ 2)
        = (1 + m) * ((1 + m) ^ n - (1 + n * m + n * (n - 1) / 2 * m ^ 2))
          + (n * (n - 1) / 2) * m ^ 3 := by
      push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul _ (m ^ 3), abs_pow, add_mul]
    have h1 : |1 + m| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]; linarith
    have h2 := mul_le_mul h1 (h m hm) (abs_nonneg _) (by norm_num)
    linarith

/-- The first four moments of a sum of independent centred copies of `u`. -/
private lemma sum_moments {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ → ℝ}
    (hu : Measurable u) (hI : ∀ k : ℕ, Integrable (fun z => u z ^ k) μ)
    (h0 : ∫ z, u z ∂μ = 0) (s : Finset ι) :
    (∀ k : ℕ, Integrable (fun z : ι → ℝ => (∑ i ∈ s, u (z i)) ^ k) (Measure.pi fun _ => μ)) ∧
    ∫ z : ι → ℝ, ∑ i ∈ s, u (z i) ∂(Measure.pi fun _ => μ) = 0 ∧
    ∫ z : ι → ℝ, (∑ i ∈ s, u (z i)) ^ 2 ∂(Measure.pi fun _ => μ) = #s * ∫ z, u z ^ 2 ∂μ ∧
    ∫ z : ι → ℝ, (∑ i ∈ s, u (z i)) ^ 3 ∂(Measure.pi fun _ => μ) = #s * ∫ z, u z ^ 3 ∂μ ∧
    ∫ z : ι → ℝ, (∑ i ∈ s, u (z i)) ^ 4 ∂(Measure.pi fun _ => μ)
      = #s * ∫ z, u z ^ 4 ∂μ + 3 * #s * (#s - 1) * (∫ z, u z ^ 2 ∂μ) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨iI, i1, i2, i3, i4⟩ := ih
    set P : Measure (ι → ℝ) := Measure.pi fun _ => μ with hP
    set S : (ι → ℝ) → ℝ := fun z => ∑ i ∈ s, u (z i) with hS
    have hSm : Measurable S := by fun_prop
    have hUm : Measurable fun z : ι → ℝ => u (z j) := by fun_prop
    have hmp : MeasurePreserving (Function.eval j) P μ := measurePreserving_eval (fun _ => μ) j
    -- the new variable is independent of the sum of the other variables
    have hind : IndepFun S (fun z : ι → ℝ => u (z j)) P := by
      have h := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ => u)
        fun _ => hu.aemeasurable).indepFun_finsetSum_of_notMem (fun i => by fun_prop) hj
      refine h.congr (.of_forall fun z => ?_) (.of_forall fun z => rfl)
      simp only [hS, Finset.sum_apply]
    have hUI : ∀ l : ℕ, Integrable (fun z : ι → ℝ => u (z j) ^ l) P := fun l =>
      hmp.integrable_comp_of_integrable (hI l)
    have hUe : ∀ l : ℕ, ∫ z, u (z j) ^ l ∂P = ∫ z, u z ^ l ∂μ := fun l =>
      integral_comp_eval (μ := fun _ : ι => μ) (hu.pow_const l).aestronglyMeasurable
    have hpow : ∀ k l : ℕ, IndepFun (fun z => S z ^ k) (fun z : ι → ℝ => u (z j) ^ l) P :=
      fun k l => hind.comp (φ := fun x => x ^ k) (ψ := fun x => x ^ l) (by fun_prop) (by fun_prop)
    have hmixI : ∀ k l : ℕ, Integrable (fun z => S z ^ k * u (z j) ^ l) P := fun k l =>
      (hpow k l).integrable_mul (iI k) (hUI l)
    have hmixE : ∀ k l : ℕ, ∫ z, S z ^ k * u (z j) ^ l ∂P
        = (∫ z, S z ^ k ∂P) * ∫ z, u z ^ l ∂μ := fun k l => by
      rw [(hpow k l).integral_fun_mul_eq_mul_integral
        (hSm.pow_const k).aestronglyMeasurable (hUm.pow_const l).aestronglyMeasurable, hUe]
    have hins : ∀ z : ι → ℝ, ∑ i ∈ insert j s, u (z i) = S z + u (z j) := fun z => by
      rw [sum_insert hj, add_comm]
    have hbin : ∀ k : ℕ, ∫ z, (S z + u (z j)) ^ k ∂P
        = ∑ m ∈ range (k + 1), (∫ z, S z ^ m ∂P) * (∫ z, u z ^ (k - m) ∂μ) * (k.choose m) := by
      intro k
      simp_rw [add_pow]
      rw [integral_finsetSum _ fun m _ => (hmixI m (k - m)).mul_const _]
      refine sum_congr rfl fun m _ => ?_
      rw [integral_mul_const, hmixE]
    have hcard : (#(insert j s) : ℝ) = #s + 1 := by rw [card_insert_of_notMem hj]; push_cast; rfl
    simp only [hins, hcard]
    have i1' : ∫ z, S z ^ 1 ∂P = 0 := by simpa using i1
    have i2' : ∫ z, S z ^ 2 ∂P = #s * ∫ z, u z ^ 2 ∂μ := i2
    have i3' : ∫ z, S z ^ 3 ∂P = #s * ∫ z, u z ^ 3 ∂μ := i3
    have i4' : ∫ z, S z ^ 4 ∂P
      = #s * ∫ z, u z ^ 4 ∂μ + 3 * #s * (#s - 1) * (∫ z, u z ^ 2 ∂μ) ^ 2 := i4
    have h0' : ∫ z, u z ^ 1 ∂μ = 0 := by simpa using h0
    refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · simp_rw [add_pow]
      exact integrable_finsetSum _ fun m _ => (hmixI m (k - m)).mul_const _
    · have := hbin 1
      simp only [sum_range_succ, sum_range_zero] at this
      simpa [i1', h0', i1, h0] using this
    · rw [hbin 2]
      simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, i1', h0', i2']
      simp
      ring
    · rw [hbin 3]
      simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, i1', h0', i3']
      simp
      ring
    · rw [hbin 4]
      simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, i1', h0', i2', i4']
      simp [Nat.choose]
      ring

/-- The moment of order `p` of `1 + X` for a centred `X ≥ -1`, with the error `C E |X| ^ 5`. -/
private lemma integral_rpow_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p c₂ c₃ c₄ C : ℝ}
    (hC : ∀ x : ℝ, -1 ≤ x →
      |(1 + x) ^ p - (1 + p * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)| ≤ C * |x| ^ 5)
    {X : Ω → ℝ} (hX : Measurable X) (hI : ∀ k : ℕ, Integrable (fun ω => X ω ^ k) P)
    (h1 : ∀ ω, -1 ≤ X ω) (h0 : ∫ ω, X ω ∂P = 0) :
    |∫ ω, (1 + X ω) ^ p ∂P - (1 + c₂ * ∫ ω, X ω ^ 2 ∂P + c₃ * ∫ ω, X ω ^ 3 ∂P
      + c₄ * ∫ ω, X ω ^ 4 ∂P)| ≤ C * ∫ ω, |X ω| ^ 5 ∂P := by
  set Q : Ω → ℝ := fun ω => 1 + p * X ω + c₂ * X ω ^ 2 + c₃ * X ω ^ 3 + c₄ * X ω ^ 4 with hQ
  have hI1 : Integrable X P := by simpa using hI 1
  have a1 : Integrable (fun ω => 1 + p * X ω) P := (integrable_const _).add (hI1.const_mul _)
  have a2 := a1.add ((hI 2).const_mul c₂)
  have a3 := a2.add ((hI 3).const_mul c₃)
  have hQI : Integrable Q P := a3.add ((hI 4).const_mul c₄)
  have hQe : ∫ ω, Q ω ∂P = 1 + c₂ * ∫ ω, X ω ^ 2 ∂P + c₃ * ∫ ω, X ω ^ 3 ∂P
      + c₄ * ∫ ω, X ω ^ 4 ∂P := by
    have e4 := integral_add a3 ((hI 4).const_mul c₄)
    have e3 := integral_add a2 ((hI 3).const_mul c₃)
    have e2 := integral_add a1 ((hI 2).const_mul c₂)
    have e1 := integral_add (integrable_const (1 : ℝ)) (hI1.const_mul p) (μ := P)
    simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul, h0]
      at e1 e2 e3 e4
    simp only [hQ]
    linarith
  have h5 : Integrable (fun ω => C * |X ω| ^ 5) P := by
    have := (hI 5).abs.const_mul C
    simpa [abs_pow] using this
  have hRI : Integrable (fun ω => (1 + X ω) ^ p - Q ω) P :=
    h5.mono' (by fun_prop) (.of_forall fun ω => hC _ (h1 ω))
  have hF : ∫ ω, (1 + X ω) ^ p ∂P = ∫ ω, ((1 + X ω) ^ p - Q ω) ∂P + ∫ ω, Q ω ∂P := by
    rw [← integral_add hRI hQI]; simp
  rw [hF, hQe, add_sub_cancel_right, ← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono hRI.abs h5 fun ω => hC _ (h1 ω))

private lemma measurable_stepRatio (a : ℝ) : Measurable (stepRatio a) := by
  unfold stepRatio; fun_prop

/-- `|ξ - 1|` is at most `a` times an envelope that does not depend on `a`. -/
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

/-- The comparison of the two expansions. `A` is one factor of the product and `B` is the moment of
the sum. All terms with one variable cancel, and `(6 c₄ - c₂ ^ 2) (n choose 2) m₂ ^ 2` remains. -/
private lemma eventually_lt_of_expansion {n : ℕ} (hn : 2 ≤ n) {q c₂ c₃ c₄ : ℝ} (hq : 0 < q)
    (hc : c₂ ^ 2 < 6 * c₄) {m₂ m₃ m₄ A B : ℝ → ℝ}
    (hlow : ∀ a, q ^ 2 * a ^ 2 ≤ m₂ a)
    (h2 : m₂ =O[𝓝[>] 0] fun a => a ^ 2) (h3 : m₃ =O[𝓝[>] 0] fun a => a ^ 3)
    (h4 : m₄ =O[𝓝[>] 0] fun a => a ^ 4)
    (hA : (fun a => A a - (1 + c₂ * m₂ a + c₃ * m₃ a + c₄ * m₄ a)) =O[𝓝[>] 0] fun a => a ^ 5)
    (hB : (fun a => B a - (1 + c₂ * (n * m₂ a) + c₃ * (n * m₃ a)
      + c₄ * (n * m₄ a + 3 * n * (n - 1) * m₂ a ^ 2))) =O[𝓝[>] 0] fun a => a ^ 5) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), A a ^ n < B a := by
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hle1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
  have pw : ∀ j k : ℕ, j ≤ k → (fun a : ℝ => a ^ k) =O[𝓝[>] 0] fun a => a ^ j := by
    intro j k hjk
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hpos, hle1] with a h0 h1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact pow_le_pow_of_le_one h0.le h1 hjk
  set r : ℝ → ℝ := fun a => A a - (1 + c₂ * m₂ a + c₃ * m₃ a + c₄ * m₄ a) with hr
  set R : ℝ → ℝ := fun a => B a - (1 + c₂ * (n * m₂ a) + c₃ * (n * m₃ a)
      + c₄ * (n * m₄ a + 3 * n * (n - 1) * m₂ a ^ 2)) with hR
  -- `m = E (1 + u) ^ p - 1` and its part `d` of order at least three
  set d : ℝ → ℝ := fun a => c₃ * m₃ a + c₄ * m₄ a + r a with hd
  have hdO : d =O[𝓝[>] 0] fun a => a ^ 3 :=
    ((h3.const_mul_left c₃).add ((h4.trans (pw 3 4 (by norm_num))).const_mul_left c₄)).add
      (hA.trans (pw 3 5 (by norm_num)))
  set m : ℝ → ℝ := fun a => c₂ * m₂ a + d a with hm
  have hmO : m =O[𝓝[>] 0] fun a => a ^ 2 :=
    (h2.const_mul_left c₂).add (hdO.trans (pw 2 3 (by norm_num)))
  have hsq : (fun a => d a * (m a + c₂ * m₂ a)) =O[𝓝[>] 0] fun a => a ^ 5 := by
    refine (hdO.mul (hmO.add (h2.const_mul_left c₂))).congr_right fun a => ?_
    ring
  obtain ⟨C, hC0, hC⟩ := one_add_pow_bound n
  have hm0 : Tendsto m (𝓝[>] 0) (𝓝 0) := by
    refine hmO.trans_tendsto ?_
    have : Tendsto (fun a : ℝ => a ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hbin : (fun a => (1 + m a) ^ n - (1 + n * m a + n * (n - 1) / 2 * m a ^ 2))
      =O[𝓝[>] 0] fun a => a ^ 5 := by
    have h1 : (fun a => (1 + m a) ^ n - (1 + n * m a + n * (n - 1) / 2 * m a ^ 2))
        =O[𝓝[>] 0] fun a => m a ^ 3 := by
      refine IsBigO.of_bound C ?_
      filter_upwards [hm0 (Metric.closedBall_mem_nhds 0 one_pos)] with a ha
      have ha' : |m a| ≤ 1 := by simpa using ha
      simpa [abs_pow] using hC _ ha'
    refine h1.trans (((hmO.pow 3).congr_right fun a => ?_).trans (pw 5 6 (by norm_num)))
    ring
  set E : ℝ → ℝ := fun a => R a - n * r a - n * (n - 1) / 2 * (d a * (m a + c₂ * m₂ a))
    - ((1 + m a) ^ n - (1 + n * m a + n * (n - 1) / 2 * m a ^ 2)) with hE
  have hEO : E =O[𝓝[>] 0] fun a => a ^ 5 :=
    ((hB.sub (hA.const_mul_left _)).sub (hsq.const_mul_left _)).sub hbin
  have hident : ∀ a, B a - A a ^ n = n * (n - 1) / 2 * (6 * c₄ - c₂ ^ 2) * m₂ a ^ 2 + E a := by
    intro a
    have : A a = 1 + m a := by simp only [hm, hd, hr]; ring
    rw [this]
    simp only [hE, hR, hm, hd]
    ring
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set D : ℝ := n * (n - 1) / 2 * (6 * c₄ - c₂ ^ 2) * q ^ 4 with hD
  have hDpos : 0 < D := by
    have h1 : (0 : ℝ) < n - 1 := by linarith
    have h2 : 0 < 6 * c₄ - c₂ ^ 2 := by linarith
    positivity
  have hE4 : E =o[𝓝[>] 0] fun a => a ^ 4 := by
    refine hEO.trans_isLittleO ?_
    exact (isLittleO_pow_pow (by norm_num)).mono nhdsWithin_le_nhds
  filter_upwards [hE4.bound (half_pos hDpos), hpos] with a ha h0
  have h4 : 0 < a ^ 4 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg h4.le] at ha
  have hmain : D * a ^ 4 ≤ n * (n - 1) / 2 * (6 * c₄ - c₂ ^ 2) * m₂ a ^ 2 := by
    have h5 : (q ^ 2 * a ^ 2) ^ 2 ≤ m₂ a ^ 2 := by gcongr; exact hlow a
    have h1 : (0 : ℝ) < n - 1 := by linarith
    have h2 : 0 < 6 * c₄ - c₂ ^ 2 := by linarith
    calc D * a ^ 4 = n * (n - 1) / 2 * (6 * c₄ - c₂ ^ 2) * (q ^ 2 * a ^ 2) ^ 2 := by
          rw [hD]; ring
      _ ≤ _ := by gcongr
  have := (abs_le.1 ha).1
  have := hident a
  nlinarith [mul_pos hDpos h4]

/-- Integrability and size of the moments of `u = q (ξ - 1)`. -/
private lemma step_moments {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (k : ℕ) :
    Integrable (fun z => (q * (stepRatio a z - 1)) ^ k) (gaussianReal 0 1) ∧
    ∫ z, |q * (stepRatio a z - 1)| ^ k ∂(gaussianReal 0 1)
      ≤ (∫ z, Real.exp (2 * (|z| + 1)) ^ k ∂(gaussianReal 0 1)) * a ^ k := by
  have hb : ∀ z, |q * (stepRatio a z - 1)| ^ k ≤ Real.exp (2 * (|z| + 1)) ^ k * a ^ k := by
    intro z
    rw [← mul_pow]
    gcongr
    rw [abs_mul, abs_of_pos hq]
    have h1 := abs_stepRatio_sub_one_le ha ha1 z
    nlinarith [abs_nonneg (stepRatio a z - 1)]
  have hm : Measurable fun z => q * (stepRatio a z - 1) :=
    ((measurable_stepRatio a).sub_const 1).const_mul q
  have hI : Integrable (fun z => (q * (stepRatio a z - 1)) ^ k) (gaussianReal 0 1) :=
    ((integrable_envelope k).mul_const _).mono' (hm.pow_const k).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs, abs_pow]; exact hb z)
  refine ⟨hI, ?_⟩
  rw [← integral_mul_const]
  exact integral_mono (by simpa [abs_pow] using hI.abs) ((integrable_envelope k).mul_const _) hb

/-- **Below the order `3/2` the inequality is false** if the noise is large. -/
theorem prod_lt_sum_rpow (hT : 2 ≤ Fintype.card ι) {p : ℝ} (hp1 : 1 < p) (hp : p < 3 / 2) :
    ∃ a₀ > 0, ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∏ _i : ι, ∫ z, (1 + 1 / (Fintype.card ι : ℝ) * (stepRatio a z - 1)) ^ p ∂(gaussianReal 0 1)
        < ∫ z, (1 + ∑ i : ι, 1 / (Fintype.card ι : ℝ) * (stepRatio a (z i) - 1)) ^ p
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hT' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hT
  have hTq : (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) = 1 := by field_simp
  have hq : 0 < 1 / (Fintype.card ι : ℝ) := by positivity
  have hq1 : 1 / (Fintype.card ι : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  set n := Fintype.card ι with hn
  set q : ℝ := 1 / (n : ℝ) with hqdef
  obtain ⟨C, hC0, hC⟩ := rpow_taylor_bound (p := p) (by linarith) (by linarith)
  set c₂ := p * (p - 1) / 2 with hc₂
  set c₃ := p * (p - 1) * (p - 2) / 6 with hc₃
  set c₄ := p * (p - 1) * (p - 2) * (p - 3) / 24 with hc₄
  have hc : c₂ ^ 2 < 6 * c₄ := by
    have : 6 * c₄ - c₂ ^ 2 = p * (p - 1) * (3 / 2 - p) := by rw [hc₂, hc₄]; ring
    have h : 0 < p * (p - 1) * (3 / 2 - p) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hum : ∀ a, Measurable fun z => q * (stepRatio a z - 1) := fun a =>
    ((measurable_stepRatio a).sub_const 1).const_mul q
  have hu0 : ∀ a, ∫ z, q * (stepRatio a z - 1) ∂(gaussianReal 0 1) = 0 := fun a => by
    rw [integral_const_mul, integral_stepRatio, mul_zero]
  have hu1 : ∀ a z, -q ≤ q * (stepRatio a z - 1) := fun a z => by
    have : 0 < stepRatio a z := Real.exp_pos _
    nlinarith
  set K : ℕ → ℝ := fun k => ∫ z, Real.exp (2 * (|z| + 1)) ^ k ∂(gaussianReal 0 1) with hK
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds one_pos))
  have hmom : ∀ k : ℕ, (fun a => ∫ z, (q * (stepRatio a z - 1)) ^ k ∂(gaussianReal 0 1))
      =O[𝓝[>] 0] fun a => a ^ k := by
    intro k
    refine IsBigO.of_bound (K k) ?_
    filter_upwards [hsmall] with a ⟨h0, h1⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [abs_pow] using (step_moments hq hq1 h0 h1 k).2
  have key := eventually_lt_of_expansion (n := n) (q := q) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (m₂ := fun a => ∫ z, (q * (stepRatio a z - 1)) ^ 2 ∂(gaussianReal 0 1))
    (m₃ := fun a => ∫ z, (q * (stepRatio a z - 1)) ^ 3 ∂(gaussianReal 0 1))
    (m₄ := fun a => ∫ z, (q * (stepRatio a z - 1)) ^ 4 ∂(gaussianReal 0 1))
    (A := fun a => ∫ z, (1 + q * (stepRatio a z - 1)) ^ p ∂(gaussianReal 0 1))
    (B := fun a => ∫ z, (1 + ∑ i : ι, q * (stepRatio a (z i) - 1)) ^ p
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
    hT hq hc ?_ (hmom 2) (hmom 3) (hmom 4) ?_ ?_
  · obtain ⟨a₀, ha₀, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
    refine ⟨a₀, ha₀, fun a h0 h1 => ?_⟩
    rw [prod_const, card_univ]
    exact h ⟨h0, h1⟩
  · intro a
    simp only [mul_pow, integral_const_mul]
    gcongr
    exact sq_le_integral_stepRatio a
  · -- one step
    refine IsBigO.of_bound (C * K 5) ?_
    filter_upwards [hsmall] with a ⟨h0, h1⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine (integral_rpow_expansion hC (hum a) (fun k => (step_moments hq hq1 h0 h1 k).1)
      (fun z => by linarith [hu1 a z]) (hu0 a)).trans ?_
    rw [mul_assoc]
    gcongr
    exact (step_moments hq hq1 h0 h1 5).2
  · -- the sum of all steps
    refine IsBigO.of_bound (C * (n ^ 5 * K 5)) ?_
    filter_upwards [hsmall] with a ⟨h0, h1⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    obtain ⟨sI, s1, s2, s3, s4⟩ := sum_moments (ι := ι) (hum a)
      (fun k => (step_moments hq hq1 h0 h1 k).1) (hu0 a) univ
    have hSm : Measurable fun z : ι → ℝ => ∑ i, q * (stepRatio a (z i) - 1) :=
      Finset.measurable_sum _ fun i _ => (hum a).comp (measurable_pi_apply i)
    have hge : ∀ z : ι → ℝ, -1 ≤ ∑ i, q * (stepRatio a (z i) - 1) := fun z => by
      have h := Finset.card_nsmul_le_sum univ (fun i => q * (stepRatio a (z i) - 1)) (-q)
        fun i _ => hu1 a (z i)
      rw [card_univ, ← hn, nsmul_eq_mul] at h
      linarith
    have hexp := integral_rpow_expansion hC hSm sI hge s1
    rw [s2, s3, s4, card_univ, ← hn] at hexp
    refine hexp.trans ?_
    rw [mul_assoc]
    gcongr
    -- the fifth absolute moment of the sum
    have h5 : Integrable (fun z => |q * (stepRatio a z - 1)| ^ 5) (gaussianReal 0 1) := by
      simpa only [abs_pow] using (step_moments hq hq1 h0 h1 5).1.abs
    have h5i : ∀ i : ι, Integrable (fun z : ι → ℝ => |q * (stepRatio a (z i) - 1)| ^ 5)
        (Measure.pi fun _ : ι => gaussianReal 0 1) := fun i =>
      integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) h5
    calc ∫ z : ι → ℝ, |∑ i, q * (stepRatio a (z i) - 1)| ^ 5
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        ≤ ∫ z : ι → ℝ, (n : ℝ) ^ 4 * ∑ i, |q * (stepRatio a (z i) - 1)| ^ 5
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
          refine integral_mono (by simpa only [abs_pow] using (sI 5).abs)
            ((integrable_finsetSum _ fun i _ => h5i i).const_mul _) fun z => ?_
          have h := pow_sum_le_card_mul_sum_pow (s := (univ : Finset ι))
            (f := fun i => |q * (stepRatio a (z i) - 1)|) (fun i _ => abs_nonneg _) 4
          rw [card_univ, ← hn] at h
          refine le_trans ?_ h
          gcongr
          exact abs_sum_le_sum_abs _ _
      _ = (n : ℝ) ^ 5 * ∫ z, |q * (stepRatio a z - 1)| ^ 5 ∂(gaussianReal 0 1) := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => h5i i]
          have : ∀ i : ι, ∫ z : ι → ℝ, |q * (stepRatio a (z i) - 1)| ^ 5
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
              = ∫ z, |q * (stepRatio a z - 1)| ^ 5 ∂(gaussianReal 0 1) := fun i =>
            integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) h5.aestronglyMeasurable
          simp only [this, sum_const, card_univ, ← hn, nsmul_eq_mul]
          ring
      _ ≤ (n : ℝ) ^ 5 * (K 5 * a ^ 5) := by
          gcongr
          exact (step_moments hq hq1 h0 h1 5).2
      _ = (n : ℝ) ^ 5 * K 5 * a ^ 5 := by ring

end DPLean
