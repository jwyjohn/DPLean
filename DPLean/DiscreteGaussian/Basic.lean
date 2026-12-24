import DPLean.OneDirection.Probit

/-!
# The discrete Gaussian law on the integers

For `a = 1 / σ > 0` the discrete Gaussian law has the mass `dgMass a k = exp (-(a k)² / 2) / θ` at the integer `k`, where `θ` is the
sum of the weights (`dgNorm`). `dgCDF a j` is its distribution function, `dgLevel a j = Φ⁻¹ (dgCDF a j)` is the level of the cut
after `j`, and `dgStep a j = dgLevel a j - dgLevel a (j - 1)` is the length of the cell of `j`: the standard normal law gives the
mass `dgMass a j` to the interval `(dgLevel a (j - 1), dgLevel a j]`. `dgMuStar a = 2 Φ⁻¹ ((1 + dgMass a 0) / 2)` is the length of the
central cell.

* `dgMass_zero_gt`, `lt_dgMuStar`: the central cell is longer than `a = 1 / σ`.
* `lt_dgStep`: each cell is longer than `a = 1 / σ`.

So, for each `σ > 0`, the discrete Gaussian mechanism with sensitivity `1` does not satisfy `(1/σ)`-Gaussian differential privacy
(`DPLean.DiscreteGaussian.Tradeoff`). This failure is not new: Awan and Ramasethu (JMLR 25, 2024, Examples 8 and 10) state it,
identify the test at the centre, and check it by numbers for `σ = 1`. Here it is proved for each `σ > 0`, and for each cell. The
proofs compare the cells with a grid of intervals of the equal length `a` under the normal law (the grid of a continuous Gaussian
number that is rounded to an integer).

The statement is about the GDP parameter only. The discrete Gaussian mechanism has the same zCDP bound as the continuous Gaussian
mechanism (Canonne, Kamath and Steinke, arXiv 2004.00010, Theorem 4); that bound is not affected.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The weight `exp (-(a k)² / 2)` of the integer `k`; `a = 1 / σ`. -/
noncomputable def dgWeight (a : ℝ) (k : ℤ) : ℝ := Real.exp (-(a * k) ^ 2 / 2)

/-- The sum of the weights. -/
noncomputable def dgNorm (a : ℝ) : ℝ := ∑' k : ℤ, dgWeight a k

/-- The mass of the integer `k` under the discrete Gaussian law. -/
noncomputable def dgMass (a : ℝ) (k : ℤ) : ℝ := dgWeight a k / dgNorm a

/-- The distribution function: the mass of the integers `k ≤ j`. -/
noncomputable def dgCDF (a : ℝ) (j : ℤ) : ℝ := ∑' k : ℤ, if k ≤ j then dgMass a k else 0

/-- The level `Φ⁻¹ (F j)` of the cut after `j`. -/
noncomputable def dgLevel (a : ℝ) (j : ℤ) : ℝ := probit (dgCDF a j)

/-- The length of the cell of `j`. -/
noncomputable def dgStep (a : ℝ) (j : ℤ) : ℝ := dgLevel a j - dgLevel a (j - 1)

/-- The length of the central cell. This is the exact Gaussian-DP parameter of the shift by `1`. -/
noncomputable def dgMuStar (a : ℝ) : ℝ := 2 * probit ((1 + dgMass a 0) / 2)

/-! ### Basic facts -/

theorem dgWeight_pos (a : ℝ) (k : ℤ) : 0 < dgWeight a k := by
  exact Real.exp_pos _

theorem dgWeight_neg (a : ℝ) (k : ℤ) : dgWeight a (-k) = dgWeight a k := by
  unfold dgWeight
  push_cast
  congr 2
  ring

theorem summable_dgWeight {a : ℝ} (ha : 0 < a) : Summable (dgWeight a) := by
  have hr : Real.exp (-(a ^ 2 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := pow_pos ha 2
    linarith
  -- comparison with a geometric series, because `n ≤ n²`
  have h : Summable fun n : ℕ => dgWeight a (n : ℤ) := by
    refine Summable.of_nonneg_of_le (fun n => (dgWeight_pos a _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
    unfold dgWeight
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    nlinarith
  refine Summable.of_nat_of_neg h ?_
  simpa only [dgWeight_neg] using h

theorem dgNorm_pos {a : ℝ} (ha : 0 < a) : 0 < dgNorm a := by
  exact (summable_dgWeight ha).tsum_pos (fun k => (dgWeight_pos a k).le) 0 (dgWeight_pos a 0)

theorem dgMass_pos {a : ℝ} (ha : 0 < a) (k : ℤ) : 0 < dgMass a k := by
  exact div_pos (dgWeight_pos a k) (dgNorm_pos ha)

theorem dgMass_neg (a : ℝ) (k : ℤ) : dgMass a (-k) = dgMass a k := by
  rw [dgMass, dgWeight_neg, dgMass]

theorem hasSum_dgMass {a : ℝ} (ha : 0 < a) : HasSum (dgMass a) 1 := by
  have h := (summable_dgWeight ha).hasSum.div_const (dgNorm a)
  rwa [← dgNorm, div_self (dgNorm_pos ha).ne'] at h

/-- The ratio of the masses of two integers. -/
theorem dgMass_mul_exp {a : ℝ} (_ha : 0 < a) (j k : ℤ) :
    dgMass a (j + k) = dgMass a j * Real.exp (-(a ^ 2) * (2 * j * k + k ^ 2) / 2) := by
  unfold dgMass dgWeight
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  push_cast
  congr 2
  ring

private theorem dgCut_nonneg {a : ℝ} (ha : 0 < a) (j k : ℤ) :
    0 ≤ if k ≤ j then dgMass a k else 0 := by
  split_ifs
  exacts [(dgMass_pos ha k).le, le_rfl]

private theorem dgCut_le {a : ℝ} (ha : 0 < a) (j k : ℤ) :
    (if k ≤ j then dgMass a k else 0) ≤ dgMass a k := by
  split_ifs
  exacts [le_rfl, (dgMass_pos ha k).le]

private theorem summable_dgCut {a : ℝ} (ha : 0 < a) (j : ℤ) :
    Summable fun k : ℤ => if k ≤ j then dgMass a k else 0 :=
  Summable.of_nonneg_of_le (dgCut_nonneg ha j) (dgCut_le ha j) (hasSum_dgMass ha).summable

theorem dgCDF_pos {a : ℝ} (ha : 0 < a) (j : ℤ) : 0 < dgCDF a j := by
  refine (summable_dgCut ha j).tsum_pos (dgCut_nonneg ha j) j ?_
  simpa using dgMass_pos ha j

theorem dgCDF_lt_one {a : ℝ} (ha : 0 < a) (j : ℤ) : dgCDF a j < 1 := by
  rw [← (hasSum_dgMass ha).tsum_eq]
  refine Summable.tsum_lt_tsum (i := j + 1) (dgCut_le ha j) ?_ (summable_dgCut ha j)
    (hasSum_dgMass ha).summable
  simpa using dgMass_pos ha (j + 1)

theorem dgCDF_sub {a : ℝ} (ha : 0 < a) (j : ℤ) : dgCDF a j - dgCDF a (j - 1) = dgMass a j := by
  unfold dgCDF
  rw [← (summable_dgCut ha j).tsum_sub (summable_dgCut ha (j - 1)), tsum_eq_single j]
  · simp
  · intro k hk
    by_cases h : k ≤ j
    · rw [ite_eq_left h, ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right h, ite_eq_right (by omega), sub_self]

/-- The symmetry of the law. -/
theorem dgCDF_neg {a : ℝ} (ha : 0 < a) (j : ℤ) : dgCDF a (-1 - j) = 1 - dgCDF a j := by
  have h1 : dgCDF a (-1 - j) = ∑' k : ℤ, if j < k then dgMass a k else 0 := by
    unfold dgCDF
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply, dgMass_neg]
    exact if_congr (by omega) rfl rfl
  have h2 : Summable fun k : ℤ => if j < k then dgMass a k else 0 := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hasSum_dgMass ha).summable <;>
    · have := (dgMass_pos ha k).le
      split_ifs <;> simp [this]
  rw [h1, eq_sub_iff_add_eq, dgCDF, ← h2.tsum_add (summable_dgCut ha j),
    ← (hasSum_dgMass ha).tsum_eq]
  refine tsum_congr fun k => ?_
  by_cases h : k ≤ j
  · rw [ite_eq_left h, ite_eq_right (by omega), zero_add]
  · rw [ite_eq_right h, ite_eq_left (by omega), add_zero]

theorem dgCDF_zero {a : ℝ} (ha : 0 < a) : dgCDF a 0 = (1 + dgMass a 0) / 2 := by
  have h1 := dgCDF_neg ha 0
  have h2 := dgCDF_sub ha 0
  rw [show (-1 : ℤ) - 0 = 0 - 1 by norm_num] at h1
  linarith

theorem Phi_dgLevel {a : ℝ} (ha : 0 < a) (j : ℤ) : Phi (dgLevel a j) = dgCDF a j := by
  exact Phi_probit (dgCDF_pos ha j) (dgCDF_lt_one ha j)

theorem dgLevel_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (dgLevel a) := by
  refine strictMono_int_of_lt_succ fun j => ?_
  rw [← Phi_strictMono.lt_iff_lt, Phi_dgLevel ha, Phi_dgLevel ha]
  have h1 := dgCDF_sub ha (j + 1)
  have h2 := dgMass_pos ha (j + 1)
  rw [add_sub_cancel_right] at h1
  linarith

theorem dgLevel_neg {a : ℝ} (ha : 0 < a) (j : ℤ) : dgLevel a (-1 - j) = -dgLevel a j := by
  apply Phi_strictMono.injective
  rw [Phi_neg, Phi_dgLevel ha, Phi_dgLevel ha, dgCDF_neg ha]

/-- The normal law gives the mass of `j` to the cell of `j`. -/
theorem Phi_dgLevel_sub {a : ℝ} (ha : 0 < a) (j : ℤ) : Phi (dgLevel a j) - Phi (dgLevel a (j - 1)) = dgMass a j := by
  rw [Phi_dgLevel ha, Phi_dgLevel ha, dgCDF_sub ha]

theorem dgStep_pos {a : ℝ} (ha : 0 < a) (j : ℤ) : 0 < dgStep a j := by
  exact sub_pos.2 (dgLevel_strictMono ha (by omega))

/-- The cells are symmetric about the centre. -/
theorem dgStep_neg {a : ℝ} (ha : 0 < a) (j : ℤ) : dgStep a (-j) = dgStep a j := by
  have h1 := dgLevel_neg ha (j - 1)
  have h2 := dgLevel_neg ha j
  rw [show -1 - (j - 1) = -j by ring] at h1
  rw [show -1 - j = -j - 1 by ring] at h2
  rw [dgStep, dgStep, h1, h2]
  ring

theorem dgStep_zero {a : ℝ} (ha : 0 < a) : dgStep a 0 = dgMuStar a := by
  have h := dgLevel_neg ha 0
  rw [show (-1 : ℤ) - 0 = 0 - 1 by norm_num] at h
  rw [dgStep, h, dgMuStar, ← dgCDF_zero ha, ← dgLevel]
  ring

/-- The distance between two cuts is the sum of the lengths of the cells between them. -/
theorem dgLevel_sub_eq_sum {a : ℝ} (j : ℤ) (D : ℕ) :
    dgLevel a j - dgLevel a (j - D) = ∑ i ∈ Finset.range D, dgStep a (j - i) := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, dgStep]
    push_cast
    rw [← sub_sub j (n : ℤ) 1]
    ring

/-! ### Each cell is longer than `a` -/

private theorem tendsto_dgCDF_atTop {a : ℝ} (ha : 0 < a) (j : ℤ) :
    Tendsto (fun n : ℕ => dgCDF a (j + n)) atTop (𝓝 1) := by
  rw [← (hasSum_dgMass ha).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (hasSum_dgMass ha).summable (fun k => ?_)
    (Eventually.of_forall fun n k => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k - j).toNat] with n hn
    rw [ite_eq_left (by omega)]
  · rw [Real.norm_of_nonneg (dgCut_nonneg ha _ k)]
    exact dgCut_le ha _ k

private theorem tendsto_dgCDF_atBot {a : ℝ} (ha : 0 < a) (j : ℤ) :
    Tendsto (fun n : ℕ => dgCDF a (j - n)) atTop (𝓝 0) := by
  have h := (tendsto_dgCDF_atTop ha (-1 - j)).const_sub 1
  rw [sub_self] at h
  refine h.congr fun n => ?_
  rw [← dgCDF_neg ha]
  congr 1
  ring

private theorem Phi_sub_eq_integral (u v : ℝ) : Phi v - Phi u = ∫ s in u..v, phi s :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Phi x)
    (continuous_phi.intervalIntegrable u v)).symm

/-- The normal mass of the interval `(g - a, g]` moved by `k a`, against the ratio of the masses of
`j + k` and `j`. The proof uses `1 + x < exp x` for `x ≠ 0`. -/
private theorem shifted_mass_gt {a : ℝ} (ha : 0 < a) (g : ℝ) (j k : ℤ) (hk : k ≠ 0) :
    Real.exp (-(a ^ 2) * (2 * j * k + k ^ 2) / 2) *
        (Phi g - Phi (g - a) + k * ∫ s in (g - a)..g, phi s * (a * (a * j - s))) <
      Phi (g + k * a) - Phi (g - a + k * a) := by
  have hc := continuous_phi
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  -- the mass of the moved interval, on the interval `(g - a, g]`
  have h1 : Phi (g + k * a) - Phi (g - a + k * a) =
      Real.exp (-(a ^ 2) * (2 * j * k + k ^ 2) / 2) *
        ∫ s in (g - a)..g, phi s * Real.exp (k * (a * (a * j - s))) := by
    rw [Phi_sub_eq_integral, ← intervalIntegral.integral_comp_add_right (fun s => phi s),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [phi_eq]
    have h : Real.exp (-(s + k * a) ^ 2 / 2) =
        Real.exp (-(a ^ 2) * (2 * j * k + k ^ 2) / 2) *
          (Real.exp (-s ^ 2 / 2) * Real.exp (k * (a * (a * j - s)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h]
    ring
  have h2 : Phi g - Phi (g - a) + k * ∫ s in (g - a)..g, phi s * (a * (a * j - s)) =
      ∫ s in (g - a)..g, phi s * (k * (a * (a * j - s)) + 1) := by
    rw [Phi_sub_eq_integral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [h1, h2]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun s _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (phi_pos s).le) ?_
  have hs : ∀ s : ℝ, a * j - s ≠ 0 → phi s * (k * (a * (a * j - s)) + 1) <
      phi s * Real.exp (k * (a * (a * j - s))) := fun s hs =>
    mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp (mul_ne_zero hk' (mul_ne_zero ha.ne' hs))) (phi_pos s)
  by_cases h : a * j - g = 0
  · exact ⟨g - a, ⟨le_rfl, by linarith⟩, hs _ (by intro h'; linarith)⟩
  · exact ⟨g, ⟨by linarith, le_rfl⟩, hs _ h⟩

/-- The proof of `lt_dgStep`. If the cell of `j` is not longer than `a`, then on one side of the cell
each interval of the grid has a larger normal mass than the related integer. But the total masses on
that side do not permit this. -/
private theorem lt_dgStep_aux {a : ℝ} (ha : 0 < a) (j : ℤ) : a < dgStep a j := by
  by_contra! hd
  rw [dgStep] at hd
  have hF := Phi_dgLevel ha j
  have hF' := Phi_dgLevel ha (j - 1)
  set g := dgLevel a j
  -- the interval `(g - a, g]` contains the cell of `j`
  have hle : Phi (g - a) ≤ dgCDF a (j - 1) := by
    rw [← hF']
    exact Phi_strictMono.monotone (by linarith)
  have hm : dgMass a j ≤ Phi g - Phi (g - a) := by
    rw [← dgCDF_sub ha j]
    linarith
  set A := ∫ s in (g - a)..g, phi s * (a * (a * j - s)) with hA
  have key : ∀ k : ℤ, k ≠ 0 → 0 ≤ k * A →
      dgMass a (j + k) < Phi (g + k * a) - Phi (g - a + k * a) := by
    intro k hk hkA
    refine lt_of_le_of_lt ?_ (shifted_mass_gt ha g j k hk)
    rw [dgMass_mul_exp ha, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hna : Tendsto (fun n : ℕ => (n : ℝ) * a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ha
  rcases le_total 0 A with h0 | h0
  · -- the intervals on the right side
    have hmono : StrictMono fun n : ℕ => Phi (g + n * a) - dgCDF a (j + n) := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      have h1 := key (n + 1) (by omega) (mul_nonneg (by push_cast; positivity) h0)
      have h2 := dgCDF_sub ha (j + (n + 1))
      rw [show j + ((n : ℤ) + 1) - 1 = j + n by ring] at h2
      rw [← h2] at h1
      push_cast at h1 ⊢
      rw [show g - a + ((n : ℝ) + 1) * a = g + n * a by ring] at h1
      linarith
    have hlim : Tendsto (fun n : ℕ => Phi (g + n * a) - dgCDF a (j + n)) atTop (𝓝 (1 - 1)) :=
      (tendsto_Phi_atTop.comp (tendsto_atTop_add_const_left _ g hna)).sub
        (tendsto_dgCDF_atTop ha j)
    have h1 := hmono.monotone.ge_of_tendsto hlim 1
    have h2 := hmono zero_lt_one
    simp only [Nat.cast_zero, zero_mul, add_zero] at h2
    linarith
  · -- the intervals on the left side
    have hanti : StrictAnti fun n : ℕ => Phi (g - a - n * a) - dgCDF a (j - 1 - n) := by
      refine strictAnti_nat_of_succ_lt fun n => ?_
      have h1 := key (-(n + 1)) (by omega)
        (mul_nonneg_of_nonpos_of_nonpos (by push_cast; linarith [n.cast_nonneg (α := ℝ)]) h0)
      have h2 := dgCDF_sub ha (j + -(n + 1))
      rw [show j + -((n : ℤ) + 1) = j - 1 - n by ring] at h1 h2
      rw [← h2] at h1
      push_cast at h1 ⊢
      rw [show g + -((n : ℝ) + 1) * a = g - a - n * a by ring,
        show g - a + -((n : ℝ) + 1) * a = g - a - (n + 1) * a by ring] at h1
      rw [← sub_sub (j - 1) (n : ℤ) 1]
      linarith
    have hbot : Tendsto (fun n : ℕ => g - a - n * a) atTop atBot :=
      (tendsto_atBot_add_const_left _ (g - a) (tendsto_neg_atTop_atBot.comp hna)).congr
        fun n => (sub_eq_add_neg _ _).symm
    have hlim : Tendsto (fun n : ℕ => Phi (g - a - n * a) - dgCDF a (j - 1 - n)) atTop
        (𝓝 (0 - 0)) :=
      (tendsto_Phi_atBot.comp hbot).sub (tendsto_dgCDF_atBot ha (j - 1))
    have h1 := hanti.antitone.le_of_tendsto hlim 1
    have h2 := hanti zero_lt_one
    simp only [Nat.cast_zero, zero_mul, sub_zero] at h2
    linarith

/-- **The central mass is larger than the normal mass of an interval of the length `a`.** -/
theorem dgMass_zero_gt {a : ℝ} (ha : 0 < a) : Phi (a / 2) - Phi (-(a / 2)) < dgMass a 0 := by
  -- this is `lt_dgStep_aux` for the central cell
  have h := lt_dgStep_aux ha 0
  have h1 := dgLevel_neg ha 0
  rw [show (-1 : ℤ) - 0 = 0 - 1 by norm_num] at h1
  rw [dgStep, h1] at h
  have h2 : Phi (a / 2) < Phi (dgLevel a 0) := Phi_strictMono (by linarith)
  rw [Phi_dgLevel ha, dgCDF_zero ha] at h2
  rw [Phi_neg]
  linarith

/-- **The central cell is longer than `a = 1 / σ`.** -/
theorem lt_dgMuStar {a : ℝ} (ha : 0 < a) : a < dgMuStar a := by
  rw [← dgStep_zero ha]
  exact lt_dgStep_aux ha 0

/-- **Each cell is longer than `a = 1 / σ`.** -/
theorem lt_dgStep {a : ℝ} (ha : 0 < a) (j : ℤ) : a < dgStep a j := by
  exact lt_dgStep_aux ha j

end DPLean
