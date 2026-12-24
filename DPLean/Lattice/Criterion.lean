import DPLean.DiscreteGaussian.Centre

/-!
# A curvature condition for the exact Gaussian-DP parameter of integer noise

**The setting.** The noise `X` is an integer. Its masses `p k` are positive, symmetric (`p (-k) = p k`), and have the sum `1`
(`IsSymmLatticeLaw p`). Let `s j = log p (j + 1) - 2 log p j + log p (j - 1)` be the second difference of the logarithm of the
masses (`latCurv p j`).

**Condition C** (`CurvatureMono p`): `s j ≤ s (j + 1)` for each integer `j ≥ 0`. In words: away from the centre, the second
difference does not decrease. Condition C and the finite sum of the masses imply that the law is log-concave (`latCurv_nonpos`).
So log-concavity is not a separate assumption.

Let `F` be the distribution function (`latCDF p`), let `g j = Φ⁻¹ (F j)` be the levels (`latLevel p`), and let
`d j = g j - g (j - 1)` be the lengths of the cells (`latStep p`). `latMeasure p` is the law of `X`, and `latShift p D` is the law of
`X + D`.

**The theorems**, for a law that satisfies condition C:

* `latStep_succ_lt`: `d (j + 1) < d j` for each `j ≥ 0`. The cells get strictly shorter away from the centre. The inequality is
  strict also when condition C holds with equalities.
* `indist_gdp_latShift_one_iff`, `symIndist_gdp_latShift_one_iff`: the pair `(X, X + 1)` satisfies `μ`-Gaussian differential privacy
  if and only if `μ ≥ latMuStar p = 2 Φ⁻¹ ((1 + p 0) / 2)`. The second theorem is for both directions of the pair.
* `indist_gdp_latShift_iff_latMuShift` (a natural number `D ≥ 1`), `symIndist_gdp_latShift_iff_latMuShift` (an integer `D ≠ 0`, both
  directions): the pair `(X, X + D)` satisfies `μ`-GDP if and only if `μ ≥ latMuShift p |D|`. Here
  `latMuShift p n = g ⌊n/2⌋ - g (⌊n/2⌋ - n)` is the length of the window of `n` cells around the centre. It is `2 g(r)` for
  `n = 2r + 1` (`latMuShift_odd`) and `g(r) + g(r - 1)` for `n = 2r` (`latMuShift_even`).
* `indist_gdp_latShift_iff`: the reduction to windows, for a positive symmetric law with log-concave masses, a shift `D ≥ 1` and
  `μ ≥ 0`. It does not need condition C.

**The instances:**

* The discrete Laplace law `p k ∝ exp (-ε |k|)`, `ε > 0` (`dlapMass ε`). It satisfies condition C (`curvatureMono_dlapMass`). Its exact
  parameter for a shift by `1` is `2 Φ⁻¹ (e^ε / (1 + e^ε))` (`symIndist_gdp_dlap_one_iff`).
* The discrete Gaussian law. Its second difference is constant (`latCurv_dgMass`), so it satisfies condition C
  (`curvatureMono_dgMass`).

**The proof.** Assume that a cell `j ≥ 0` has two neighbours that are at least as long. Compare the integers `j, j + 1, …` with a grid of
intervals of the equal length `d j`. For the logarithms of the normal masses of the grid the second difference strictly decreases
(`cellLogDiff_strictAntiOn`). For the logarithms of the masses of the integers it does not decrease, by condition C. So each interval of the grid has at most the mass
of its integer, and one interval has a smaller mass. But the total masses on the right side of the cell `j` are equal. This is a
contradiction.

**Limits.** One release, integer shifts, scalar noise. On paper the symmetric Skellam law (the difference of two independent Poisson
variables with the same mean) also satisfies condition C; the paper proof derives the necessary inequality for a ratio of Bessel
functions from known differential equations. This is not in the file. Condition C is sufficient. On paper it is not necessary. The lower
bound `n / σ < μ(n)` of the discrete Gaussian case uses one more property of that law; it has no general form here.

**Earlier work.** Awan and Ramasethu (JMLR 2024, arXiv 2308.08343) for the central testing bound and discrete canonical noise; Su, Su
and Wang (arXiv 2410.09296, Theorem A.7) for the trade-off function of the scalar discrete Gaussian pair (the reduction to windows for
a log-concave law needs a monotone-likelihood-ratio argument in addition); the discrete Gaussian case is `DPLean.DiscreteGaussian`.
For the discrete Laplace law the exact parameter follows directly from known results: Kairouz, Oh and Viswanath (arXiv 1311.0776,
Appendix C) reduce the mechanism to binary randomized response, and the exact Gaussian-DP parameter of binary randomized response is
known. This file gives a direct proof.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### The setting -/

/-- `p` is the mass function of a symmetric law on the integers that gives a positive mass to each integer. -/
structure IsSymmLatticeLaw (p : ℤ → ℝ) : Prop where
  /-- Each integer has a positive mass. -/
  pos : ∀ k, 0 < p k
  /-- The law is symmetric. -/
  neg : ∀ k, p (-k) = p k
  /-- The masses have the sum `1`. -/
  hasSum : HasSum p 1

/-- The second difference of the logarithm of the masses:
`s j = (log p (j + 1) - log p j) - (log p j - log p (j - 1))`. -/
noncomputable def latCurv (p : ℤ → ℝ) (j : ℤ) : ℝ :=
  Real.log (p (j + 1)) - 2 * Real.log (p j) + Real.log (p (j - 1))

/-- **Condition C**: away from the centre, the second difference of the logarithm of the masses does not decrease. -/
def CurvatureMono (p : ℤ → ℝ) : Prop := ∀ j : ℤ, 0 ≤ j → latCurv p j ≤ latCurv p (j + 1)

theorem CurvatureMono.le_add {p : ℤ → ℝ} (hC : CurvatureMono p) {j : ℤ} (hj : 0 ≤ j) (k : ℕ) :
    latCurv p j ≤ latCurv p (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hC (j + k) (by positivity)
    push_cast
    rw [← add_assoc]
    exact ih.trans h

theorem latCurv_neg {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : latCurv p (-j) = latCurv p j := by
  rw [latCurv, latCurv, show -j + 1 = -(j - 1) by ring, show -j - 1 = -(j + 1) by ring, hL.neg, hL.neg, hL.neg]
  ring

/-- **Condition C implies log-concavity.** If one second difference is positive, then the masses increase from some integer on,
and their sum is not finite. -/
theorem latCurv_nonpos {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) (j : ℤ) : latCurv p j ≤ 0 := by
  have key (m : ℕ) : latCurv p m ≤ 0 := by
    by_contra! hs
    -- the increments of `log p` increase at least linearly
    have hr (k : ℕ) : Real.log (p (m + k)) - Real.log (p (m + k - 1)) + latCurv p m ≤
        Real.log (p (m + k + 1)) - Real.log (p (m + k)) := by
      have h := hC.le_add (Int.natCast_nonneg m) k
      have h' : latCurv p (m + k) = Real.log (p (m + k + 1)) - 2 * Real.log (p (m + k))
        + Real.log (p (m + k - 1)) := rfl
      linarith
    have hlin (k : ℕ) : Real.log (p m) - Real.log (p (m - 1)) + (k + 1) * latCurv p m ≤
        Real.log (p (m + k + 1)) - Real.log (p (m + k)) := by
      induction k with
      | zero => simpa using hr 0
      | succ k ih =>
        have h := hr (k + 1)
        push_cast at h ⊢
        rw [show (m : ℤ) + (k + 1) - 1 = m + k by ring, show (m : ℤ) + (k + 1) = m + k + 1 by ring] at h
        rw [show (m : ℤ) + (k + 1) = m + k + 1 by ring]
        linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (-(Real.log (p m) - Real.log (p (m - 1))) / latCurv p m)
    rw [div_lt_iff₀ hs] at hK
    -- so the masses do not decrease from `m + K` on
    have hmono : Monotone fun n : ℕ => p (m + K + n) := by
      refine monotone_nat_of_le_succ fun n => ?_
      rw [← Real.log_le_log_iff (hL.pos _) (hL.pos _)]
      have h := hlin (K + n)
      have hn : 0 ≤ (n : ℝ) * latCurv p m := by positivity
      push_cast at h ⊢
      rw [← add_assoc (m : ℤ)] at h
      rw [← add_assoc]
      linarith
    have hlim : Tendsto (fun n : ℕ => p (m + K + n)) atTop (𝓝 0) :=
      (hL.hasSum.summable.comp_injective (i := fun n : ℕ => (m : ℤ) + K + n)
        (fun x y h => by simpa using h)).tendsto_atTop_zero
    exact absurd (hmono.ge_of_tendsto hlim 0) (not_le.2 (hL.pos _))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact key n
  · rw [latCurv_neg hL]; exact key n

/-! ### The distribution function, the levels and the cells -/

/-- The distribution function: the mass of the integers `k ≤ j`. -/
noncomputable def latCDF (p : ℤ → ℝ) (j : ℤ) : ℝ := ∑' k : ℤ, if k ≤ j then p k else 0

/-- The level `Φ⁻¹ (F j)` of the cut after `j`. -/
noncomputable def latLevel (p : ℤ → ℝ) (j : ℤ) : ℝ := probit (latCDF p j)

/-- The length of the cell of `j`. -/
noncomputable def latStep (p : ℤ → ℝ) (j : ℤ) : ℝ := latLevel p j - latLevel p (j - 1)

/-- The length of the central cell. Under condition C this is the exact Gaussian-DP parameter of the shift by `1`. -/
noncomputable def latMuStar (p : ℤ → ℝ) : ℝ := 2 * probit ((1 + p 0) / 2)

private theorem latCut_nonneg {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j k : ℤ) :
    0 ≤ if k ≤ j then p k else 0 := by
  split_ifs
  exacts [(hL.pos k).le, le_rfl]

private theorem latCut_le {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j k : ℤ) :
    (if k ≤ j then p k else 0) ≤ p k := by
  split_ifs
  exacts [le_rfl, (hL.pos k).le]

private theorem summable_latCut {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) :
    Summable fun k : ℤ => if k ≤ j then p k else 0 :=
  Summable.of_nonneg_of_le (latCut_nonneg hL j) (latCut_le hL j) hL.hasSum.summable

theorem latCDF_pos {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : 0 < latCDF p j := by
  refine (summable_latCut hL j).tsum_pos (latCut_nonneg hL j) j ?_
  simpa using hL.pos j

theorem latCDF_lt_one {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : latCDF p j < 1 := by
  rw [← hL.hasSum.tsum_eq]
  refine Summable.tsum_lt_tsum (i := j + 1) (latCut_le hL j) ?_ (summable_latCut hL j)
    hL.hasSum.summable
  simpa using hL.pos (j + 1)

theorem latCDF_sub {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : latCDF p j - latCDF p (j - 1) = p j := by
  unfold latCDF
  rw [← (summable_latCut hL j).tsum_sub (summable_latCut hL (j - 1)), tsum_eq_single j]
  · simp
  · intro k hk
    by_cases h : k ≤ j
    · rw [ite_eq_left h, ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right h, ite_eq_right (by omega), sub_self]

/-- The symmetry of the law. -/
theorem latCDF_neg {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : latCDF p (-1 - j) = 1 - latCDF p j := by
  have h1 : latCDF p (-1 - j) = ∑' k : ℤ, if j < k then p k else 0 := by
    unfold latCDF
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply, hL.neg]
    exact if_congr (by omega) rfl rfl
  have h2 : Summable fun k : ℤ => if j < k then p k else 0 := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hL.hasSum.summable <;>
    · have := (hL.pos k).le
      split_ifs <;> simp [this]
  rw [h1, eq_sub_iff_add_eq, latCDF, ← h2.tsum_add (summable_latCut hL j),
    ← hL.hasSum.tsum_eq]
  refine tsum_congr fun k => ?_
  by_cases h : k ≤ j
  · rw [ite_eq_left h, ite_eq_right (by omega), zero_add]
  · rw [ite_eq_right h, ite_eq_left (by omega), add_zero]

theorem latCDF_zero {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) : latCDF p 0 = (1 + p 0) / 2 := by
  have h1 := latCDF_neg hL 0
  have h2 := latCDF_sub hL 0
  rw [show (-1 : ℤ) - 0 = 0 - 1 by norm_num] at h1
  linarith

theorem Phi_latLevel {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : Phi (latLevel p j) = latCDF p j := by
  exact Phi_probit (latCDF_pos hL j) (latCDF_lt_one hL j)

theorem latLevel_strictMono {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) : StrictMono (latLevel p) := by
  refine strictMono_int_of_lt_succ fun j => ?_
  rw [← Phi_strictMono.lt_iff_lt, Phi_latLevel hL, Phi_latLevel hL]
  have h1 := latCDF_sub hL (j + 1)
  have h2 := hL.pos (j + 1)
  rw [add_sub_cancel_right] at h1
  linarith

theorem latLevel_neg {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : latLevel p (-1 - j) = -latLevel p j := by
  apply Phi_strictMono.injective
  rw [Phi_neg, Phi_latLevel hL, Phi_latLevel hL, latCDF_neg hL]

/-- The normal law gives the mass of `j` to the cell of `j`. -/
theorem Phi_latLevel_sub {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) :
    Phi (latLevel p j) - Phi (latLevel p (j - 1)) = p j := by
  rw [Phi_latLevel hL, Phi_latLevel hL, latCDF_sub hL]

theorem latStep_pos {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : 0 < latStep p j := by
  exact sub_pos.2 (latLevel_strictMono hL (by omega))

/-- The cells are symmetric about the centre. -/
theorem latStep_neg {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) : latStep p (-j) = latStep p j := by
  have h1 := latLevel_neg hL (j - 1)
  have h2 := latLevel_neg hL j
  rw [show -1 - (j - 1) = -j by ring] at h1
  rw [show -1 - j = -j - 1 by ring] at h2
  rw [latStep, latStep, h1, h2]
  ring

theorem latStep_zero {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) : latStep p 0 = latMuStar p := by
  have h := latLevel_neg hL 0
  rw [show (-1 : ℤ) - 0 = 0 - 1 by norm_num] at h
  rw [latStep, h, latMuStar, ← latCDF_zero hL, ← latLevel]
  ring

theorem latMuStar_pos {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) : 0 < latMuStar p :=
  latStep_zero hL ▸ latStep_pos hL 0

/-- The distance between two cuts is the sum of the lengths of the cells between them. -/
theorem latLevel_sub_eq_sum {p : ℤ → ℝ} (j : ℤ) (D : ℕ) :
    latLevel p j - latLevel p (j - D) = ∑ i ∈ Finset.range D, latStep p (j - i) := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, latStep]
    push_cast
    rw [← sub_sub j (n : ℤ) 1]
    ring

/-! ### The laws of `X` and `X + D`, and the reduction to windows -/

/-- The law with the masses `p` as a measure on the integers. -/
noncomputable def latMeasure (p : ℤ → ℝ) :
    Measure ℤ := Measure.sum fun k : ℤ => ENNReal.ofReal (p k) • Measure.dirac k

/-- The law of `X + D`, where `X` has the law `latMeasure p`. -/
noncomputable def latShift (p : ℤ → ℝ) (D : ℤ) : Measure ℤ := (latMeasure p).map fun x => x + D

private theorem summable_latMass {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) : Summable p := hL.hasSum.summable

/-- The probability of a set is the sum of the masses of its elements. -/
theorem latMeasure_apply {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (S : Set ℤ) :
    latMeasure p S = ENNReal.ofReal (∑' k, S.indicator p k) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => indicator_nonneg (fun k _ => (hL.pos k).le) i)
    ((summable_latMass hL).indicator S), latMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  refine tsum_congr fun k => ?_
  by_cases hk : k ∈ S <;> simp [hk]

/-- The same for the shifted law: the mass of `k` is `p (k - D)`. -/
theorem latShift_apply {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (D : ℤ) (S : Set ℤ) :
    latShift p D S = ENNReal.ofReal (∑' k, S.indicator (fun k => p (k - D)) k) := by
  rw [latShift, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    latMeasure_apply hL, ← (Equiv.addRight D).tsum_eq (S.indicator fun k => p (k - D))]
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : k + D ∈ S <;> simp [indicator, hk]

/-- The law is even. -/
private theorem latMeasure_map_neg {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) :
    (latMeasure p).map (fun x => -x) = latMeasure p := by
  ext S hS
  rw [Measure.map_apply (measurable_of_countable _) hS, latMeasure_apply hL, latMeasure_apply hL,
    ← (Equiv.neg ℤ).tsum_eq (S.indicator p)]
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : -k ∈ S <;> simp [indicator, hk, hL.neg]

private theorem one_sub_latCDF {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) :
    1 - latCDF p j = Phi (-latLevel p j) := by
  rw [Phi_neg, Phi_latLevel hL]

theorem latMeasure_singleton {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (k : ℤ) :
    latMeasure p {k} = ENNReal.ofReal (p k) := by
  have h : ∑' i, ({k} : Set ℤ).indicator p i = ({k} : Set ℤ).indicator p k :=
    tsum_eq_single k fun b hb => indicator_of_notMem (by simpa using hb) _
  rw [latMeasure_apply hL, h, indicator_of_mem (mem_singleton k)]

theorem isProbabilityMeasure_latMeasure {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) :
    IsProbabilityMeasure (latMeasure p) := by
  refine ⟨?_⟩
  rw [latMeasure_apply hL, indicator_univ, hL.hasSum.tsum_eq, ENNReal.ofReal_one]

theorem isProbabilityMeasure_latShift {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (D : ℤ) :
    IsProbabilityMeasure (latShift p D) := by
  have := isProbabilityMeasure_latMeasure hL
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 this

theorem latMeasure_Iic {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) :
    latMeasure p (Set.Iic j) = ENNReal.ofReal (latCDF p j) := by
  rw [latMeasure_apply hL, latCDF]
  simp only [indicator, mem_Iic]

theorem latMeasure_Ioi {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) :
    latMeasure p (Set.Ioi j) = ENNReal.ofReal (1 - latCDF p j) := by
  have := isProbabilityMeasure_latMeasure hL
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, latMeasure_Iic hL,
    ENNReal.ofReal_sub _ (latCDF_pos hL j).le, ENNReal.ofReal_one]

theorem latShift_Ioi {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (D j : ℤ) :
    latShift p D (Set.Ioi j) = ENNReal.ofReal (1 - latCDF p (j - D)) := by
  have h : (fun x : ℤ => x + D) ⁻¹' Ioi j = Ioi (j - D) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    omega
  rw [latShift, Measure.map_apply (measurable_of_countable _) measurableSet_Ioi, h, latMeasure_Ioi hL]

/-- The mirror image `x ↦ D - x` exchanges the two laws of the pair. -/
theorem latMeasure_map_sub {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (D : ℤ) :
    (latMeasure p).map (fun x => D - x) = latShift p D ∧ (latShift p D).map (fun x => D - x) = latMeasure p := by
  have h1 : (latMeasure p).map (fun x => D - x) = latShift p D := by
    have h : (fun x : ℤ => D - x) = (fun x => x + D) ∘ fun x => -x := by
      funext x
      simp only [Function.comp_apply]
      ring
    rw [h, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      latMeasure_map_neg hL, latShift]
  refine ⟨h1, ?_⟩
  rw [← h1, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have h : ((fun x : ℤ => D - x) ∘ fun x => D - x) = id := by
    funext x
    simp
  rw [h, Measure.map_id]

/-- The sum of the masses above `j`. -/
private theorem tsum_Ioi {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) :
    ∑' k, (Ioi j).indicator p k = 1 - latCDF p j := by
  have h := latMeasure_Ioi hL j
  rw [latMeasure_apply hL] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun i => indicator_nonneg (fun k _ => (hL.pos k).le) i)
    (sub_nonneg.2 (latCDF_lt_one hL j).le)).1 h

private theorem tsum_shift_Ioi {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (D j : ℤ) :
    ∑' k, (Ioi j).indicator (fun k => p (k - D)) k = 1 - latCDF p (j - D) := by
  have h := latShift_Ioi hL D j
  rw [latShift_apply hL] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun i => indicator_nonneg (fun k _ => (hL.pos (k - D)).le) i)
    (sub_nonneg.2 (latCDF_lt_one hL (j - D)).le)).1 h

/-- **The likelihood ratio `p (k - D) / p k` is monotone in `k`**, for a log-concave law (without division). -/
private theorem latRatio_mono {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hv : ∀ j, latCurv p j ≤ 0) (D : ℕ)
    {j k : ℤ} (hjk : j ≤ k) : p (j - D) * p k ≤ p (k - D) * p j := by
  -- the increments of `log p` decrease
  have hr : Antitone fun i : ℤ => Real.log (p (i + 1)) - Real.log (p i) := by
    refine antitone_int_of_succ_le fun i => ?_
    have := hv (i + 1)
    rw [latCurv, add_sub_cancel_right] at this
    linarith
  have hm : Monotone fun i : ℤ => Real.log (p (i - D)) - Real.log (p i) := by
    refine monotone_int_of_le_succ fun i => ?_
    have := hr (show i - D ≤ i by omega)
    simp only at this
    rw [show i - (D : ℤ) + 1 = i + 1 - D by ring] at this
    linarith
  have h := hm hjk
  simp only at h
  rw [← Real.log_le_log_iff (mul_pos (hL.pos _) (hL.pos _)) (mul_pos (hL.pos _) (hL.pos _)),
    Real.log_mul (hL.pos _).ne' (hL.pos _).ne', Real.log_mul (hL.pos _).ne' (hL.pos _).ne']
  linarith

/-- **Neyman-Pearson for the pair**: with the slope `c` equal to the likelihood ratio at `j`, the test `Ioi j` has the largest
value of `Q S - c * P S`. -/
private theorem line_bound {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hv : ∀ j, latCurv p j ≤ 0) {D : ℕ}
    (S : Set ℤ) (j : ℤ) :
    ∑' k, S.indicator (fun k => p (k - D)) k
        - (p (j - D) / p j) * ∑' k, S.indicator p k
      ≤ (1 - latCDF p (j - D))
        - (p (j - D) / p j) * (1 - latCDF p j) := by
  set c := (p (j - D) / p j) with hc
  have hp := summable_latMass hL
  have hq : Summable fun k : ℤ => p (k - D) := (Equiv.subRight (D : ℤ)).summable_iff.2 hp
  rw [← tsum_Ioi hL j, ← tsum_shift_Ioi hL D j]
  have hsum : ∀ T : Set ℤ, HasSum
      (fun k => T.indicator (fun k => p (k - D)) k - c * T.indicator p k)
      (∑' k, T.indicator (fun k => p (k - D)) k - c * ∑' k, T.indicator p k) :=
    fun T => (hq.indicator T).hasSum.sub ((hp.indicator T).hasSum.mul_left c)
  refine hasSum_le (fun k => ?_) (hsum S) (hsum (Ioi j))
  by_cases hkj : j < k
  · -- above `j` the ratio is at least `c`
    have h1 : c * p k ≤ p (k - D) := by
      rw [hc, div_mul_eq_mul_div, div_le_iff₀ (hL.pos j)]
      exact latRatio_mono hL hv D hkj.le
    by_cases hk : k ∈ S <;> simp [indicator, hk, hkj, h1]
  · -- at `j` and below `j` the ratio is at most `c`
    have h1 : p (k - D) ≤ c * p k := by
      rw [hc, div_mul_eq_mul_div, le_div_iff₀ (hL.pos j)]
      exact latRatio_mono hL hv D (not_lt.1 hkj)
    by_cases hk : k ∈ S <;> simp [indicator, hk, hkj, h1]

/-- Each `x` in `(0, 1)` is between two adjacent knots `1 - F j` and `1 - F (j - 1)`. -/
private theorem exists_knot {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ j : ℤ, 1 - latCDF p j ≤ x ∧ x ≤ 1 - latCDF p (j - 1) := by
  have := isProbabilityMeasure_latMeasure hL
  have hmono : ∀ i j : ℤ, i ≤ j → latCDF p i ≤ latCDF p j := fun i j hij => by
    rw [← Phi_latLevel hL, ← Phi_latLevel hL]
    exact Phi_strictMono.monotone ((latLevel_strictMono hL).monotone hij)
  have htop : ∃ j : ℤ, 1 - latCDF p j ≤ x := by
    have h := tendsto_measure_Iic_atTop (latMeasure p)
    rw [measure_univ] at h
    have h1 : ENNReal.ofReal (1 - x) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      linarith
    obtain ⟨j, hj⟩ := (h.eventually (lt_mem_nhds h1)).exists
    rw [latMeasure_Iic hL, ENNReal.ofReal_lt_ofReal_iff (latCDF_pos hL j)] at hj
    exact ⟨j, by linarith⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x < 1 - latCDF p m := by
    -- the mirror image of a cut near `1`
    have h := tendsto_measure_Iic_atTop (latMeasure p)
    rw [measure_univ] at h
    have h1 : ENNReal.ofReal x < 1 := by rwa [ENNReal.ofReal_lt_one]
    obtain ⟨j, hj⟩ := (h.eventually (lt_mem_nhds h1)).exists
    rw [latMeasure_Iic hL, ENNReal.ofReal_lt_ofReal_iff (latCDF_pos hL j)] at hj
    exact ⟨-1 - j, by rw [latCDF_neg hL]; linarith⟩
  obtain ⟨j, hj, hmin⟩ := Int.exists_least_of_bdd (P := fun j => 1 - latCDF p j ≤ x)
    ⟨m, fun z hz => by
      by_contra hlt
      have := hmono z m (not_le.1 hlt).le
      linarith⟩ htop
  refine ⟨j, hj, ?_⟩
  by_contra hlt
  have := hmin (j - 1) (not_le.1 hlt).le
  omega

/-- The real form of the direction `⇐` of the reduction: the point `(P S, Q S)` is below the Gaussian curve. -/
private theorem tsum_shift_le_Phi {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p)
    (hv : ∀ j, latCurv p j ≤ 0) (hμ : 0 ≤ μ) {D : ℕ}
    
    (h : ∀ j : ℤ, latLevel p j - latLevel p (j - D) ≤ μ) (S : Set ℤ)
    (hx0 : 0 < ∑' k, S.indicator p k) (hx1 : ∑' k, S.indicator p k < 1) :
    ∑' k, S.indicator (fun k => p (k - D)) k
      ≤ Phi (probit (∑' k, S.indicator p k) + μ) := by
  obtain ⟨j, hj1, hj2⟩ := exists_knot hL hx0 hx1
  have hline := line_bound hL hv (D := D) S j
  have hratio : p (j - D) = p (j - D) / p j * p j := (div_mul_cancel₀ _ (hL.pos j).ne').symm
  set x := ∑' k, S.indicator p k
  set c := (p (j - D) / p j)
  have hp := hL.pos j
  have hF := latCDF_sub hL j
  have hFD := latCDF_sub hL (j - D)
  -- the curve is above each knot
  have hknot : ∀ i : ℤ, 1 - latCDF p (i - D) ≤ Phi (probit (1 - latCDF p i) + μ) := fun i => by
    rw [one_sub_latCDF hL, one_sub_latCDF hL, probit_Phi]
    refine Phi_strictMono.monotone ?_
    linarith [h i]
  have hmem : ∀ i : ℤ, 1 - latCDF p i ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨by linarith [latCDF_lt_one hL i], by linarith [latCDF_pos hL i]⟩
  -- `x` is the convex combination of the two knots with the weight `t`
  set t := (x - (1 - latCDF p j)) / p j with ht
  have htp : t * p j = x - (1 - latCDF p j) := div_mul_cancel₀ _ hp.ne'
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht1 : t ≤ 1 := (div_le_one hp).2 (by linarith)
  have hconc := (concaveOn_Phi_probit_add hμ).2 (hmem j) (hmem (j - 1))
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul] at hconc
  have hcomb : (1 - t) * (1 - latCDF p j) + t * (1 - latCDF p (j - 1)) = x := by
    linear_combination htp + t * hF
  rw [hcomb] at hconc
  have hk1 := mul_le_mul_of_nonneg_left (hknot j) (sub_nonneg.2 ht1)
  have hk2 := mul_le_mul_of_nonneg_left (hknot (j - 1)) ht0
  have hj' : j - 1 - (D : ℤ) = j - D - 1 := by ring
  rw [hj'] at hk2
  -- the line through the two knots has the slope `c`
  have hval : (1 - t) * (1 - latCDF p (j - D)) + t * (1 - latCDF p (j - D - 1))
      = (1 - latCDF p (j - D)) + c * (x - (1 - latCDF p j)) := by
    linear_combination t * hFD + t * hratio + c * htp
  linarith

/-- **The reduction**, for a log-concave law. The pair `(X, X + D)` satisfies `μ`-GDP if and only if each window of `D` cells has a length of at most `μ`. -/
theorem indist_gdp_latShift_iff {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p) (hv : ∀ j, latCurv p j ≤ 0)
    (hμ : 0 ≤ μ) {D : ℕ} (_hD : 1 ≤ D) :
    Indist (Curve.gdp μ) (latMeasure p) (latShift p D) ↔ ∀ j : ℤ, latLevel p j - latLevel p (j - D) ≤ μ := by
  constructor
  · -- the test "the output is larger than `j`"
    intro h j
    have h1 := h (measurableSet_Ioi (a := j))
    rw [latShift_Ioi hL, latMeasure_Ioi hL, one_sub_latCDF hL, one_sub_latCDF hL, ofReal_Phi,
      ofReal_Phi, Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff] at h1
    linarith
  · intro h S _
    have := isProbabilityMeasure_latMeasure hL
    have := isProbabilityMeasure_latShift hL D
    -- the two trivial cases
    rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp
    rcases eq_or_ne (latMeasure p S) 1 with h1 | h1
    · rw [h1, Curve.gdp_apply_one]
      exact prob_le_one
    -- the probability of `S` is in `(0, 1)`
    set x : ℝ := ∑' k, S.indicator p k with hx
    have hP : latMeasure p S = ENNReal.ofReal x := latMeasure_apply hL S
    have hx0 : 0 < x := by
      refine ((summable_latMass hL).indicator S).tsum_pos
        (fun i => indicator_nonneg (fun k _ => (hL.pos k).le) i) k ?_
      rw [indicator_of_mem hk]
      exact hL.pos k
    have hx1 : x < 1 := by
      have h2 : latMeasure p S < 1 := lt_of_le_of_ne prob_le_one h1
      rwa [hP, ENNReal.ofReal_lt_one] at h2
    have h2 := tsum_shift_le_Phi hL hv hμ h S hx0 hx1
    rw [hP, latShift_apply hL, ← Phi_probit hx0 hx1, ofReal_Phi, Curve.gdp_stdNormalCDF,
      ← ofReal_Phi]
    exact ENNReal.ofReal_le_ofReal h2

/-- The reversed pair has the same condition. -/
theorem indist_gdp_latShift_iff' {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p) (hv : ∀ j, latCurv p j ≤ 0)
    (hμ : 0 ≤ μ) {D : ℕ} (hD : 1 ≤ D) :
    Indist (Curve.gdp μ) (latShift p D) (latMeasure p) ↔ ∀ j : ℤ, latLevel p j - latLevel p (j - D) ≤ μ := by
  rw [← indist_gdp_latShift_iff hL hv hμ hD]
  obtain ⟨h1, h2⟩ := latMeasure_map_sub hL (D : ℤ)
  constructor
  · intro h
    have h3 := h.map (measurable_of_countable fun x : ℤ => (D : ℤ) - x)
    rwa [h1, h2] at h3
  · intro h
    have h3 := h.map (measurable_of_countable fun x : ℤ => (D : ℤ) - x)
    rwa [h1, h2] at h3

/-- The test "the output is positive" shows that the shift by `1` does not satisfy `μ`-GDP for `μ < latMuStar p`. -/
theorem not_indist_gdp_latShift_one {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p) (hμ : μ < latMuStar p) :
    ¬ Indist (Curve.gdp μ) (latMeasure p) (latShift p 1) := by
  intro h
  have h1 := h (measurableSet_Ioi (a := (0 : ℤ)))
  have h2 : latLevel p (0 - 1) = -latLevel p 0 := by
    rw [← latLevel_neg hL 0]
    norm_num
  have h3 : latMuStar p = 2 * latLevel p 0 := by rw [latMuStar, latLevel, latCDF_zero hL]
  rw [latShift_Ioi hL, latMeasure_Ioi hL, one_sub_latCDF hL, one_sub_latCDF hL, ofReal_Phi,
    ofReal_Phi, Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff, h2] at h1
  linarith

/-! ### The cells get shorter away from the centre -/

/-- The centre of a cell with `j ≥ 0` is not negative. -/
private lemma latLevel_add_nonneg {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) {j : ℤ} (hj : 0 ≤ j) :
    0 ≤ latLevel p j + latLevel p (j - 1) := by
  have h1 := (latLevel_strictMono hL).monotone hj
  have h2 := (latLevel_strictMono hL).monotone (show (-1 - 0 : ℤ) ≤ j - 1 by omega)
  rw [latLevel_neg hL] at h2
  linarith

/-- A cell with `j ≥ 0` cannot have two neighbours that are at least as long. The proof compares the cells `j, j + 1, …` with the
grid of intervals of the equal length `latStep p j` that starts with the cell of `j`. -/
private lemma false_of_neighbours {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) {j : ℤ}
    (hj : 0 ≤ j)
    
    (h1 : latStep p j ≤ latStep p (j + 1)) (h2 : latStep p j ≤ latStep p (j - 1)) : False := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = latStep p j := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (latLevel p j + latLevel p (j - 1)) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ latStep_pos hL j
  have hc0 : 0 ≤ c := by have := latLevel_add_nonneg hL hj; linarith
  have hδ' : δ = latLevel p j - latLevel p (j - 1) := hδ
  have hr : c + δ / 2 = latLevel p j := by linarith
  have hl : c - δ / 2 = latLevel p (j - 1) := by linarith
  rw [← hδ] at h1 h2
  simp only [latStep, add_sub_cancel_right] at h1 h2
  -- the masses of the three central intervals
  have m0 : cellMass c δ = p j := by rw [cellMass, hr, hl, Phi_latLevel_sub hL]
  have m1 : cellMass (c + δ) δ ≤ p (j + 1) := by
    rw [cellMass, ← Phi_latLevel_sub hL (j + 1), add_sub_cancel_right,
      show c + δ - δ / 2 = latLevel p j by linarith]
    have := Phi_strictMono.monotone (show c + δ + δ / 2 ≤ latLevel p (j + 1) by linarith)
    linarith
  have m2 : cellMass (c - δ) δ ≤ p (j - 1) := by
    rw [cellMass, ← Phi_latLevel_sub hL (j - 1), show c - δ + δ / 2 = latLevel p (j - 1) by linarith]
    have := Phi_strictMono.monotone (show latLevel p (j - 1 - 1) ≤ c - δ - δ / 2 by linarith)
    linarith
  have hS0 : cellLogDiff δ c ≤ latCurv p j := by
    have l1 := Real.log_le_log (cellMass_pos _ hδ0) m1
    have l2 := Real.log_le_log (cellMass_pos _ hδ0) m2
    rw [cellLogDiff, m0, latCurv]
    linarith
  -- the difference of the logarithms of the masses
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ k, e k =
      Real.log (cellMass (c + k * δ) δ) - Real.log (p (j + k)) := ⟨_, fun _ => rfl⟩
  have e0 : e 0 = 0 := by simp [he, m0]
  have e1 : e 1 ≤ 0 := by
    have l1 := Real.log_le_log (cellMass_pos _ hδ0) m1
    simp only [he, Nat.cast_one, one_mul]
    linarith
  have hdiff (k : ℕ) : e (k + 2) - e (k + 1) < e (k + 1) - e k := by
    have hS : cellLogDiff δ (c + (k + 1) * δ) < cellLogDiff δ c :=
      cellLogDiff_strictAntiOn hδ0 (mem_Ici.2 hc0) (mem_Ici.2 (by positivity))
        (by have : 0 < ((k : ℝ) + 1) * δ := by positivity
            linarith)
    have hp := hC.le_add hj (k + 1)
    have i1 : j + ((k : ℤ) + 1) + 1 = j + (k + 2) := by ring
    have i2 : j + ((k : ℤ) + 1) - 1 = j + k := by ring
    have r1 : c + ((k : ℝ) + 1) * δ + δ = c + (k + 2) * δ := by ring
    have r2 : c + ((k : ℝ) + 1) * δ - δ = c + k * δ := by ring
    push_cast at hp
    simp only [latCurv] at hp hS0
    rw [i1, i2] at hp
    rw [cellLogDiff, r1, r2] at hS
    simp only [he]
    push_cast
    linarith
  have hstep (k : ℕ) : e (k + 1) - e k ≤ 0 := by
    induction k with
    | zero => rw [zero_add, e0]; linarith
    | succ k ih => exact (hdiff k).le.trans ih
  have hneg (k : ℕ) : e k ≤ 0 := by
    induction k with
    | zero => exact e0.le
    | succ k ih => linarith [hstep k]
  have hm (k : ℕ) : cellMass (c + k * δ) δ ≤ p (j + k) := by
    have := hneg k
    rw [he] at this
    exact (Real.log_le_log_iff (cellMass_pos _ hδ0) (hL.pos _)).1 (by linarith)
  have hm2 : cellMass (c + 2 * δ) δ < p (j + 2) := by
    have h3 : e 2 < 0 := by have := hdiff 0; simp only [zero_add] at this; linarith
    rw [he] at h3
    push_cast at h3
    exact (Real.log_lt_log_iff (cellMass_pos _ hδ0) (hL.pos _)).1 (by linarith)
  -- the sums of the masses, with a fixed gap from the interval `j + 2`
  have hsum (n : ℕ) : Phi (latLevel p j + (n + 2 : ℕ) * δ) + (p (j + 2) - cellMass (c + 2 * δ) δ) ≤
      Phi (latLevel p (j + (n + 2 : ℕ))) := by
    have tel (k : ℕ) : Phi (latLevel p j + (k + 1 : ℕ) * δ) - Phi (latLevel p j + k * δ) =
        cellMass (c + (k + 1 : ℕ) * δ) δ := by
      rw [cellMass]
      congr 2 <;> push_cast <;> linarith
    have telp (k : ℕ) : Phi (latLevel p (j + (k + 1 : ℕ))) - Phi (latLevel p (j + k)) =
        p (j + (k + 1 : ℕ)) := by
      rw [← Phi_latLevel_sub hL]
      congr 3
      push_cast
      ring
    induction n with
    | zero =>
      have t1 := tel 0
      have t2 := tel 1
      have p1 := telp 0
      have p2 := telp 1
      have q1 := hm 1
      norm_num at t1 t2 p1 p2 q1 ⊢
      linarith
    | succ n ih =>
      have t := tel (n + 2)
      have t2 := telp (n + 2)
      have q := hm (n + 2 + 1)
      rw [show n + 1 + 2 = n + 2 + 1 by ring]
      linarith
  -- the left side tends to `1 + gap`
  have hlim : Tendsto (fun n : ℕ => Phi (latLevel p j + (n + 2 : ℕ) * δ)) atTop (𝓝 1) := by
    refine tendsto_Phi_atTop.comp (tendsto_atTop_add_const_left _ _ (Tendsto.atTop_mul_const hδ0 ?_))
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have := le_of_tendsto (hlim.add_const (p (j + 2) - cellMass (c + 2 * δ) δ))
    (Eventually.of_forall fun n => (hsum n).trans (Phi_lt_one _).le)
  linarith

/-- **The cells get strictly shorter away from the centre**, under condition C. -/
theorem latStep_succ_lt {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) {j : ℤ} (hj : 0 ≤ j) :
    latStep p (j + 1) < latStep p j := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  clear hj
  induction n with
  | zero =>
    by_contra! h
    refine false_of_neighbours hL hC le_rfl h ?_
    have := latStep_neg hL 1
    simp only [Nat.cast_zero, zero_add, zero_sub] at h ⊢
    rwa [this]
  | succ n ih =>
    by_contra! h
    refine false_of_neighbours hL hC (by positivity) h ?_
    push_cast
    rw [add_sub_cancel_right]
    exact ih.le

/-- The central cell is the longest cell. -/
theorem latStep_le_latMuStar {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) (j : ℤ) :
    latStep p j ≤ latMuStar p := by
  have key (n : ℕ) : latStep p n ≤ latMuStar p := by
    induction n with
    | zero => exact (latStep_zero hL).le
    | succ n ih =>
      push_cast
      exact (latStep_succ_lt hL hC (Int.natCast_nonneg n)).le.trans ih
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact key n
  · rw [latStep_neg hL]; exact key n

/-- Only the central cell has the largest length. -/
theorem latStep_lt_latMuStar {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) {j : ℤ} (hj : j ≠ 0) :
    latStep p j < latMuStar p := by
  have key (n : ℕ) (hn : n ≠ 0) : latStep p n < latMuStar p := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    push_cast
    exact (latStep_succ_lt hL hC (Int.natCast_nonneg m)).trans_le (latStep_le_latMuStar hL hC m)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact key n (by simpa using hj)
  · rw [latStep_neg hL]; exact key n (by simpa using hj)

/-- A window of `D` cells has a length of at most `D μ*`. -/
theorem latLevel_sub_le {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) (j : ℤ) (D : ℕ) :
    latLevel p j - latLevel p (j - D) ≤ D * latMuStar p := by
  rw [latLevel_sub_eq_sum]
  calc ∑ i ∈ Finset.range D, latStep p (j - i) ≤ ∑ _i ∈ Finset.range D, latMuStar p :=
        Finset.sum_le_sum fun i _ => latStep_le_latMuStar hL hC _
    _ = D * latMuStar p := by simp

/-! ### The exact parameters -/

/-- **The exact Gaussian-DP parameter for a shift by `1`.** The number `μ` can have any sign. -/
theorem indist_gdp_latShift_one_iff {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) :
    Indist (Curve.gdp μ) (latMeasure p) (latShift p 1) ↔ latMuStar p ≤ μ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hlt
    exact not_indist_gdp_latShift_one hL hlt h
  · have := (indist_gdp_latShift_iff (D := 1) hL (latCurv_nonpos hL hC) ((latMuStar_pos hL).le.trans h) le_rfl).2
      fun j => (latLevel_sub_le hL hC j 1).trans (by simpa using h)
    simpa using this

/-- **The exact Gaussian-DP parameter for a shift by `1`, both directions of the pair.** -/
theorem symIndist_gdp_latShift_one_iff {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) :
    SymIndist (Curve.gdp μ) (latMeasure p) (latShift p 1) ↔ latMuStar p ≤ μ := by
  refine ⟨fun h => (indist_gdp_latShift_one_iff hL hC).1 h.1,
    fun h => ⟨(indist_gdp_latShift_one_iff hL hC).2 h, ?_⟩⟩
  have := (indist_gdp_latShift_iff' (D := 1) hL (latCurv_nonpos hL hC) ((latMuStar_pos hL).le.trans h) le_rfl).2
    fun j => (latLevel_sub_le hL hC j 1).trans (by simpa using h)
  simpa using this

/-- The total length of the window of `D` cells around the centre: `g(⌊D/2⌋) − g(⌊D/2⌋ − D)`. -/
noncomputable def latMuShift (p : ℤ → ℝ) (D : ℕ) :
    ℝ := latLevel p ((D / 2 : ℕ) : ℤ) - latLevel p (((D / 2 : ℕ) : ℤ) - (D : ℤ))

/-- A shift by `1`: the central cell. -/
theorem latMuShift_one {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) : latMuShift p 1 = latMuStar p := by
  simp [latMuShift, ← latStep_zero hL, latStep]

/-- An odd shift. -/
theorem latMuShift_odd {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (r : ℕ) :
    latMuShift p (2 * r + 1) = 2 * latLevel p (r : ℤ) := by
  have h1 : (2 * r + 1) / 2 = r := by omega
  have h2 : (r : ℤ) - ((2 * r + 1 : ℕ) : ℤ) = -1 - r := by push_cast; ring
  rw [latMuShift, h1, h2, latLevel_neg hL]
  ring

/-- An even shift. -/
theorem latMuShift_even {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (r : ℕ) :
    latMuShift p (2 * r) = latLevel p (r : ℤ) + latLevel p ((r : ℤ) - 1) := by
  have h1 : 2 * r / 2 = r := by omega
  have h2 : (r : ℤ) - ((2 * r : ℕ) : ℤ) = -1 - ((r : ℤ) - 1) := by push_cast; ring
  rw [latMuShift, h1, h2, latLevel_neg hL]
  ring

/-- A cell that is farther from the centre is not longer. -/
private lemma latStep_le_of_natAbs_le {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p)
    (hC : CurvatureMono p) {x y : ℤ} (h : x.natAbs ≤ y.natAbs) :
    latStep p y ≤ latStep p x := by
  have anti : Antitone fun n : ℕ => latStep p n := antitone_nat_of_succ_le fun n => by
    push_cast
    exact (latStep_succ_lt hL hC (Int.natCast_nonneg n)).le
  have abs (z : ℤ) : latStep p z = latStep p (z.natAbs : ℤ) := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · simp
    · rw [latStep_neg hL]; simp
  rw [abs x, abs y]
  exact anti h

/-- **The window around the centre is the longest window.** -/
theorem latLevel_sub_le_latMuShift {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) (j : ℤ)
    (D : ℕ) :
    latLevel p j - latLevel p (j - D) ≤ latMuShift p D := by
  obtain ⟨c, hc⟩ : ∃ c, c = D / 2 := ⟨_, rfl⟩
  rw [latMuShift, ← hc]
  -- to the right of the centre the windows get shorter
  have up (n : ℕ) : latLevel p ((c : ℤ) + n) - latLevel p ((c : ℤ) + n - D) ≤
      latLevel p (c : ℤ) - latLevel p ((c : ℤ) - D) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := latStep_le_of_natAbs_le hL hC (x := (c : ℤ) + n + 1 - D) (y := (c : ℤ) + n + 1) (by omega)
      rw [latStep, latStep, add_sub_cancel_right,
        show (c : ℤ) + n + 1 - D - 1 = c + n - D by ring] at h
      push_cast
      rw [← add_assoc]
      linarith
  -- to the left of the centre the windows get shorter
  have down (n : ℕ) : latLevel p ((c : ℤ) - n) - latLevel p ((c : ℤ) - n - D) ≤
      latLevel p (c : ℤ) - latLevel p ((c : ℤ) - D) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := latStep_le_of_natAbs_le hL hC (x := (c : ℤ) - n) (y := (c : ℤ) - n - D) (by omega)
      rw [latStep, latStep, show (c : ℤ) - n - D - 1 = c - n - 1 - D by ring] at h
      push_cast
      rw [← sub_sub]
      linarith
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (j - c)
  · rw [show j = (c : ℤ) + n by omega]; exact up n
  · rw [show j = (c : ℤ) - n by omega]; exact down n

/-- For `D ≥ 2` the exact parameter is smaller than `D` times the parameter of a shift by `1`. -/
theorem latMuShift_lt_mul {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (hC : CurvatureMono p) {D : ℕ} (hD : 2 ≤ D) :
    latMuShift p D < (D : ℝ) * latMuStar p := by
  rw [latMuShift, latLevel_sub_eq_sum]
  calc _ < ∑ _i ∈ Finset.range D, latMuStar p :=
        Finset.sum_lt_sum (fun i _ => latStep_le_latMuStar hL hC _)
          ⟨0, Finset.mem_range.2 (by omega), latStep_lt_latMuStar hL hC (by omega)⟩
    _ = (D : ℝ) * latMuStar p := by simp

/-- The exact parameter increases with the shift. -/
theorem latMuShift_strictMono {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) : StrictMono (latMuShift p) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [latMuShift_even hL, latMuShift_odd hL]
    linarith [latLevel_strictMono hL (show (r : ℤ) - 1 < r by omega)]
  · rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, latMuShift_even hL, latMuShift_odd hL]
    push_cast
    rw [add_sub_cancel_right]
    linarith [latLevel_strictMono hL (show (r : ℤ) < r + 1 by omega)]

theorem latMuShift_pos {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) {D : ℕ} (hD : 1 ≤ D) : 0 < latMuShift p D :=
  sub_pos.2 (latLevel_strictMono hL (by omega))

/-- The test "the output is larger than `⌊D/2⌋`" gives the lower bound for `μ`. Condition C is not necessary here. -/
theorem latMuShift_le_of_indist {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p) {D : ℕ}
    (h : Indist (Curve.gdp μ) (latMeasure p) (latShift p D)) : latMuShift p D ≤ μ := by
  have h1 := h (measurableSet_Ioi (a := ((D / 2 : ℕ) : ℤ)))
  rw [latShift_Ioi hL, latMeasure_Ioi hL, one_sub_latCDF hL, one_sub_latCDF hL, ofReal_Phi,
    ofReal_Phi, Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff] at h1
  rw [latMuShift]
  linarith

/-- **The exact Gaussian-DP parameter for a shift by `D ≥ 1`.** -/
theorem indist_gdp_latShift_iff_latMuShift {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p)
    (hC : CurvatureMono p) {D : ℕ} (hD : 1 ≤ D) :
    Indist (Curve.gdp μ) (latMeasure p) (latShift p D) ↔ latMuShift p D ≤ μ := by
  refine ⟨latMuShift_le_of_indist hL, fun h => ?_⟩
  exact (indist_gdp_latShift_iff hL (latCurv_nonpos hL hC) ((latMuShift_pos hL hD).le.trans h) hD).2
    fun j => (latLevel_sub_le_latMuShift hL hC j D).trans h

/-- **The exact Gaussian-DP parameter for each integer shift `D ≠ 0`, both directions of the pair.** -/
theorem symIndist_gdp_latShift_iff_latMuShift {p : ℤ → ℝ} {μ : ℝ} (hL : IsSymmLatticeLaw p)
    (hC : CurvatureMono p) {D : ℤ} (hD : D ≠ 0) :
    SymIndist (Curve.gdp μ) (latMeasure p) (latShift p D) ↔ latMuShift p D.natAbs ≤ μ := by
  have key (n : ℕ) (hn : n ≠ 0) :
      SymIndist (Curve.gdp μ) (latMeasure p) (latShift p n) ↔ latMuShift p n ≤ μ := by
    have hn1 := Nat.one_le_iff_ne_zero.2 hn
    refine ⟨fun h => latMuShift_le_of_indist hL h.1,
      fun h => ⟨(indist_gdp_latShift_iff_latMuShift hL hC hn1).2 h, ?_⟩⟩
    exact (indist_gdp_latShift_iff' hL (latCurv_nonpos hL hC) ((latMuShift_pos hL hn1).le.trans h) hn1).2
      fun j => (latLevel_sub_le_latMuShift hL hC j n).trans h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg D
  · simpa using key n (by simpa using hD)
  · rw [Int.natAbs_neg, Int.natAbs_natCast, ← key n (by simpa using hD)]
    -- the translations by `n` and `-n` exchange the pair of the shift `-n` and the reversed pair of `n`
    have e (m : ℤ) : (latShift p m).map (fun x : ℤ => x + -m) = latMeasure p := by
      rw [latShift, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]
    constructor <;> intro h
    · have h1 := (h.map (f := fun x : ℤ => x + -(-(n : ℤ))) (by fun_prop)).symm
      rw [e] at h1
      simpa [latShift] using h1
    · have h1 := (h.map (f := fun x : ℤ => x + -(n : ℤ)) (by fun_prop)).symm
      rw [e] at h1
      simpa [latShift] using h1

/-! ### Instance: the discrete Laplace law -/

/-- The mass of the integer `k` under the discrete Laplace (two-sided geometric) law: `exp (-ε |k|)`, divided by the sum
`(1 + e^{-ε}) / (1 - e^{-ε})` of the weights. -/
noncomputable def dlapMass (ε : ℝ) (k : ℤ) : ℝ :=
  (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε * |(k : ℝ)|)

theorem dlapMass_zero (ε : ℝ) : dlapMass ε 0 = (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) := by
  simp [dlapMass]

private lemma dlapNorm_pos {ε : ℝ} (hε : 0 < ε) : 0 < (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) :=
  div_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))) (by positivity)

/-- The discrete Laplace law is a symmetric law with positive masses. -/
theorem isSymmLatticeLaw_dlapMass {ε : ℝ} (hε : 0 < ε) : IsSymmLatticeLaw (dlapMass ε) where
  pos k := mul_pos (dlapNorm_pos hε) (Real.exp_pos _)
  neg k := by simp [dlapMass]
  hasSum := by
    obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-ε) := ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ Real.exp_pos _
    have hr1 : r < 1 := hr ▸ Real.exp_lt_one_iff.2 (by linarith)
    have hg := hasSum_geometric_of_lt_one hr0.le hr1
    -- the integers `0, 1, 2, …` and the integers `-1, -2, …`
    have h1 : HasSum (fun n : ℕ => dlapMass ε n) ((1 - r) / (1 + r) * (1 - r)⁻¹) := by
      refine (hg.mul_left _).congr_fun fun n => ?_
      rw [dlapMass, ← hr, hr, ← Real.exp_nat_mul]
      congr 2
      push_cast
      rw [abs_of_nonneg (by positivity)]
      ring
    have h2 : HasSum (fun n : ℕ => dlapMass ε (-((n : ℤ) + 1))) ((1 - r) / (1 + r) * r * (1 - r)⁻¹) := by
      refine (hg.mul_left _).congr_fun fun n => ?_
      rw [dlapMass, ← hr, mul_assoc, ← pow_succ', hr, ← Real.exp_nat_mul]
      congr 2
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      ring
    have h := h1.of_nat_of_neg_add_one h2
    have h3 : (1 - r) / (1 + r) * (1 - r)⁻¹ + (1 - r) / (1 + r) * r * (1 - r)⁻¹ = 1 := by
      have : 1 - r ≠ 0 := by linarith
      have : 1 + r ≠ 0 := by linarith
      field_simp
    rwa [h3] at h

private lemma log_dlapMass {ε : ℝ} (hε : 0 < ε) (k : ℤ) :
    Real.log (dlapMass ε k) = Real.log ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε))) + -ε * |(k : ℝ)| := by
  rw [dlapMass, Real.log_mul (dlapNorm_pos hε).ne' (Real.exp_ne_zero _), Real.log_exp]

/-- The second difference is `-2 ε` at the centre. -/
theorem latCurv_dlapMass_zero {ε : ℝ} (hε : 0 < ε) : latCurv (dlapMass ε) 0 = -2 * ε := by
  simp only [latCurv, log_dlapMass hε]
  norm_num
  ring

/-- The second difference is `0` away from the centre. -/
theorem latCurv_dlapMass_of_pos {ε : ℝ} (hε : 0 < ε) {j : ℤ} (hj : 1 ≤ j) : latCurv (dlapMass ε) j = 0 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [latCurv, log_dlapMass hε]
  push_cast
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ j + 1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ j),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ j - 1)]
  ring

/-- **The discrete Laplace law satisfies condition C.** -/
theorem curvatureMono_dlapMass {ε : ℝ} (hε : 0 < ε) : CurvatureMono (dlapMass ε) := by
  intro j hj
  rw [latCurv_dlapMass_of_pos hε (show 1 ≤ j + 1 by omega)]
  rcases hj.eq_or_lt with rfl | h
  · rw [latCurv_dlapMass_zero hε]
    linarith
  · exact (latCurv_dlapMass_of_pos hε h).le

/-- The central cell of the discrete Laplace law: `2 Φ⁻¹ ((1 + p₀) / 2) = 2 Φ⁻¹ (e^ε / (1 + e^ε))` with
`p₀ = (1 - e^{-ε}) / (1 + e^{-ε})`. The right side is the known value for the conversion from `ε`-DP to GDP. -/
theorem latMuStar_dlapMass (ε : ℝ) :
    latMuStar (dlapMass ε) = 2 * probit (Real.exp ε / (1 + Real.exp ε)) := by
  rw [latMuStar, dlapMass_zero, Real.exp_neg]
  congr 2
  have := Real.exp_pos ε
  field_simp
  ring

/-- **The exact Gaussian-DP parameter of the discrete Laplace law for a shift by `1`**, in the form `2 Φ⁻¹ ((1 + p₀) / 2)` with
`p₀ = (1 - e^{-ε}) / (1 + e^{-ε})`. -/
theorem symIndist_gdp_dlap_one_iff' {ε μ : ℝ} (hε : 0 < ε) :
    SymIndist (Curve.gdp μ) (latMeasure (dlapMass ε)) (latShift (dlapMass ε) 1) ↔
      2 * probit ((1 + (1 - Real.exp (-ε)) / (1 + Real.exp (-ε))) / 2) ≤ μ := by
  rw [symIndist_gdp_latShift_one_iff (isSymmLatticeLaw_dlapMass hε) (curvatureMono_dlapMass hε),
    latMuStar, dlapMass_zero]

/-- **The exact Gaussian-DP parameter of the discrete Laplace law for a shift by `1`** is `2 Φ⁻¹ (e^ε / (1 + e^ε))`.
Remark: this value is equal to the known conversion from `ε`-DP to GDP. On paper this law satisfies `ε`-DP for a shift by `1`, so
the conversion is exact for it. The file does not contain that conversion as a theorem. -/
theorem symIndist_gdp_dlap_one_iff {ε μ : ℝ} (hε : 0 < ε) :
    SymIndist (Curve.gdp μ) (latMeasure (dlapMass ε)) (latShift (dlapMass ε) 1) ↔
      2 * probit (Real.exp ε / (1 + Real.exp ε)) ≤ μ := by
  rw [symIndist_gdp_latShift_one_iff (isSymmLatticeLaw_dlapMass hε) (curvatureMono_dlapMass hε),
    latMuStar_dlapMass]

/-- The exact Gaussian-DP parameter of the discrete Laplace law for each integer shift `D ≠ 0`. -/
theorem symIndist_gdp_dlap_iff {ε μ : ℝ} (hε : 0 < ε) {D : ℤ} (hD : D ≠ 0) :
    SymIndist (Curve.gdp μ) (latMeasure (dlapMass ε)) (latShift (dlapMass ε) D) ↔
      latMuShift (dlapMass ε) D.natAbs ≤ μ :=
  symIndist_gdp_latShift_iff_latMuShift (isSymmLatticeLaw_dlapMass hε) (curvatureMono_dlapMass hε) hD

/-! ### Instance: the discrete Gaussian law -/

/-- The discrete Gaussian law is a symmetric law with positive masses. -/
theorem isSymmLatticeLaw_dgMass {a : ℝ} (ha : 0 < a) : IsSymmLatticeLaw (dgMass a) :=
  ⟨dgMass_pos ha, dgMass_neg a, hasSum_dgMass ha⟩

/-- The second difference of the discrete Gaussian law is the constant `-a² = -1 / σ²`. -/
theorem latCurv_dgMass {a : ℝ} (ha : 0 < a) (j : ℤ) : latCurv (dgMass a) j = -a ^ 2 := by
  have h (k : ℤ) : Real.log (dgMass a (j + k)) =
      Real.log (dgMass a j) + -(a ^ 2) * (2 * j * k + k ^ 2) / 2 := by
    rw [dgMass_mul_exp ha, Real.log_mul (dgMass_pos ha j).ne' (Real.exp_ne_zero _), Real.log_exp]
  have h1 := h 1
  have h2 := h (-1)
  rw [← sub_eq_add_neg] at h2
  rw [latCurv, h1, h2]
  push_cast
  ring

/-- **The discrete Gaussian law satisfies condition C**, with equalities. So the theorems of `DPLean.DiscreteGaussian` on the exact
parameter are instances of the theorems of this file. -/
theorem curvatureMono_dgMass {a : ℝ} (ha : 0 < a) : CurvatureMono (dgMass a) := fun j _ => by
  rw [latCurv_dgMass ha, latCurv_dgMass ha]

/-- The measures and the parameters of this file agree with those of `DPLean.DiscreteGaussian`. -/
theorem latMeasure_dgMass (a : ℝ) :
    latMeasure (dgMass a) = dgMeasure a ∧ (∀ D, latShift (dgMass a) D = dgShift a D) ∧
      latMuStar (dgMass a) = dgMuStar a :=
  ⟨rfl, fun _ => rfl, rfl⟩

end DPLean
