import DPLean.DiscreteGaussian.Tradeoff
import DPLean.DiscreteGaussian.Cell

/-!
# The exact Gaussian-DP parameter of the discrete Gaussian mechanism

The cells of the discrete Gaussian law get shorter away from the centre (`dgStep_succ_lt`). So the central cell is the longest
(`dgStep_le_dgMuStar`), and with the reduction of `DPLean.DiscreteGaussian.Tradeoff`:

* `indist_gdp_dgShift_one_iff`: the pair `(X, X + 1)` satisfies `μ`-Gaussian differential privacy **if and only if**
  `μ ≥ dgMuStar a = 2 Φ⁻¹ ((1 + P(X = 0)) / 2)`. Both directions of the pair have this condition (`symIndist_gdp_dgShift_one_iff`).
* `symIndist_gdp_dgShift`: a shift by an integer `D ≠ 0` satisfies `(|D| μ*)`-GDP. The exact parameter for each integer shift is
  in `DPLean.DiscreteGaussian.Shift`.

Source of the direction: Chen, Pandey and Awan (arXiv 2611.01218, 31 October 2026, Section 4) say that, to their knowledge, a
direct GDP guarantee for this mechanism is not available. They describe a direction; they do not state the theorems of this file.
Earlier results: the failure of `(1/σ)`-GDP, with the test at the centre (Awan and Ramasethu, JMLR 2024, Examples 8 and 10); the
trade-off function of the pair (Su, Su and Wang, arXiv 2410.09296, Theorem A.7); the bound `3 / σ` for this case, stated in
arXiv 2507.19116 (Appendix A.4, Lemma 4; an external review of this project found gaps in its proof); a bound below `2 / σ` that
follows through zCDP from Theorem 7 of arXiv 2611.01218. To our knowledge the new parts are: the cells get shorter away from the
centre, so the test at the centre gives the exact parameter. The exact value is larger than `1 / σ` (`lt_dgMuStar`); on paper it
is smaller than `2 / σ`. The central cell is not the longest cell for each symmetric log-concave law on the integers; the proof
here uses the Gaussian form of the weights.

Limits. The noise is one discrete Gaussian number, and the query has one coordinate. The distributed mechanism for secure
aggregation (arXiv 2102.06387) uses quantization, modular arithmetic and sums of discrete Gaussian numbers; these theorems do not
cover it. Sampling is not covered.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The second difference of the logarithm of the masses is `-a²`. -/
private lemma log_dgMass_diff {a : ℝ} (ha : 0 < a) (j : ℤ) :
    Real.log (dgMass a (j + 1)) - 2 * Real.log (dgMass a j) + Real.log (dgMass a (j - 1)) = -a ^ 2 := by
  have h (k : ℤ) : Real.log (dgMass a (j + k)) =
      Real.log (dgMass a j) + -(a ^ 2) * (2 * j * k + k ^ 2) / 2 := by
    rw [dgMass_mul_exp ha, Real.log_mul (dgMass_pos ha j).ne' (Real.exp_ne_zero _), Real.log_exp]
  have h1 := h 1
  have h2 := h (-1)
  rw [← sub_eq_add_neg] at h2
  rw [h1, h2]
  push_cast
  ring

/-- The centre of a cell with `j ≥ 0` is not negative. -/
private lemma dgLevel_add_nonneg {a : ℝ} (ha : 0 < a) {j : ℤ} (hj : 0 ≤ j) :
    0 ≤ dgLevel a j + dgLevel a (j - 1) := by
  have h1 := (dgLevel_strictMono ha).monotone hj
  have h2 := (dgLevel_strictMono ha).monotone (show (-1 - 0 : ℤ) ≤ j - 1 by omega)
  rw [dgLevel_neg ha] at h2
  linarith

/-- A cell with `j ≥ 0` cannot have two neighbours that are at least as long. The proof compares the cells `j, j + 1, …` with the
grid of intervals of the equal length `dgStep a j` that starts with the cell of `j`. -/
private lemma false_of_neighbours {a : ℝ} (ha : 0 < a) {j : ℤ} (hj : 0 ≤ j)
    (h1 : dgStep a j ≤ dgStep a (j + 1)) (h2 : dgStep a j ≤ dgStep a (j - 1)) : False := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dgStep a j := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (dgLevel a j + dgLevel a (j - 1)) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ dgStep_pos ha j
  have hc0 : 0 ≤ c := by have := dgLevel_add_nonneg ha hj; linarith
  have hδ' : δ = dgLevel a j - dgLevel a (j - 1) := hδ
  have hr : c + δ / 2 = dgLevel a j := by linarith
  have hl : c - δ / 2 = dgLevel a (j - 1) := by linarith
  rw [← hδ] at h1 h2
  simp only [dgStep, add_sub_cancel_right] at h1 h2
  -- the masses of the three central intervals
  have m0 : cellMass c δ = dgMass a j := by rw [cellMass, hr, hl, Phi_dgLevel_sub ha]
  have m1 : cellMass (c + δ) δ ≤ dgMass a (j + 1) := by
    rw [cellMass, ← Phi_dgLevel_sub ha (j + 1), add_sub_cancel_right,
      show c + δ - δ / 2 = dgLevel a j by linarith]
    have := Phi_strictMono.monotone (show c + δ + δ / 2 ≤ dgLevel a (j + 1) by linarith)
    linarith
  have m2 : cellMass (c - δ) δ ≤ dgMass a (j - 1) := by
    rw [cellMass, ← Phi_dgLevel_sub ha (j - 1), show c - δ + δ / 2 = dgLevel a (j - 1) by linarith]
    have := Phi_strictMono.monotone (show dgLevel a (j - 1 - 1) ≤ c - δ - δ / 2 by linarith)
    linarith
  have hS0 : a ^ 2 + cellLogDiff δ c ≤ 0 := by
    have l1 := Real.log_le_log (cellMass_pos _ hδ0) m1
    have l2 := Real.log_le_log (cellMass_pos _ hδ0) m2
    have := log_dgMass_diff ha j
    rw [cellLogDiff, m0]
    linarith
  -- the difference of the logarithms of the masses
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ k, e k =
      Real.log (cellMass (c + k * δ) δ) - Real.log (dgMass a (j + k)) := ⟨_, fun _ => rfl⟩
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
    have hp := log_dgMass_diff ha (j + (k + 1))
    have i1 : j + ((k : ℤ) + 1) + 1 = j + (k + 2) := by ring
    have i2 : j + ((k : ℤ) + 1) - 1 = j + k := by ring
    have r1 : c + ((k : ℝ) + 1) * δ + δ = c + (k + 2) * δ := by ring
    have r2 : c + ((k : ℝ) + 1) * δ - δ = c + k * δ := by ring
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
  have hm (k : ℕ) : cellMass (c + k * δ) δ ≤ dgMass a (j + k) := by
    have := hneg k
    rw [he] at this
    exact (Real.log_le_log_iff (cellMass_pos _ hδ0) (dgMass_pos ha _)).1 (by linarith)
  have hm2 : cellMass (c + 2 * δ) δ < dgMass a (j + 2) := by
    have h3 : e 2 < 0 := by have := hdiff 0; simp only [zero_add] at this; linarith
    rw [he] at h3
    push_cast at h3
    exact (Real.log_lt_log_iff (cellMass_pos _ hδ0) (dgMass_pos ha _)).1 (by linarith)
  -- the sums of the masses, with a fixed gap from the interval `j + 2`
  have hsum (n : ℕ) : Phi (dgLevel a j + (n + 2 : ℕ) * δ) + (dgMass a (j + 2) - cellMass (c + 2 * δ) δ) ≤
      Phi (dgLevel a (j + (n + 2 : ℕ))) := by
    have tel (k : ℕ) : Phi (dgLevel a j + (k + 1 : ℕ) * δ) - Phi (dgLevel a j + k * δ) =
        cellMass (c + (k + 1 : ℕ) * δ) δ := by
      rw [cellMass]
      congr 2 <;> push_cast <;> linarith
    have telp (k : ℕ) : Phi (dgLevel a (j + (k + 1 : ℕ))) - Phi (dgLevel a (j + k)) =
        dgMass a (j + (k + 1 : ℕ)) := by
      rw [← Phi_dgLevel_sub ha]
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
      have p := telp (n + 2)
      have q := hm (n + 2 + 1)
      rw [show n + 1 + 2 = n + 2 + 1 by ring]
      linarith
  -- the left side tends to `1 + gap`
  have hlim : Tendsto (fun n : ℕ => Phi (dgLevel a j + (n + 2 : ℕ) * δ)) atTop (𝓝 1) := by
    refine tendsto_Phi_atTop.comp (tendsto_atTop_add_const_left _ _ (Tendsto.atTop_mul_const hδ0 ?_))
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have := le_of_tendsto (hlim.add_const (dgMass a (j + 2) - cellMass (c + 2 * δ) δ))
    (Eventually.of_forall fun n => (hsum n).trans (Phi_lt_one _).le)
  linarith

/-- **The cells get shorter away from the centre.** -/
theorem dgStep_succ_lt {a : ℝ} (ha : 0 < a) {j : ℤ} (hj : 0 ≤ j) : dgStep a (j + 1) < dgStep a j := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  clear hj
  induction n with
  | zero =>
    by_contra! h
    refine false_of_neighbours ha le_rfl h ?_
    have := dgStep_neg ha 1
    simp only [Nat.cast_zero, zero_add, zero_sub] at h ⊢
    rwa [this]
  | succ n ih =>
    by_contra! h
    refine false_of_neighbours ha (by positivity) h ?_
    push_cast
    rw [add_sub_cancel_right]
    exact ih.le

/-- The central cell is the longest cell. -/
theorem dgStep_le_dgMuStar {a : ℝ} (ha : 0 < a) (j : ℤ) : dgStep a j ≤ dgMuStar a := by
  have key (n : ℕ) : dgStep a n ≤ dgMuStar a := by
    induction n with
    | zero => exact (dgStep_zero ha).le
    | succ n ih =>
      push_cast
      exact (dgStep_succ_lt ha (Int.natCast_nonneg n)).le.trans ih
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact key n
  · rw [dgStep_neg ha]; exact key n

/-- Only the central cell has the largest length. -/
theorem dgStep_lt_dgMuStar {a : ℝ} (ha : 0 < a) {j : ℤ} (hj : j ≠ 0) : dgStep a j < dgMuStar a := by
  have key (n : ℕ) (hn : n ≠ 0) : dgStep a n < dgMuStar a := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    push_cast
    exact (dgStep_succ_lt ha (Int.natCast_nonneg m)).trans_le (dgStep_le_dgMuStar ha m)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact key n (by simpa using hj)
  · rw [dgStep_neg ha]; exact key n (by simpa using hj)

/-- A window of `D` cells has a length of at most `D μ*`. -/
theorem dgLevel_sub_le {a : ℝ} (ha : 0 < a) (j : ℤ) (D : ℕ) : dgLevel a j - dgLevel a (j - D) ≤ D * dgMuStar a := by
  rw [dgLevel_sub_eq_sum]
  calc ∑ i ∈ Finset.range D, dgStep a (j - i) ≤ ∑ _i ∈ Finset.range D, dgMuStar a :=
        Finset.sum_le_sum fun i _ => dgStep_le_dgMuStar ha _
    _ = D * dgMuStar a := by simp

/-- **The exact Gaussian-DP parameter of the discrete Gaussian mechanism with sensitivity `1`.** -/
theorem indist_gdp_dgShift_one_iff {a μ : ℝ} (ha : 0 < a) :
    Indist (Curve.gdp μ) (dgMeasure a) (dgShift a 1) ↔ dgMuStar a ≤ μ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hlt
    exact not_indist_gdp_dgShift_one ha hlt h
  · have := (indist_gdp_dgShift_iff (D := 1) ha ((ha.trans (lt_dgMuStar ha)).le.trans h) le_rfl).2
      fun j => (dgLevel_sub_le ha j 1).trans (by simpa using h)
    simpa using this

/-- Both directions of the pair. -/
theorem symIndist_gdp_dgShift_one_iff {a μ : ℝ} (ha : 0 < a) :
    SymIndist (Curve.gdp μ) (dgMeasure a) (dgShift a 1) ↔ dgMuStar a ≤ μ := by
  refine ⟨fun h => (indist_gdp_dgShift_one_iff ha).1 h.1,
    fun h => ⟨(indist_gdp_dgShift_one_iff ha).2 h, ?_⟩⟩
  have := (indist_gdp_dgShift_iff' (D := 1) ha ((ha.trans (lt_dgMuStar ha)).le.trans h) le_rfl).2
    fun j => (dgLevel_sub_le ha j 1).trans (by simpa using h)
  simpa using this

/-- A shift by an integer `D ≠ 0` satisfies `(|D| μ*)`-GDP in both directions. -/
theorem symIndist_gdp_dgShift {a : ℝ} (ha : 0 < a) {D : ℤ} (hD : D ≠ 0) :
    SymIndist (Curve.gdp (|(D : ℝ)| * dgMuStar a)) (dgMeasure a) (dgShift a D) := by
  have hμ : 0 ≤ dgMuStar a := (ha.trans (lt_dgMuStar ha)).le
  have key (n : ℕ) (hn : n ≠ 0) :
      SymIndist (Curve.gdp (n * dgMuStar a)) (dgMeasure a) (dgShift a n) :=
    ⟨(indist_gdp_dgShift_iff ha (by positivity) (Nat.one_le_iff_ne_zero.2 hn)).2
        fun j => dgLevel_sub_le ha j n,
      (indist_gdp_dgShift_iff' ha (by positivity) (Nat.one_le_iff_ne_zero.2 hn)).2
        fun j => dgLevel_sub_le ha j n⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg D
  · simpa using key n (by simpa using hD)
  · -- the translation by `-n` maps the pair of the shift `n` to the reversed pair of the shift `-n`
    have h := ((key n (by simpa using hD)).map (f := fun x : ℤ => x + -(n : ℤ)) (by fun_prop)).symm
    have e : (dgShift a n).map (fun x : ℤ => x + -(n : ℤ)) = dgMeasure a := by
      rw [dgShift, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]
    rw [e] at h
    simpa [dgShift] using h

end DPLean
