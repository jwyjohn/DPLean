import DPLean.DiscreteGaussian.Vector
import DPLean.Core.GDPTest
import DPLean.OneDirection.ImpliedGDP

/-!
# The discrete Gaussian mechanism for integer vectors: the composition bound is strict, and a lower bound

**The setting.** The mechanism adds an independent discrete Gaussian number with the parameter `σ` (`a = 1 / σ`) to each of `d`
integers. Two neighbouring inputs change the query by an integer vector `D`. The pair of the output laws is
`(dgVec a d, dgVecShift a D)`. `DPLean.DiscreteGaussian.Vector` shows that this pair is `dgMuVec a D`-GDP, where
`dgMuVec a D = √(∑ i, dgMuShift a |D i| ²) ≤ ‖D‖₂ · μ*`. Here `dgMuShift a n` is the exact parameter of one coordinate with the shift
`n`, and `μ* = dgMuStar a` is the value for `n = 1`.

**The results.**

* `exists_lt_dgMuVec_symIndist`: if two or more coordinates change, then the pair is `μ`-GDP for some `μ < dgMuVec a D`. So the
  composition bound is not the exact parameter.
* `exists_lt_norm_mul_symIndist`: if `‖D‖₂ > 1`, then the pair is `μ`-GDP for some `μ < ‖D‖₂ · μ*`. For an integer vector,
  `‖D‖₂ > 1` says that `D` is not zero and not a unit vector `± e i`. (For a unit vector, `μ*` is the exact parameter:
  `symIndist_gdp_dgVecShift_single_iff`.)
* `exists_lt_mul_forall_symIndist`: for each sensitivity `Δ > 1` one `μ < Δ · μ*` is sufficient for all dimensions `d` and all integer
  vectors `D` with `‖D‖₂ ≤ Δ`. So the constant `Δ · μ*` is valid, but it is never attained for `Δ > 1`.
* `lt_sq_of_indist_dgVecShift` (`D ≠ 0`, strict) and `le_sq_of_indist_dgVecShift` (each `D`): if the pair is `μ`-GDP, then `μ²` is at
  least `‖D‖₂² / σ² + 8 · #odd(D) · log (ϑ_0 / ϑ_{1/2})`. Here `ϑ_c = ∑ k, exp (-(k - c)² / (2 σ²))` (`dgTheta`), and `#odd(D)` is the
  number of the odd entries. `dgTheta_half_lt` shows `ϑ_{1/2} < ϑ_0`, so each odd entry gives a positive term.
* `norm_mul_lt_of_indist_dgVecShift`: for each `D ≠ 0` a valid parameter is larger than `‖D‖₂ / σ`, the value of the continuous
  Gaussian mechanism.
* `exp_le_affinity_of_indist_gdp`: a general lemma. Let `Q` be a probability law with a measurable real log density for `P`. If
  `(P, Q)` is `μ`-GDP, the affinity `∫ √(dQ/dP) dP` is at least `exp (-μ² / 8)`.

**The proof of the strict inequality.** Let `D i ≠ 0` and `D j ≠ 0` (if `D i < 0`, reflect the coordinate `i` first). A monotone map `T` sends the standard normal law to the law of `X i`.
Let `R` be the image of `N(dgMuShift a |D i|, 1)` under `T`. If `R` replaces the law of `X i + D i`, the product pair is still
`dgMuVec a D`-GDP. The likelihood-ratio tests of the lattice pair are the half-spaces `{x | c < ⟨D, x⟩}`. For a fixed value of the other coordinates, such a test is a
half-line for the coordinate `i`. `R` gives at least the probability of `X i + D i` to it, and strictly more if the half-line is far from
the centre. The coordinate `j` moves the half-line far from the centre with a positive probability. So each half-space is strictly below the
Gaussian curve of the bound. For rare events, an exponential moment shows that each parameter larger than `‖D‖₂ / σ` is sufficient, and
`‖D‖₂ / σ < dgMuVec a D`. A compactness argument for the other events gives one parameter `μ < dgMuVec a D`.

**The proof of the lower bound.** The affinity is an integral of `∫ min (p, t q)` over the slopes `t`. For each `t`, a `μ`-GDP pair has at
least the minimum of the Gaussian pair. The affinity of the vector pair is a product, and a coordinate gives
`exp (-n² / (8 σ²)) · ϑ_{n/2} / ϑ_0`. The theta sum has the period `1`, so only the parity of `n` is important. The inequality is strict,
because the best test of the lattice pair does not change on an interval of slopes, and the best test of the Gaussian pair does.

**Limits.** One release; a fixed integer shift; independent coordinates with one `σ`. The value of `μ` in the strict inequalities is not
explicit. This file gives bounds for an arbitrary fixed integer shift. `DPLean.DiscreteGaussian.WorstDirection` finds the worst directions
for an integer `ℓ₂` sensitivity in stated ranges of large noise. A closed form for the exact Gaussian-DP parameter of a general integer
vector stays open.

**Earlier work.** Canonne, Kamath and Steinke (arXiv 2004.00010) give the exact privacy loss of the vector pair (Theorem 15), and
Proposition 5 contains the calculation with the translated theta sum, for Rényi orders `α ≥ 1`. The calculation is also correct for the order
`1/2`. With the monotonicity of the affinity, products and the parity it gives the lower bound with `≤`; so the nonstrict lower bound follows
easily from known identities. The strict inequality for each nonzero shift needs the extra argument about an interval of slopes (see the
proof above). Proposition 3.4 of arXiv 2606.29835 gives the exact trade-off function of the composition as weighted sums. The composition bound
is Corollary 3.3 of Dong, Roth and Su (arXiv 1905.02383). Kairouz, Liu and Steinke (arXiv 2102.06387) study sums of discrete Gaussian
numbers. We did not find the strict inequalities or the displayed lower bound with the odd coordinates in the literature.
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Two facts about the normal law -/

private theorem Phi_neg_le_exp {z : ℝ} (hz : 0 ≤ z) : Phi (-z) ≤ Real.exp (-(z ^ 2) / 2) := by
  have hi : Integrable (fun x : ℝ => Real.exp (-z * x)) (gaussianReal 0 1) := integrable_exp_mul_gaussianReal _
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x : ℝ => x) (-z) (neg_nonpos.2 hz) hi
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [NNReal.coe_one]
  ring

/-- The Gaussian curve is strictly below its tangent at the level `z`, at each other level `w`. -/
private theorem Phi_tangent_lt {B : ℝ} (hB : 0 < B) {z w : ℝ} (hw : w ≠ z) :
    Phi (w + B) - Real.exp (-B * z - B ^ 2 / 2) * Phi w < Phi (z + B) - Real.exp (-B * z - B ^ 2 / 2) * Phi z := by
  set t := Real.exp (-B * z - B ^ 2 / 2) with ht
  have hd (x : ℝ) : HasDerivAt (fun x => Phi (x + B) - t * Phi x)
      (phi x * (Real.exp (-B * x - B ^ 2 / 2) - t)) x := by
    have h1 := ((hasDerivAt_Phi (x + B)).comp_add_const x B).sub ((hasDerivAt_Phi x).const_mul t)
    refine h1.congr_deriv ?_
    rw [phi_eq, phi_eq, mul_sub, mul_assoc, ← Real.exp_add]
    rw [show -x ^ 2 / 2 + (-B * x - B ^ 2 / 2) = -(x + B) ^ 2 / 2 by ring]
    ring
  have hdiff : Differentiable ℝ fun x => Phi (x + B) - t * Phi x := fun x => (hd x).differentiableAt
  rcases hw.lt_or_gt with h | h
  · refine strictMonoOn_of_deriv_pos (convex_Iic z) hdiff.continuous.continuousOn (fun x hx => ?_)
      (mem_Iic.2 h.le) self_mem_Iic h
    rw [(hd x).deriv]
    rw [interior_Iic] at hx
    refine mul_pos (phi_pos x) (sub_pos.2 (Real.exp_lt_exp.2 ?_))
    nlinarith [Set.mem_Iio.1 hx]
  · refine strictAntiOn_of_deriv_neg (convex_Ici z) hdiff.continuous.continuousOn (fun x hx => ?_)
      self_mem_Ici (mem_Ici.2 h.le) h
    rw [(hd x).deriv]
    rw [interior_Ici] at hx
    refine mul_neg_of_pos_of_neg (phi_pos x) (sub_neg.2 (Real.exp_lt_exp.2 ?_))
    nlinarith [Set.mem_Ioi.1 hx]

private theorem Phi_tangent {B : ℝ} (hB : 0 < B) (z w : ℝ) :
    Phi (w + B) - Real.exp (-B * z - B ^ 2 / 2) * Phi w ≤ Phi (z + B) - Real.exp (-B * z - B ^ 2 / 2) * Phi z := by
  rcases eq_or_ne w z with rfl | h
  · exact le_rfl
  · exact (Phi_tangent_lt hB h).le

/-- The tangent bound for each probability `p`, in the form of the library curve. -/
private theorem gdp_tangent {B : ℝ} (hB : 0 < B) (z : ℝ) {p : ℝ≥0∞} (hp : p ≤ 1) :
    (Curve.gdp B p).toReal - Real.exp (-B * z - B ^ 2 / 2) * p.toReal
      ≤ Phi (z + B) - Real.exp (-B * z - B ^ 2 / 2) * Phi z := by
  rcases eq_or_ne p 0 with rfl | h0
  · rw [Curve.gdp_apply_zero]
    refine le_of_tendsto (x := atBot) ?_ (Eventually.of_forall fun w => Phi_tangent hB z w)
    simpa using ((tendsto_Phi_atBot.comp (tendsto_atBot_add_const_right _ B tendsto_id)).sub
      (tendsto_Phi_atBot.const_mul _))
  rcases eq_or_ne p 1 with rfl | h1
  · rw [Curve.gdp_apply_one]
    refine le_of_tendsto (x := atTop) ?_ (Eventually.of_forall fun w => Phi_tangent hB z w)
    simpa using ((tendsto_Phi_atTop.comp (tendsto_atTop_add_const_right _ B tendsto_id)).sub
      (tendsto_Phi_atTop.const_mul _))
  obtain ⟨w, rfl⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0) (lt_of_le_of_ne hp h1)
  rw [Curve.gdp_stdNormalCDF, ← ofReal_Phi, ← ofReal_Phi, ENNReal.toReal_ofReal (Phi_pos _).le,
    ENNReal.toReal_ofReal (Phi_pos _).le]
  exact Phi_tangent hB z w

/-! ### From strictness at each threshold to a smaller parameter -/

section Compactness

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **The compactness step.** Let the pair be `B`-GDP. For each slope, let one best test be strictly below the Gaussian curve
(`hgap`). For small events, in both directions, let a parameter `μ' < B` be sufficient. Then one parameter `μ < B` is
sufficient for all events. -/
private theorem exists_lt_indist_gdp {B μ' M : ℝ} (hB : 0 < B) (hμ' : μ' < B) (h : Indist (Curve.gdp B) P Q)
    (hgap : ∀ z : ℝ, ∃ C, MeasurableSet C ∧ Q C < Curve.gdp B (P C) ∧ ∀ S, MeasurableSet S →
      Q.real S - Real.exp (-B * z - B ^ 2 / 2) * P.real S ≤ Q.real C - Real.exp (-B * z - B ^ 2 / 2) * P.real C)
    (h1 : ∀ S, MeasurableSet S → ∀ w ≤ -M, P S = Curve.stdNormalCDF w → Q S ≤ Curve.stdNormalCDF (w + μ'))
    (h2 : ∀ S, MeasurableSet S → ∀ w ≤ -M, Q S = Curve.stdNormalCDF w → P S ≤ Curve.stdNormalCDF (w + μ')) :
    ∃ μ, 0 ≤ μ ∧ μ < B ∧ Indist (Curve.gdp μ) P Q := by
  -- the middle range of the levels
  have hmid : ∃ δ > 0, ∀ w ∈ Icc (-M) M, ∀ S, MeasurableSet S → P S = Curve.stdNormalCDF w →
      Q S ≤ Curve.stdNormalCDF (w + (B - δ)) := by
    refine isCompact_Icc.induction_on (p := fun s : Set ℝ => ∃ δ > 0, ∀ w ∈ s, ∀ S, MeasurableSet S →
      P S = Curve.stdNormalCDF w → Q S ≤ Curve.stdNormalCDF (w + (B - δ))) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨δ, hδ, ht⟩
      exact ⟨δ, hδ, fun w hw => ht w (hst hw)⟩
    · rintro s t ⟨δ, hδ, hs⟩ ⟨δ', hδ', ht⟩
      refine ⟨min δ δ', lt_min hδ hδ', fun w hw S hS hP => ?_⟩
      rcases hw with hw | hw
      · exact (hs w hw S hS hP).trans (Curve.stdNormalCDF_mono (by linarith [min_le_left δ δ']))
      · exact (ht w hw S hS hP).trans (Curve.stdNormalCDF_mono (by linarith [min_le_right δ δ']))
    · intro z _
      obtain ⟨C, _, hlt, hbest⟩ := hgap z
      set t := Real.exp (-B * z - B ^ 2 / 2)
      have hfin : Curve.gdp B (P C) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (Curve.gdp_apply_le_one B prob_le_one)
      have hC : Q.real C - t * P.real C < Phi (z + B) - t * Phi z := by
        have := (ENNReal.toReal_lt_toReal (measure_ne_top Q C) hfin).2 hlt
        have h3 := gdp_tangent hB z (p := P C) prob_le_one
        simp only [measureReal_def]
        linarith
      -- the strict inequality is stable for levels near `z` and parameters near `B`
      have hcont : Continuous fun x : ℝ × ℝ => Phi (x.1 + (B - x.2)) - t * Phi x.1 := by
        have := continuous_Phi
        fun_prop
      have hev := hcont.tendsto (z, 0) |>.eventually (lt_mem_nhds (a := Q.real C - t * P.real C) (by simpa using hC))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hev⟩ := hev
      refine ⟨Metric.ball z ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε), ε / 2, half_pos hε,
        fun w hw S hS hP => ?_⟩
      have h4 := hev (y := (w, ε / 2)) (by
        rw [Prod.dist_eq]
        refine max_lt hw ?_
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      have h5 := hbest S hS
      have h6 : P.real S = Phi w := by
        rw [measureReal_def, hP, ← ofReal_Phi, ENNReal.toReal_ofReal (Phi_pos w).le]
      rw [h6] at h5
      rw [← ofReal_Phi, ← ENNReal.ofReal_toReal (measure_ne_top Q S)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only at h4
      rw [← measureReal_def]
      linarith
  obtain ⟨δ, hδ, hmid⟩ := hmid
  refine ⟨max 0 (max μ' (B - δ)), le_max_left _ _, max_lt hB (max_lt hμ' (by linarith)), fun S hS => ?_⟩
  set μ := max 0 (max μ' (B - δ)) with hμ
  have e1 : μ' ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have e2 : B - δ ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  rcases eq_or_ne (P S) 0 with h0 | h0
  · have := h hS
    rw [h0, Curve.gdp_apply_zero] at this
    rw [h0, Curve.gdp_apply_zero]
    exact this
  rcases eq_or_ne (P S) 1 with h3 | h3
  · rw [h3, Curve.gdp_apply_one]
    exact prob_le_one
  obtain ⟨w, hw⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0) (lt_of_le_of_ne prob_le_one h3)
  rw [← hw, Curve.gdp_stdNormalCDF]
  rcases le_total w (-M) with hwM | hwM
  · exact (h1 S hS w hwM hw.symm).trans (Curve.stdNormalCDF_mono (by linarith))
  rcases le_total w M with hwM' | hwM'
  · exact (hmid w ⟨hwM, hwM'⟩ S hS hw.symm).trans (Curve.stdNormalCDF_mono (by linarith))
  -- a large event: use the complement
  have hPc : P Sᶜ = Curve.stdNormalCDF (-w) := by
    rw [prob_compl_eq_one_sub hS, ← hw, Curve.stdNormalCDF_neg]
  have hgoal : Curve.stdNormalCDF (-w - μ) ≤ Q Sᶜ := by
    rcases eq_or_ne (Q Sᶜ) 0 with h4 | h4
    · have h5 := h.gdp_symm hS.compl
      rw [h4, Curve.gdp_apply_zero, hPc] at h5
      exact absurd h5 (not_le.2 (Curve.stdNormalCDF_pos _))
    rcases eq_or_ne (Q Sᶜ) 1 with h5 | h5
    · rw [h5]
      exact Curve.stdNormalCDF_le_one _
    obtain ⟨v, hv⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h4) (lt_of_le_of_ne prob_le_one h5)
    rw [← hv]
    refine Curve.stdNormalCDF_mono ?_
    rcases le_total v (-M) with hvM | hvM
    · have h6 := h2 Sᶜ hS.compl v hvM hv.symm
      rw [hPc, Curve.stdNormalCDF_le_iff] at h6
      linarith
    · linarith [le_max_left 0 (max μ' (B - δ))]
  have h7 : Q S = 1 - Q Sᶜ := by
    rw [prob_compl_eq_one_sub hS, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [h7, show w + μ = -(-w - μ) by ring, Curve.stdNormalCDF_neg]
  exact tsub_le_tsub_left hgoal 1

end Compactness

/-! ### One coordinate: a Gaussian pair with the same first law -/

private theorem dgMeasure_map_neg' {a : ℝ} (ha : 0 < a) : (dgMeasure a).map (fun x => -x) = dgMeasure a := by
  have h := (dgMeasure_map_sub ha 0).1
  simpa [dgShift] using h

/-- The levels are not bounded. -/
private theorem dgLevel_bounds {a : ℝ} (ha : 0 < a) (n : ℕ) :
    dgLevel a 0 + n * a ≤ dgLevel a n ∧ dgLevel a (0 - n) ≤ dgLevel a 0 - n * a := by
  have key (j : ℤ) : (n : ℝ) * a ≤ dgLevel a j - dgLevel a (j - n) := by
    rw [dgLevel_sub_eq_sum]
    calc (n : ℝ) * a = ∑ _i ∈ Finset.range n, a := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (lt_dgStep ha _).le
  have h1 := key n
  have h2 := key 0
  rw [sub_self] at h1
  constructor <;> linarith

/-- The monotone map that sends the standard normal law to the discrete Gaussian law: `z ≤ g j` if and only if the image of `z`
is at most `j`. -/
private theorem exists_dgQuantile {a : ℝ} (ha : 0 < a) : ∃ T : ℝ → ℤ, ∀ z j, T z ≤ j ↔ z ≤ dgLevel a j := by
  have h (z : ℝ) : ∃ k : ℤ, ∀ j, k ≤ j ↔ z ≤ dgLevel a j := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|z - dgLevel a 0| / a)
    rw [div_lt_iff₀ ha] at hn
    obtain ⟨b1, b2⟩ := dgLevel_bounds ha n
    have a1 := le_abs_self (z - dgLevel a 0)
    have a2 := neg_abs_le (z - dgLevel a 0)
    obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd (P := fun j => z ≤ dgLevel a j)
      ⟨0 - n, fun j hj => by
        by_contra hlt
        have := dgLevel_strictMono ha (not_le.1 hlt)
        linarith⟩ ⟨n, by linarith⟩
    exact ⟨k, fun j => ⟨fun hkj => hk.trans ((dgLevel_strictMono ha).monotone hkj), hmin j⟩⟩
  choose T hT using h
  exact ⟨T, hT⟩

/-- The window of `n` cells that ends at `j ≥ n` is strictly shorter than the central window. -/
private theorem window_lt {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : n ≤ j) :
    dgLevel a j - dgLevel a (j - n) < dgMuShift a n := by
  have h1 := dgLevel_sub_le_dgMuShift ha (j - 1) n
  -- the cells strictly decrease on the nonnegative side
  have anti : StrictAnti fun m : ℕ => dgStep a m := strictAnti_nat_of_succ_lt fun m => by
    push_cast
    exact dgStep_succ_lt ha (Int.natCast_nonneg m)
  have h2 : dgStep a j < dgStep a (j - n) := by
    have h3 := anti (show (j - n).toNat < j.toNat by omega)
    simp only at h3
    rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h3
  rw [dgStep, dgStep, show j - (n : ℤ) - 1 = j - 1 - n by ring] at h2
  linarith

/-- A positive shift: a law `R` such that `(X, R)` is `dgMuShift a n`-GDP, and each upper half-line has at least the probability
that it has under `X + n`, with a strict inequality for the half-lines that are far from the centre. -/
private theorem exists_coupling_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    ∃ R : Measure ℤ, IsProbabilityMeasure R ∧ Indist (Curve.gdp (dgMuShift a n)) (dgMeasure a) R ∧
      (∀ j : ℤ, dgShift a n (Ioi j) ≤ R (Ioi j)) ∧ ∀ j : ℤ, n ≤ j → dgShift a n (Ioi j) < R (Ioi j) := by
  obtain ⟨T, hT⟩ := exists_dgQuantile ha
  have hpre (j : ℤ) : T ⁻¹' Iic j = Iic (dgLevel a j) := by
    ext z
    exact hT z j
  have hTm : Measurable T := measurable_of_Iic fun j => by
    rw [hpre]
    exact measurableSet_Iic
  set u := dgMuShift a n with hu
  have hu0 : 0 ≤ u := (by positivity : (0 : ℝ) ≤ n * a).trans (mul_lt_dgMuShift ha hn).le
  have hP : (gaussianReal 0 1).map T = dgMeasure a := by
    have := isProbabilityMeasure_dgMeasure ha
    have := (Measure.isProbabilityMeasure_map_iff (μ := gaussianReal 0 1) hTm.aemeasurable).2 inferInstance
    refine Measure.ext_of_Iic _ _ fun j => ?_
    rw [Measure.map_apply hTm measurableSet_Iic, hpre, dgMeasure_Iic ha, ← Phi_dgLevel ha, ofReal_Phi]
    rfl
  have hR (j : ℤ) : (gaussianReal u 1).map T (Ioi j) = ENNReal.ofReal (Phi (u - dgLevel a j)) := by
    have h1 : T ⁻¹' Ioi j = Ioi (dgLevel a j) := by
      rw [← compl_Iic, Set.preimage_compl, hpre, compl_Iic]
    rw [Measure.map_apply hTm measurableSet_Ioi, h1, ← gaussianReal_real_Ioi, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hQ (j : ℤ) : dgShift a n (Ioi j) = ENNReal.ofReal (Phi (-dgLevel a (j - n))) := by
    rw [dgShift_Ioi ha, Phi_neg, Phi_dgLevel ha]
  refine ⟨(gaussianReal u 1).map T, (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance, ?_,
    fun j => ?_, fun j hj => ?_⟩
  · rw [← hP]
    refine Indist.map ((gaussianReal_gdp_iff one_ne_zero).2 ?_) hTm
    simp [abs_of_nonneg hu0]
  · rw [hQ, hR]
    refine ENNReal.ofReal_le_ofReal (Phi_strictMono.monotone ?_)
    linarith [dgLevel_sub_le_dgMuShift ha j n]
  · rw [hQ, hR]
    refine (ENNReal.ofReal_lt_ofReal_iff (Phi_pos _)).2 (Phi_strictMono ?_)
    linarith [window_lt ha hn hj]

/-- The same for each integer shift `n ≠ 0`, with the half-lines `{x | c < n x}`. -/
private theorem exists_coupling {a : ℝ} (ha : 0 < a) {n : ℤ} (hn : n ≠ 0) :
    ∃ R : Measure ℤ, IsProbabilityMeasure R ∧ Indist (Curve.gdp (dgMuShift a n.natAbs)) (dgMeasure a) R ∧
      (∀ c : ℝ, dgShift a n {x | c < n * x} ≤ R {x | c < n * x}) ∧
      ∃ K : ℝ, ∀ c, K ≤ c → dgShift a n {x | c < n * x} < R {x | c < n * x} := by
  -- a positive shift
  have pos (m : ℕ) (hm : 1 ≤ m) : ∃ R : Measure ℤ, IsProbabilityMeasure R ∧
      Indist (Curve.gdp (dgMuShift a m)) (dgMeasure a) R ∧
      (∀ c : ℝ, dgShift a m {x : ℤ | c < m * x} ≤ R {x : ℤ | c < m * x}) ∧
      ∃ K : ℝ, ∀ c, K ≤ c → dgShift a m {x : ℤ | c < m * x} < R {x : ℤ | c < m * x} := by
    obtain ⟨R, h0, h1, h2, h3⟩ := exists_coupling_pos ha hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e (c : ℝ) : {x : ℤ | c < m * x} = Ioi ⌊c / m⌋ := by
      ext x
      rw [Set.mem_Ioi, Int.floor_lt, div_lt_iff₀ hm0, mul_comm (x : ℝ)]
      rfl
    refine ⟨R, h0, h1, fun c => by rw [e]; exact h2 _, m * m, fun c hc => ?_⟩
    rw [e]
    refine h3 _ (Int.le_floor.2 ?_)
    rw [le_div_iff₀ hm0]
    exact_mod_cast hc
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using pos m (by omega)
  · -- a negative shift: the mirror image
    obtain ⟨R, h0, h1, h2, K, h3⟩ := pos m (by omega)
    have hneg : Measurable fun x : ℤ => -x := measurable_of_countable _
    have hs : dgShift a (-(m : ℤ)) = (dgShift a m).map fun x => -x := by
      rw [dgShift, dgShift, Measure.map_map hneg (measurable_of_countable _)]
      conv_lhs => rw [← dgMeasure_map_neg' ha, Measure.map_map (measurable_of_countable _) hneg]
      congr 1
      funext x
      simp only [Function.comp_apply]
      ring
    have e (c : ℝ) : (fun x : ℤ => -x) ⁻¹' {x : ℤ | c < ((-(m : ℤ) : ℤ) : ℝ) * x} = {x : ℤ | c < m * x} := by
      ext x
      simp
    refine ⟨R.map fun x => -x, (Measure.isProbabilityMeasure_map_iff hneg.aemeasurable).2 h0, ?_, fun c => ?_, K, fun c hc => ?_⟩
    · have := h1.map hneg
      rw [dgMeasure_map_neg' ha] at this
      simpa using this
    · rw [hs, Measure.map_apply hneg (MeasurableSet.of_discrete), Measure.map_apply hneg (MeasurableSet.of_discrete), e]
      exact h2 c
    · rw [hs, Measure.map_apply hneg (MeasurableSet.of_discrete), Measure.map_apply hneg (MeasurableSet.of_discrete), e]
      exact h3 c hc

/-! ### The vector pair -/

/-- The linear functional `⟨D, x⟩` on the integer vectors. -/
private noncomputable def dgDot {d : ℕ} (D x : Fin d → ℤ) : ℝ := ∑ i, (D i : ℝ) * x i

/-- The square of the `ℓ₂` norm of an integer vector. -/
private noncomputable def dgSq {d : ℕ} (D : Fin d → ℤ) : ℝ := ∑ i, (D i : ℝ) ^ 2

private theorem isProbabilityMeasure_dgVec {a : ℝ} (ha : 0 < a) (d : ℕ) : IsProbabilityMeasure (dgVec a d) := by
  have := isProbabilityMeasure_dgMeasure ha
  rw [dgVec]
  infer_instance

private theorem isProbabilityMeasure_dgVecShift {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    IsProbabilityMeasure (dgVecShift a D) := by
  have (i : Fin d) := isProbabilityMeasure_dgShift ha (D i)
  rw [dgVecShift_eq_pi ha]
  infer_instance

private theorem dgShift_singleton {a : ℝ} (ha : 0 < a) (n k : ℤ) :
    dgShift a n {k} = ENNReal.ofReal (dgMass a (k - n)) := by
  have h : (fun x : ℤ => x + n) ⁻¹' {k} = {k - n} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [dgShift, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete), h, dgMeasure_singleton ha]

/-- The likelihood ratio of the vector pair. -/
private theorem dgVecShift_eq_withDensity {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    dgVecShift a D = (dgVec a d).withDensity fun x => ENNReal.ofReal (Real.exp (a ^ 2 * dgDot D x - a ^ 2 * dgSq D / 2)) := by
  have := isProbabilityMeasure_dgMeasure ha
  have (i : Fin d) := isProbabilityMeasure_dgShift ha (D i)
  refine Measure.ext_of_singleton fun x => ?_
  rw [withDensity_apply _ (MeasurableSet.of_discrete), Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac, dgVecShift_eq_pi ha, dgVec, Measure.pi_singleton, Measure.pi_singleton, smul_eq_mul]
  simp_rw [dgShift_singleton ha, dgMeasure_singleton ha]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (dgMass_pos ha _).le,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => (dgMass_pos ha _).le,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (dgMass_pos ha _).le)]
  congr 1
  have h (i : Fin d) : dgMass a (x i - D i) =
      dgMass a (x i) * Real.exp (a ^ 2 * ((D i : ℝ) * x i) - a ^ 2 * (D i : ℝ) ^ 2 / 2) := by
    rw [sub_eq_add_neg, dgMass_mul_exp ha]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib, dgDot, dgSq, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div]

/-- **The best tests.** For the slope `exp (a² c - a² ‖D‖² / 2)` the half-space `{x | c < ⟨D, x⟩}` is a best test. -/
private theorem halfspace_best {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (c : ℝ) (S : Set (Fin d → ℤ)) :
    dgVecShift a D (S \ {x | c < dgDot D x})
        ≤ ENNReal.ofReal (Real.exp (a ^ 2 * c - a ^ 2 * dgSq D / 2)) * dgVec a d (S \ {x | c < dgDot D x}) ∧
      ENNReal.ofReal (Real.exp (a ^ 2 * c - a ^ 2 * dgSq D / 2)) * dgVec a d ({x | c < dgDot D x} \ S)
        ≤ dgVecShift a D ({x | c < dgDot D x} \ S) := by
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  rw [dgVecShift_eq_withDensity ha, withDensity_apply _ (MeasurableSet.of_discrete),
    withDensity_apply _ (MeasurableSet.of_discrete), ← setLIntegral_const, ← setLIntegral_const]
  constructor
  · refine setLIntegral_mono (measurable_of_countable _) fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h : dgDot D x ≤ c := not_lt.1 hx.2
    linarith [mul_le_mul_of_nonneg_left h ha2]
  · refine setLIntegral_mono (measurable_of_countable _) fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h : c < dgDot D x := hx.1
    linarith [mul_le_mul_of_nonneg_left h.le ha2]

private theorem halfspace_best_real {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (c : ℝ) (S : Set (Fin d → ℤ)) :
    (dgVecShift a D).real S - Real.exp (a ^ 2 * c - a ^ 2 * dgSq D / 2) * (dgVec a d).real S
      ≤ (dgVecShift a D).real {x | c < dgDot D x}
        - Real.exp (a ^ 2 * c - a ^ 2 * dgSq D / 2) * (dgVec a d).real {x | c < dgDot D x} := by
  have := isProbabilityMeasure_dgVec ha d
  have := isProbabilityMeasure_dgVecShift ha D
  obtain ⟨h1, h2⟩ := halfspace_best ha D c S
  set C := {x | c < dgDot D x}
  set t := Real.exp (a ^ 2 * c - a ^ 2 * dgSq D / 2) with ht
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have h1' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
  have h2' := ENNReal.toReal_mono (measure_ne_top _ _) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0] at h1' h2'
  simp only [← measureReal_def] at h1' h2'
  have e (μ : Measure (Fin d → ℤ)) [IsProbabilityMeasure μ] (A B : Set (Fin d → ℤ)) :
      μ.real A = μ.real (A ∩ B) + μ.real (A \ B) := (measureReal_inter_add_sdiff (MeasurableSet.of_discrete)).symm
  rw [e _ S C, e (dgVec a d) S C, e _ C S, e (dgVec a d) C S, inter_comm C S]
  linarith

/-- **Strictness for each half-space.** If two coordinates change, then each half-space is strictly below the Gaussian curve of the
composition bound. -/
private theorem halfspace_lt {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) (hi : D i ≠ 0)
    (hj : D j ≠ 0) (c : ℝ) :
    dgVecShift a D {x | c < dgDot D x} < Curve.gdp (dgMuVec a D) (dgVec a d {x | c < dgDot D x}) := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  have := isProbabilityMeasure_dgMeasure ha
  have hQi (k : Fin (d + 1)) := isProbabilityMeasure_dgShift ha (D k)
  obtain ⟨R, hR0, hR1, hR2, K, hR3⟩ := exists_coupling ha hi
  -- replace the coordinate `i` of the shifted law by the Gaussian law `R`
  let Q' : Fin (d + 1) → Measure ℤ := fun k => if k = i then R else dgShift a (D k)
  have hQ' (k : Fin (d + 1)) : IsProbabilityMeasure (Q' k) := by
    simp only [Q']
    split_ifs <;> infer_instance
  have hQ'i : Q' i = R := ite_eq_left rfl
  have hQ's (k : Fin d) : Q' (i.succAbove k) = dgShift a (D (i.succAbove k)) := ite_eq_right (Fin.succAbove_ne i k)
  have hle : Measure.pi Q' {x | c < dgDot D x} ≤ Curve.gdp (dgMuVec a D) (dgVec a (d + 1) {x | c < dgDot D x}) := by
    refine indist_gdp_pi (fun _ => dgMeasure a) Q' (fun k => dgMuShift a (D k).natAbs) (fun k => ?_)
      (MeasurableSet.of_discrete)
    by_cases hk : k = i
    · subst hk
      rw [hQ'i]
      exact hR1
    · simp only [Q', ite_eq_right hk]
      -- the exact parameter of the coordinate `k`
      by_cases h0 : D k = 0
      · have e0 : dgShift a 0 = dgMeasure a := by simp [dgShift]
        rw [h0, e0, Int.natAbs_zero, show dgMuShift a 0 = 0 by simp [dgMuShift], Curve.gdp_zero]
        exact Indist.refl _
      · have h1 : (0 : ℝ) ≤ dgMuShift a (D k).natAbs :=
          (by positivity : (0 : ℝ) ≤ ((D k).natAbs : ℝ) * a).trans (mul_lt_dgMuShift ha (by omega)).le
        exact ((symIndist_gdp_dgShift_iff_dgMuShift ha h1 h0).2 le_rfl).1
  refine lt_of_lt_of_le ?_ hle
  -- integrate over the other coordinates
  rw [dgVecShift_eq_pi ha]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℤ) i
  have key (ν : Fin (d + 1) → Measure ℤ) [∀ k, IsProbabilityMeasure (ν k)] :
      Measure.pi ν {x | c < dgDot D x} = ∫⁻ y : Fin d → ℤ,
        ν i {x : ℤ | c - ∑ k, (D (i.succAbove k) : ℝ) * y k < D i * x} ∂Measure.pi fun k => ν (i.succAbove k) := by
    have h1 := (measurePreserving_piFinSuccAbove ν i).symm
    rw [← h1.map_eq, Measure.map_apply h1.measurable (MeasurableSet.of_discrete),
      Measure.prod_apply_symm (h1.measurable (MeasurableSet.of_discrete))]
    refine lintegral_congr fun y => congrArg _ ?_
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dgDot, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.sum_univ_succAbove _ i, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact sub_lt_iff_lt_add.symm
  rw [key, key]
  simp_rw [hQ'i, hQ's]
  -- a point `y` of the other coordinates that moves the half-line far from the centre
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨m, hm⟩ := exists_nat_ge (K - c)
  let y₀ : Fin d → ℤ := Pi.single j' (-(D j).sign * m)
  have hy : K ≤ c - ∑ k, (D (i.succAbove k) : ℝ) * y₀ k := by
    rw [Finset.sum_eq_single j' (fun k _ hk => by simp [y₀, Pi.single_eq_of_ne hk]) (by simp)]
    simp only [y₀, Pi.single_eq_same, hj']
    have h1 : (1 : ℤ) ≤ D j * (D j).sign := by
      rw [Int.mul_sign_self]
      omega
    have h2 : (1 : ℝ) ≤ (D j : ℝ) * ((D j).sign : ℝ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    nlinarith
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (measurable_of_countable _).aemeasurable ?_
    (Eventually.of_forall fun y => hR2 _) (s := {y₀}) ?_ (Eventually.of_forall ?_)
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun y => prob_le_one).trans ?_)
    simp
  · rw [Measure.pi_singleton]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    rw [dgShift_singleton ha]
    exact (ENNReal.ofReal_pos.2 (dgMass_pos ha _)).ne'
  · rintro y rfl
    exact hR3 _ hy

/-! ### Theta sums and exponential moments -/

/-- The theta sum with the centre `c`: `ϑ_c = ∑ k, exp (-(a (k - c))² / 2)`, with `a = 1 / σ`. -/
noncomputable def dgTheta (a c : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-(a * (k - c)) ^ 2 / 2)

theorem dgTheta_zero (a : ℝ) : dgTheta a 0 = dgNorm a := by
  simp [dgTheta, dgNorm, dgWeight]

theorem summable_dgTheta {a : ℝ} (ha : 0 < a) (c : ℝ) : Summable fun k : ℤ => Real.exp (-(a * (k - c)) ^ 2 / 2) := by
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_)
    ((summable_dgWeight (half_pos ha)).mul_left (Real.exp (a ^ 2 * c ^ 2 / 2)))
  rw [dgWeight, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg ((k : ℝ) - 2 * c)), mul_nonneg (sq_nonneg a) (sq_nonneg (k : ℝ))]

theorem dgTheta_pos {a : ℝ} (ha : 0 < a) (c : ℝ) : 0 < dgTheta a c :=
  (summable_dgTheta ha c).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- The theta sum has the period `1`. -/
theorem dgTheta_add_int (a c : ℝ) (n : ℤ) : dgTheta a (c + n) = dgTheta a c := by
  rw [dgTheta, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  congr 4
  ring

/-- A bound for all centres. -/
private theorem dgTheta_le {a : ℝ} (ha : 0 < a) (c : ℝ) : dgTheta a c ≤ dgNorm (a / 2) := by
  have h : dgTheta a c = dgTheta a (c - round c) := by
    rw [← dgTheta_add_int a (c - round c) (round c), sub_add_cancel]
  rw [h]
  have hr := abs_le.1 (abs_sub_round c)
  set r := c - round c
  refine (summable_dgTheta ha r).tsum_le_tsum (fun k => ?_) (summable_dgWeight (half_pos ha))
  rw [dgWeight, Real.exp_le_exp]
  have h2 : (k : ℝ) ^ 2 / 4 ≤ (k - r) ^ 2 := by
    obtain rfl | hk | hk : k = 0 ∨ 1 ≤ k ∨ k ≤ -1 := by omega
    · simpa using sq_nonneg r
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]

/-- The exponential moment of one discrete Gaussian number. -/
private theorem lintegral_exp_dgMeasure {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∫⁻ x : ℤ, ENNReal.ofReal (Real.exp (r * x)) ∂dgMeasure a
      = ENNReal.ofReal (Real.exp (r ^ 2 / (2 * a ^ 2)) * (dgTheta a (r / a ^ 2) / dgNorm a)) := by
  have h (k : ℤ) : dgMass a k * Real.exp (r * k)
      = Real.exp (r ^ 2 / (2 * a ^ 2)) / dgNorm a * Real.exp (-(a * (k - r / a ^ 2)) ^ 2 / 2) := by
    rw [dgMass, dgWeight, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hs := (summable_dgTheta ha (r / a ^ 2)).mul_left (Real.exp (r ^ 2 / (2 * a ^ 2)) / dgNorm a)
  rw [dgMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul (dgMass_pos ha _).le, h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => ?_) hs, tsum_mul_left, ← dgTheta]
  · congr 1
    ring
  · exact mul_nonneg (div_nonneg (Real.exp_pos _).le (dgNorm_pos ha).le) (Real.exp_pos _).le

/-- The exponential moment of the linear functional `⟨D, x⟩`. -/
private theorem lintegral_exp_dgVec {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * dgDot D x)) ∂dgVec a d
      = ENNReal.ofReal (Real.exp (r ^ 2 * dgSq D / (2 * a ^ 2)) * ∏ i, (dgTheta a (r * D i / a ^ 2) / dgNorm a)) := by
  have := isProbabilityMeasure_dgMeasure ha
  have h (x : Fin d → ℤ) : ENNReal.ofReal (Real.exp (r * dgDot D x)) =
      ∏ i, ENNReal.ofReal (Real.exp (r * D i * x i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, dgDot, Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [h]
  have hm (i : Fin d) : Measurable fun x : ℤ => ENNReal.ofReal (Real.exp (r * D i * x)) := measurable_of_countable _
  have hind : iIndepFun (fun (i : Fin d) (x : Fin d → ℤ) => ENNReal.ofReal (Real.exp (r * D i * x i))) (dgVec a d) :=
    iIndepFun_pi (μ := fun _ : Fin d => dgMeasure a) (X := fun i (x : ℤ) => ENNReal.ofReal (Real.exp (r * D i * x)))
      fun i => (hm i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind fun i => measurable_of_countable _]
  have h1 (i : Fin d) : ∫⁻ x : Fin d → ℤ, ENNReal.ofReal (Real.exp (r * D i * x i)) ∂dgVec a d =
      ENNReal.ofReal (Real.exp ((r * D i) ^ 2 / (2 * a ^ 2)) * (dgTheta a (r * D i / a ^ 2) / dgNorm a)) := by
    rw [← lintegral_exp_dgMeasure ha, ← (measurePreserving_eval (fun _ : Fin d => dgMeasure a) i).map_eq,
      lintegral_map (hm i) (measurable_pi_apply i)]
    rfl
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le
    (div_nonneg (dgTheta_pos ha _).le (dgNorm_pos ha).le), Finset.prod_mul_distrib, ← Real.exp_sum, dgSq,
    Finset.mul_sum, Finset.sum_div]
  simp only [mul_pow]

/-! ### Rare events -/

/-- The tail of the shifted law in the direction `D`. -/
private theorem dgVecShift_halfspace_le {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    dgVecShift a D {x | c < dgDot D x} ≤ ENNReal.ofReal ((dgNorm (a / 2) / dgNorm a) ^ d *
      Real.exp (s * dgSq D + s ^ 2 * dgSq D / (2 * a ^ 2) - s * c)) := by
  have hθ := dgNorm_pos ha
  rw [dgVecShift_eq_withDensity ha, withDensity_apply _ (MeasurableSet.of_discrete)]
  calc _ ≤ ∫⁻ x in {x | c < dgDot D x}, ENNReal.ofReal (Real.exp (-(a ^ 2 * dgSq D / 2) - s * c)) *
        ENNReal.ofReal (Real.exp ((a ^ 2 + s) * dgDot D x)) ∂dgVec a d := by
        refine setLIntegral_mono (measurable_of_countable _) fun x hx => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h : c < dgDot D x := hx
        linarith [mul_le_mul_of_nonneg_left h.le hs]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(a ^ 2 * dgSq D / 2) - s * c)) *
        ENNReal.ofReal (Real.exp ((a ^ 2 + s) * dgDot D x)) ∂dgVec a d := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
        rw [lintegral_const_mul _ (measurable_of_countable _), lintegral_exp_dgVec ha,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, mul_comm]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (le_of_eq ?_) (Real.exp_pos _).le (by
          have := (dgNorm_pos (half_pos ha)).le
          positivity))
        · refine (Finset.prod_le_prod₀ (fun i _ => div_nonneg (dgTheta_pos ha _).le hθ.le)
            fun i _ => div_le_div_of_nonneg_right (dgTheta_le ha _) hθ.le).trans (le_of_eq ?_)
          simp [div_pow]
        · congr 1
          field_simp
          ring

/-- **Rare events.** If the event `S` has the probability `Φ (-z)` under `X`, its probability under `X + D` is at most a constant
times `exp (-(z - ν)² / 2)`, where `ν = ‖D‖ / σ`. -/
private theorem rare_event_le {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (hD : 0 < dgSq D) {z : ℝ}
    (hz : Real.sqrt (dgSq D) * a ≤ z) {S : Set (Fin d → ℤ)} (hS : dgVec a d S = Curve.stdNormalCDF (-z)) :
    dgVecShift a D S ≤ ENNReal.ofReal ((1 + (dgNorm (a / 2) / dgNorm a) ^ d) *
      Real.exp (-(z - Real.sqrt (dgSq D) * a) ^ 2 / 2)) := by
  set ν := Real.sqrt (dgSq D) * a with hν
  have hν0 : 0 < ν := mul_pos (Real.sqrt_pos.2 hD) ha
  have hN : dgSq D = ν ^ 2 / a ^ 2 := by
    rw [hν, mul_pow, Real.sq_sqrt hD.le, mul_div_cancel_right₀ _ (pow_pos ha 2).ne']
  set K := (dgNorm (a / 2) / dgNorm a) ^ d with hK
  have hK0 : 0 ≤ K := pow_nonneg (div_nonneg (dgNorm_pos (half_pos ha)).le (dgNorm_pos ha).le) d
  set c := ν * z / a ^ 2 with hc
  have h1 := (halfspace_best ha D c S).1
  have h2 := dgVecShift_halfspace_le ha D (s := a ^ 2 * (z - ν) / ν)
    (div_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.2 hz)) hν0.le) c
  rw [← hK, show a ^ 2 * (z - ν) / ν * dgSq D + (a ^ 2 * (z - ν) / ν) ^ 2 * dgSq D / (2 * a ^ 2)
      - a ^ 2 * (z - ν) / ν * c = -(z - ν) ^ 2 / 2 by rw [hN, hc]; field_simp; ring] at h2
  have h3 : dgVec a d (S \ {x | c < dgDot D x}) ≤ ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)) := by
    refine (measure_mono sdiff_subset).trans ?_
    rw [hS, ← ofReal_Phi]
    exact ENNReal.ofReal_le_ofReal (Phi_neg_le_exp (hν0.le.trans hz))
  have h4 : dgVecShift a D (S \ {x | c < dgDot D x}) ≤ ENNReal.ofReal (Real.exp (-(z - ν) ^ 2 / 2)) := by
    refine (h1.trans (mul_le_mul_right h3 _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    rw [hN, hc]
    field_simp
    ring
  calc dgVecShift a D S ≤ dgVecShift a D (S \ {x | c < dgDot D x}) + dgVecShift a D {x | c < dgDot D x} := by
        refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
        by_cases hxc : x ∈ {x | c < dgDot D x}
        · exact Or.inr hxc
        · exact Or.inl ⟨hx, hxc⟩
    _ ≤ ENNReal.ofReal (Real.exp (-(z - ν) ^ 2 / 2)) + ENNReal.ofReal (K * Real.exp (-(z - ν) ^ 2 / 2)) := add_le_add h4 h2
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hK0 (Real.exp_pos _).le)]
        congr 1
        ring

/-- A lower bound for the normal tail: a constant times `exp (-y² / 2)` is at most `Φ (-(y - δ))` for large `y`. -/
private theorem exists_const_mul_exp_le (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, ∀ y, M ≤ y → K * Real.exp (-y ^ 2 / 2) ≤ Phi (-(y - δ)) := by
  set h := δ / 2 with hh
  have hh0 : 0 < h := half_pos hδ
  have ht : Tendsto (fun y : ℝ => h * (√(2 * Real.pi))⁻¹ * Real.exp (y * h - h ^ 2 / 2)) atTop atTop := by
    have : 0 < h * (√(2 * Real.pi))⁻¹ := by positivity
    refine Tendsto.const_mul_atTop this (Real.tendsto_exp_atTop.comp ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hh0)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually_ge_atTop K)
  refine ⟨max M δ, fun y hy => ?_⟩
  have hy1 := hM y ((le_max_left _ _).trans hy)
  have hy2 : δ ≤ y := (le_max_right _ _).trans hy
  -- the mean value theorem on an interval of the length `h`
  obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope Phi phi (show -(y - h) < -(y - δ) by rw [hh] at *; linarith)
    continuous_Phi.continuousOn fun x _ => hasDerivAt_Phi x
  have hlen : -(y - δ) - -(y - h) = h := by rw [hh]; ring
  rw [hlen, eq_div_iff hh0.ne'] at hx'
  have hphi : phi (y - h) ≤ phi x := by
    rw [phi_eq, phi_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : 0 ≤ y - δ := by linarith
    nlinarith [hx.1, hx.2]
  calc K * Real.exp (-y ^ 2 / 2)
      ≤ h * (√(2 * Real.pi))⁻¹ * Real.exp (y * h - h ^ 2 / 2) * Real.exp (-y ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hy1 (Real.exp_pos _).le
    _ = phi (y - h) * h := by
        rw [mul_assoc, ← Real.exp_add, phi_eq, show y * h - h ^ 2 / 2 + -y ^ 2 / 2 = -(y - h) ^ 2 / 2 by ring]
        ring
    _ ≤ phi x * h := mul_le_mul_of_nonneg_right hphi hh0.le
    _ ≤ Phi (-(y - δ)) := by
        rw [hx']
        linarith [Phi_pos (-(y - h))]

/-- For rare events each parameter `μ' > ‖D‖ / σ` is sufficient. -/
private theorem exists_tail {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (hD : 0 < dgSq D) {μ' : ℝ}
    (hμ' : Real.sqrt (dgSq D) * a < μ') :
    ∃ M, ∀ S : Set (Fin d → ℤ), ∀ w ≤ -M, dgVec a d S = Curve.stdNormalCDF w →
      dgVecShift a D S ≤ Curve.stdNormalCDF (w + μ') := by
  obtain ⟨M, hM⟩ := exists_const_mul_exp_le (1 + (dgNorm (a / 2) / dgNorm a) ^ d) (sub_pos.2 hμ')
  refine ⟨max M 0 + Real.sqrt (dgSq D) * a, fun S w hw hS => ?_⟩
  have h1 := le_max_left M 0
  have h2 := le_max_right M 0
  refine (rare_event_le ha D hD (z := -w) (by linarith) (by rwa [neg_neg])).trans ?_
  rw [← ofReal_Phi]
  refine ENNReal.ofReal_le_ofReal ((hM _ (by linarith)).trans (le_of_eq ?_))
  congr 1
  ring

/-- The mirror image `x ↦ D - x` exchanges the two laws of the pair. -/
private theorem dgVec_map_sub {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    (dgVec a d).map (fun x => D - x) = dgVecShift a D ∧ (dgVecShift a D).map (fun x => D - x) = dgVec a d := by
  have h0 := isProbabilityMeasure_dgMeasure ha
  have hQi (k : Fin d) := isProbabilityMeasure_dgShift ha (D k)
  have h1 (i : Fin d) := dgMeasure_map_sub ha (D i)
  have i1 (i : Fin d) : IsProbabilityMeasure ((dgMeasure a).map fun x => D i - x) := by rw [(h1 i).1]; infer_instance
  have i2 (i : Fin d) : IsProbabilityMeasure ((dgShift a (D i)).map fun x => D i - x) := by rw [(h1 i).2]; infer_instance
  constructor
  · have h := Measure.pi_map_pi (μ := fun _ : Fin d => dgMeasure a) (f := fun i x => D i - x)
      fun i => (measurable_of_countable _).aemeasurable
    simp_rw [(h1 _).1, ← dgVecShift_eq_pi ha] at h
    exact h
  · have h := Measure.pi_map_pi (μ := fun i : Fin d => dgShift a (D i)) (f := fun i x => D i - x)
      fun i => (measurable_of_countable _).aemeasurable
    simp_rw [(h1 _).2, ← dgVecShift_eq_pi ha] at h
    exact h

/-- The same for the reversed pair. -/
private theorem exists_tail' {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (hD : 0 < dgSq D) {μ' : ℝ}
    (hμ' : Real.sqrt (dgSq D) * a < μ') :
    ∃ M, ∀ S : Set (Fin d → ℤ), ∀ w ≤ -M, dgVecShift a D S = Curve.stdNormalCDF w →
      dgVec a d S ≤ Curve.stdNormalCDF (w + μ') := by
  obtain ⟨M, hM⟩ := exists_tail ha D hD hμ'
  obtain ⟨e1, e2⟩ := dgVec_map_sub ha D
  refine ⟨M, fun S w hw hS => ?_⟩
  have hm : Measurable fun x : Fin d → ℤ => D - x := measurable_of_countable _
  have h := hM ((fun x => D - x) ⁻¹' S) w hw
  rw [← Measure.map_apply hm (MeasurableSet.of_discrete), ← Measure.map_apply hm (MeasurableSet.of_discrete), e1, e2] at h
  exact h hS

/-! ### The strict inequality -/

private theorem dgMuStar_pos' {a : ℝ} (ha : 0 < a) : 0 < dgMuStar a := ha.trans (lt_dgMuStar ha)

/-- **The composition bound is not attained if two coordinates change.** If `D i ≠ 0` and `D j ≠ 0` for two coordinates `i ≠ j`, then
the pair `(X, X + D)` is `μ`-GDP in both directions for some `μ` that is strictly smaller than the composition bound
`dgMuVec a D = √(∑ i, dgMuShift a |D i| ²)`. -/
theorem exists_lt_dgMuVec_symIndist {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) (hi : D i ≠ 0)
    (hj : D j ≠ 0) :
    ∃ μ, 0 ≤ μ ∧ μ < dgMuVec a D ∧ SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D) := by
  have := isProbabilityMeasure_dgVec ha d
  have := isProbabilityMeasure_dgVecShift ha D
  have hD : 0 < dgSq D := Finset.sum_pos' (fun k _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩
  obtain ⟨μ', h1, h2⟩ := exists_between (norm_mul_lt_dgMuVec ha D ⟨i, hi⟩)
  have hB : 0 < dgMuVec a D := (by positivity : 0 ≤ Real.sqrt (∑ i, (D i : ℝ) ^ 2) * a).trans_lt (h1.trans h2)
  obtain ⟨M₁, hM₁⟩ := exists_tail ha D hD h1
  obtain ⟨M₂, hM₂⟩ := exists_tail' ha D hD h1
  have hgap (z : ℝ) : ∃ C, MeasurableSet C ∧ dgVecShift a D C < Curve.gdp (dgMuVec a D) (dgVec a d C) ∧ ∀ S, MeasurableSet S →
      (dgVecShift a D).real S - Real.exp (-dgMuVec a D * z - dgMuVec a D ^ 2 / 2) * (dgVec a d).real S
        ≤ (dgVecShift a D).real C - Real.exp (-dgMuVec a D * z - dgMuVec a D ^ 2 / 2) * (dgVec a d).real C := by
    -- the half-space with the slope of the Gaussian curve at the level `z`
    obtain ⟨c, hc⟩ : ∃ c, a ^ 2 * c - a ^ 2 * dgSq D / 2 = -dgMuVec a D * z - dgMuVec a D ^ 2 / 2 := by
      refine ⟨(-dgMuVec a D * z - dgMuVec a D ^ 2 / 2 + a ^ 2 * dgSq D / 2) / a ^ 2, ?_⟩
      rw [mul_div_cancel₀ _ (pow_pos ha 2).ne']
      ring
    refine ⟨{x | c < dgDot D x}, MeasurableSet.of_discrete, halfspace_lt ha D hij hi hj c, fun S _ => ?_⟩
    rw [← hc]
    exact halfspace_best_real ha D c S
  obtain ⟨μ, hμ0, hμ, h⟩ := exists_lt_indist_gdp (M := max M₁ M₂) hB h2 (symIndist_gdp_dgVecShift ha D).1 hgap
    (fun S _ w hw => hM₁ S w (hw.trans (neg_le_neg (le_max_left _ _))))
    (fun S _ w hw => hM₂ S w (hw.trans (neg_le_neg (le_max_right _ _))))
  exact ⟨μ, hμ0, hμ, h, h.gdp_symm⟩

/-- An integer vector with a norm larger than `1` has an entry of at least `2`, or two nonzero entries. -/
private theorem two_le_or_two_ne_zero {d : ℕ} (D : Fin d → ℤ) (hD : 1 < ∑ i, (D i : ℝ) ^ 2) :
    (∃ i, 2 ≤ (D i).natAbs) ∨ ∃ i j, i ≠ j ∧ D i ≠ 0 ∧ D j ≠ 0 := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have hle : ∑ i, (D i : ℝ) ^ 2 ≤ 1 := by
    by_cases h0 : ∃ i, D i ≠ 0
    · obtain ⟨i, hi⟩ := h0
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [h2 i j hj.symm hi]; simp) (by simp), sq_le_one_iff_abs_le_one]
      have := h1 i
      rw [← Int.cast_abs]
      exact_mod_cast (by rw [Int.abs_eq_natAbs]; omega : |D i| ≤ 1)
    · push Not at h0
      simp [h0]
  linarith

/-- **The constant `Δ · μ*` is not attained for one shift.** Let `D` be an integer vector with `‖D‖₂ > 1`; so `D` is not zero and
not a unit vector `± e i`. Then the pair `(X, X + D)` is `μ`-GDP in both directions for some `μ < ‖D‖₂ · μ*`. -/
theorem exists_lt_norm_mul_symIndist {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ)
    (hD : 1 < Real.sqrt (∑ i, (D i : ℝ) ^ 2)) :
    ∃ μ, 0 ≤ μ ∧ μ < Real.sqrt (∑ i, (D i : ℝ) ^ 2) * dgMuStar a ∧
      SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D) := by
  rcases two_le_or_two_ne_zero D ((Real.lt_sqrt zero_le_one).1 hD |>.trans_eq' (by norm_num)) with h | ⟨i, j, hij, hi, hj⟩
  · exact ⟨dgMuVec a D, Real.sqrt_nonneg _, dgMuVec_lt ha D h, symIndist_gdp_dgVecShift ha D⟩
  · obtain ⟨μ, h0, h1, h2⟩ := exists_lt_dgMuVec_symIndist ha D hij hi hj
    exact ⟨μ, h0, h1.trans_le (dgMuVec_le ha D), h2⟩

/-- One parameter for all vectors of a fixed dimension `d`: there are finitely many vectors. -/
private theorem exists_lt_mul_forall_symIndist_aux {a Δ : ℝ} (ha : 0 < a) (hΔ : 1 < Δ) (d : ℕ) :
    ∃ μ, 0 ≤ μ ∧ μ < Δ * dgMuStar a ∧ ∀ D : Fin d → ℤ, Real.sqrt (∑ i, (D i : ℝ) ^ 2) ≤ Δ →
      SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D) := by
  have hpos := dgMuStar_pos' ha
  have hΔ0 : 0 < Δ := one_pos.trans hΔ
  -- the result for one vector
  have h1 (D : Fin d → ℤ) : ∃ μ, μ < Δ * dgMuStar a ∧ (Real.sqrt (∑ i, (D i : ℝ) ^ 2) ≤ Δ →
      SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D)) := by
    by_cases h : 1 < Real.sqrt (∑ i, (D i : ℝ) ^ 2)
    · obtain ⟨μ, _, h2, h3⟩ := exists_lt_norm_mul_symIndist ha D h
      by_cases h4 : Real.sqrt (∑ i, (D i : ℝ) ^ 2) ≤ Δ
      · exact ⟨μ, h2.trans_le (mul_le_mul_of_nonneg_right h4 hpos.le), fun _ => h3⟩
      · exact ⟨0, by positivity, fun h5 => absurd h5 h4⟩
    · exact ⟨1 * dgMuStar a, mul_lt_mul_of_pos_right hΔ hpos,
        fun _ => symIndist_gdp_dgVecShift_of_norm_le ha D (not_lt.1 h)⟩
  choose f hf1 hf2 using h1
  -- there are finitely many vectors
  have hfin : {D : Fin d → ℤ | Real.sqrt (∑ i, (D i : ℝ) ^ 2) ≤ Δ}.Finite := by
    refine (Set.finite_Icc (fun _ => -⌈Δ⌉) fun _ => ⌈Δ⌉).subset fun D hD => ?_
    have h2 (i : Fin d) : |(D i : ℝ)| ≤ ⌈Δ⌉ := by
      rw [← Real.sqrt_sq_eq_abs]
      refine (Real.sqrt_le_sqrt ?_).trans ((show _ ≤ Δ from hD).trans (Int.le_ceil Δ))
      exact Finset.single_le_sum (f := fun i => (D i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have h3 (i : Fin d) : |D i| ≤ ⌈Δ⌉ := by exact_mod_cast h2 i
    exact ⟨fun i => (abs_le.1 (h3 i)).1, fun i => (abs_le.1 (h3 i)).2⟩
  obtain ⟨F, hF⟩ := hfin.exists_finset
  refine ⟨(insert 0 (F.image f)).max' (Finset.insert_nonempty _ _), Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_,
    fun D hD => (hf2 D hD).mono (Curve.gdp_mono (Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f ((hF D).2 hD)))))⟩
  rw [Finset.max'_lt_iff]
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · positivity
  · obtain ⟨D, _, rfl⟩ := Finset.mem_image.1 hy
    exact hf1 D

/-- A coordinate that does not change can be removed. -/
private theorem symIndist_of_zero {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {n : ℕ} (D : Fin (n + 1) → ℤ) {i : Fin (n + 1)}
    (hi : D i = 0) (h : SymIndist (Curve.gdp μ) (dgVec a n) (dgVecShift a fun k => D (i.succAbove k))) :
    SymIndist (Curve.gdp μ) (dgVec a (n + 1)) (dgVecShift a D) := by
  have := isProbabilityMeasure_dgMeasure ha
  have (k : Fin (n + 1)) := isProbabilityMeasure_dgShift ha (D k)
  have h0 := isProbabilityMeasure_dgVec ha (n + 1)
  have h1 := isProbabilityMeasure_dgVecShift ha D
  have hP := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => dgMeasure a) i).symm
  have hQ := (measurePreserving_piFinSuccAbove (fun k : Fin (n + 1) => dgShift a (D k)) i).symm
  have hi0 : dgShift a (D i) = dgMeasure a := by simp [hi, dgShift]
  have h2 := h.1
  rw [dgVecShift_eq_pi ha, dgVec] at h2
  have hc := (gdp_composes 0 μ).comp (dgMeasure a) (dgShift a (D i))
    (Kernel.const ℤ (Measure.pi fun _ : Fin n => dgMeasure a))
    (Kernel.const ℤ (Measure.pi fun k : Fin n => dgShift a (D (i.succAbove k))))
    (by rw [hi0, Curve.gdp_zero]; exact Indist.refl _) (fun ω => by simpa only [Kernel.const_apply] using h2)
  rw [Measure.compProd_const, Measure.compProd_const, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hμ] at hc
  have h3 : Indist (Curve.gdp μ) (dgVec a (n + 1)) (dgVecShift a D) := by
    rw [dgVecShift_eq_pi ha, dgVec, ← hP.map_eq, ← hQ.map_eq]
    exact hc.map (MeasurableEquiv.measurable _)
  exact ⟨h3, h3.gdp_symm⟩

/-- **The constant `Δ · μ*` is not attained for a sensitivity `Δ > 1`.** For each `Δ > 1` there is one `μ < Δ · μ*` such that the pair
`(X, X + D)` is `μ`-GDP in both directions for all dimensions `d` and all integer vectors `D` with `‖D‖₂ ≤ Δ`. -/
theorem exists_lt_mul_forall_symIndist {a Δ : ℝ} (ha : 0 < a) (hΔ : 1 < Δ) :
    ∃ μ, 0 ≤ μ ∧ μ < Δ * dgMuStar a ∧ ∀ (d : ℕ) (D : Fin d → ℤ), Real.sqrt (∑ i, (D i : ℝ) ^ 2) ≤ Δ →
      SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D) := by
  choose f hf0 hf1 hf2 using exists_lt_mul_forall_symIndist_aux ha hΔ
  -- the dimensions up to `N` are sufficient
  obtain ⟨N, hN⟩ := exists_nat_gt (Δ ^ 2)
  have hne : ((Finset.range (N + 1)).image f).Nonempty := by simp
  set μ := ((Finset.range (N + 1)).image f).max' hne with hμ
  have hle (d : ℕ) (hd : d ≤ N) : f d ≤ μ :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega)))
  have hμ0 : 0 ≤ μ := (hf0 0).trans (hle 0 N.zero_le)
  refine ⟨μ, hμ0, ?_, fun d => ?_⟩
  · rw [hμ, Finset.max'_lt_iff]
    intro y hy
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hy
    exact hf1 d
  induction d with
  | zero => exact fun D hD => (hf2 0 D hD).mono (Curve.gdp_mono (hle 0 N.zero_le))
  | succ n ih =>
    intro D hD
    by_cases hn : n + 1 ≤ N
    · exact (hf2 _ D hD).mono (Curve.gdp_mono (hle _ hn))
    -- one coordinate does not change
    have hsq : ∑ i, (D i : ℝ) ^ 2 ≤ Δ ^ 2 := (Real.sqrt_le_left (by linarith)).1 hD
    obtain ⟨i, hi⟩ : ∃ i, D i = 0 := by
      by_contra! h0
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ ∑ i, (D i : ℝ) ^ 2 := by
        calc ((n + 1 : ℕ) : ℝ) = ∑ _i : Fin (n + 1), (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => by
              have : 1 ≤ D i ^ 2 := Int.add_one_le_iff.2 (sq_pos_of_ne_zero (h0 i))
              exact_mod_cast this
      have h2 : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 1)
      linarith
    refine symIndist_of_zero ha hμ0 D hi (ih _ ?_)
    rw [Fin.sum_univ_succAbove _ i, hi] at hD
    simpa using hD

/-! ### The affinity of a Gaussian-DP pair -/

section Affinity

/-- The constant `∫ exp (-|s| / 2) ds`, written as an integral of `min 1 (exp s) * exp (-s / 2)`. -/
private noncomputable def affConst : ℝ≥0∞ := ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-s / 2) * min 1 (Real.exp s))

private theorem affConst_ne_zero : affConst ≠ 0 := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-s / 2) * min 1 (Real.exp s)) := by fun_prop
  rw [affConst, Ne, lintegral_eq_zero_iff hm]
  intro h
  have h1 : ∀ᵐ s : ℝ, False := h.mono fun s hs => by
    have : 0 < Real.exp (-s / 2) * min 1 (Real.exp s) := mul_pos (Real.exp_pos _) (lt_min one_pos (Real.exp_pos _))
    exact (ENNReal.ofReal_pos.2 this).ne' hs
  simp [ae_iff] at h1

private theorem affConst_ne_top : affConst ≠ ⊤ := by
  have hi : Integrable fun s : ℝ => 8 * (1 + s ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul 8
  refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_)
  -- the integrand is at most `exp (-|s| / 2)`
  have h1 : Real.exp (-s / 2) * min 1 (Real.exp s) ≤ Real.exp (-(|s| / 2)) := by
    rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      calc _ ≤ Real.exp (-s / 2) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
        _ = _ := by rw [mul_one]; congr 1; ring
    · rw [h]
      calc _ ≤ Real.exp (-s / 2) * Real.exp s := mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine h1.trans ?_
  have h2 := Real.quadratic_le_exp_of_nonneg (div_nonneg (abs_nonneg s) zero_le_two)
  have h3 : (1 + s ^ 2) / 8 ≤ Real.exp (|s| / 2) := by nlinarith [sq_abs s, abs_nonneg s]
  rw [Real.exp_neg]
  calc (Real.exp (|s| / 2))⁻¹ ≤ ((1 + s ^ 2) / 8)⁻¹ := inv_anti₀ (by positivity) h3
    _ = 8 * (1 + s ^ 2)⁻¹ := by rw [inv_div, div_eq_mul_inv]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The minimum of the two densities, with the slope `exp s`. -/
private noncomputable def minInt (P : Measure Ω) (ℓ : Ω → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (min 1 (Real.exp (s + ℓ x))) ∂P

/-- The affinity is an integral of the minima over all slopes. -/
private theorem lintegral_minInt (P : Measure Ω) [SFinite P] {ℓ : Ω → ℝ} (hℓ : Measurable ℓ) :
    ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-s / 2)) * minInt P ℓ s
      = affConst * ∫⁻ x, ENNReal.ofReal (Real.exp (ℓ x / 2)) ∂P := by
  have h1 (s : ℝ) : ENNReal.ofReal (Real.exp (-s / 2)) * minInt P ℓ s =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-s / 2) * min 1 (Real.exp (s + ℓ x))) ∂P := by
    rw [minInt, ← lintegral_const_mul _ (by fun_prop)]
    simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  -- translate the slope
  rw [affConst, ← lintegral_add_right_eq_self (fun s : ℝ => ENNReal.ofReal (Real.exp (-s / 2) * min 1 (Real.exp s))) (ℓ x),
    mul_comm, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun s => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  congr 3
  ring

/-- The set where the first density is the smaller one gives the minimum. -/
private theorem minInt_eq (P : Measure Ω) {ℓ : Ω → ℝ} (hℓ : Measurable ℓ) (s : ℝ) :
    minInt P ℓ s = P {x | 0 ≤ s + ℓ x} + ENNReal.ofReal (Real.exp s) *
      (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x))) {x | 0 ≤ s + ℓ x}ᶜ := by
  have hA : MeasurableSet {x | 0 ≤ s + ℓ x} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [minInt, ← lintegral_add_compl _ hA, withDensity_apply _ hA.compl, ← lintegral_const_mul _ (by fun_prop)]
  congr 1
  · rw [← setLIntegral_one]
    refine setLIntegral_congr_fun hA fun x hx => ?_
    rw [min_eq_left (Real.one_le_exp hx), ENNReal.ofReal_one]
  · refine setLIntegral_congr_fun hA.compl fun x hx => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.2 (not_le.1 (show ¬ 0 ≤ s + ℓ x from hx)).le)]

/-- Each other set gives at least the minimum. -/
private theorem minInt_le (P : Measure Ω) {ℓ : Ω → ℝ} (hℓ : Measurable ℓ) (s : ℝ) {E : Set Ω} (hE : MeasurableSet E) :
    minInt P ℓ s ≤ P E + ENNReal.ofReal (Real.exp s) *
      (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x))) Eᶜ := by
  rw [minInt, ← lintegral_add_compl _ hE, withDensity_apply _ hE.compl, ← lintegral_const_mul _ (by fun_prop)]
  refine add_le_add ?_ ?_
  · rw [← setLIntegral_one]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- The logarithm of the likelihood ratio of `N(μ, 1)` and `N(0, 1)`. -/
private noncomputable def gaussLog (μ x : ℝ) : ℝ := μ * x - μ ^ 2 / 2

private theorem measurable_gaussLog (μ : ℝ) : Measurable (gaussLog μ) := by
  unfold gaussLog
  fun_prop

private theorem gaussianReal_eq (μ : ℝ) :
    gaussianReal μ 1 = (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (Real.exp (gaussLog μ x)) :=
  gaussianReal_eq_withDensity μ

/-- The minimum of a Gaussian pair is at most the value of a half-line. -/
private theorem minInt_gauss_le (μ s w : ℝ) :
    minInt (gaussianReal 0 1) (gaussLog μ) s ≤ Curve.stdNormalCDF w +
      ENNReal.ofReal (Real.exp s) * (1 - Curve.stdNormalCDF (w + μ)) := by
  have h := minInt_le (gaussianReal 0 1) (measurable_gaussLog μ) s (measurableSet_Ioi (a := -w))
  have h1 (m : ℝ) : gaussianReal m 1 (Ioi (-w)) = Curve.stdNormalCDF (w + m) := by
    rw [← ofReal_Phi, show w + m = m - -w by ring, ← gaussianReal_real_Ioi, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rwa [← gaussianReal_eq, prob_compl_eq_one_sub measurableSet_Ioi, h1, h1, add_zero] at h

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : Ω → ℝ}

/-- For a `μ`-GDP pair, the minimum is at least the minimum of the Gaussian pair. -/
private theorem minInt_gauss_le_minInt {μ : ℝ} (hℓ : Measurable ℓ)
    (hQ : IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x))))
    (h : Indist (Curve.gdp μ) P (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x)))) (s : ℝ) :
    minInt (gaussianReal 0 1) (gaussLog μ) s ≤ minInt P ℓ s := by
  have hA : MeasurableSet {x | 0 ≤ s + ℓ x} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [minInt_eq P hℓ s]
  set A := {x | 0 ≤ s + ℓ x}
  have hAQ := h hA
  rw [prob_compl_eq_one_sub hA]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right (tsub_le_tsub_left hAQ 1) _) _)
  rcases eq_or_ne (P A) 0 with h0 | h0
  · have h1 := minInt_le (gaussianReal 0 1) (measurable_gaussLog μ) s MeasurableSet.empty
    rw [← gaussianReal_eq] at h1
    simpa [h0, Curve.gdp_apply_zero] using h1
  rcases eq_or_ne (P A) 1 with h1 | h1
  · have h2 := minInt_le (gaussianReal 0 1) (measurable_gaussLog μ) s MeasurableSet.univ
    rw [← gaussianReal_eq] at h2
    simpa [h1, Curve.gdp_apply_one] using h2
  obtain ⟨w, hw⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0) (lt_of_le_of_ne prob_le_one h1)
  rw [← hw, Curve.gdp_stdNormalCDF]
  exact minInt_gauss_le μ s w

omit [IsProbabilityMeasure P] in
/-- The strict form: for a fixed level `w` there is one exceptional slope. -/
private theorem minInt_gauss_lt_minInt {μ : ℝ} (hμ : 0 < μ) (hℓ : Measurable ℓ)
    (hQ : IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x))))
    (h : Indist (Curve.gdp μ) P (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x)))) {s w : ℝ}
    (hw : P {x | 0 ≤ s + ℓ x} = Curve.stdNormalCDF w) (hs : s ≠ μ * w + μ ^ 2 / 2) :
    minInt (gaussianReal 0 1) (gaussLog μ) s < minInt P ℓ s := by
  have hA : MeasurableSet {x | 0 ≤ s + ℓ x} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [minInt_eq P hℓ s]
  have hAQ := h hA
  rw [prob_compl_eq_one_sub hA]
  rw [hw, Curve.gdp_stdNormalCDF] at hAQ
  rw [hw]
  refine lt_of_lt_of_le ?_ (add_le_add_right (mul_le_mul_right (tsub_le_tsub_left hAQ 1) _) _)
  -- the best half-line for the slope `exp s` has the level `z ≠ w`
  obtain ⟨z, hz⟩ : ∃ z, s = μ * z + μ ^ 2 / 2 := ⟨(s - μ ^ 2 / 2) / μ, by field_simp; ring⟩
  have hwz : w ≠ z := by
    rintro rfl
    exact hs hz
  refine (minInt_gauss_le μ s z).trans_lt ?_
  have e (y : ℝ) : Curve.stdNormalCDF y + ENNReal.ofReal (Real.exp s) * (1 - Curve.stdNormalCDF (y + μ)) =
      ENNReal.ofReal (Phi y + Real.exp s * (1 - Phi (y + μ))) := by
    rw [← ofReal_Phi, ← ofReal_Phi, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Phi_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (Phi_pos _).le
        (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Phi_lt_one _).le))]
  rw [e, e]
  refine (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg (Phi_pos _)
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Phi_lt_one _).le)))).2 ?_
  have h3 := mul_lt_mul_of_pos_left (Phi_tangent_lt hμ hwz) (Real.exp_pos s)
  have h4 : Real.exp s * Real.exp (-μ * z - μ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, hz]
    ring_nf
    exact Real.exp_zero
  have h5 (y : ℝ) : Real.exp s * (Phi (y + μ) - Real.exp (-μ * z - μ ^ 2 / 2) * Phi y) =
      Real.exp s * Phi (y + μ) - Phi y := by
    linear_combination -Phi y * h4
  rw [h5, h5] at h3
  linarith

private theorem gauss_affinity (μ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (gaussLog μ x / 2)) ∂gaussianReal 0 1 = ENNReal.ofReal (Real.exp (-μ ^ 2 / 8)) := by
  have h (x : ℝ) : Real.exp (gaussLog μ x / 2) = Real.exp (-μ ^ 2 / 4) * Real.exp (μ / 2 * x) := by
    rw [← Real.exp_add, gaussLog]
    congr 1
    ring
  have hi := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (μ / 2)).const_mul (Real.exp (-μ ^ 2 / 4))
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity), integral_const_mul]
  have h1 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (μ / 2)
  rw [mgf] at h1
  rw [h1, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- **The affinity of a `μ`-GDP pair.** Let `Q` have the density `exp ℓ` for `P`. If `(P, Q)` is `μ`-GDP, then the affinity
`∫ √(dQ/dP) dP` is at least `exp (-μ² / 8)`, the affinity of the pair `N(0, 1)`, `N(μ, 1)`. -/
theorem exp_le_affinity_of_indist_gdp {μ : ℝ} (hℓ : Measurable ℓ)
    (hQ : IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x))))
    (h : Indist (Curve.gdp μ) P (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x)))) :
    ENNReal.ofReal (Real.exp (-μ ^ 2 / 8)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (ℓ x / 2)) ∂P := by
  rw [← gauss_affinity, ← ENNReal.mul_le_mul_iff_right affConst_ne_zero affConst_ne_top,
    ← lintegral_minInt _ (measurable_gaussLog μ), ← lintegral_minInt _ hℓ]
  exact lintegral_mono fun s => mul_le_mul_right (minInt_gauss_le_minInt hℓ hQ h s) _

/-- The strict form, if the best tests do not change on an interval of slopes. -/
private theorem exp_lt_affinity {μ : ℝ} (hμ : 0 < μ) (hℓ : Measurable ℓ)
    (hQ : IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x))))
    (h : Indist (Curve.gdp μ) P (P.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x)))) {s₁ s₂ w : ℝ} (hs : s₁ < s₂)
    (hw : ∀ s ∈ Ioo s₁ s₂, P {x | 0 ≤ s + ℓ x} = Curve.stdNormalCDF w) :
    ENNReal.ofReal (Real.exp (-μ ^ 2 / 8)) < ∫⁻ x, ENNReal.ofReal (Real.exp (ℓ x / 2)) ∂P := by
  rw [← gauss_affinity, ← ENNReal.mul_lt_mul_iff_right affConst_ne_zero affConst_ne_top,
    ← lintegral_minInt _ (measurable_gaussLog μ), ← lintegral_minInt _ hℓ]
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-s / 2)) * minInt P ℓ s := by
    refine Measurable.mul (by fun_prop) ?_
    unfold minInt
    exact Measurable.lintegral_prod_right' (f := fun p : ℝ × Ω => ENNReal.ofReal (min 1 (Real.exp (p.1 + ℓ p.2))))
      (by fun_prop)
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on hm.aemeasurable ?_
    (Eventually.of_forall fun s => mul_le_mul_right (minInt_gauss_le_minInt hℓ hQ h s) _)
    (s := Ioo s₁ s₂ \ {μ * w + μ ^ 2 / 2}) ?_ (Eventually.of_forall fun s hs => ?_)
  · rw [lintegral_minInt _ (measurable_gaussLog μ), gauss_affinity]
    exact ENNReal.mul_ne_top affConst_ne_top ENNReal.ofReal_ne_top
  · rw [measure_sdiff_null (measure_singleton _), Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hs)).ne'
  · exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
      (minInt_gauss_lt_minInt hμ hℓ hQ h (hw s hs.1) hs.2)

end Affinity

/-! ### The lower bound with the odd coordinates -/

/-- The theta sum at an integer is `dgNorm`, and at an integer plus `1 / 2` it is `dgTheta a (1 / 2)`. -/
private theorem dgTheta_half_int (a : ℝ) (n : ℤ) :
    dgTheta a ((n : ℝ) / 2) = if Odd n then dgTheta a (1 / 2) else dgTheta a 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [← dgTheta_add_int a (1 / 2) m]
    congr 1
    push_cast
    ring
  · obtain ⟨m, rfl⟩ := Int.not_odd_iff_even.1 h
    rw [← dgTheta_add_int a 0 m]
    congr 1
    push_cast
    ring

/-- The sum of the two theta sums is the theta sum of the lattice of the half-integers. -/
private theorem dgTheta_zero_add_half {a : ℝ} (ha : 0 < a) : dgTheta a 0 + dgTheta a (1 / 2) = dgNorm (a / 2) := by
  have he : HasSum ((dgWeight (a / 2)) ∘ fun k : ℤ => 2 * k) (dgTheta a 0) := by
    convert! (summable_dgTheta ha 0).hasSum using 1
    funext k
    simp only [Function.comp_apply, dgWeight]
    congr 1
    push_cast
    ring
  have ho : HasSum ((dgWeight (a / 2)) ∘ fun k : ℤ => 2 * k - 1) (dgTheta a (1 / 2)) := by
    convert! (summable_dgTheta ha (1 / 2)).hasSum using 1
    funext k
    simp only [Function.comp_apply, dgWeight]
    congr 1
    push_cast
    ring
  have ie : Function.Injective fun k : ℤ => 2 * k := fun x y h => by simp only at h; omega
  have io : Function.Injective fun k : ℤ => 2 * k - 1 := fun x y h => by simp only at h; omega
  have hc : IsCompl (Set.range fun k : ℤ => 2 * k) (Set.range fun k : ℤ => 2 * k - 1) := by
    rw [isCompl_iff, Set.disjoint_iff_inter_eq_empty, codisjoint_iff_le_sup]
    constructor
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨y, rfl⟩, z, hz⟩
      omega
    · intro x _
      rcases Int.even_or_odd' x with ⟨k, h | h⟩
      · exact Or.inl ⟨k, h.symm⟩
      · exact Or.inr ⟨k + 1, by simp only; omega⟩
  have h := HasSum.add_isCompl hc (ie.hasSum_range_iff.2 he) (io.hasSum_range_iff.2 ho)
  exact h.unique (summable_dgWeight (half_pos ha)).hasSum

/-- **The theta sum is larger at an integer centre than at a half-integer centre.** The proof uses the Poisson summation formula. -/
theorem dgTheta_half_lt {a : ℝ} (ha : 0 < a) : dgTheta a (1 / 2) < dgTheta a 0 := by
  have hπ := Real.pi_pos
  have h0 := dgTheta_zero_add_half ha
  -- Poisson summation for the parameter `b`
  have poisson {b : ℝ} (hb : 0 < b) : dgNorm b = √(2 * Real.pi) / b * dgNorm (2 * Real.pi / b) := by
    have h := Real.tsum_exp_neg_mul_int_sq (a := b ^ 2 / (2 * Real.pi)) (by positivity)
    have e1 : dgNorm b = ∑' n : ℤ, Real.exp (-Real.pi * (b ^ 2 / (2 * Real.pi)) * (n : ℝ) ^ 2) := by
      refine tsum_congr fun n => ?_
      rw [dgWeight]
      congr 1
      field_simp
    have e2 : dgNorm (2 * Real.pi / b) = ∑' n : ℤ, Real.exp (-Real.pi / (b ^ 2 / (2 * Real.pi)) * (n : ℝ) ^ 2) := by
      refine tsum_congr fun n => ?_
      rw [dgWeight]
      congr 1
      field_simp
    rw [e1, h, ← e2, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb.le, one_div_div]
  have h1 := poisson ha
  have h2 := poisson (half_pos ha)
  have h3 : dgNorm (2 * Real.pi / (a / 2)) < dgNorm (2 * Real.pi / a) := by
    have p1 : 0 < 2 * Real.pi / (a / 2) := by positivity
    have p2 : 0 < 2 * Real.pi / a := by positivity
    have p3 : 2 * Real.pi / (a / 2) = 2 * (2 * Real.pi / a) := by field_simp
    refine Summable.tsum_lt_tsum (i := 1) (fun k => ?_) ?_ (summable_dgWeight p1) (summable_dgWeight p2)
    · rw [dgWeight, dgWeight, Real.exp_le_exp, p3]
      nlinarith [sq_nonneg (2 * Real.pi / a * k)]
    · rw [dgWeight, dgWeight, Real.exp_lt_exp, p3]
      push_cast
      nlinarith [pow_pos p2 2]
  have h4 : 0 < √(2 * Real.pi) / a := by positivity
  have h5 : √(2 * Real.pi) / (a / 2) = 2 * (√(2 * Real.pi) / a) := by field_simp
  rw [h5] at h2
  rw [dgTheta_zero] at h0 ⊢
  nlinarith [mul_lt_mul_of_pos_left h3 h4]

/-- The affinity of the vector pair. -/
private theorem affinity_dgVec {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((a ^ 2 * dgDot D x - a ^ 2 * dgSq D / 2) / 2)) ∂dgVec a d
      = ENNReal.ofReal (Real.exp (-(a ^ 2 * dgSq D) / 8 -
        (#{i | Odd (D i)} : ℝ) * Real.log (dgTheta a 0 / dgTheta a (1 / 2)))) := by
  have h (x : Fin d → ℤ) : ENNReal.ofReal (Real.exp ((a ^ 2 * dgDot D x - a ^ 2 * dgSq D / 2) / 2)) =
      ENNReal.ofReal (Real.exp (-(a ^ 2 * dgSq D) / 4)) * ENNReal.ofReal (Real.exp (a ^ 2 / 2 * dgDot D x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [lintegral_const_mul _ (measurable_of_countable _), lintegral_exp_dgVec ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← mul_assoc, ← Real.exp_add]
  have h0 := dgTheta_pos ha 0
  have h1 := dgTheta_pos ha (1 / 2)
  have hp : ∏ i, (dgTheta a (a ^ 2 / 2 * D i / a ^ 2) / dgNorm a) =
      Real.exp (-((#{i | Odd (D i)} : ℝ) * Real.log (dgTheta a 0 / dgTheta a (1 / 2)))) := by
    have hi (i : Fin d) : dgTheta a (a ^ 2 / 2 * D i / a ^ 2) / dgNorm a =
        if Odd (D i) then dgTheta a (1 / 2) / dgTheta a 0 else 1 := by
      rw [show a ^ 2 / 2 * (D i : ℝ) / a ^ 2 = (D i : ℝ) / 2 by field_simp, dgTheta_half_int, ← dgTheta_zero]
      split_ifs
      · rfl
      · exact div_self h0.ne'
    simp_rw [hi]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← mul_neg, ← Real.log_inv, inv_div,
      Real.exp_nat_mul, Real.exp_log (div_pos h1 h0)]
  rw [hp, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **The lower bound with the odd coordinates.** Let `D ≠ 0` be an integer vector. If the pair `(X, X + D)` is `μ`-GDP, then
`μ²` is larger than `‖D‖² / σ² + 8 · #odd(D) · log (ϑ_0 / ϑ_{1/2})`. Here `a = 1 / σ`, and `#odd(D)` is the number of the odd entries of
`D`. -/
theorem lt_sq_of_indist_dgVecShift {a μ : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (hD : ∃ i, D i ≠ 0)
    (h : Indist (Curve.gdp μ) (dgVec a d) (dgVecShift a D)) :
    a ^ 2 * ∑ i, (D i : ℝ) ^ 2 + 8 * #{i | Odd (D i)} * Real.log (dgTheta a 0 / dgTheta a (1 / 2)) < μ ^ 2 := by
  obtain ⟨i, hi⟩ := hD
  have hP := isProbabilityMeasure_dgVec ha d
  have hQ := isProbabilityMeasure_dgVecShift ha D
  have hN : 0 < dgSq D := Finset.sum_pos' (fun k _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hlog : 0 ≤ Real.log (dgTheta a 0 / dgTheta a (1 / 2)) :=
    Real.log_nonneg ((one_le_div (dgTheta_pos ha _)).2 (dgTheta_half_lt ha).le)
  have hℓ : Measurable fun x : Fin d → ℤ => a ^ 2 * dgDot D x - a ^ 2 * dgSq D / 2 := measurable_of_countable _
  rw [dgVecShift_eq_withDensity ha] at h hQ
  -- the inequality without strictness shows `μ ≠ 0`
  have h1 := exp_le_affinity_of_indist_gdp hℓ hQ h
  rw [affinity_dgVec ha, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at h1
  have hμ : 0 < |μ| := by
    rw [abs_pos]
    rintro rfl
    nlinarith [mul_pos ha2 hN, mul_nonneg (Nat.cast_nonneg (α := ℝ) #{i | Odd (D i)}) hlog]
  -- the best test does not change for the slopes in one interval
  have hset : ∀ s ∈ Set.Ioo (a ^ 2 * dgSq D / 2 - a ^ 2) (a ^ 2 * dgSq D / 2),
      {x : Fin d → ℤ | 0 ≤ s + (a ^ 2 * dgDot D x - a ^ 2 * dgSq D / 2)} = {x | 0 < dgDot D x} := by
    rintro s ⟨hs1, hs2⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      by_contra hlt
      nlinarith [mul_nonneg ha2.le (sub_nonneg.2 (not_lt.1 hlt))]
    · intro hx
      have h3 : dgDot D x = ((∑ k, D k * x k : ℤ) : ℝ) := by simp [dgDot]
      rw [h3] at hx ⊢
      have h4 : (1 : ℝ) ≤ ((∑ k, D k * x k : ℤ) : ℝ) := by exact_mod_cast hx
      nlinarith [mul_le_mul_of_nonneg_left h4 ha2.le]
  have hsing (x : Fin d → ℤ) : 0 < dgVec a d {x} := by
    have := isProbabilityMeasure_dgMeasure ha
    rw [dgVec, Measure.pi_singleton, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    rw [dgMeasure_singleton ha]
    exact (ENNReal.ofReal_pos.2 (dgMass_pos ha _)).ne'
  have hpos : 0 < dgVec a d {x | 0 < dgDot D x} := by
    refine (hsing D).trans_le (measure_mono (Set.singleton_subset_iff.2 ?_))
    have : dgDot D D = dgSq D := Finset.sum_congr rfl fun k _ => (sq _).symm
    exact hN.trans_eq this.symm
  have hlt : dgVec a d {x | 0 < dgDot D x} < 1 := by
    refine lt_of_le_of_ne prob_le_one fun h1 => ?_
    have h2 := (prob_compl_eq_zero_iff (MeasurableSet.of_discrete)).2 h1
    refine (hsing 0).ne' (measure_mono_null (Set.singleton_subset_iff.2 ?_) h2)
    simp [dgDot]
  obtain ⟨w, hw⟩ := Curve.exists_stdNormalCDF_eq hpos hlt
  have h2 := exp_lt_affinity hμ hℓ hQ (h.mono (Curve.gdp_mono (le_abs_self μ))) (sub_lt_self _ ha2)
    fun s hs => by rw [hset s hs, hw]
  rw [affinity_dgVec ha, sq_abs, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at h2
  rw [← dgSq]
  linarith

/-- The same lower bound for each integer vector, `D = 0` included, without strictness. -/
theorem le_sq_of_indist_dgVecShift {a μ : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ)
    (h : Indist (Curve.gdp μ) (dgVec a d) (dgVecShift a D)) :
    a ^ 2 * ∑ i, (D i : ℝ) ^ 2 + 8 * #{i | Odd (D i)} * Real.log (dgTheta a 0 / dgTheta a (1 / 2)) ≤ μ ^ 2 := by
  by_cases hD : ∃ i, D i ≠ 0
  · exact (lt_sq_of_indist_dgVecShift ha D hD h).le
  · push Not at hD
    simp [hD, sq_nonneg]

/-- **The parameter `‖D‖₂ / σ` of the continuous Gaussian mechanism is too small for each integer vector `D ≠ 0`.** -/
theorem norm_mul_lt_of_indist_dgVecShift {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {d : ℕ} (D : Fin d → ℤ) (hD : ∃ i, D i ≠ 0)
    (h : Indist (Curve.gdp μ) (dgVec a d) (dgVecShift a D)) :
    Real.sqrt (∑ i, (D i : ℝ) ^ 2) * a < μ := by
  have h1 := lt_sq_of_indist_dgVecShift ha D hD h
  have hlog : 0 ≤ Real.log (dgTheta a 0 / dgTheta a (1 / 2)) :=
    Real.log_nonneg ((one_le_div (dgTheta_pos ha _)).2 (dgTheta_half_lt ha).le)
  refine lt_of_pow_lt_pow_left₀ 2 hμ ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #{i | Odd (D i)}) hlog]

end DPLean
