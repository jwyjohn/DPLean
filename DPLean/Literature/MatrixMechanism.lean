import DPLean.Paper.Result2Adaptive
import DPLean.Core.GaussianTight

/-!
# Correlated noise (the matrix mechanism) for many groupings

Correlated-noise training (DP-FTRL, the matrix mechanism) works on the stream of the
per-step clipped gradient sums `G = (G_1, …, G_T)`. For a real strategy matrix `C`
(`m × T`) it releases `C G + Z` with Gaussian noise `Z`, and then a linear
post-processing. Papers:

* [CMRT23] Choquette-Choo, McMahan, Rush, Thakurta, "Multi-Epoch Matrix Factorization
  Mechanisms for Private Machine Learning", ICML 2023. The sensitivity is
  `sup ‖C u‖_F`. Corollary 2.1 and Eq. (3): if `CᵀC ≥ 0` entrywise, then
  `sens² = max_π Σ_{s,t ∈ π} (CᵀC)_{st}` over the participation patterns `π`.
* [CGMMRTX23] Choquette-Choo, Ganesh, McKenna, McMahan, Rush, Thakurta, Xu,
  "(Amplified) Banded Matrix Factorization", NeurIPS 2023. Eq. (5):
  `sens² ≤ max_π Σ_{i,j ∈ π} |(CᵀC)_{ij}|`. Theorem 2: for banded `C`,
  `sens ≤ κ √k'`, where `κ` bounds the column norms of `C` and `k'` is the number of
  participations. This is an upper bound. The paper also gives a dynamic program for the
  exact value.
* [DMRST22] Denisov, McMahan, Rush, Smith, Thakurta, NeurIPS 2022, Theorem 2.1: take a
  full-rank lower-triangular workload `A = B C` with any factorization that satisfies the
  sensitivity premise. Then the Gaussian guarantee of the non-adaptive release
  `B (C G + Z)` also holds for adaptive streams. The triangular condition is on the
  workload `A`. The ICML 2023 paper [CMRT23], Theorem 2.2, extends the argument to
  several participations. This general adaptive transfer theorem is NOT formalized here,
  in particular for factorizations with sign cancellation.

These papers use one privacy unit and indicator participation patterns (`W = 1_π`).
This file uses real weights `W : Fin T → ℝ` (the per-step group weight `W_u(t)` of the
library). `W_u(t)` is a deterministic sum of record weights. No record sampling takes
place here. The results are about one fixed weight pattern. No theorem here takes the
maximum over participation patterns. The results are:

* C1 `norm_sq_applyMat_le`: for a stream with `‖Δ_t‖ ≤ W_t` for all `t`,
  `‖C Δ‖² ≤ Σ_{s,t} |(CᵀC)_{st}| W_s W_t` (`gramAbs`). This is the weighted form of
  Eq. (5) of [CGMMRTX23], for one fixed pattern `W`.
* C2 `norm_sq_applyMat_unit`, `gram_eq_sum_mulVec_sq`: the stream `Δ_t = W_t e` reaches
  `‖C W‖₂²`, and `Σ_{s,t} (CᵀC)_{st} W_s W_t = ‖C W‖₂²`.
* C3 `isGreatest_streamNorms`: if `CᵀC ≥ 0` entrywise, `W ≥ 0` and `E` is a nontrivial
  real inner-product space, the largest value of `‖C Δ‖` over the streams with
  `‖Δ_t‖ ≤ W_t` is `‖C W‖₂`. This is the weighted form of Corollary 2.1 / Eq. (3) of
  [CMRT23], for one fixed pattern `W`. Without the sign condition:
  `streamNorms_bounds` (`‖C W‖₂ ≤ sup ≤ sqrt (gramAbs C W)`).
* C4 `corr_sens`, `corr_gdp`, `corr_gdp_multi`: the non-adaptive mechanism releases
  `C` applied to the stacked weighted clipped sums, plus noise of scale `σ C₀`. For each
  grouping it is `(B / σ)`-GDP, where `B` is any common bound on `sqrt (gramAbs C W_u)`
  over the groups `u`. This needs nonnegative weights, `C₀ > 0`, `σ > 0`, zero-out
  adjacency and `IsGDPNoise` at scale `σ C₀`. One noise serves all groupings.
* C5 `corr_gdp_lower`, `corr_gdp_iff`: with isotropic Gaussian noise, each GDP
  parameter is at least `‖C W_u‖₂ / σ` for each group `u` with `‖C W_u‖₂ > 0` (no sign
  condition). `corr_gdp_iff` needs a nontrivial finite-dimensional real inner-product
  space `E`, the Borel structure, isotropic Gaussian noise, nonnegative weights,
  `C₀, σ > 0`, `CᵀC ≥ 0` entrywise and at least one group with `‖C W_u‖₂ > 0`. Then the
  mechanism is `μ`-GDP if and only if `‖C W_u‖₂ / σ ≤ μ` for all groups `u`. The lower
  bound is for the released query itself. Later processing can lose it.
* C6 special cases: `C = 1` (`corrQuery_one`, `gramAbs_one`, `sum_one_mulVec_sq`: the
  independent-noise formula of `prop2_T_steps`), indicator weights
  (`sum_mulVec_indicator_sq`, Eq. (3) of [CMRT23]), orthogonal participations and banded
  matrices (`sum_mulVec_sq_of_orthogonal`, `sum_mulVec_indicator_sq_of_banded`, the form
  of Theorem 2 of [CGMMRTX23]), and a small example in which correlated noise changes
  the order of two groups (`example_order`).
* C7 the adaptive form, by composition: `corrDpsgd_gdp` gives the upper bound
  `sqrt (Σ_t (Σ_s |C_{ts}| W_u(s))²) / σ`, and `corrDpsgd_gdp_of_nonneg` gives the upper
  bound `‖C W_u‖₂ / σ` when all entries of `C` are nonnegative. These are upper bounds,
  not exact values. The mechanism `corrDpsgd` evaluates the gradients `grad s ω` at the
  CURRENT state `ω` at every step, for every `s`. It does not store earlier gradients.
  It returns the final state, which can discard the noisy observations. The arithmetic is
  `sum_mulVec_sq_le_abs`, `sum_mulVec_sq_eq_abs`.

C1–C3 are the weighted versions of the published indicator-pattern formulas. The
per-grouping statements C4, C5 and C7 are statements of this library. We do not claim
that a paper states them in this form. They are direct weighted extensions of the
published results: replace each unit row constraint by `W_t`, then apply the Gaussian
mechanism (C4, C5) or ordinary GDP composition (C7).
-/

open MeasureTheory Finset Matrix
open scoped RealInnerProductSpace

namespace DPLean.MatrixMechanism

/-! ### Linear algebra of the stream -/

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m T : ℕ}

/-- The matrix `C` applied to a stream `g = (g_1, …, g_T)` of vectors: row `r` of the
result is `Σ_t C r t • g t`. -/
noncomputable def applyMat (C : Matrix (Fin m) (Fin T) ℝ) (g : PiLp 2 (fun _ : Fin T => E)) :
    PiLp 2 (fun _ : Fin m => E) :=
  WithLp.toLp 2 fun r => ∑ t, C r t • g t

/-- `gramAbs C W = Σ_{s,t} |(CᵀC)_{st}| W_s W_t`. For indicator weights this is the
bound of Eq. (5) of [CGMMRTX23]. -/
noncomputable def gramAbs (C : Matrix (Fin m) (Fin T) ℝ) (W : Fin T → ℝ) : ℝ :=
  ∑ s, ∑ t, |(Cᵀ * C) s t| * W s * W t

/-- `applyMat C` is additive: it maps a difference to a difference. -/
theorem applyMat_sub (C : Matrix (Fin m) (Fin T) ℝ) (g h : PiLp 2 (fun _ : Fin T => E)) :
    applyMat C g - applyMat C h = applyMat C (g - h) := by
  ext r
  simp [applyMat, smul_sub, Finset.sum_sub_distrib]

/-- `applyMat C` maps zero to zero. -/
theorem applyMat_zero (C : Matrix (Fin m) (Fin T) ℝ) :
    applyMat C (0 : PiLp 2 (fun _ : Fin T => E)) = 0 := by
  ext r
  simp [applyMat]

/-- The squared norm of `C g` is `Σ_{s,t} (CᵀC)_{st} ⟪g_s, g_t⟫`. -/
theorem norm_sq_applyMat (C : Matrix (Fin m) (Fin T) ℝ) (g : PiLp 2 (fun _ : Fin T => E)) :
    ‖applyMat C g‖ ^ 2 = ∑ s, ∑ t, (Cᵀ * C) s t * ⟪g s, g t⟫ := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [applyMat, PiLp.toLp_apply]
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **C2, the quadratic form.** `Σ_{s,t} (CᵀC)_{st} W_s W_t = ‖C W‖₂²`. -/
theorem gram_eq_sum_mulVec_sq (C : Matrix (Fin m) (Fin T) ℝ) (W : Fin T → ℝ) :
    ∑ s, ∑ t, (Cᵀ * C) s t * W s * W t = ∑ r, ((C *ᵥ W) r) ^ 2 := by
  simp_rw [sq, Matrix.mulVec, dotProduct, Finset.sum_mul_sum, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]; arg 2; ext x; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- **C1, upper bound (any `C`).** If a stream satisfies `‖Δ_t‖ ≤ W_t` for each step
`t`, then `‖C Δ‖² ≤ gramAbs C W`. This is the weighted form of Eq. (5) of [CGMMRTX23] for
one fixed pattern `W`. It does not take the maximum over participation patterns. -/
theorem norm_sq_applyMat_le (C : Matrix (Fin m) (Fin T) ℝ) {Δ : PiLp 2 (fun _ : Fin T => E)}
    {W : Fin T → ℝ} (hΔ : ∀ t, ‖Δ t‖ ≤ W t) : ‖applyMat C Δ‖ ^ 2 ≤ gramAbs C W := by
  rw [norm_sq_applyMat, gramAbs]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  have h1 : |⟪Δ s, Δ t⟫| ≤ W s * W t :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hΔ s) (hΔ t) (norm_nonneg _) ((norm_nonneg _).trans (hΔ s)))
  calc (Cᵀ * C) s t * ⟪Δ s, Δ t⟫ ≤ |(Cᵀ * C) s t * ⟪Δ s, Δ t⟫| := le_abs_self _
    _ = |(Cᵀ * C) s t| * |⟪Δ s, Δ t⟫| := abs_mul _ _
    _ ≤ |(Cᵀ * C) s t| * (W s * W t) := by gcongr
    _ = |(Cᵀ * C) s t| * W s * W t := by ring

/-- A collinear stream `Δ_t = W_t • v` is mapped to `(C W)_r • v`. -/
theorem applyMat_collinear (C : Matrix (Fin m) (Fin T) ℝ) (W : Fin T → ℝ) (v : E) :
    applyMat C (WithLp.toLp 2 fun t => W t • v) = WithLp.toLp 2 fun r => (C *ᵥ W) r • v := by
  ext r
  simp [applyMat, Matrix.mulVec, dotProduct, smul_smul, Finset.sum_smul]

/-- The squared norm of `C` applied to the collinear stream `Δ_t = W_t • v` is
`‖v‖² ‖C W‖₂²`. -/
theorem norm_sq_applyMat_collinear (C : Matrix (Fin m) (Fin T) ℝ) (W : Fin T → ℝ) (v : E) :
    ‖applyMat C (WithLp.toLp 2 fun t => W t • v)‖ ^ 2 = ‖v‖ ^ 2 * ∑ r, ((C *ᵥ W) r) ^ 2 := by
  rw [applyMat_collinear, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [norm_smul, mul_pow, mul_comm]


/-- **C2, the collinear stream reaches `‖C W‖₂`.** For a unit vector `e` and
`Δ_t = W_t • e` (no sign condition): `‖C Δ‖² = ‖C W‖₂²`. -/
theorem norm_sq_applyMat_unit (C : Matrix (Fin m) (Fin T) ℝ) (W : Fin T → ℝ) {e : E}
    (he : ‖e‖ = 1) :
    ‖applyMat C (WithLp.toLp 2 fun t => W t • e)‖ ^ 2 = ∑ r, ((C *ᵥ W) r) ^ 2 := by
  rw [norm_sq_applyMat_collinear, he, one_pow, one_mul]

/-- For `W ≥ 0`, `‖C W‖₂² ≤ gramAbs C W`. -/
theorem gram_le_gramAbs (C : Matrix (Fin m) (Fin T) ℝ) {W : Fin T → ℝ} (hW : ∀ t, 0 ≤ W t) :
    ∑ r, ((C *ᵥ W) r) ^ 2 ≤ gramAbs C W := by
  rw [← gram_eq_sum_mulVec_sq, gramAbs]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  have := mul_nonneg (hW s) (hW t)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) this

/-- If `CᵀC ≥ 0` entrywise, `gramAbs C W = ‖C W‖₂²` for each `W`. -/
theorem gramAbs_eq_of_nonneg (C : Matrix (Fin m) (Fin T) ℝ) (hX : ∀ s t, 0 ≤ (Cᵀ * C) s t)
    (W : Fin T → ℝ) : gramAbs C W = ∑ r, ((C *ᵥ W) r) ^ 2 := by
  rw [← gram_eq_sum_mulVec_sq, gramAbs]
  simp_rw [abs_of_nonneg (hX _ _)]

/-- Scaling of the weights: `gramAbs C (a W) = a² gramAbs C W`. -/
theorem gramAbs_smul (C : Matrix (Fin m) (Fin T) ℝ) (a : ℝ) (W : Fin T → ℝ) :
    gramAbs C (fun t => a * W t) = a ^ 2 * gramAbs C W := by
  simp only [gramAbs, Finset.mul_sum]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- The values `‖C Δ‖` over all streams `Δ` with `‖Δ_t‖ ≤ W_t` for each step `t`. -/
def streamNorms (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Matrix (Fin m) (Fin T) ℝ) (W : Fin T → ℝ) : Set ℝ :=
  {x | ∃ Δ : PiLp 2 (fun _ : Fin T => E), (∀ t, ‖Δ t‖ ≤ W t) ∧ ‖applyMat C Δ‖ = x}

/-- For `W ≥ 0` and `E ≠ 0`, the collinear stream reaches the value `‖C W‖₂`. -/
theorem collinear_mem_streamNorms [Nontrivial E] (C : Matrix (Fin m) (Fin T) ℝ)
    {W : Fin T → ℝ} (hW : ∀ t, 0 ≤ W t) :
    Real.sqrt (∑ r, ((C *ᵥ W) r) ^ 2) ∈ streamNorms E C W := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨WithLp.toLp 2 fun t => W t • e, fun t => ?_, ?_⟩
  · simp [norm_smul, he, abs_of_nonneg (hW t)]
  · rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_applyMat_collinear, he, one_pow, one_mul]

/-- Each value of `streamNorms` is at most `sqrt (gramAbs C W)` (by C1). -/
theorem le_sqrt_gramAbs_of_mem_streamNorms (C : Matrix (Fin m) (Fin T) ℝ) {W : Fin T → ℝ}
    {x : ℝ} (hx : x ∈ streamNorms E C W) : x ≤ Real.sqrt (gramAbs C W) := by
  obtain ⟨Δ, hΔ, rfl⟩ := hx
  rw [← Real.sqrt_sq (norm_nonneg (applyMat C Δ))]
  exact Real.sqrt_le_sqrt (norm_sq_applyMat_le C hΔ)

/-- **C3, the two-sided bound (any `C`).** For `W ≥ 0` and `E ≠ 0`: the value `‖C W‖₂`
is reached, each value is at most `sqrt (gramAbs C W)`, and `‖C W‖₂ ≤ sqrt (gramAbs C W)`. -/
theorem streamNorms_bounds [Nontrivial E] (C : Matrix (Fin m) (Fin T) ℝ) {W : Fin T → ℝ}
    (hW : ∀ t, 0 ≤ W t) :
    Real.sqrt (∑ r, ((C *ᵥ W) r) ^ 2) ∈ streamNorms E C W ∧
      (∀ x ∈ streamNorms E C W, x ≤ Real.sqrt (gramAbs C W)) ∧
      Real.sqrt (∑ r, ((C *ᵥ W) r) ^ 2) ≤ Real.sqrt (gramAbs C W) :=
  ⟨collinear_mem_streamNorms C hW, fun _ hx => le_sqrt_gramAbs_of_mem_streamNorms C hx,
    Real.sqrt_le_sqrt (gram_le_gramAbs C hW)⟩

/-- **C3, the exact value.** If `CᵀC ≥ 0` entrywise, `W ≥ 0` and `E ≠ 0`, the largest
value of `‖C Δ‖` over the streams with `‖Δ_t‖ ≤ W_t` is `‖C W‖₂`. This is the weighted
form of Corollary 2.1 / Eq. (3) of [CMRT23] for one fixed pattern `W`. It does not take
the maximum over participation patterns. -/
theorem isGreatest_streamNorms [Nontrivial E] (C : Matrix (Fin m) (Fin T) ℝ)
    (hX : ∀ s t, 0 ≤ (Cᵀ * C) s t) {W : Fin T → ℝ} (hW : ∀ t, 0 ≤ W t) :
    IsGreatest (streamNorms E C W) (Real.sqrt (∑ r, ((C *ᵥ W) r) ^ 2)) := by
  refine ⟨collinear_mem_streamNorms C hW, fun x hx => ?_⟩
  rw [← gramAbs_eq_of_nonneg C hX]
  exact le_sqrt_gramAbs_of_mem_streamNorms C hx

end Algebra

/-! ### The mechanism -/

section Mechanism

variable {ι : Type*} [Fintype ι] {U : Type*} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m T : ℕ}

/-- The query of the matrix mechanism: `C` applied to the stacked clipped sums of
`Paper.stackedClipSum`. Record `i` holds one vector for each step; step `t` uses the
weights `w t` and the clip norm `C₀`. -/
noncomputable def corrQuery (C : Matrix (Fin m) (Fin T) ℝ) (w : Fin T → ι → ℝ) (C₀ : ℝ)
    (x : ι → Fin T → E) : PiLp 2 (fun _ : Fin m => E) :=
  applyMat C (Paper.stackedClipSum w C₀ x)

/-- **C6, `C = 1`.** With the identity matrix, the query is the stacked query of
`prop2_T_steps`. -/
theorem corrQuery_one (w : Fin T → ι → ℝ) (C₀ : ℝ) :
    corrQuery (E := E) (1 : Matrix (Fin T) (Fin T) ℝ) w C₀ = Paper.stackedClipSum w C₀ := by
  funext x
  ext r
  simp [corrQuery, applyMat, Matrix.one_apply]

/-- **C4, sensitivity for each group (zero-out adjacency).** If
`sqrt (gramAbs C W_u) ≤ B` for each group `u`, where `W_u t = G.weight (w t) u`, the
query `corrQuery C w C₀` has sensitivity at most `C₀ * B`. -/
theorem corr_sens (G : Grouping ι U) (C : Matrix (Fin m) (Fin T) ℝ) {w : Fin T → ι → ℝ}
    (hw : ∀ t i, 0 ≤ w t i) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {B : ℝ}
    (hB : ∀ u, Real.sqrt (gramAbs C fun t => G.weight (w t) u) ≤ B) :
    Sens (G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E))) (C₀ * B)
      (corrQuery C w C₀) := by
  intro x x' hadj
  obtain ⟨u, hz, h⟩ := hadj
  rw [dist_eq_norm, corrQuery, corrQuery, applyMat_sub]
  set Δ := Paper.stackedClipSum w C₀ x - Paper.stackedClipSum w C₀ x'
  have hstep : ∀ t, ‖Δ t‖ ≤ C₀ * G.weight (w t) u := by
    intro t
    simp only [Δ, PiLp.sub_apply, Paper.stackedClipSum]
    refine norm_clipSum_sub_le_zeroOut G (hw t) hC₀ u (fun i => ?_) (fun i hi => ?_)
    · rcases hz i with e | e | e
      · exact Or.inl (congrFun e t)
      · exact Or.inr (Or.inl (congrFun e t))
      · exact Or.inr (Or.inr (congrFun e t))
    · exact congrFun (h i hi) t
  have h2 := norm_sq_applyMat_le C hstep
  rw [gramAbs_smul] at h2
  calc ‖applyMat C Δ‖ = Real.sqrt (‖applyMat C Δ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C₀ ^ 2 * gramAbs C fun t => G.weight (w t) u) := Real.sqrt_le_sqrt h2
    _ = C₀ * Real.sqrt (gramAbs C fun t => G.weight (w t) u) := by
        rw [Real.sqrt_mul (sq_nonneg C₀), Real.sqrt_sq hC₀]
    _ ≤ C₀ * B := by gcongr; exact hB u

/-- **C4, GDP for one grouping.** The non-adaptive mechanism releases `C` applied to the
stacked weighted clipped sums, plus noise of Gaussian type (`IsGDPNoise`) with scale
`σ * C₀`. Assume nonnegative weights, `C₀ > 0`, `σ > 0` and zero-out adjacency. Then the
mechanism is `(B / σ)`-GDP for the grouping, where `B` is any common bound on
`sqrt (gramAbs C W_u)` over the groups `u`. This is an upper bound. -/
theorem corr_gdp [MeasurableSpace (PiLp 2 (fun _ : Fin m => E))]
    [MeasurableAdd (PiLp 2 (fun _ : Fin m => E))] (G : Grouping ι U)
    (C : Matrix (Fin m) (Fin T) ℝ) (ν : Measure (PiLp 2 (fun _ : Fin m => E))) {σ C₀ : ℝ}
    (hσ : 0 < σ) (hC₀ : 0 < C₀) (hν : IsGDPNoise ν (σ * C₀)) {w : Fin T → ι → ℝ}
    (hw : ∀ t i, 0 ≤ w t i) {B : ℝ}
    (hB : ∀ u, Real.sqrt (gramAbs C fun t => G.weight (w t) u) ≤ B) :
    DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E))) (Curve.gdp (B / σ))
      ((ShiftNoise.ofGDP ν (σ * C₀) (mul_pos hσ hC₀) hν).mech (corrQuery C w C₀)) := by
  have h := gaussian_mechanism_gdp ν (σ * C₀) (mul_pos hσ hC₀) hν
    (corr_sens G C hw hC₀.le hB)
  have e : C₀ * B / (σ * C₀) = B / σ := by field_simp
  rw [e] at h
  exact h

/-- **C4, several groupings.** One noise: for each grouping `j`, the matrix mechanism
is `(B j / σ)`-GDP, where `B j` bounds `sqrt (gramAbs C W_u)` over the groups `u` of
grouping `j`. -/
theorem corr_gdp_multi {J : Type*} [MeasurableSpace (PiLp 2 (fun _ : Fin m => E))]
    [MeasurableAdd (PiLp 2 (fun _ : Fin m => E))] (𝒢 : MultiGrouping ι J)
    (C : Matrix (Fin m) (Fin T) ℝ) (ν : Measure (PiLp 2 (fun _ : Fin m => E))) {σ C₀ : ℝ}
    (hσ : 0 < σ) (hC₀ : 0 < C₀) (hν : IsGDPNoise ν (σ * C₀)) {w : Fin T → ι → ℝ}
    (hw : ∀ t i, 0 ≤ w t i) {B : J → ℝ}
    (hB : ∀ j u, Real.sqrt (gramAbs C fun t => (𝒢.grouping j).weight (w t) u) ≤ B j)
    (j : J) :
    DP ((𝒢.grouping j).Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E)))
      (Curve.gdp (B j / σ))
      ((ShiftNoise.ofGDP ν (σ * C₀) (mul_pos hσ hC₀) hν).mech (corrQuery C w C₀)) :=
  corr_gdp (𝒢.grouping j) C ν hσ hC₀ hν hw (hB j)


/-! ### Lower bound and exact value -/

/-- The witness data: the vector `v` on the records of group `u`, zero elsewhere. -/
private noncomputable def onGroup (G : Grouping ι U) (u : U) (v : E) : ι → E :=
  open Classical in fun i => if G.mem i u then v else 0

private theorem clipSum_onGroup (G : Grouping ι U) (w : ι → ℝ) {C₀ : ℝ} (u : U) {v : E}
    (hv : ‖v‖ ≤ C₀) : clipSum w C₀ (onGroup G u v) = G.weight w u • v := by
  classical
  unfold clipSum onGroup Grouping.weight
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : G.mem i u
  · simp only [hi, ↓reduceIte]
    rw [clip_of_norm_le hv, Set.indicator_of_mem (by simpa using hi)]
  · simp only [hi, ↓reduceIte]
    rw [clip_zero, smul_zero, Set.indicator_of_notMem (by simpa using hi), zero_smul]

/-- The witness pair: every record of group `u` holds `C₀ • e` at every step against
zero. The query changes by exactly `C₀ * ‖C W_u‖₂`. -/
theorem corr_witness (G : Grouping ι U) (C : Matrix (Fin m) (Fin T) ℝ) (w : Fin T → ι → ℝ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (u : U) {e : E} (he : ‖e‖ = 1) :
    ∃ x x' : ι → Fin T → E, G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E)) x x' ∧
      dist (corrQuery C w C₀ x) (corrQuery C w C₀ x') =
        C₀ * Real.sqrt (∑ r, ((C *ᵥ fun t => G.weight (w t) u) r) ^ 2) := by
  classical
  refine ⟨fun i _ => onGroup G u (C₀ • e) i, fun _ => 0,
    ⟨u, fun i => Or.inr (Or.inr rfl), fun i hi => funext fun t => by simp [onGroup, hi]⟩, ?_⟩
  have hn : ‖C₀ • e‖ = C₀ := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hC₀]
  have h1 : Paper.stackedClipSum w C₀ (fun i _ => onGroup G u (C₀ • e) i) =
      WithLp.toLp 2 fun t => G.weight (w t) u • (C₀ • e) := by
    ext t
    simp only [Paper.stackedClipSum, PiLp.toLp_apply]
    exact clipSum_onGroup G (w t) u hn.le
  have h0 : Paper.stackedClipSum w C₀ (fun _ => (0 : Fin T → E)) = 0 := by
    ext t
    simp [Paper.stackedClipSum, clipSum]
  rw [dist_eq_norm, corrQuery, corrQuery, h1, h0, applyMat_zero, sub_zero,
    ← Real.sqrt_sq (norm_nonneg _), norm_sq_applyMat_collinear, hn,
    Real.sqrt_mul (sq_nonneg C₀), Real.sqrt_sq hC₀]

/-- **C5, lower bound (any `C`).** Let `E` be a nontrivial finite-dimensional real
inner-product space, with the Borel structure on the output space, and let `C₀, σ > 0`.
With the isotropic Gaussian noise `N(0, (σ C₀)² I)`, if the matrix mechanism is `μ`-GDP
for the grouping (zero-out adjacency), then `‖C W_u‖₂ / σ ≤ μ` for the group `u`, if
`‖C W_u‖₂ > 0`. No sign condition on `C` or on the weights is needed. The witness
(`corr_witness`) sets every record of `u` to `C₀ • e` at every step, against zero. -/
theorem corr_gdp_lower [Nontrivial E] [FiniteDimensional ℝ E]
    [MeasurableSpace (PiLp 2 (fun _ : Fin m => E))] [BorelSpace (PiLp 2 (fun _ : Fin m => E))]
    (G : Grouping ι U) (C : Matrix (Fin m) (Fin T) ℝ) (w : Fin T → ι → ℝ) {σ C₀ : ℝ}
    (hσ : 0 < σ) (hC₀ : 0 < C₀) (u : U)
    (hpos : 0 < ∑ r, ((C *ᵥ fun t => G.weight (w t) u) r) ^ 2) {μ : ℝ}
    (h : DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian (PiLp 2 (fun _ : Fin m => E)) (σ * C₀)) (σ * C₀)
        (mul_pos hσ hC₀) (isoGaussian_isGDPNoise (mul_pos hσ hC₀))).mech (corrQuery C w C₀))) :
    Real.sqrt (∑ r, ((C *ᵥ fun t => G.weight (w t) u) r) ^ 2) / σ ≤ μ := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨x, x', hadj, hd⟩ := corr_witness G C w hC₀.le u he
  have hne : corrQuery C w C₀ x ≠ corrQuery C w C₀ x' := by
    rw [← dist_pos, hd]
    exact mul_pos hC₀ (Real.sqrt_pos.mpr hpos)
  have := gaussian_mechanism_gdp_lower (mul_pos hσ hC₀) hadj hne h
  rw [hd] at this
  have e : C₀ * Real.sqrt (∑ r, ((C *ᵥ fun t => G.weight (w t) u) r) ^ 2) / (σ * C₀) =
      Real.sqrt (∑ r, ((C *ᵥ fun t => G.weight (w t) u) r) ^ 2) / σ := by field_simp
  rwa [e] at this

/-- **C5, the exact parameter.** Let `E` be a nontrivial finite-dimensional real
inner-product space, with the Borel structure on the output space. Let `CᵀC ≥ 0`
entrywise, the weights be nonnegative, `C₀, σ > 0`, and some group have `‖C W_u‖₂ > 0`
(`hpos`). With the isotropic Gaussian noise `N(0, (σ C₀)² I)` and zero-out adjacency, the
non-adaptive matrix mechanism is `μ`-GDP for the grouping if and only if
`‖C W_u‖₂ / σ ≤ μ` for all groups `u`. The condition `hpos` gives one pair with distinct
outputs. So the proof also covers groups with `‖C W_u‖₂ = 0`. -/
theorem corr_gdp_iff [Nontrivial E] [FiniteDimensional ℝ E]
    [MeasurableSpace (PiLp 2 (fun _ : Fin m => E))] [BorelSpace (PiLp 2 (fun _ : Fin m => E))]
    (G : Grouping ι U) (C : Matrix (Fin m) (Fin T) ℝ) (hX : ∀ s t, 0 ≤ (Cᵀ * C) s t)
    {w : Fin T → ι → ℝ} (hw : ∀ t i, 0 ≤ w t i) {σ C₀ : ℝ} (hσ : 0 < σ) (hC₀ : 0 < C₀)
    (hpos : ∃ u, 0 < ∑ r, ((C *ᵥ fun t => G.weight (w t) u) r) ^ 2) {μ : ℝ} :
    DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian (PiLp 2 (fun _ : Fin m => E)) (σ * C₀)) (σ * C₀)
          (mul_pos hσ hC₀) (isoGaussian_isGDPNoise (mul_pos hσ hC₀))).mech
          (corrQuery C w C₀)) ↔
      ∀ u, Real.sqrt (∑ r, ((C *ᵥ fun t => G.weight (w t) u) r) ^ 2) / σ ≤ μ := by
  constructor
  · intro h u
    obtain ⟨u₀, hu₀⟩ := hpos
    have h0 := corr_gdp_lower G C w hσ hC₀ u₀ hu₀ h
    rcases (sum_nonneg fun r _ => sq_nonneg ((C *ᵥ fun t => G.weight (w t) u) r)).lt_or_eq
      with hp | hp
    · exact corr_gdp_lower G C w hσ hC₀ u hp h
    · rw [← hp, Real.sqrt_zero, zero_div]
      exact (div_nonneg (Real.sqrt_nonneg _) hσ.le).trans h0
  · intro h
    have hB : ∀ u, Real.sqrt (gramAbs C fun t => G.weight (w t) u) ≤ σ * μ := by
      intro u
      rw [gramAbs_eq_of_nonneg C hX, ← div_le_iff₀' hσ]
      exact h u
    have := corr_gdp (E := E) G C _ hσ hC₀ (isoGaussian_isGDPNoise (mul_pos hσ hC₀)) hw hB
    rwa [mul_div_cancel_left₀ _ hσ.ne'] at this


end Mechanism

/-! ### Special cases -/

section Special

variable {m T : ℕ}

/-- If all entries of `C` are nonnegative, so are all entries of `CᵀC`. -/
theorem gram_nonneg_of_nonneg {C : Matrix (Fin m) (Fin T) ℝ} (hC : ∀ r t, 0 ≤ C r t)
    (s t : Fin T) : 0 ≤ (Cᵀ * C) s t := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun r _ => mul_nonneg (hC r s) (hC r t)

/-- The diagonal of `CᵀC` holds the squared column norms of `C`. -/
theorem gram_diag (C : Matrix (Fin m) (Fin T) ℝ) (t : Fin T) :
    (Cᵀ * C) t t = ∑ r, (C r t) ^ 2 := by
  simp [Matrix.mul_apply, sq]

/-- **C6, `C = 1`.** `‖1 W‖₂² = Σ_t W_t²`. -/
theorem sum_one_mulVec_sq (W : Fin T → ℝ) :
    ∑ r, (((1 : Matrix (Fin T) (Fin T) ℝ) *ᵥ W) r) ^ 2 = ∑ t, (W t) ^ 2 := by
  simp

/-- **C6, `C = 1`.** `gramAbs 1 W = Σ_t W_t²`: the bound of `corr_sens` is the bound
of `prop2_T_steps_sens`. -/
theorem gramAbs_one (W : Fin T → ℝ) :
    gramAbs (1 : Matrix (Fin T) (Fin T) ℝ) W = ∑ t, (W t) ^ 2 := by
  rw [gramAbs_eq_of_nonneg _ (gram_nonneg_of_nonneg fun r t => by
    rw [Matrix.one_apply]; split_ifs <;> norm_num), sum_one_mulVec_sq]

/-- **C6, indicator weights.** For `W = 1_π`,
`‖C W‖₂² = Σ_{s ∈ π} Σ_{t ∈ π} (CᵀC)_{st}` (Eq. (3) of [CMRT23]). -/
theorem sum_mulVec_indicator_sq (C : Matrix (Fin m) (Fin T) ℝ) (π : Finset (Fin T)) :
    ∑ r, ((C *ᵥ fun t => if t ∈ π then (1 : ℝ) else 0) r) ^ 2 =
      ∑ s ∈ π, ∑ t ∈ π, (Cᵀ * C) s t := by
  rw [← gram_eq_sum_mulVec_sq]
  simp [mul_ite, Finset.sum_ite_mem]

/-- **C6, orthogonal participations.** If `(CᵀC)_{st} = 0` whenever `s ≠ t`,
`W_s ≠ 0` and `W_t ≠ 0`, then `‖C W‖₂² = Σ_t (CᵀC)_{tt} W_t²`. -/
theorem sum_mulVec_sq_of_orthogonal (C : Matrix (Fin m) (Fin T) ℝ) (W : Fin T → ℝ)
    (h : ∀ s t, s ≠ t → W s ≠ 0 → W t ≠ 0 → (Cᵀ * C) s t = 0) :
    ∑ r, ((C *ᵥ W) r) ^ 2 = ∑ t, (Cᵀ * C) t t * (W t) ^ 2 := by
  rw [← gram_eq_sum_mulVec_sq]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · ring
  · intro t _ hts
    by_cases hs : W s = 0
    · simp [hs]
    by_cases ht : W t = 0
    · simp [ht]
    rw [h s t (Ne.symm hts) hs ht]
    ring
  · simp

/-- A lower-triangular `b`-banded matrix (`C r t ≠ 0` only for `t ≤ r < t + b`) has
`(CᵀC)_{st} = 0` when `s` and `t` are at least `b` steps apart. -/
theorem gram_eq_zero_of_banded {C : Matrix (Fin m) (Fin T) ℝ} {b : ℕ}
    (hC : ∀ r t, C r t ≠ 0 → (t : ℕ) ≤ r ∧ (r : ℕ) < t + b) {s t : Fin T}
    (hst : (s : ℕ) + b ≤ t ∨ (t : ℕ) + b ≤ s) : (Cᵀ * C) s t = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun r _ => ?_
  rw [Matrix.transpose_apply]
  by_cases h1 : C r s = 0
  · simp [h1]
  by_cases h2 : C r t = 0
  · simp [h2]
  obtain ⟨a1, b1⟩ := hC r s h1
  obtain ⟨a2, b2⟩ := hC r t h2
  omega

/-- **C6, banded matrices.** Let `C` be lower-triangular and `b`-banded, let the
steps of the fixed pattern `π` be pairwise at least `b` apart, and let the columns of `C`
in `π` have the same squared norm `c²`. Then `‖C 1_π‖₂² = |π| c²`.

Theorem 2 of [CGMMRTX23] is different. It is the upper bound `sens ≤ κ √k'`, where `κ`
bounds the column norms, and it comes with a dynamic program for the exact value. This
theorem does not maximize over participation patterns and does not implement the dynamic
program. With unequal column norms the bound of the paper can be strict: for
`C = diag(2, 1)`, `b = 1` and `k' = 2` the sensitivity is `√5 < 2√2`. -/
theorem sum_mulVec_indicator_sq_of_banded {C : Matrix (Fin m) (Fin T) ℝ} {b : ℕ}
    (hC : ∀ r t, C r t ≠ 0 → (t : ℕ) ≤ r ∧ (r : ℕ) < t + b) {π : Finset (Fin T)}
    (hπ : ∀ s ∈ π, ∀ t ∈ π, s ≠ t → (s : ℕ) + b ≤ t ∨ (t : ℕ) + b ≤ s) {c : ℝ}
    (hcol : ∀ t ∈ π, ∑ r, (C r t) ^ 2 = c ^ 2) :
    ∑ r, ((C *ᵥ fun t => if t ∈ π then (1 : ℝ) else 0) r) ^ 2 = π.card * c ^ 2 := by
  rw [sum_mulVec_sq_of_orthogonal]
  · simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun t ht => (gram_diag C t).trans (hcol t ht)]
    simp
  · intro s t hst hs ht
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs ht
    exact gram_eq_zero_of_banded hC (hπ s hs t ht hst)

/-- The matrix `!![1, 0; 1, 1]` of the example. -/
def exampleMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]

/-- **C6, correlated noise can change the order of groups.** With `C = !![1, 0; 1, 1]`:
the weights `(1, 0)` and `(0, 1)` have the same `Σ_t W_t² = 1` (the same parameter
with independent noise), but `‖C W‖₂² = 2` and `1`. The weights `(0, 5/4)` have the
larger `Σ_t W_t² = 25/16` but the smaller `‖C W‖₂² = 25/16 < 2`. So `(0, 5/4)` and
`(1, 0)` change order. The theorem computes only squared norms and the condition
`CᵀC ≥ 0`. The GDP contributions of the single groups are the square roots divided by
`σ`, for example `√2 / σ` and `1 / σ`, under the hypotheses of `corr_gdp_iff`. -/
theorem example_order :
    (∑ t, (![1, 0] : Fin 2 → ℝ) t ^ 2 = 1 ∧ ∑ t, (![0, 1] : Fin 2 → ℝ) t ^ 2 = 1 ∧
      ∑ r, ((exampleMat *ᵥ ![1, 0]) r) ^ 2 = 2 ∧ ∑ r, ((exampleMat *ᵥ ![0, 1]) r) ^ 2 = 1) ∧
    (∑ t, (![0, 5 / 4] : Fin 2 → ℝ) t ^ 2 = 25 / 16 ∧
      ∑ r, ((exampleMat *ᵥ ![0, 5 / 4]) r) ^ 2 = 25 / 16) ∧
    ∀ s t, 0 ≤ (exampleMatᵀ * exampleMat) s t := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, gram_nonneg_of_nonneg fun r t => ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [exampleMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num
  · simp [exampleMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  · simp [Fin.sum_univ_two]; norm_num
  · simp [exampleMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num
  · fin_cases r <;> fin_cases t <;> simp [exampleMat]

/-! ### The adaptive form: arithmetic -/

/-- **C7, arithmetic.** `‖C W‖₂² ≤ Σ_r (Σ_s |C_{rs}| |W_s|)²`. -/
theorem sum_mulVec_sq_le_abs (C : Matrix (Fin m) (Fin T) ℝ) (W : Fin T → ℝ) :
    ∑ r, ((C *ᵥ W) r) ^ 2 ≤ ∑ r, (∑ s, |C r s| * |W s|) ^ 2 := by
  refine sum_le_sum fun r _ => ?_
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [Matrix.mulVec, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]

/-- **C7, arithmetic.** If all entries of `C` are nonnegative,
`‖C W‖₂² = Σ_r (Σ_s |C_{rs}| W_s)²`. -/
theorem sum_mulVec_sq_eq_abs (C : Matrix (Fin m) (Fin T) ℝ) (hC : ∀ r s, 0 ≤ C r s)
    (W : Fin T → ℝ) :
    ∑ r, ((C *ᵥ W) r) ^ 2 = ∑ r, (∑ s, |C r s| * W s) ^ 2 := by
  simp [Matrix.mulVec, dotProduct, abs_of_nonneg (hC _ _)]

/-- **C7, arithmetic.** For `W ≥ 0`, `‖C W‖₂ ≤ sqrt (Σ_r (Σ_s |C_{rs}| W_s)²)`. -/
theorem sqrt_sum_mulVec_sq_le_abs (C : Matrix (Fin m) (Fin T) ℝ) {W : Fin T → ℝ}
    (hW : ∀ s, 0 ≤ W s) :
    Real.sqrt (∑ r, ((C *ᵥ W) r) ^ 2) ≤ Real.sqrt (∑ r, (∑ s, |C r s| * W s) ^ 2) := by
  refine Real.sqrt_le_sqrt ((sum_mulVec_sq_le_abs C W).trans (le_of_eq ?_))
  simp [abs_of_nonneg (hW _)]


end Special

/-! ### The adaptive form: the mechanism -/

section Adaptive

universe v

open ProbabilityTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι] {U : Type*} {α : ι → Type*} {Ω : Type v} [MeasurableSpace Ω]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T : ℕ}

/-- The query of step `t` of adaptive correlated-noise training:
`Σ_s C t s • G_s`, where `G_s` is the clipped weighted sum of the gradients
`grad s ω`. The state `ω` is the transcript; `grad s ω` reads from it the model of
step `s`. For a lower-triangular `C` only the steps `s ≤ t` count. -/
noncomputable def corrStepQuery (C : Matrix (Fin T) (Fin T) ℝ) (w : Fin T → ι → ℝ) (C₀ : ℝ)
    (grad : Fin T → Ω → (i : ι) → α i → E) (t : Fin T) (ω : Ω) (D : ∀ i, α i) : E :=
  ∑ s, C t s • Paper.sgdQuery (w s) C₀ (grad s) ω D

/-- Adaptive correlated-noise training: `T` stages; stage `t` releases
`corrStepQuery … t ω D + N(0, (σ C₀)² I)` and updates the state with `upd t`.

The mechanism is adaptive: each query depends on the current state `ω`. At every step it
evaluates `grad s ω` for every `s` at the CURRENT state. It imposes no invariant that the
gradients of earlier steps stay the same. That would need a transcript that stores them,
with matching readers. The mechanism returns the final state, which can discard all noisy
observations. -/
noncomputable def corrDpsgd (C : Matrix (Fin T) (Fin T) ℝ) (w : Fin T → ι → ℝ) (C₀ σ : ℝ)
    (grad : Fin T → Ω → (i : ι) → α i → E) (upd : Fin T → Ω × E → Ω) (P : Measure Ω)
    (D : ∀ i, α i) : Measure Ω :=
  runStages P ((List.finRange T).map fun t =>
    noisyStep (isoGaussian E (σ * C₀)) (corrStepQuery C w C₀ grad t) (upd t) D)

omit [MeasurableSpace Ω] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The query of step `t` changes by at most `C₀ * Σ_s |C t s| W_u(s)` when the records
of group `u` change (zero-out adjacency). -/
theorem corrStepQuery_sub_le (G : Grouping ι U) (z : ∀ i, α i) (C : Matrix (Fin T) (Fin T) ℝ)
    {w : Fin T → ι → ℝ} (hw : ∀ t i, 0 ≤ w t i) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (grad : Fin T → Ω → (i : ι) → α i → E) (hz : ∀ s ω i, grad s ω i (z i) = 0)
    (t : Fin T) (ω : Ω) (u : U) {D D' : ∀ i, α i} (hr : ∀ i, RecRel.zeroOut z i (D i) (D' i))
    (hD : ∀ i, ¬ G.mem i u → D i = D' i) :
    ‖corrStepQuery C w C₀ grad t ω D - corrStepQuery C w C₀ grad t ω D'‖ ≤
      C₀ * ∑ s, |C t s| * G.weight (w s) u := by
  unfold corrStepQuery
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have := Paper.sgdQuery_sub_le G z (hw s) hC₀ (grad s) (hz s) ω u hr hD
  calc |C t s| * ‖Paper.sgdQuery (w s) C₀ (grad s) ω D - Paper.sgdQuery (w s) C₀ (grad s) ω D'‖
      ≤ |C t s| * (C₀ * G.weight (w s) u) := by gcongr
    _ = C₀ * (|C t s| * G.weight (w s) u) := by ring

/-- **C7, the adaptive form (any `C`).** By the GDP composition theorem, adaptive
correlated-noise training is `(B / σ)`-GDP for the grouping, where `B` bounds
`sqrt (Σ_t (Σ_s |C t s| W_u(s))²)` over the groups `u`. This is an upper bound. It needs
nonnegative weights, `C₀, σ > 0`, zero gradients on the null record, measurable noisy
updates and one initial probability law. -/
theorem corrDpsgd_gdp (G : Grouping ι U) (z : ∀ i, α i) (C : Matrix (Fin T) (Fin T) ℝ)
    (w : Fin T → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i) {C₀ σ : ℝ} (hC₀ : 0 < C₀) (hσ : 0 < σ)
    (grad : Fin T → Ω → (i : ι) → α i → E) (hz : ∀ s ω i, grad s ω i (z i) = 0)
    (upd : Fin T → Ω × E → Ω)
    (hm : ∀ t D, Measurable fun p : Ω × E =>
      upd t (p.1, corrStepQuery C w C₀ grad t p.1 D + p.2))
    {B : ℝ} (hB : ∀ u, Real.sqrt (∑ t, (∑ s, |C t s| * G.weight (w s) u) ^ 2) ≤ B)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj (RecRel.zeroOut z)) (Curve.gdp (B / σ)) (corrDpsgd C w C₀ σ grad upd P) := by
  intro D D' ⟨u, hr, hD⟩
  let N := ShiftNoise.ofGDP (isoGaussian E (σ * C₀)) (σ * C₀) (mul_pos hσ hC₀)
    (isoGaussian_isGDPNoise (mul_pos hσ hC₀))
  have : SFinite N.ν := (inferInstance : SFinite (isoGaussian E (σ * C₀)))
  -- the per-step parameter
  set a : Fin T → ℝ := fun t => ∑ s, |C t s| * G.weight (w s) u with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t =>
    sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (Paper.weight_nonneg G (hw s) u)
  have hstep : ∀ t ω, Indist (Curve.gdp (a t / σ))
      (noisyStep (isoGaussian E (σ * C₀)) (corrStepQuery C w C₀ grad t) (upd t) D ω)
      (noisyStep (isoGaussian E (σ * C₀)) (corrStepQuery C w C₀ grad t) (upd t) D' ω) := by
    intro t ω
    have h := noisyStep_indist N (corrStepQuery C w C₀ grad t) (upd t) (hm t D) (hm t D')
      (ω := ω) (corrStepQuery_sub_le G z C hw hC₀.le grad hz t ω u hr hD)
    rw [ShiftNoise.ofGDP_curve] at h
    have he : C₀ * a t / (σ * C₀) = a t / σ := by field_simp
    rwa [he] at h
  let κ : Fin T → (∀ i, α i) → Kernel Ω Ω := fun t D =>
    noisyStep (isoGaussian E (σ * C₀)) (corrStepQuery C w C₀ grad t) (upd t) D
  let θ : Fin T → ℝ≥0 := fun t => ⟨a t / σ, div_nonneg (ha0 t) hσ.le⟩
  let mk : Fin T → Stage Ω gdpFam := fun t =>
    @Stage.mk Ω _ ℝ≥0 gdpFam (κ t D) (κ t D') (θ t)
      (noisyStep_isMarkovKernel _ _ _ _ (hm t D))
      (noisyStep_isMarkovKernel _ _ _ _ (hm t D'))
      (fun ω => hstep t ω)
  let stages := (List.finRange T).map mk
  have h0 : Indist (Curve.gdp ((0 : ℝ≥0) : ℝ)) P P := by
    simpa using (Indist.refl P).mono Curve.one_le_gdp_zero
  have h := runStages_indist_gdp stages h0
  have hκ : stages.map (·.κ) = (List.finRange T).map fun t => κ t D := by
    simp [stages, mk, List.map_map, Function.comp_def]
  have hη : stages.map (·.η) = (List.finRange T).map fun t => κ t D' := by
    simp [stages, mk, List.map_map, Function.comp_def]
  have hsum : (stages.map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum = ∑ t, (a t / σ) ^ 2 := by
    rw [Fin.sum_univ_def]
    simp [stages, mk, θ, List.map_map, Function.comp_def]
    rfl
  rw [hκ, hη, hsum] at h
  refine h.mono (Curve.gdp_mono ?_)
  rw [NNReal.coe_zero, sq, zero_mul, zero_add, Paper.sqrt_sum_div_sq _ hσ]
  exact div_le_div_of_nonneg_right (hB u) hσ.le


/-- **C7, nonnegative `C`.** Let `C` be square with all entries nonnegative. Assume
nonnegative weights, `C₀, σ > 0`, zero gradients on the null record (`hz`), measurable
noisy updates (`hm`), one initial probability law `P`, and a common bound `B ≥ ‖C W_u‖₂`
for every group `u`. Then adaptive correlated-noise training is `(B / σ)`-GDP. This is
the same value as the non-adaptive `corr_gdp_iff`, but here it is only an upper bound
(`B / σ` suffices). It is not exact: with gradients that are identically zero the
mechanism is `0`-GDP. -/
theorem corrDpsgd_gdp_of_nonneg (G : Grouping ι U) (z : ∀ i, α i)
    (C : Matrix (Fin T) (Fin T) ℝ) (hC : ∀ r s, 0 ≤ C r s)
    (w : Fin T → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i) {C₀ σ : ℝ} (hC₀ : 0 < C₀) (hσ : 0 < σ)
    (grad : Fin T → Ω → (i : ι) → α i → E) (hz : ∀ s ω i, grad s ω i (z i) = 0)
    (upd : Fin T → Ω × E → Ω)
    (hm : ∀ t D, Measurable fun p : Ω × E =>
      upd t (p.1, corrStepQuery C w C₀ grad t p.1 D + p.2))
    {B : ℝ} (hB : ∀ u, Real.sqrt (∑ r, ((C *ᵥ fun t => G.weight (w t) u) r) ^ 2) ≤ B)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    DP (G.Adj (RecRel.zeroOut z)) (Curve.gdp (B / σ)) (corrDpsgd C w C₀ σ grad upd P) :=
  corrDpsgd_gdp G z C w hw hC₀ hσ grad hz upd hm
    (fun u => (sum_mulVec_sq_eq_abs C hC (fun t => G.weight (w t) u)) ▸ hB u) P

end Adaptive

end DPLean.MatrixMechanism
