import DPLean.Paper.Result6Sandwich
import DPLean.Core.GDPTest

/-!
# Result 6: the sandwich for the worst direction of the carrier

`Paper/Result6Sandwich.lean` proves the sandwich of Proposition 6 for a scalar family:
noise scale 1, carrier and fine unit on the same line. This file states the sandwich
in a finite-dimensional real inner product space `E`, with the noise scale `s > 0`, for
the worst direction of the carrier, as the paper does.

Notation. The paper writes `c` for the norm of the carrier. Here `c` is the norm of the
carrier divided by the noise scale: `‖v‖ = c s`. The paper lets the fine unit have a
shift of norm at most `a`; the lower bounds here need the actual shift `‖d‖ = a > 0`.
The space `E` must be nontrivial for the statements about `dirDeltaWorst`. The value `q`
is a real number used as `ENNReal.ofReal q`; it is a probability for `0 ≤ q ≤ 1`.

The setting. The unsampled output is `N(y₀, s² I)` (`gaussOut s hs y₀`). The sampled
outputs are `N(y₀ + v, s² I)` without the fine unit and `N(y₀ + v + d, s² I)` with it.
Here `v` is the carrier (the other records of the coarse unit) and `d` is the
contribution of the fine unit. The coarse unit is sampled with probability `q`.
`dirDeltaOpt q ε s hs y₀ v d` is the one-sided best `δ`: the infimum of the `δ` such that
the mixture with the fine unit is `(ε, δ)`-close to the mixture without it.
`dirDeltaWorst q ε s hs y₀ a c` is the supremum of `dirDeltaOpt` over all carriers with
`‖v‖ = c s` and all fine units with `‖d‖ = a`. Put `b = log (1 + (e^ε - 1) / q)`.

* `map_inner_gaussOut`: the functional `x ↦ ⟪e, x - y₀⟫ / s` (with `‖e‖ = 1`) maps
  `N(y, s² I)` to the real normal law `N(⟪e, y - y₀⟫ / s, 1)`.
* `prop6_direction_to_scalar`, `prop6_direction_collinear_lower`: for a carrier
  `v = -(c s) e` and a fine unit `d = -a e`, a pair in `E` that is `(ε, δ)`-close gives a
  scalar pair (carrier `c`, shift `a / s`) that is `(ε, δ)`-close. So
  `q δ_Gauss(b; a / s) ≤ δ`.
* `prop6_direction_upper`, `prop6_direction_upper_symm`: for every carrier `v` and every
  `d` with `‖d‖ ≤ a`, the pair is `(ε, q δ_Gauss(ε; a / s))`-close (in both directions).
* `prop6_direction_sandwich`: `q δ_Gauss(b; a / s) ≤ dirDeltaWorst c ≤ q δ_Gauss(ε; a / s)`.
* `prop6_direction_zero_carrier`: `dirDeltaWorst 0 = q δ_Gauss(b; a / s)`.
* `prop6_direction_tendsto`: `dirDeltaWorst c → q δ_Gauss(ε; a / s)` as `c → ∞`.
* `prop6_direction_q_zero`: for `q = 0` the pair is `(ε, 0)`-close.

* `prop6_direction_of_scalar`, `prop6_direction_collinear_iff`, `dirDeltaOpt_collinear`:
  the converse of the reduction. The collinear pair in `E` is the scalar pair times a
  common Gaussian on the orthogonal part, so the two pairs are `(ε, δ)`-close for the same
  `δ`, and the best values are equal.
* `prop6_direction_symm_lower`: the lower bound also holds for the two-sided form.
* `dirDeltaOpt_le_scalar`, `dirDeltaWorst_eq_scalar`, `dirDeltaWorst_isGreatest`: the
  worst direction is the collinear one. For every carrier with `‖v‖ = c s` and every
  fine unit with `‖d‖ ≤ a`, the best `δ` is at most the scalar value. So
  `dirDeltaWorst c` equals the scalar best `δ` (carrier `c`, shift `a / s`) for each
  finite `c ≥ 0`, and for each fixed `d` with `‖d‖ = a` a carrier in the direction of
  `d` reaches it.

The lower bounds need the actual shift `‖d‖ = a` (a fine unit with `d = 0` gives
`δ = 0`). So the supremum `dirDeltaWorst` runs over `‖d‖ = a`; only the upper bounds use
`‖d‖ ≤ a`. The supremum runs over the direction of `v` and the direction of `d` at the
same time. No closed formula for the scalar best `δ` at a finite carrier `c > 0` is
proved (for `q = 1` or `ε = 0` the two ends of the sandwich are equal, so the value is
known).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace DPLean.Paper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Images under a unit functional -/

/-- The image of the standard Gaussian on `E` under `x ↦ ⟪e, x⟫` with `‖e‖ = 1` is
`N(0, 1)`. -/
theorem stdGaussian_map_inner {e : E} (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun x => ⟪e, x⟫) = gaussianReal 0 1 := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_gaussianReal, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have h := charFun_stdGaussian (t • e)
  rw [charFun_apply, norm_smul, he, mul_one, Real.norm_eq_abs] at h
  have h2 : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  rw [h2] at h
  convert h using 2
  · funext x
    congr 2
    rw [real_inner_smul_right, real_inner_comm]
    push_cast; ring
  · push_cast; ring

/-- **The image of a Gaussian output under a unit functional.** For `‖e‖ = 1` and
`s > 0`, the map `x ↦ ⟪e, x - y₀⟫ / s` sends `N(y, s² I)` to `N(⟪e, y - y₀⟫ / s, 1)`. -/
theorem map_inner_gaussOut {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1) (y₀ y : E) :
    (gaussOut s hs y).map (fun x => ⟪e, x - y₀⟫ / s) =
      gaussianReal (⟪e, y - y₀⟫ / s) 1 := by
  have hg : gaussOut s hs y =
      ((stdGaussian E).map (fun x => s • x)).map (fun z => y + z) := rfl
  rw [hg, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hf : ((fun x => ⟪e, x - y₀⟫ / s) ∘ (fun z => y + z)) ∘ (fun x : E => s • x) =
      (fun r : ℝ => r + ⟪e, y - y₀⟫ / s) ∘ (fun x => ⟪e, x⟫) := by
    funext x
    simp only [Function.comp_apply]
    rw [show y + s • x - y₀ = s • x + (y - y₀) by abel, inner_add_right,
      real_inner_smul_right]
    field_simp
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map_inner he,
    gaussianReal_map_add_const, zero_add]

/-- A measurable map commutes with a mixture. -/
theorem map_mix {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {f : Ω → Ω'}
    (hf : Measurable f) (q : ℝ≥0∞) (R P : Measure Ω) :
    (mix q R P).map f = mix q (R.map f) (P.map f) := by
  rw [mix, mix, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul]
  all_goals exact hf.aemeasurable

/-! ### The best `δ` in `E` and its worst direction -/

/-- The one-sided best `δ` in `E`: the infimum of the `δ` such that the mixture with the
fine unit, `(1 - q) N(y₀, s² I) + q N(y₀ + v + d, s² I)`, is `(ε, δ)`-close to the mixture
without it, `(1 - q) N(y₀, s² I) + q N(y₀ + v, s² I)`. -/
noncomputable def dirDeltaOpt (q ε s : ℝ) (hs : 0 < s) (y₀ v d : E) : ℝ≥0∞ :=
  sInf {δ : ℝ≥0∞ | Indist (Curve.approx ε δ)
    (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
    (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d)))}

/-- The worst direction: the supremum of `dirDeltaOpt` over all carriers `v` with
`‖v‖ = c s` and all fine units `d` with `‖d‖ = a`. -/
noncomputable def dirDeltaWorst (q ε s : ℝ) (hs : 0 < s) (y₀ : E) (a c : ℝ) : ℝ≥0∞ :=
  ⨆ (v : E) (d : E) (_ : ‖v‖ = c * s) (_ : ‖d‖ = a), dirDeltaOpt q ε s hs y₀ v d

/-- The scalar best `δ` of `Paper/Result6Sandwich.lean` (carrier `c`, shift `a`). -/
noncomputable def scalarDeltaOpt (q ε a c : ℝ) : ℝ≥0∞ :=
  sInf {δ : ℝ≥0∞ | Indist (Curve.approx ε δ)
    (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
    (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1))}

/-! ### Reduction to dimension 1 for a collinear carrier -/

/-- **Reduction to dimension 1.** Let `‖e‖ = 1`, `s > 0`, the carrier `v = -(c s) e` and
the fine unit `d = -a e`. If the pair in `E` is `c'`-close for a curve `c'`, then the
scalar pair `(1 - q) N(0, 1) + q N(-c, 1)` and `(1 - q) N(0, 1) + q N(-c - a / s, 1)` is
`c'`-close. The map is `x ↦ ⟪e, x - y₀⟫ / s`. -/
theorem prop6_direction_to_scalar {q s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1)
    (y₀ : E) {c a : ℝ} {v d : E} (hv : v = -(c * s) • e) (hd : d = -a • e) {κ : Curve}
    (h : Indist κ
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d)))) :
    Indist κ
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a / s) 1)) := by
  have hm : Measurable (fun x : E => ⟪e, x - y₀⟫ / s) := by fun_prop
  have h1 := h.map hm
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [map_mix hm, map_mix hm, map_inner_gaussOut hs he, map_inner_gaussOut hs he,
    map_inner_gaussOut hs he, sub_self, inner_zero_right, zero_div] at h1
  convert h1 using 4
  · rw [hv, add_sub_cancel_left, real_inner_smul_right, hee]
    field_simp
  · rw [hv, hd, show y₀ + -(c * s) • e + -a • e - y₀ = (-(c * s) - a) • e by
      simp only [sub_smul, neg_smul]; abel, real_inner_smul_right, hee]
    field_simp

/-- **Lower bound for a collinear carrier.** Let `0 < q ≤ 1`, `ε ≥ 0`, `c ≥ 0`, `s > 0`,
`‖e‖ = 1`, the carrier `v = -(c s) e` and the fine unit `d = -a e`. If the pair in `E`
is `(ε, δ)`-close, then `q δ_Gauss(b; a / s) ≤ δ` with `b = log (1 + (e^ε - 1) / q)`. -/
theorem prop6_direction_collinear_lower {q ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1) (y₀ : E) {c a : ℝ} (hc : 0 ≤ c)
    {v d : E} (hv : v = -(c * s) • e) (hd : d = -a • e) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ)
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d)))) :
    ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) (a / s) ≤ δ :=
  prop6_finite_carrier_lower hq hq1 hε hc (prop6_direction_to_scalar hs he y₀ hv hd h)

/-- **The scalar value is at most the collinear value in `E`.** In the setting of
`prop6_direction_to_scalar`, the scalar best `δ` (carrier `c`, shift `a / s`) is at most
`dirDeltaOpt` of the collinear pair. -/
theorem scalarDeltaOpt_le_dirDeltaOpt (q ε : ℝ) {s : ℝ} (hs : 0 < s) {e : E}
    (he : ‖e‖ = 1) (y₀ : E) {c a : ℝ} {v d : E} (hv : v = -(c * s) • e)
    (hd : d = -a • e) :
    scalarDeltaOpt q ε (a / s) c ≤ dirDeltaOpt q ε s hs y₀ v d :=
  le_sInf fun _ hδ => sInf_le (prop6_direction_to_scalar hs he y₀ hv hd hδ)

/-! ### The collinear family is the scalar family times a common Gaussian -/

/-- The standard Gaussian on `E` splits along a unit vector `e`: it is the image of
`N(0, 1) ⊗ N(0, I)` under `(r, w) ↦ r e + (w - ⟪e, w⟫ e)`. -/
theorem stdGaussian_split {e : E} (he : ‖e‖ = 1) :
    ((gaussianReal 0 1).prod (stdGaussian E)).map
      (fun p : ℝ × E => p.1 • e + (p.2 - ⟪e, p.2⟫ • e)) = stdGaussian E := by
  refine Measure.ext_of_charFun ?_
  ext t
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set u := t - ⟪e, t⟫ • e
  have hin : ∀ p : ℝ × E, ⟪p.1 • e + (p.2 - ⟪e, p.2⟫ • e), t⟫ = p.1 * ⟪e, t⟫ + ⟪p.2, u⟫ := by
    intro p
    simp only [u, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm p.2 e]; ring
  have hu : ‖u‖ ^ 2 = ‖t‖ ^ 2 - ⟪e, t⟫ ^ 2 := by
    simp only [u]
    rw [@norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm e t]
    ring
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_stdGaussian]
  simp_rw [hin]
  have hsplit : ∀ p : ℝ × E, Complex.exp (↑(p.1 * ⟪e, t⟫ + ⟪p.2, u⟫) * Complex.I) =
      Complex.exp (↑(⟪e, t⟫ * p.1) * Complex.I) * Complex.exp (↑⟪p.2, u⟫ * Complex.I) := by
    intro p
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hsplit]
  rw [integral_prod_mul (fun r : ℝ => Complex.exp (↑(⟪e, t⟫ * r) * Complex.I))
    (fun w : E => Complex.exp (↑⟪w, u⟫ * Complex.I))]
  have h1 := charFun_gaussianReal (μ := 0) (v := 1) ⟪e, t⟫
  have h2 := charFun_stdGaussian u
  rw [charFun_apply_real] at h1
  rw [charFun_apply] at h2
  have h1' : ∫ x : ℝ, Complex.exp (↑(⟪e, t⟫ * x) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (↑⟪e, t⟫ * ↑(0 : ℝ) * Complex.I - ↑((1 : NNReal) : ℝ) * ↑⟪e, t⟫ ^ 2 / 2) := by
    rw [← h1]; congr 1; funext x; push_cast; ring_nf
  rw [h1', h2, ← Complex.exp_add]
  congr 1
  have : ((‖u‖ : ℝ) : ℂ) ^ 2 = ((‖t‖ ^ 2 - ⟪e, t⟫ ^ 2 : ℝ) : ℂ) := by
    rw [← hu]; push_cast; ring
  rw [this]; push_cast; ring

/-- The Gaussian output `N(y₀ + s m e, s² I)` is the image of `N(m, 1) ⊗ N(0, I)` under
`(r, w) ↦ y₀ + s (r e + (w - ⟪e, w⟫ e))`. -/
theorem gaussOut_split {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1) (y₀ : E) (m : ℝ) :
    ((gaussianReal m 1).prod (stdGaussian E)).map
      (fun p : ℝ × E => y₀ + s • (p.1 • e + (p.2 - ⟪e, p.2⟫ • e))) =
      gaussOut s hs (y₀ + (s * m) • e) := by
  have hg : gaussOut s hs (y₀ + (s * m) • e) =
      ((stdGaussian E).map (fun x => s • x)).map (fun z => y₀ + (s * m) • e + z) := rfl
  have hm : gaussianReal m 1 = (gaussianReal 0 1).map (fun x => x + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [hg, hm, ← Measure.map_id (μ := stdGaussian E),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← stdGaussian_split he, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, smul_add, smul_smul,
    smul_sub, mul_add, add_smul]
  abel

/-- A product with a common probability measure keeps an `(ε, δ)` curve. -/
theorem indist_prod_right {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {ε : ℝ}
    {δ : ℝ≥0∞} {P Q : Measure Ω} [SFinite P] [SFinite Q] (ν : Measure Ω')
    [IsProbabilityMeasure ν]
    (h : Indist (Curve.approx ε δ) P Q) :
    Indist (Curve.approx ε δ) (P.prod ν) (Q.prod ν) := by
  intro S hS
  rw [Curve.approx_apply, Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
  calc ∫⁻ y, Q ((fun x => (x, y)) ⁻¹' S) ∂ν
      ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp ε) * P ((fun x => (x, y)) ⁻¹' S) + δ) ∂ν := by
        refine lintegral_mono fun y => ?_
        have := h (measurable_prodMk_right (y := y) hS)
        rwa [Curve.approx_apply] at this
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _
          (measurable_measure_prodMk_right hS), lintegral_const, measure_univ, mul_one]

/-- A product with a common measure commutes with a mixture. -/
theorem mix_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (q : ℝ≥0∞)
    (R P : Measure Ω) [SFinite R] [SFinite P] (ν : Measure Ω') [SFinite ν] :
    (mix q R P).prod ν = mix q (R.prod ν) (P.prod ν) := by
  rw [mix, mix, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]

private theorem mix_sFinite {Ω : Type*} [MeasurableSpace Ω] (q : ℝ≥0∞) (R P : Measure Ω)
    [SFinite R] [SFinite P] : SFinite (mix q R P) := by
  unfold mix; infer_instance

/-- **From dimension 1 back to `E`.** In the setting of `prop6_direction_to_scalar`, if
the scalar pair (carrier `c`, shift `a / s`) is `(ε, δ)`-close, then the collinear pair in
`E` is `(ε, δ)`-close. The pair in `E` is the image of the scalar pair times the common
law `N(0, I)` of the orthogonal part. -/
theorem prop6_direction_of_scalar {q ε s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1)
    (y₀ : E) {c a : ℝ} {v d : E} (hv : v = -(c * s) • e) (hd : d = -a • e) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ)
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a / s) 1))) :
    Indist (Curve.approx ε δ)
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d))) := by
  have hΨ : Measurable (fun p : ℝ × E => y₀ + s • (p.1 • e + (p.2 - ⟪e, p.2⟫ • e))) := by
    fun_prop
  have := mix_sFinite (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1)
  have := mix_sFinite (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a / s) 1)
  have h1 := (indist_prod_right (stdGaussian E) h).map hΨ
  rw [mix_prod, mix_prod, map_mix hΨ, map_mix hΨ, gaussOut_split hs he,
    gaussOut_split hs he, gaussOut_split hs he, mul_zero, zero_smul, add_zero] at h1
  subst hv hd
  rwa [show s * -c = -(c * s) by ring, show (s * (-c - a / s)) • e = -(c * s) • e + -a • e by
    rw [← add_smul]; congr 1; field_simp; ring, ← add_assoc] at h1

/-- **Reduction to dimension 1, exact.** For a collinear carrier `v = -(c s) e` and fine
unit `d = -a e` with `‖e‖ = 1`, `s > 0`: the pair in `E` is `(ε, δ)`-close if and only if
the scalar pair (carrier `c`, shift `a / s`) is `(ε, δ)`-close. -/
theorem prop6_direction_collinear_iff {q ε s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1)
    (y₀ : E) {c a : ℝ} {v d : E} (hv : v = -(c * s) • e) (hd : d = -a • e) {δ : ℝ≥0∞} :
    Indist (Curve.approx ε δ)
        (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
        (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d))) ↔
      Indist (Curve.approx ε δ)
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a / s) 1)) :=
  ⟨prop6_direction_to_scalar hs he y₀ hv hd, prop6_direction_of_scalar hs he y₀ hv hd⟩

/-- **The collinear value in `E` is the scalar value.** For a collinear carrier
`v = -(c s) e` and fine unit `d = -a e` with `‖e‖ = 1`, `s > 0`, the best `δ` in `E`
equals the scalar best `δ` with carrier `c` and shift `a / s`. -/
theorem dirDeltaOpt_collinear (q ε : ℝ) {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1)
    (y₀ : E) {c a : ℝ} {v d : E} (hv : v = -(c * s) • e) (hd : d = -a • e) :
    dirDeltaOpt q ε s hs y₀ v d = scalarDeltaOpt q ε (a / s) c := by
  unfold dirDeltaOpt scalarDeltaOpt
  congr 1
  ext δ
  exact prop6_direction_collinear_iff hs he y₀ hv hd

/-- **Lower bound, two-sided form.** In the setting of
`prop6_direction_collinear_lower`, if the collinear pair in `E` is `(ε, δ)`-close in both
directions, then `q δ_Gauss(b; a / s) ≤ δ`. -/
theorem prop6_direction_symm_lower {q ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1) (y₀ : E) {c a : ℝ} (hc : 0 ≤ c)
    {v d : E} (hv : v = -(c * s) • e) (hd : d = -a • e) {δ : ℝ≥0∞}
    (h : SymIndist (Curve.approx ε δ)
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d)))) :
    ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) (a / s) ≤ δ :=
  prop6_direction_collinear_lower hq hq1 hε hs he y₀ hc hv hd h.1

/-! ### The upper bound for every carrier -/

/-- **Upper bound for every carrier.** For every carrier `v`, every fine unit `d` with
`‖d‖ ≤ a`, `a > 0`, `s > 0`, `ε ≥ 0` and every weight `q`, the pair is
`(ε, q δ_Gauss(ε; a / s))`-close. -/
theorem prop6_direction_upper (q : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) (y₀ v : E) {d : E} (hd : ‖d‖ ≤ a) :
    Indist (Curve.approx ε (ENNReal.ofReal q * deltaGauss ε (a / s)))
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d))) :=
  prop6_upper_gauss hε ha hs _ (by rwa [dist_eq_norm, sub_add_cancel_left, norm_neg])

/-- **Upper bound for every carrier, both directions.** In the setting of
`prop6_direction_upper`, the bound holds also for the reverse direction (remove the
fine unit). -/
theorem prop6_direction_upper_symm (q : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) (y₀ v : E) {d : E} (hd : ‖d‖ ≤ a) :
    SymIndist (Curve.approx ε (ENNReal.ofReal q * deltaGauss ε (a / s)))
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
      (mix (ENNReal.ofReal q) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d))) :=
  ⟨prop6_direction_upper q hε ha hs y₀ v hd,
    prop6_upper_gauss hε ha hs _ (by rwa [dist_eq_norm, add_sub_cancel_left])⟩

/-- The best `δ` is at most the upper bound, for every carrier and every `‖d‖ ≤ a`. -/
theorem dirDeltaOpt_le (q : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (y₀ v : E) {d : E} (hd : ‖d‖ ≤ a) :
    dirDeltaOpt q ε s hs y₀ v d ≤ ENNReal.ofReal q * deltaGauss ε (a / s) :=
  sInf_le (prop6_direction_upper q hε ha hs y₀ v hd)

/-! ### The sandwich for the worst direction -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The collinear witness: a unit vector `e`, the carrier `-(c s) e` and the fine unit
`-a e` have the norms `c s` and `a`. -/
private theorem collinear_norms {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1) {c a : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) : ‖-(c * s) • e‖ = c * s ∧ ‖-a • e‖ = a := by
  rw [norm_smul, norm_smul, he, mul_one, mul_one, norm_neg, norm_neg, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hs.le), abs_of_nonneg ha]
  exact ⟨rfl, rfl⟩

/-- The collinear value is at most the worst value. -/
private theorem collinear_le_worst (q ε : ℝ) {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1)
    (y₀ : E) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    dirDeltaOpt q ε s hs y₀ (-(c * s) • e) (-a • e) ≤ dirDeltaWorst q ε s hs y₀ a c := by
  obtain ⟨h1, h2⟩ := collinear_norms hs he hc ha
  exact le_iSup₂_of_le (f := fun (v : E) (d : E) =>
    ⨆ (_ : ‖v‖ = c * s) (_ : ‖d‖ = a), dirDeltaOpt q ε s hs y₀ v d) _ _
    (le_iSup₂_of_le (f := fun (_ : ‖-(c * s) • e‖ = c * s) (_ : ‖-a • e‖ = a) =>
      dirDeltaOpt q ε s hs y₀ (-(c * s) • e) (-a • e)) h1 h2 le_rfl)

/-- **Proposition 6, the sandwich for the worst direction.** Let `0 < q ≤ 1`, `ε ≥ 0`,
`a > 0`, `s > 0`, `c ≥ 0`, and let `E` be nontrivial. The worst best `δ` over carriers
with `‖v‖ = c s` and fine units with `‖d‖ = a` satisfies
`q δ_Gauss(b; a / s) ≤ dirDeltaWorst c ≤ q δ_Gauss(ε; a / s)` with
`b = log (1 + (e^ε - 1) / q)`. The lower end comes from the collinear pair. -/
theorem prop6_direction_sandwich [Nontrivial E] {q ε a s c : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hε : 0 ≤ ε) (ha : 0 < a) (hs : 0 < s) (hc : 0 ≤ c) (y₀ : E) :
    ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) (a / s) ≤
        dirDeltaWorst q ε s hs y₀ a c ∧
      dirDeltaWorst q ε s hs y₀ a c ≤ ENNReal.ofReal q * deltaGauss ε (a / s) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨le_trans ?_ (collinear_le_worst q ε hs he y₀ hc ha.le), ?_⟩
  · exact le_sInf fun _ hδ => prop6_direction_collinear_lower hq hq1 hε hs he y₀ hc rfl rfl hδ
  · exact iSup_le fun v => iSup_le fun d => iSup_le fun _ => iSup_le fun hd =>
      dirDeltaOpt_le q hε ha hs y₀ v hd.le

/-- **No carrier: the value of one pair.** Let `0 < q ≤ 1`, `ε ≥ 0`, `s > 0` and
`‖d‖ = a > 0`. With no carrier (`v = 0`) the best `δ` is `q δ_Gauss(b; a / s)` with
`b = log (1 + (e^ε - 1) / q)`, for every direction of `d`. -/
theorem dirDeltaOpt_zero_carrier {q ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (y₀ : E) {d : E} (hd : ‖d‖ = a) :
    dirDeltaOpt q ε s hs y₀ 0 d =
      ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) (a / s) := by
  set b := Real.log (1 + (Real.exp ε - 1) / q)
  refine le_antisymm (sInf_le ?_) (le_sInf fun δ hδ => ?_)
  · -- full amplification of the Gaussian pair at the parameter `b`
    have hb : 0 ≤ b := hε.trans (prop6_eps_le_amp hq hq1 hε)
    have hy : dist (y₀ + 0) (y₀ + 0 + d) ≤ a := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hd]
    have h0 := (gaussOut_indist hs ha hy hb).mix_amplify hb hq.le hq1
    rw [prop6_log_amp hq hε] at h0
    show Indist _ _ _
    rw [add_zero] at h0 ⊢
    rw [mix_self (ENNReal.ofReal_le_one.2 hq1)]
    exact h0
  · -- the collinear lower bound with `e = -(a⁻¹) d` and `c = 0`
    have ha0 : a ≠ 0 := ha.ne'
    have he : ‖-(a⁻¹) • d‖ = 1 := by
      rw [norm_smul, norm_neg, hd, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha),
        inv_mul_cancel₀ ha0]
    refine prop6_direction_collinear_lower hq hq1 hε hs he y₀ le_rfl (c := 0)
      (by rw [zero_mul, neg_zero, zero_smul]) ?_ hδ
    rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ ha0, one_smul]

/-- **Proposition 6, worst direction, no carrier.** Let `0 < q ≤ 1`, `ε ≥ 0`, `a > 0`,
`s > 0`, and let `E` be nontrivial. With carrier size `c = 0` the worst best `δ` is the
full-amplification value: `dirDeltaWorst 0 = q δ_Gauss(b; a / s)` with
`b = log (1 + (e^ε - 1) / q)`. -/
theorem prop6_direction_zero_carrier [Nontrivial E] {q ε a s : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hε : 0 ≤ ε) (ha : 0 < a) (hs : 0 < s) (y₀ : E) :
    dirDeltaWorst q ε s hs y₀ a 0 =
      ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) (a / s) := by
  refine le_antisymm ?_ (prop6_direction_sandwich hq hq1 hε ha hs le_rfl y₀).1
  refine iSup_le fun v => iSup_le fun d => iSup_le fun hv => iSup_le fun hd => ?_
  rw [zero_mul, norm_eq_zero] at hv
  rw [hv, dirDeltaOpt_zero_carrier hq hq1 hε ha hs y₀ hd]

/-- **Proposition 6, worst direction, large carrier.** Let `0 < q ≤ 1`, `ε ≥ 0`, `a > 0`,
`s > 0`, and let `E` be nontrivial. As the carrier size `c` tends to `∞`, the worst best
`δ` tends to the upper end `q δ_Gauss(ε; a / s)`. -/
theorem prop6_direction_tendsto [Nontrivial E] {q ε a s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hε : 0 ≤ ε) (ha : 0 < a) (hs : 0 < s) (y₀ : E) :
    Filter.Tendsto (fun c => dirDeltaWorst q ε s hs y₀ a c) Filter.atTop
      (nhds (ENNReal.ofReal q * deltaGauss ε (a / s))) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (prop6_large_carrier_tendsto hq.le hq1 hε (div_pos ha hs)) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 0] with c hc
    exact (scalarDeltaOpt_le_dirDeltaOpt q ε hs he y₀ rfl rfl).trans
      (collinear_le_worst q ε hs he y₀ hc ha.le)
  · filter_upwards [Filter.eventually_ge_atTop 0] with c hc
    exact (prop6_direction_sandwich hq hq1 hε ha hs hc y₀).2

/-- **Proposition 6, worst direction, summary.** Let `0 < q ≤ 1`, `ε ≥ 0`, `a > 0`,
`s > 0`, and let `E` be nontrivial. With `b = log (1 + (e^ε - 1) / q)`:
1. `q δ_Gauss(b; a / s) ≤ dirDeltaWorst c ≤ q δ_Gauss(ε; a / s)` for each `c ≥ 0`;
2. `dirDeltaWorst 0 = q δ_Gauss(b; a / s)`;
3. `dirDeltaWorst c → q δ_Gauss(ε; a / s)` as `c → ∞`. -/
theorem prop6_direction_summary [Nontrivial E] {q ε a s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hε : 0 ≤ ε) (ha : 0 < a) (hs : 0 < s) (y₀ : E) :
    (∀ c : ℝ, 0 ≤ c →
      ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) (a / s) ≤
          dirDeltaWorst q ε s hs y₀ a c ∧
        dirDeltaWorst q ε s hs y₀ a c ≤ ENNReal.ofReal q * deltaGauss ε (a / s)) ∧
    dirDeltaWorst q ε s hs y₀ a 0 =
      ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) (a / s) ∧
    Filter.Tendsto (fun c => dirDeltaWorst q ε s hs y₀ a c) Filter.atTop
      (nhds (ENNReal.ofReal q * deltaGauss ε (a / s))) :=
  ⟨fun _ hc => prop6_direction_sandwich hq hq1 hε ha hs hc y₀,
    prop6_direction_zero_carrier hq hq1 hε ha hs y₀, prop6_direction_tendsto hq hq1 hε ha hs y₀⟩

/-! ### No sampling -/

/-- **Proposition 6, `q = 0`.** If the coarse unit is never sampled, both mixtures are the
unsampled law `N(y₀, s² I)`. So for `ε ≥ 0` the pair is `(ε, 0)`-close, for every carrier
`v` and fine unit `d`, and the best `δ` is `0`. -/
theorem prop6_direction_q_zero {ε : ℝ} (hε : 0 ≤ ε) {s : ℝ} (hs : 0 < s) (y₀ v d : E) :
    Indist (Curve.approx ε 0)
        (mix (ENNReal.ofReal 0) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
        (mix (ENNReal.ofReal 0) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d))) ∧
      dirDeltaOpt 0 ε s hs y₀ v d = 0 := by
  have h : Indist (Curve.approx ε 0)
      (mix (ENNReal.ofReal 0) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v)))
      (mix (ENNReal.ofReal 0) (gaussOut s hs y₀) (gaussOut s hs (y₀ + v + d))) := by
    intro S _
    simp only [ENNReal.ofReal_zero, mix_apply, tsub_zero, one_mul, zero_mul, add_zero,
      Curve.approx_apply]
    calc gaussOut s hs y₀ S = 1 * gaussOut s hs y₀ S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * gaussOut s hs y₀ S := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  exact ⟨h, le_antisymm (sInf_le h) bot_le⟩

/-! ### The worst direction is the collinear one -/

private theorem cdf_shift' (m t : ℝ) :
    gaussianReal m 1 (Set.Iic t) = Curve.stdNormalCDF (t - m) := by
  have h : (gaussianReal 0 1).map (fun x => x + m) = gaussianReal m 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [← h, Measure.map_apply (measurable_add_const _) measurableSet_Iic, Curve.stdNormalCDF]
  congr 1
  ext x
  change x + m ≤ t ↔ x ≤ t - m
  exact le_sub_iff_add_le.symm

/-- **No direction is worse than the collinear one.** Let `ε ≥ 0`. For every carrier `v`
with `‖v‖ = c s` and every fine unit `d` with `‖d‖ ≤ a`, the best `δ` in `E` is at most
the scalar best `δ` with carrier `c` and shift `a / s`.

Proof idea. Take a set `S` and let `t` be the level with `P S = Φ(t)`, where `P` is the
sampled law without the fine unit. The sampled law with the fine unit is `(a / s)`-GDP
close to `P`, so `Q S ≤ Φ(t + a / s)`. The unsampled law `R` is `c`-GDP close to `P` in
the reverse direction, so `Φ(t - c) ≤ R S`. The scalar test set `(-∞, t - c]` has exactly
these three values, and the mixture inequality is monotone in them. -/
theorem dirDeltaOpt_le_scalar {q ε s a c : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (y₀ v d : E) (hv : ‖v‖ = c * s) (hd : ‖d‖ ≤ a) :
    dirDeltaOpt q ε s hs y₀ v d ≤ scalarDeltaOpt q ε (a / s) c := by
  let P := gaussOut s hs (y₀ + v)
  let Q := gaussOut s hs (y₀ + v + d)
  let R := gaussOut s hs y₀
  have hi : ∀ z : E, IsProbabilityMeasure (gaussOut s hs z) := by
    intro z
    change IsProbabilityMeasure ((isoGaussian E s).map (fun x => z + x))
    infer_instance
  have hP : IsProbabilityMeasure P := hi _
  have hQ : IsProbabilityMeasure Q := hi _
  have hR : IsProbabilityMeasure R := hi _
  have hg (b : ℝ) : Sens (fun u w : E => dist u w ≤ b) b (id : E → E) := fun _ _ h => h
  have hPQ : Indist (Curve.gdp (a / s)) P Q := by
    apply gaussian_mechanism_gdp_iso hs (hg a) (a := y₀ + v) (b := y₀ + v + d)
    rwa [dist_eq_norm, sub_add_cancel_left, norm_neg]
  have hPR : Indist (Curve.gdp c) P R := by
    have h : dist (y₀ + v) y₀ ≤ c * s := by rw [dist_eq_norm, add_sub_cancel_left, hv]
    have h' := gaussian_mechanism_gdp_iso hs (hg (c * s)) h
    rw [mul_div_cancel_right₀ c hs.ne'] at h'
    exact h'
  let r := ENNReal.ofReal q
  let e := ENNReal.ofReal (Real.exp ε)
  have he : 1 ≤ e := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  refine le_sInf fun δ hδ => sInf_le ?_
  change Indist (Curve.approx ε δ) (mix r R P) (mix r R Q)
  intro S hS
  have hq := hPQ hS
  have hr := hPR.gdp_neg_le hS
  rw [Curve.approx_apply, mix_apply, mix_apply]
  change (1 - r) * R S + r * Q S ≤ e * ((1 - r) * R S + r * P S) + δ
  rcases eq_or_ne (P S) 0 with hz | hz
  · rw [hz, Curve.gdp_apply_zero] at hq
    rw [le_antisymm hq zero_le, hz]
    exact le_add_right (le_mul_of_one_le_left zero_le he)
  rcases lt_or_ge (P S) 1 with ho | ho
  · obtain ⟨t, ht⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.mpr hz) ho
    rw [← ht, Curve.gdp_stdNormalCDF] at hq hr
    have htest := prop6_lower_set hε hδ (measurableSet_Iic (a := t - c))
    rw [cdf_shift', cdf_shift', cdf_shift', sub_zero, show t - c - -c = t by ring,
      show t - c - (-c - a / s) = t + a / s by ring, ht] at htest
    rw [← sub_eq_add_neg] at hr
    have haux : r * Q S ≤ r * (e * P S) + (1 - r) * ((e - 1) * R S) + δ :=
      (mul_le_mul_right hq r).trans (htest.trans
        (add_le_add_left (add_le_add_right (mul_le_mul_right (mul_le_mul_right hr _) _) _) _))
    refine (add_le_add_right haux _).trans_eq ?_
    have hsplit : e * ((1 - r) * R S) =
        (1 - r) * R S + (1 - r) * ((e - 1) * R S) := by
      conv_lhs => rw [← add_tsub_cancel_of_le he]
      ring
    rw [mul_add e, hsplit]
    ring
  · have hle : Q S ≤ P S := prob_le_one.trans ho
    exact (add_le_add_right (mul_le_mul_right hle r) _).trans
      (le_add_right (le_mul_of_one_le_left zero_le he))

/-- **Proposition 6, the worst direction, exact for each carrier.** Let `E` be nontrivial,
`ε ≥ 0`, `a > 0`, `s > 0`, `c ≥ 0`. The worst best `δ` over carriers with `‖v‖ = c s` and
fine units with `‖d‖ = a` equals the scalar best `δ` with carrier `c` and shift `a / s`.
So the scalar family of `Paper/Result6Sandwich.lean` is the worst case of the model in
`E`, for each finite carrier. -/
theorem dirDeltaWorst_eq_scalar [Nontrivial E] {q ε s a c : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (ha : 0 < a) (hc : 0 ≤ c) (y₀ : E) :
    dirDeltaWorst q ε s hs y₀ a c = scalarDeltaOpt q ε (a / s) c := by
  refine le_antisymm (iSup_le fun v => iSup_le fun d => iSup_le fun hv => iSup_le fun hd =>
    dirDeltaOpt_le_scalar hs hε y₀ v d hv hd.le) ?_
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hv : ‖-(c * s) • e‖ = c * s := by
    rw [norm_smul, he, mul_one, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hs.le)]
  have hd : ‖-a • e‖ = a := by
    rw [norm_smul, he, mul_one, norm_neg, Real.norm_eq_abs, abs_of_pos ha]
  unfold dirDeltaWorst
  exact le_iSup_of_le (-(c * s) • e) (le_iSup_of_le (-a • e)
    (le_iSup_of_le hv (le_iSup_of_le hd (dirDeltaOpt_collinear q ε hs he y₀ rfl rfl).ge)))

/-- **The worst carrier for a fixed fine unit.** Let `E` be nontrivial, `ε ≥ 0`, `a > 0`,
`s > 0`, `c ≥ 0`, and fix a fine unit `d` with `‖d‖ = a`. Among the carriers with
`‖v‖ = c s`, the largest best `δ` is `dirDeltaWorst c`. The carrier in the direction of
`d` reaches it. So the supremum in `dirDeltaWorst` is a maximum, and the direction of `d`
does not change its value. -/
theorem dirDeltaWorst_isGreatest [Nontrivial E] {q ε s a c : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (ha : 0 < a) (hc : 0 ≤ c) (y₀ d : E) (hd : ‖d‖ = a) :
    IsGreatest {z | ∃ v : E, ‖v‖ = c * s ∧ z = dirDeltaOpt q ε s hs y₀ v d}
      (dirDeltaWorst q ε s hs y₀ a c) := by
  rw [dirDeltaWorst_eq_scalar hs hε ha hc]
  let e : E := -(a⁻¹) • d
  have he : ‖e‖ = 1 := by
    rw [show e = -(a⁻¹) • d from rfl, norm_smul, norm_neg, hd, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
  have hde : d = -a • e := by
    unfold e
    rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ ha.ne', one_smul]
  refine ⟨⟨-(c * s) • e, ?_, (dirDeltaOpt_collinear q ε hs he y₀ rfl hde).symm⟩, ?_⟩
  · rw [norm_smul, he, mul_one, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hs.le)]
  · rintro _ ⟨v, hv, rfl⟩
    exact dirDeltaOpt_le_scalar hs hε y₀ v d hv hd.le

end DPLean.Paper
