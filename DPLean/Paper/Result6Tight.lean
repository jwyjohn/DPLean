import DPLean.Paper.Result6Gauss
import DPLean.Core.GaussianTight
import DPLean.Core.PureTight

/-!
# Result 6: the bounds of Proposition 6 are exact

Proposition 6 of the paper gives the sandwich
`δ_full-amp(ε) ≤ δ(ε) ≤ q · δ_Gauss(ε; a / s)` for a fine unit inside a coarse sampled
unit. The library proves the upper bounds (`Paper/Result6.lean`,
`Paper/Result6Gauss.lean`). This file shows that both ends are reached.

* `prop6_no_carrier_gauss_iff` (lower end, no carrier): with Gaussian noise the
  amplified pair is `(log (1 + q (e^ε - 1)), q δ)`-close if and only if
  `δ_Gauss(ε; ‖y - y'‖ / s) ≤ δ`. So the no-carrier bound is exact.
* `prop6_lower_set`: a lower bound on `δ` for each test set, for general mixtures with a
  common unsampled branch.
* `prop6_sure_carrier_iff` (upper end, sure carrier): if a measurable set separates the
  unsampled branch from the sampled branches, the mixtures are `(ε, q δ)`-close if and
  only if the sampled branches are `(ε, δ)`-close. So the carrier bound is exact.
* `prop6_large_carrier_upper`, `prop6_large_carrier_lower`, `prop6_large_carrier_limit`,
  `prop6_large_carrier_tendsto` (upper end, Gaussian, dimension 1): with a carrier of
  size `c` the best `δ` lies between `q δ_Gauss(ε; a) - (1 - q)(e^ε - 1) Φ(-c - ε/a - a/2)`
  and `q δ_Gauss(ε; a)`. It tends to `q δ_Gauss(ε; a)` as `c → ∞`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DPLean.Paper

section F1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem gaussOut_eq {s : ℝ} (hs : 0 < s) (y : E) :
    gaussOut s hs y = (isoGaussian E s).map (fun z => y + z) := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem indist_shift_iff {c : Curve} (ν : Measure E) (y y' : E) :
    Indist c (ν.map (fun z => y + z)) (ν.map (fun z => y' + z)) ↔
      Indist c ν (ν.map (fun z => z + (y' - y))) := by
  constructor
  · intro h
    have h1 := h.map (measurable_sub_const y)
    rw [Measure.map_map (measurable_sub_const y) (measurable_const_add y),
      Measure.map_map (measurable_sub_const y) (measurable_const_add y')] at h1
    convert h1 using 2
    · conv_lhs => rw [← Measure.map_id (μ := ν)]
      congr 1; funext z; simp
    · funext z; simp only [Function.comp_apply]; abel
  · intro h
    have h1 := h.map (measurable_const_add y)
    rw [Measure.map_map (measurable_const_add y) (measurable_add_const _)] at h1
    convert h1 using 2
    funext z; simp only [Function.comp_apply]; abel

/-- **Proposition 6, no carrier, exact (Gaussian).** Let `y ≠ y'`, `0 < q ≤ 1`, `ε ≥ 0`.
The pair "without the fine unit" `N(y, s² I)` and "with the fine unit, sampled with
probability `q`" `(1 - q) N(y, s² I) + q N(y', s² I)` is
`(log (1 + q (e^ε - 1)), q δ)`-close if and only if `δ_Gauss(ε; dist y y' / s) ≤ δ`.
So the bound `prop6_no_carrier_gauss` cannot be improved. -/
theorem prop6_no_carrier_gauss_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {s : ℝ} (hs : 0 < s) {y y' : E} (hne : y ≠ y') {δ : ℝ≥0∞} :
    Indist
      (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
      (gaussOut s hs y) (mix (ENNReal.ofReal q) (gaussOut s hs y) (gaussOut s hs y')) ↔
      deltaGauss ε (dist y y' / s) ≤ δ := by
  have : IsProbabilityMeasure (gaussOut s hs y) := by
    rw [gaussOut_eq]; infer_instance
  rw [mix_amplify_iff hε hq0 hq1, gaussOut_eq, gaussOut_eq, indist_shift_iff,
    isoGaussian_approx_iff hs (sub_ne_zero.2 hne.symm) hε, ← dist_eq_norm, dist_comm]

end F1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A lower bound for each test set.** Let the two outputs be the mixtures
`(1 - q) R + q P` and `(1 - q) R + q Q` with a common finite unsampled branch `R`, and let
them be `(ε, δ)`-close with `ε ≥ 0`. Then for each measurable `S`:
`q Q S ≤ q e^ε P S + (1 - q) (e^ε - 1) R S + δ`.
The term `(1 - q) (e^ε - 1) R S` is the cost of the common branch. It is small when `S`
has small mass under `R` (the carrier shows that the unit was sampled). -/
theorem prop6_lower_set {ε : ℝ} (hε : 0 ≤ ε) {δ q : ℝ≥0∞} {R P Q : Measure Ω}
    [IsFiniteMeasure R] (h : Indist (Curve.approx ε δ) (mix q R P) (mix q R Q))
    {S : Set Ω} (hS : MeasurableSet S) :
    q * Q S ≤ q * (ENNReal.ofReal (Real.exp ε) * P S) +
      (1 - q) * ((ENNReal.ofReal (Real.exp ε) - 1) * R S) + δ := by
  have h1 := h hS
  simp only [Curve.approx_apply, mix_apply] at h1
  set e := ENNReal.ofReal (Real.exp ε)
  have he : e = 1 + (e - 1) := by
    refine (add_tsub_cancel_of_le ?_).symm
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  have hfin : (1 - q) * R S ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (measure_ne_top _ _)
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  have hR' : e * ((1 - q) * R S) = (1 - q) * R S + (1 - q) * ((e - 1) * R S) := by
    conv_lhs => rw [he]
    ring
  calc (1 - q) * R S + q * Q S ≤ e * ((1 - q) * R S + q * P S) + δ := h1
    _ = e * ((1 - q) * R S) + q * (e * P S) + δ := by ring
    _ = _ := by rw [hR']; ring

/-- **Proposition 6, a sure carrier makes the carrier bound exact.** Let a measurable set
`N` carry the sampled branches (`P Nᶜ = 0`, `Q Nᶜ = 0`) and miss the unsampled branch
(`R N = 0`), so the output shows with certainty if the unit was sampled. Then for each
weight `q` with `0 < q < ∞` and `ε ≥ 0`: the mixtures are `(ε, q δ)`-close if and only if
`P` and `Q` are `(ε, δ)`-close. So `ε` does not shrink and `δ` gets exactly the factor
`q`. (`visible` of `Paper/Result6.lean` is an example, with `N` the range of `Sum.inl`.) -/
theorem prop6_sure_carrier_iff {ε : ℝ} (hε : 0 ≤ ε) {δ q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ⊤)
    {R P Q : Measure Ω} {N : Set Ω} (hN : MeasurableSet N) (hR : R N = 0) (hP : P Nᶜ = 0)
    (hQ : Q Nᶜ = 0) :
    Indist (Curve.approx ε (q * δ)) (mix q R P) (mix q R Q) ↔
      Indist (Curve.approx ε δ) P Q := by
  refine ⟨fun h S hS => ?_, fun h => prop6_upper hε h q R⟩
  have h1 := h (hS.inter hN)
  have hRS : R (S ∩ N) = 0 := measure_mono_null Set.inter_subset_right hR
  have key : ∀ M : Measure Ω, M Nᶜ = 0 → M (S ∩ N) = M S := fun M hM => by
    rw [← measure_inter_add_sdiff S hN,
      measure_mono_null (s := S \ N) (Set.sdiff_subset_compl S N) hM, add_zero]
  simp only [Curve.approx_apply, mix_apply, hRS, key P hP, key Q hQ, mul_zero,
    zero_add] at h1 ⊢
  rw [show ENNReal.ofReal (Real.exp ε) * (q * P S) + q * δ
    = q * (ENNReal.ofReal (Real.exp ε) * P S + δ) by ring] at h1
  exact (ENNReal.mul_le_mul_iff_right hq0 hq).1 h1


/-- The CDF of `N(m, 1)`. -/
private theorem gaussianReal_Iic (m t : ℝ) :
    gaussianReal m 1 (Set.Iic t) = Curve.stdNormalCDF (t - m) := by
  have h : (gaussianReal 0 1).map (fun x => x + m) = gaussianReal m 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [← h, Measure.map_apply (measurable_add_const _) measurableSet_Iic, Curve.stdNormalCDF]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  constructor <;> intro hx <;> linarith

/-- **Large carrier, dimension 1, upper bound.** The unsampled branch is `N(0, 1)`. The
sampled branches are `N(-c, 1)` (without the fine unit) and `N(-c - a, 1)` (with it): the
carrier shifts the output by `c`, the fine unit by `a > 0`. For each `c`, each weight
`q` and `ε ≥ 0`, the mixtures are `(ε, q δ_Gauss(ε; a))`-close. -/
theorem prop6_large_carrier_upper (q : ℝ) {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 < a) (c : ℝ) :
    Indist (Curve.approx ε (ENNReal.ofReal q * deltaGauss ε a))
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1)) := by
  have h0 := (deltaGauss_exact ha ε (deltaGauss ε a)).2 le_rfl
  have h1 := h0.map (measurable_add_const (-c))
  rw [gaussianReal_map_add_const, gaussianReal_map_add_const, zero_add,
    show -a + -c = -c - a by ring] at h1
  exact h1.mix_common hε _ _

/-- **Large carrier, dimension 1, lower bound.** In the setting of
`prop6_large_carrier_upper`, let `0 ≤ q ≤ 1` and `ε ≥ 0`. If the mixtures are
`(ε, δ)`-close, then
`q δ_Gauss(ε; a) ≤ δ + (1 - q) (e^ε - 1) Φ(-c - ε / a - a / 2)`.
The test set is the half-line `(-∞, -c - ε / a - a / 2]`. -/
theorem prop6_large_carrier_lower {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε a : ℝ} (hε : 0 ≤ ε)
    (c : ℝ) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ)
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1))) :
    ENNReal.ofReal q * deltaGauss ε a ≤
      δ + ENNReal.ofReal ((1 - q) * (Real.exp ε - 1)) *
        Curve.stdNormalCDF (-c - ε / a - a / 2) := by
  have h2 := prop6_lower_set hε h (measurableSet_Iic (a := -c - ε / a - a / 2))
  rw [gaussianReal_Iic, gaussianReal_Iic, gaussianReal_Iic,
    show -c - ε / a - a / 2 - (-c - a) = -ε / a + a / 2 by ring,
    show -c - ε / a - a / 2 - -c = -ε / a - a / 2 by ring, sub_zero] at h2
  have hK : (1 - ENNReal.ofReal q) * ((ENNReal.ofReal (Real.exp ε) - 1) *
      Curve.stdNormalCDF (-c - ε / a - a / 2)) = ENNReal.ofReal ((1 - q) * (Real.exp ε - 1)) *
        Curve.stdNormalCDF (-c - ε / a - a / 2) := by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_sub _ hq0,
      ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, mul_assoc]
  rw [hK] at h2
  rw [deltaGauss, ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top), tsub_le_iff_right]
  calc ENNReal.ofReal q * Curve.stdNormalCDF (-ε / a + a / 2) ≤ _ := h2
    _ = _ := by ring

/-- **Large carrier, dimension 1, the gap closes.** In the setting of
`prop6_large_carrier_lower`: for each `η > 0` there is a carrier size `c₀` such that for
each `c ≥ c₀` and each `δ`, if the mixtures are `(ε, δ)`-close then
`q δ_Gauss(ε; a) ≤ δ + η`. -/
theorem prop6_large_carrier_limit {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε a : ℝ} (hε : 0 ≤ ε)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ c₀ : ℝ, ∀ c ≥ c₀, ∀ δ : ℝ≥0∞, Indist (Curve.approx ε δ)
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1)) →
      ENNReal.ofReal q * deltaGauss ε a ≤ δ + η := by
  set K := ENNReal.ofReal ((1 - q) * (Real.exp ε - 1))
  have hlin : Filter.Tendsto (fun c : ℝ => -c - ε / a - a / 2) Filter.atTop Filter.atBot := by
    have := Filter.tendsto_atBot_add_const_right Filter.atTop (-(ε / a) - a / 2)
      Filter.tendsto_neg_atTop_atBot
    convert this using 1
    funext c; ring
  have ht : Filter.Tendsto (fun c : ℝ => K * Curve.stdNormalCDF (-c - ε / a - a / 2))
      Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul (Curve.tendsto_stdNormalCDF_atBot.comp hlin)
      (Or.inr (ENNReal.ofReal_ne_top (r := (1 - q) * (Real.exp ε - 1))))
    rw [mul_zero] at this
    exact this
  obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hη))
  refine ⟨c₀, fun c hc δ h => ?_⟩
  calc ENNReal.ofReal q * deltaGauss ε a
      ≤ δ + K * Curve.stdNormalCDF (-c - ε / a - a / 2) :=
        prop6_large_carrier_lower hq0 hq1 hε c h
    _ ≤ δ + η := by gcongr; exact (hc₀ c hc).le

/-- **Large carrier, dimension 1, the best `δ` tends to the carrier bound.** Let
`0 ≤ q ≤ 1`, `ε ≥ 0`, `a > 0`. The smallest `δ` such that the mixtures of
`prop6_large_carrier_upper` are `(ε, δ)`-close tends to `q δ_Gauss(ε; a)` as the carrier
size `c` tends to `∞`. So the upper bound of Proposition 6 is the best possible bound
that holds for every carrier. -/
theorem prop6_large_carrier_tendsto {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε a : ℝ} (hε : 0 ≤ ε)
    (ha : 0 < a) :
    Filter.Tendsto (fun c : ℝ => sInf {δ : ℝ≥0∞ | Indist (Curve.approx ε δ)
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1))})
      Filter.atTop (nhds (ENNReal.ofReal q * deltaGauss ε a)) := by
  have hfin : ENNReal.ofReal q * deltaGauss ε a ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans (Curve.stdNormalCDF_le_one _)))
  refine (ENNReal.tendsto_nhds hfin).2 fun η hη => ?_
  obtain ⟨c₀, hc₀⟩ := prop6_large_carrier_limit hq0 hq1 hε hη
  refine Filter.eventually_atTop.2 ⟨c₀, fun c hc => ⟨?_, ?_⟩⟩
  · exact le_sInf fun δ hδ => tsub_le_iff_right.2 (hc₀ c hc δ hδ)
  · exact (sInf_le (prop6_large_carrier_upper q hε ha c)).trans le_self_add

end DPLean.Paper
