import DPLean.Core.Sampling
import DPLean.Core.PureTight
import DPLean.Core.SamplingTight

/-!
# Cluster sampling: the exact pure-DP amplification

Source: Bun, Drechsler, Gaboardi, McMillan, Sarathy, "Controlling Privacy Loss in Sampling
Schemes: An Analysis of Stratified and Cluster Sampling", FORC 2022.

Setting. The data is split into clusters. A cluster is in the sample with probability `q`
(Poisson sampling of clusters). All records of a sampled cluster are used. The protected
unit is ONE record, and the mechanism on the sample is pure `ε`-DP.

There are three output distributions for a fixed pair of data sets:

* `R`: the cluster of the target record is not sampled;
* `P`: the cluster is sampled, and the target record is absent;
* `Q`: the cluster is sampled, and the target record is present.

The two sampled mechanisms are `mix q R P` and `mix q R Q`. The *visibility* `κ` of the
cluster is a bound `P ≤ e^κ R`. For a cluster with `n` other records and an `ε`-DP
mechanism, group privacy gives `κ = n ε`.

The amplified parameter is
`clusterEps q ε κ = log (1 + q (e^ε - 1) / (q + (1 - q) e^{-κ}))`.

In this file `Indist (Curve.pureDP ε) A B` means `B S ≤ e^ε A S` for every event `S`.
The *forward* (add) direction bounds `mix q R Q` by `mix q R P`. The *reverse* (remove)
direction bounds `mix q R P` by `mix q R Q`.

Main results:

* `cluster_upper` (B1): the forward direction. If `Q ≤ e^ε P` and `P ≤ e^κ R`, then
  `mix q R Q ≤ e^{clusterEps q ε κ} mix q R P`. This is the Poisson-sampling analogue of
  the formula of Theorem 8 of Bun et al.
* `cluster_upper_remove`, `cluster_symm` (B2): the reverse direction and the two-sided
  form, with the weaker value `clusterEps q ε (κ + ε)`.
* `cluster_upper_reverse`, `cluster_symm_sharp` (B2'): the reverse direction already holds
  at the same value `clusterEps q ε κ`. So the two-sided form holds at `clusterEps q ε κ`.
* Properties of `clusterEps` (B3): it is the standard amplification for `κ = 0`, it grows
  with `κ`, and it stays below `ε`. For `q > 0` it tends to `ε` as `κ → ∞`. So a large
  cluster removes the amplification. (For `q = 0` the value stays `0`.)
* `laplace_cluster_iff`, `cluster_exact` (B4): the forward bound is exact.
  `laplace_cluster_iff` needs `ε > 0`, the Laplace scale `1 / ε`, `c ≥ 0`, and the shifts
  `0`, `c`, `c + 1` for `R`, `P`, `Q`. It realizes one cluster. All other contributions
  are zero or fixed. A literal record count needs `c ∈ ℕ` (`sampled_cluster_count`). In
  `cluster_exact` the value `κ / ε` can be fractional. `laplace_cluster_symm_iff` is the
  two-sided form of `laplace_cluster_iff`.
* `Indist.sampled_cluster` (B5): the forward bound for a real sampler (independent
  inclusion). It needs the extra visibility condition `hvis`. `sampled_cluster_count`
  applies it to the Laplace count.
* `cluster_chain` (B6): the group-privacy form with `κ = n ε`.
* `cluster_steps` (B7): `T` adaptive steps cost at most `T * clusterEps q ε κ`. This is a
  forward composition upper bound. No multi-step sharpness is proved.

## Relation to Bun et al.

Their Theorem 7 is an existential lower bound. Their Theorem 8 is a universal upper
bound. Both are about sampling without replacement. Neither original theorem is
formalized here. Only the formula of Theorem 8 is recovered: with `r = ℓ / k` and the
right `κ`, `clusterEps` is the same rational expression. Their two bounds use extrema
over the OTHER clusters `j ≠ i`. So the two bounds coincide when the other clusters have
equal sizes. For example, cluster sizes `(2, 3, 3)` give equal bounds for the first
cluster.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### The amplified parameter -/

/-- The amplified pure-DP parameter of Poisson cluster sampling:
`log (1 + q (e^ε - 1) / (q + (1 - q) e^{-κ}))`. Here `q` is the sampling rate of the
cluster, `ε` the parameter of one record, and `κ` the visibility of the cluster. -/
noncomputable def clusterEps (q ε κ : ℝ) : ℝ :=
  Real.log (1 + q * (Real.exp ε - 1) / (q + (1 - q) * Real.exp (-κ)))

/-- The denominator `q + (1 - q) e^{-κ}` is positive for `0 ≤ q ≤ 1`. -/
private lemma denom_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (κ : ℝ) :
    0 < q + (1 - q) * Real.exp (-κ) := by
  have h1 : 0 ≤ (1 - q) * Real.exp (-κ) := mul_nonneg (by linarith) (Real.exp_pos _).le
  rcases hq0.eq_or_lt with h | h
  · subst h; simpa using Real.exp_pos (-κ)
  · linarith

/-- The fraction `q (e^ε - 1) / (q + (1 - q) e^{-κ})` is nonnegative. -/
private lemma frac_nonneg {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) (κ : ℝ) :
    0 ≤ q * (Real.exp ε - 1) / (q + (1 - q) * Real.exp (-κ)) :=
  div_nonneg (mul_nonneg hq0 (by linarith [Real.one_le_exp hε])) (denom_pos hq0 hq1 κ).le

/-- `exp (clusterEps q ε κ) = 1 + q (e^ε - 1) / (q + (1 - q) e^{-κ})`. -/
theorem exp_clusterEps {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) (κ : ℝ) :
    Real.exp (clusterEps q ε κ) = 1 + q * (Real.exp ε - 1) / (q + (1 - q) * Real.exp (-κ)) :=
  Real.exp_log (by linarith [frac_nonneg hq0 hq1 hε κ])

/-! ### B3: properties of `clusterEps` -/

/-- With visibility `0`, `clusterEps` is the standard amplification by sampling. -/
theorem clusterEps_zero (q ε : ℝ) :
    clusterEps q ε 0 = Real.log (1 + q * (Real.exp ε - 1)) := by
  simp [clusterEps]

/-- Sampling rate `1`: no amplification. -/
theorem clusterEps_one (ε κ : ℝ) : clusterEps 1 ε κ = ε := by
  simp [clusterEps]

/-- Sampling rate `0`: no privacy loss. -/
theorem clusterEps_rate_zero (ε κ : ℝ) : clusterEps 0 ε κ = 0 := by
  simp [clusterEps]

/-- `clusterEps` grows with the visibility `κ`. -/
theorem clusterEps_mono {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) {κ κ' : ℝ}
    (h : κ ≤ κ') : clusterEps q ε κ ≤ clusterEps q ε κ' := by
  unfold clusterEps
  have hD := denom_pos hq0 hq1 κ'
  refine Real.log_le_log (by linarith [frac_nonneg hq0 hq1 hε κ]) ?_
  have hden : q + (1 - q) * Real.exp (-κ') ≤ q + (1 - q) * Real.exp (-κ) := by
    have := Real.exp_le_exp.2 (neg_le_neg h)
    nlinarith
  have := div_le_div_of_nonneg_left (mul_nonneg hq0 (by linarith [Real.one_le_exp hε]) :
    0 ≤ q * (Real.exp ε - 1)) hD hden
  linarith

/-- `clusterEps` is at least the standard amplification (for `κ ≥ 0`). -/
theorem log_amplify_le_clusterEps {q ε κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (hκ : 0 ≤ κ) : Real.log (1 + q * (Real.exp ε - 1)) ≤ clusterEps q ε κ := by
  rw [← clusterEps_zero]
  exact clusterEps_mono hq0 hq1 hε hκ

/-- `clusterEps` is at most `ε`: cluster sampling never costs more than no sampling. -/
theorem clusterEps_le {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) (κ : ℝ) :
    clusterEps q ε κ ≤ ε := by
  have hD := denom_pos hq0 hq1 κ
  have hE := Real.one_le_exp hε
  unfold clusterEps
  rw [Real.log_le_iff_le_exp (by linarith [frac_nonneg hq0 hq1 hε κ])]
  have h1 : q * (Real.exp ε - 1) / (q + (1 - q) * Real.exp (-κ)) ≤ Real.exp ε - 1 := by
    rw [div_le_iff₀ hD]
    have : 0 ≤ (1 - q) * Real.exp (-κ) := mul_nonneg (by linarith) (Real.exp_pos _).le
    nlinarith
  linarith

/-- **A large cluster removes the amplification.** For `0 < q ≤ 1`, `clusterEps q ε κ`
tends to `ε` as the visibility `κ` tends to `∞`. -/
theorem tendsto_clusterEps {q ε : ℝ} (hq0 : 0 < q) :
    Tendsto (fun κ => clusterEps q ε κ) atTop (𝓝 ε) := by
  have h1 : Tendsto (fun κ : ℝ => q + (1 - q) * Real.exp (-κ)) atTop (𝓝 q) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - q)).const_add q
    simpa using this
  have h2 : Tendsto (fun κ : ℝ => 1 + q * (Real.exp ε - 1) / (q + (1 - q) * Real.exp (-κ)))
      atTop (𝓝 (Real.exp ε)) := by
    have := (tendsto_const_nhds (x := q * (Real.exp ε - 1))).div h1 hq0.ne'
    have := this.const_add 1
    convert this using 2
    field_simp
    ring
  have h3 := (Real.continuousAt_log (Real.exp_pos ε).ne').tendsto.comp h2
  rw [Real.log_exp] at h3
  exact h3

/-- **Any cluster costs something.** For `0 < q < 1`, `0 < ε`, `0 < κ`, `clusterEps` is
strictly above the standard amplification. -/
theorem log_amplify_lt_clusterEps {q ε κ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε)
    (hκ : 0 < κ) : Real.log (1 + q * (Real.exp ε - 1)) < clusterEps q ε κ := by
  have hE : 0 < Real.exp ε - 1 := by linarith [Real.add_one_lt_exp hε.ne']
  have hK : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hD := denom_pos hq0.le hq1.le κ
  have hD1 : q + (1 - q) * Real.exp (-κ) < 1 := by nlinarith
  unfold clusterEps
  refine Real.log_lt_log (by nlinarith) ?_
  have : q * (Real.exp ε - 1) < q * (Real.exp ε - 1) / (q + (1 - q) * Real.exp (-κ)) := by
    rw [lt_div_iff₀ hD]
    have := mul_pos hq0 hE
    nlinarith
  linarith

/-- **Cluster sampling still helps.** For `0 < q < 1` and `0 < ε`, `clusterEps` is strictly
below `ε`. -/
theorem clusterEps_lt {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) (κ : ℝ) :
    clusterEps q ε κ < ε := by
  have hE : 0 < Real.exp ε - 1 := by linarith [Real.add_one_lt_exp hε.ne']
  have hD := denom_pos hq0.le hq1.le κ
  unfold clusterEps
  rw [Real.log_lt_iff_lt_exp (by linarith [frac_nonneg hq0.le hq1.le hε.le κ])]
  have h1 : q * (Real.exp ε - 1) / (q + (1 - q) * Real.exp (-κ)) < Real.exp ε - 1 := by
    rw [div_lt_iff₀ hD]
    have : 0 < (1 - q) * Real.exp (-κ) := mul_pos (by linarith) (Real.exp_pos _)
    nlinarith
  linarith

/-! ### B1: the upper bound -/

/-- `1 - ofReal q = ofReal (1 - q)` in `ℝ≥0∞`. -/
private lemma one_sub_ofReal' {q : ℝ} (hq0 : 0 ≤ q) :
    (1 : ℝ≥0∞) - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
  rw [ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]

/-- The real-number core of `cluster_upper`. -/
private lemma cluster_real {q ε κ r p y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (hy : y ≤ Real.exp ε * p) (hvis : p ≤ Real.exp κ * r) :
    (1 - q) * r + q * y ≤
      (1 + q * (Real.exp ε - 1) / (q + (1 - q) * Real.exp (-κ))) * ((1 - q) * r + q * p) := by
  set D := q + (1 - q) * Real.exp (-κ) with hD_def
  have hD : 0 < D := denom_pos hq0 hq1 κ
  have hE : 0 ≤ Real.exp ε - 1 := by linarith [Real.one_le_exp hε]
  -- `e^{-κ} p ≤ r`
  have hpr : Real.exp (-κ) * p ≤ r := by
    have := mul_le_mul_of_nonneg_left hvis (Real.exp_pos (-κ)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  -- `p D ≤ (1 - q) r + q p`
  have hpD : p * D ≤ (1 - q) * r + q * p := by
    have := mul_le_mul_of_nonneg_left hpr (sub_nonneg.2 hq1)
    rw [hD_def]; nlinarith
  have hA : 0 ≤ q * (Real.exp ε - 1) := mul_nonneg hq0 hE
  have key : q * (Real.exp ε - 1) * p ≤ q * (Real.exp ε - 1) / D * ((1 - q) * r + q * p) := by
    calc q * (Real.exp ε - 1) * p = q * (Real.exp ε - 1) / D * (p * D) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpD (div_nonneg hA hD.le)
  have hqy : q * y ≤ q * (Real.exp ε * p) := mul_le_mul_of_nonneg_left hy hq0
  nlinarith

/-- `ofReal a * ofReal r + ofReal b * ofReal y = ofReal (a r + b y)` for nonnegative reals. -/
private lemma ofReal_lin {a r b y : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    ENNReal.ofReal a * ENNReal.ofReal r + ENNReal.ofReal b * ENNReal.ofReal y =
      ENNReal.ofReal (a * r + b * y) := by
  rw [ENNReal.ofReal_add (mul_nonneg ha hr) (mul_nonneg hb hy), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul hb]

/-- A finite measure of an event as `ofReal` of its real value. -/
private lemma eq_ofReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Set Ω) : μ S = ENNReal.ofReal (μ S).toReal :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

section Mix

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **B1: cluster sampling, upper bound (forward direction).** Let `R`, `P`, `Q` be
finite measures: `R` is the output when the cluster is not sampled, `P` when it is sampled
without the target record, `Q` when it is sampled with the target record. Assume
`0 ≤ q ≤ 1`, `ε ≥ 0`, `Q ≤ e^ε P` (`hPQ`) and `P ≤ e^κ R` (`hRP`, the visibility of the
cluster). Then `mix q R Q ≤ e^{clusterEps q ε κ} mix q R P`. This is the forward (add)
direction only. The reverse direction is `cluster_upper_reverse`.

This is the Poisson-sampling analogue of the formula of Theorem 8 of Bun et al.
(FORC 2022). With the right `κ` the formula is the same rational expression as theirs.
Their theorem is about sampling without replacement. It is not formalized here. -/
theorem cluster_upper {q ε κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    {R P Q : Measure Ω} [IsFiniteMeasure R] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : Indist (Curve.pureDP ε) P Q) (hRP : Indist (Curve.pureDP κ) R P) :
    Indist (Curve.pureDP (clusterEps q ε κ))
      (mix (ENNReal.ofReal q) R P) (mix (ENNReal.ofReal q) R Q) := by
  intro S hS
  have hy := hPQ hS
  have hv := hRP hS
  rw [Curve.pureDP_apply] at hy hv ⊢
  rw [mix_apply, mix_apply, one_sub_ofReal' hq0, exp_clusterEps hq0 hq1 hε]
  rw [eq_ofReal P S, eq_ofReal Q S] at hy
  rw [eq_ofReal R S, eq_ofReal P S] at hv
  rw [eq_ofReal R S, eq_ofReal P S, eq_ofReal Q S]
  have hr : 0 ≤ (R S).toReal := ENNReal.toReal_nonneg
  have hp : 0 ≤ (P S).toReal := ENNReal.toReal_nonneg
  have hy0 : 0 ≤ (Q S).toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hy hv
  have hf := frac_nonneg hq0 hq1 hε κ
  have h1q : 0 ≤ 1 - q := by linarith
  rw [ofReal_lin h1q hr hq0 hy0, ofReal_lin h1q hr hq0 hp,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (cluster_real hq0 hq1 hε hy hv)

/-- **B2: the other direction (remove the target record).** If `Q` and `P` are
`ε`-pure DP close in both directions and `P ≤ e^κ R`, then `mix q R P` is
`clusterEps q ε (κ + ε)`-bounded by `mix q R Q`. The proof is `cluster_upper` with `P` and
`Q` exchanged: the visibility of `Q` is `κ + ε`, by the chain `R → P → Q`. The value
`κ + ε` is not sharp. `cluster_upper_reverse` gives the same direction with `κ`. -/
theorem cluster_upper_remove {q ε κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    {R P Q : Measure Ω} [IsFiniteMeasure R] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Indist (Curve.pureDP ε) Q P) (hPQ : Indist (Curve.pureDP ε) P Q)
    (hRP : Indist (Curve.pureDP κ) R P) :
    Indist (Curve.pureDP (clusterEps q ε (κ + ε)))
      (mix (ENNReal.ofReal q) R Q) (mix (ENNReal.ofReal q) R P) := by
  have hRQ : Indist (Curve.pureDP (κ + ε)) R Q := by
    have := hRP.trans hPQ
    rwa [Curve.pureDP_mul_pureDP, add_comm] at this
  exact cluster_upper hq0 hq1 hε hQP hRQ

/-- **B2, two-sided form.** If `P` and `Q` are `ε`-close in both directions and
`P ≤ e^κ R`, then the sampled mechanisms are `clusterEps q ε (κ + ε)`-pure DP close in
both directions. The value `κ + ε` is not sharp. `cluster_symm_sharp` gives the two-sided
form with `κ`. -/
theorem cluster_symm {q ε κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    {R P Q : Measure Ω} [IsFiniteMeasure R] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : SymIndist (Curve.pureDP ε) P Q) (hRP : Indist (Curve.pureDP κ) R P) :
    SymIndist (Curve.pureDP (clusterEps q ε (κ + ε)))
      (mix (ENNReal.ofReal q) R P) (mix (ENNReal.ofReal q) R Q) := by
  refine ⟨(cluster_upper hq0 hq1 hε hPQ.1 hRP).mono
    (Curve.approx_mono (clusterEps_mono hq0 hq1 hε (by linarith)) le_rfl), ?_⟩
  exact cluster_upper_remove hq0 hq1 hε hPQ.2 hPQ.1 hRP

/-! ### B2': the reverse direction at the same value -/

/-- The real-number core of `cluster_upper_reverse`. -/
private lemma cluster_reverse_real {q ε κ r p y : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hp : p ≤ Real.exp ε * y) (hv : p ≤ Real.exp κ * r) :
    (1 - q) * r + q * p ≤ Real.exp (clusterEps q ε κ) * ((1 - q) * r + q * y) := by
  have hE : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hq1 := sub_nonneg.mpr hq'
  have hD : 0 < q + (1 - q) * Real.exp (-κ) := denom_pos hq hq' κ
  -- `e^{-κ} (p - y) ≤ (e^ε - 1) r`
  have h1 : Real.exp (-κ) * (p - y) ≤ (Real.exp ε - 1) * r := by
    rcases le_total p y with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h)).trans
        (mul_nonneg hE hr)
    have hy' : Real.exp (-κ) * y ≤ r := by
      have hh := mul_le_mul_of_nonneg_left (h.trans hv) (Real.exp_pos (-κ)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
    calc
      _ ≤ Real.exp (-κ) * ((Real.exp ε - 1) * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = (Real.exp ε - 1) * (Real.exp (-κ) * y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy' hE
  have h2 : (q + (1 - q) * Real.exp (-κ)) * (p - y) ≤
      (Real.exp ε - 1) * ((1 - q) * r + q * y) := by
    linarith only [mul_le_mul_of_nonneg_left h1 hq1, mul_le_mul_of_nonneg_left hp hq]
  rw [exp_clusterEps hq hq' hε, add_mul, one_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add',
    le_div_iff₀ hD]
  linarith only [mul_le_mul_of_nonneg_left h2 hq]

/-- **B2': the reverse direction at the same value** (review finding 2). Assume
`0 ≤ q ≤ 1`, `ε ≥ 0`, `P ≤ e^ε Q` (`hQP`) and `P ≤ e^κ R` (`hRP`). Then
`mix q R P ≤ e^{clusterEps q ε κ} mix q R Q`. So the reverse (remove) direction holds at
the same value `clusterEps q ε κ` as the forward direction of `cluster_upper`. It does not
need `κ + ε` as in `cluster_upper_remove`, and it does not need `Q ≤ e^ε P`. -/
theorem cluster_upper_reverse {q ε κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    {R P Q : Measure Ω} [IsFiniteMeasure R] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Indist (Curve.pureDP ε) Q P) (hRP : Indist (Curve.pureDP κ) R P) :
    Indist (Curve.pureDP (clusterEps q ε κ))
      (mix (ENNReal.ofReal q) R Q) (mix (ENNReal.ofReal q) R P) := by
  intro S hS
  have h₁ := hQP hS
  have h₂ := hRP hS
  rw [Curve.pureDP_apply] at h₁ h₂ ⊢
  rw [mix_apply, mix_apply]
  have hq' := ENNReal.ofReal_le_one.mpr hq1
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] at h₁ h₂ ⊢
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hq' ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h₁ h₂ ⊢
  exact cluster_reverse_real hq0 hq1 hε ENNReal.toReal_nonneg h₁ h₂

/-- **B2': the sharp two-sided form** (review finding 2). If `P` and `Q` are `ε`-pure DP
close in both directions and `P ≤ e^κ R`, then the sampled mechanisms `mix q R P` and
`mix q R Q` are `clusterEps q ε κ`-pure DP close in both directions. This improves the
value `clusterEps q ε (κ + ε)` of `cluster_symm`. The forward half is `cluster_upper`, the
reverse half is `cluster_upper_reverse`. -/
theorem cluster_symm_sharp {q ε κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    {R P Q : Measure Ω} [IsFiniteMeasure R] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : SymIndist (Curve.pureDP ε) P Q) (hRP : Indist (Curve.pureDP κ) R P) :
    SymIndist (Curve.pureDP (clusterEps q ε κ))
      (mix (ENNReal.ofReal q) R P) (mix (ENNReal.ofReal q) R Q) :=
  ⟨cluster_upper hq0 hq1 hε hPQ.1 hRP, cluster_upper_reverse hq0 hq1 hε hPQ.2 hRP⟩

/-! ### B6: the group-privacy form -/

/-- **B6: cluster sampling with group privacy.** A chain `M 0, M 1, …, M (n + 1)` of
finite measures: `M 0` is the output when the cluster is not sampled, then the `n` other
records of the cluster are added one by one, then the target record. If each step is
`ε`-pure DP close (forward direction), then the sampled mechanisms
`mix q (M 0) (M n)` and `mix q (M 0) (M (n + 1))` are `clusterEps q ε (n ε)`-close.
The visibility `κ = n ε` comes from group privacy along the chain. -/
theorem cluster_chain {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (M : ℕ → Measure Ω) [∀ k, IsFiniteMeasure (M k)] (n : ℕ)
    (h : ∀ k < n + 1, Indist (Curve.pureDP ε) (M k) (M (k + 1))) :
    Indist (Curve.pureDP (clusterEps q ε (n * ε)))
      (mix (ENNReal.ofReal q) (M 0) (M n)) (mix (ENNReal.ofReal q) (M 0) (M (n + 1))) := by
  have hg : Indist (Curve.pureDP (n * ε)) (M 0) (M n) := by
    have := IndistSpace.close_pow_of_chain (Curve.pureDP ε) M n (fun k hk => h k (by omega))
    rw [Curve.pureDP_pow] at this
    exact this
  exact cluster_upper hq0 hq1 hε (h n (by omega)) hg

end Mix

/-! ### B4: the bound is exact (Laplace counting query) -/

/-- The Laplace mass of a half-line beyond a shift (as in `Core/PureTight.lean`). -/
private lemma laplace_halfline' {b : ℝ} (v : ℝ) {T S : Set ℝ} (hT : MeasurableSet T)
    (hS : MeasurableSet S) (hpre : (fun z => z + v) ⁻¹' S = T)
    (habs : ∀ x ∈ T, |x + v| = |x| + |v|) :
    laplaceMeasure b S = ENNReal.ofReal (Real.exp (-|v| / b)) * laplaceMeasure b T := by
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) with hf
  have fm : Measurable f := by fun_prop
  rw [laplaceMeasure, withDensity_apply _ hS, withDensity_apply _ hT]
  have key : ∫⁻ y in S, f y = ∫⁻ x in T, f (x + v) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hT,
      ← lintegral_add_right_eq_self _ v]
    congr 1; funext x
    subst hpre
    rfl
  rw [key, ← lintegral_const_mul _ fm]
  refine setLIntegral_congr_fun hT (fun x hx => ?_)
  simp only [hf]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, habs x hx, ← mul_div_assoc, ← Real.exp_add]
  congr 3; ring

/-- The Laplace mass of `[0, ∞)` is positive. -/
private lemma laplace_Ici_pos {b : ℝ} (hb : 0 < b) : laplaceMeasure b (Set.Ici 0) ≠ 0 := by
  rw [laplaceMeasure, withDensity_apply _ measurableSet_Ici, ← pos_iff_ne_zero,
    setLIntegral_pos_iff (by fun_prop)]
  have : Function.support (fun x : ℝ => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) =
      Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ,
      iff_true]
    positivity
  rw [this, Set.univ_inter]
  simp

/-- The Laplace mass of `[t, ∞)` for `t ≥ 0` is `e^{-t/b}` times the mass of `[0, ∞)`. -/
private lemma laplace_Ici {b t : ℝ} (ht : 0 ≤ t) :
    laplaceMeasure b (Set.Ici t) =
      ENNReal.ofReal (Real.exp (-t / b)) * laplaceMeasure b (Set.Ici 0) := by
  have := laplace_halfline' (b := b) t measurableSet_Ici measurableSet_Ici
    (S := Set.Ici t) (T := Set.Ici 0) (by ext x; simp) (fun x hx => by
      simp only [Set.mem_Ici] at hx
      rw [abs_of_nonneg hx, abs_of_nonneg ht, abs_of_nonneg (by linarith)])
  rwa [abs_of_nonneg ht] at this

/-- The shifted Laplace distribution `L.map (· + v)` gives `[t, ∞)` the mass of
`[t - v, ∞)`. -/
private lemma laplace_map_Ici (b v t : ℝ) :
    ((laplaceMeasure b).map fun z => z + v) (Set.Ici t) = laplaceMeasure b (Set.Ici (t - v)) := by
  rw [Measure.map_apply (measurable_add_const v) measurableSet_Ici]
  congr 1
  ext z; simp only [Set.mem_preimage, Set.mem_Ici]
  constructor <;> intro h <;> linarith

/-- The Laplace counting query with `c` other records satisfies the hypotheses of
`cluster_upper` with `κ = c ε`: the one-record step. -/
theorem laplace_cluster_step {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Indist (Curve.pureDP ε) ((laplaceMeasure (1 / ε)).map fun z => z + c)
      ((laplaceMeasure (1 / ε)).map fun z => z + (c + 1)) := by
  have hb : 0 < 1 / ε := by positivity
  have h := (laplace_shift_indist hb 1).map (measurable_add_const c)
  rw [Measure.map_map (measurable_add_const c) (measurable_add_const 1)] at h
  have e : ((fun z : ℝ => z + c) ∘ fun z => z + 1) = fun z => z + (c + 1) := by
    funext z; simp only [Function.comp]; ring
  rw [e] at h
  have e2 : |(1 : ℝ)| / (1 / ε) = ε := by simp
  rwa [e2] at h

/-- The Laplace counting query with `c ≥ 0` other records: the visibility step
`P ≤ e^{c ε} R`. -/
theorem laplace_cluster_vis {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 ≤ c) :
    Indist (Curve.pureDP (c * ε)) (laplaceMeasure (1 / ε))
      ((laplaceMeasure (1 / ε)).map fun z => z + c) := by
  have h := laplace_shift_indist (b := 1 / ε) (by positivity) c
  have e : |c| / (1 / ε) = c * ε := by rw [abs_of_nonneg hc]; field_simp
  rwa [e] at h

/-- **B4: the Poisson cluster bound is exact.** The Laplace counting query with scale
`1 / ε` (so one record costs `ε`), for a cluster with `c ≥ 0` other records. `R` is the
Laplace distribution (cluster not sampled), `P` is `R` shifted by `c` (cluster sampled,
target record absent), `Q` is `R` shifted by `c + 1` (target record present). For
`0 ≤ q ≤ 1` and every `ε₀`, the sampled pair is `ε₀`-pure DP close if and only if
`clusterEps q ε (c ε) ≤ ε₀`. The event that reaches the bound is the half-line
`[c + 1, ∞)`.

This is an equivalence for the forward inequality only. The two-sided equivalence is
`laplace_cluster_symm_iff`. The theorem needs `ε > 0`, the scale `1 / ε`, `c ≥ 0` and the
shifts `0`, `c`, `c + 1`. The value `c` can be any nonnegative real. A literal record count
needs `c ∈ ℕ`. The instance realizes one cluster, and all other contributions are zero or
fixed. With other random contributions the equality can fail. (The two bounds of Bun et
al. for sampling without replacement coincide when the other clusters have equal
sizes.) -/
theorem laplace_cluster_iff {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε) {c : ℝ}
    (hc : 0 ≤ c) (ε₀ : ℝ) :
    Indist (Curve.pureDP ε₀)
        (mix (ENNReal.ofReal q) (laplaceMeasure (1 / ε))
          ((laplaceMeasure (1 / ε)).map fun z => z + c))
        (mix (ENNReal.ofReal q) (laplaceMeasure (1 / ε))
          ((laplaceMeasure (1 / ε)).map fun z => z + (c + 1))) ↔
      clusterEps q ε (c * ε) ≤ ε₀ := by
  have hb : 0 < 1 / ε := by positivity
  have := laplaceMeasure_isProbabilityMeasure hb
  constructor
  swap
  · intro h
    exact (cluster_upper hq0 hq1 hε.le (laplace_cluster_step hε c)
      (laplace_cluster_vis hε hc)).mono (Curve.approx_mono h le_rfl)
  intro h
  -- the event `[c + 1, ∞)`
  have hS := h (measurableSet_Ici (a := c + 1))
  rw [Curve.pureDP_apply, mix_apply, mix_apply, laplace_map_Ici, laplace_map_Ici,
    sub_self, laplace_Ici (by linarith), show c + 1 - c = 1 by ring, laplace_Ici zero_le_one,
    one_sub_ofReal' hq0] at hS
  -- move to real numbers
  set H := (laplaceMeasure (1 / ε) (Set.Ici 0)).toReal with hH_def
  have hH : 0 < H := ENNReal.toReal_pos (laplace_Ici_pos hb) (measure_ne_top _ _)
  rw [eq_ofReal (laplaceMeasure (1 / ε)) (Set.Ici 0), ← hH_def] at hS
  set A := Real.exp (-(c + 1) / (1 / ε)) with hA_def
  set B := Real.exp (-1 / (1 / ε)) with hB_def
  have hA0 : 0 < A := Real.exp_pos _
  have hB0 : 0 < B := Real.exp_pos _
  have h1q : 0 ≤ 1 - q := by linarith
  rw [← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_mul hB0.le,
    ofReal_lin h1q (by positivity) hq0 hH.le, ofReal_lin h1q (by positivity) hq0 (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hS
  -- `A e^ε = e^{-c ε}` and `B e^ε = 1`
  set E := Real.exp ε with hE_def
  set F := Real.exp (-(c * ε)) with hF_def
  have hAE : A * E = F := by
    rw [hA_def, hE_def, hF_def, ← Real.exp_add]; congr 1; field_simp; ring
  have hBE : B * E = 1 := by
    rw [hB_def, hE_def, ← Real.exp_add, ← Real.exp_zero]; congr 1; field_simp; ring
  have hE0 : 0 < E := Real.exp_pos _
  set e0 := Real.exp ε₀ with he0
  have he00 : 0 < e0 := Real.exp_pos _
  -- divide by `H`, multiply by `E`
  have h1 : (1 - q) * A + q ≤ e0 * ((1 - q) * A + q * B) := by
    have : ((1 - q) * A + q) * H ≤ (e0 * ((1 - q) * A + q * B)) * H := by
      calc ((1 - q) * A + q) * H = (1 - q) * (A * H) + q * H := by ring
        _ ≤ e0 * ((1 - q) * (A * H) + q * (B * H)) := hS
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hH
  have h2 : (1 - q) * F + q * E ≤ e0 * ((1 - q) * F + q) := by
    have := mul_le_mul_of_nonneg_right h1 hE0.le
    have e1 : ((1 - q) * A + q) * E = (1 - q) * F + q * E := by
      linear_combination (1 - q) * hAE
    have e2 : e0 * ((1 - q) * A + q * B) * E = e0 * ((1 - q) * F + q) := by
      linear_combination e0 * (1 - q) * hAE + e0 * q * hBE
    linarith
  have hD := denom_pos hq0 hq1 (c * ε)
  unfold clusterEps
  rw [Real.log_le_iff_le_exp (by linarith [frac_nonneg hq0 hq1 hε.le (c * ε)])]
  rw [← hE_def, ← hF_def, ← he0] at *
  have : q * (E - 1) / (q + (1 - q) * F) ≤ e0 - 1 := by
    rw [div_le_iff₀ hD]; linarith
  linarith

/-- **B4, existence form.** For all `0 ≤ q ≤ 1`, `0 ≤ ε`, `0 ≤ κ` there are probability
measures `R`, `P`, `Q` on `ℝ` that satisfy the hypotheses of `cluster_upper` and for which
the sampled pair is `ε₀`-pure DP close in the forward direction only if
`clusterEps q ε κ ≤ ε₀`. This is universal sharpness of the forward bound. For `ε > 0` the
instance is the Laplace query with shift `c = κ / ε`. This value can be fractional, so it
need not be a record count. For `ε = 0` the instance is `R = P = Q = δ₀`, and
`clusterEps q 0 κ = 0`. -/
theorem cluster_exact {q ε κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) (hκ : 0 ≤ κ) :
    ∃ R P Q : Measure ℝ, IsProbabilityMeasure R ∧ IsProbabilityMeasure P ∧
      IsProbabilityMeasure Q ∧ Indist (Curve.pureDP ε) P Q ∧ Indist (Curve.pureDP κ) R P ∧
      ∀ ε₀ : ℝ, Indist (Curve.pureDP ε₀) (mix (ENNReal.ofReal q) R P)
        (mix (ENNReal.ofReal q) R Q) → clusterEps q ε κ ≤ ε₀ := by
  rcases hε.eq_or_lt with h0 | hε
  · -- `ε = 0`: three equal point masses
    subst h0
    have hq' : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
    have hP : IsProbabilityMeasure (mix (ENNReal.ofReal q) (Measure.dirac (0 : ℝ))
        (Measure.dirac 0)) := mix_isProbabilityMeasure _ hq' _ _
    refine ⟨Measure.dirac 0, Measure.dirac 0, Measure.dirac 0, inferInstance, inferInstance,
      inferInstance, ?_, ?_, fun ε₀ h => ?_⟩
    · rw [Curve.pureDP_zero]; exact Indist.refl _
    · intro S _
      rw [Curve.pureDP_apply]
      refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hκ)
    · have hu := h MeasurableSet.univ
      rw [Curve.pureDP_apply, measure_univ, mul_one, ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.one_le_exp_iff] at hu
      simpa [clusterEps] using hu
  have hb : 0 < 1 / ε := by positivity
  have := laplaceMeasure_isProbabilityMeasure hb
  have hc : 0 ≤ κ / ε := div_nonneg hκ hε.le
  have hcε : κ / ε * ε = κ := by field_simp
  refine ⟨laplaceMeasure (1 / ε), (laplaceMeasure (1 / ε)).map fun z => z + κ / ε,
    (laplaceMeasure (1 / ε)).map fun z => z + (κ / ε + 1), inferInstance,
    inferInstance, inferInstance,
    laplace_cluster_step hε _, ?_, fun ε₀ h => ?_⟩
  · have := laplace_cluster_vis hε hc
    rwa [hcε] at this
  · have := (laplace_cluster_iff hq0 hq1 hε hc ε₀).1 h
    rwa [hcε] at this

/-- **B4, two-sided form** (review finding 2). The Laplace counting query of
`laplace_cluster_iff`: scale `1 / ε` with `ε > 0`, `c ≥ 0` other records, and the shifts
`0`, `c`, `c + 1`. For `0 ≤ q ≤ 1` and every `ε₀`, the sampled pair is `ε₀`-pure DP close
in BOTH directions if and only if `clusterEps q ε (c ε) ≤ ε₀`. The forward half is
`laplace_cluster_iff`. The reverse half is `cluster_upper_reverse`. -/
theorem laplace_cluster_symm_iff {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε) {c : ℝ}
    (hc : 0 ≤ c) (ε₀ : ℝ) :
    SymIndist (Curve.pureDP ε₀)
        (mix (ENNReal.ofReal q) (laplaceMeasure (1 / ε))
          ((laplaceMeasure (1 / ε)).map fun z => z + c))
        (mix (ENNReal.ofReal q) (laplaceMeasure (1 / ε))
          ((laplaceMeasure (1 / ε)).map fun z => z + (c + 1))) ↔
      clusterEps q ε (c * ε) ≤ ε₀ := by
  have hf := laplace_cluster_iff hq0 hq1 hε hc ε₀
  refine ⟨fun h => hf.mp h.1, fun h => ⟨hf.mpr h, ?_⟩⟩
  have hb : 0 < 1 / ε := by positivity
  have := laplaceMeasure_isProbabilityMeasure hb
  -- the one-record step in the reverse direction
  have hQP := (laplaceNoise _ hb).indist_of_dist_le
    (x := c + 1) (y := c) (Δ := 1) (by simp)
  change Indist (Curve.pureDP (1 / (1 / ε))) ((laplaceMeasure (1 / ε)).map fun z => c + 1 + z)
    ((laplaceMeasure (1 / ε)).map fun z => c + z) at hQP
  rw [one_div_one_div, show (fun z => c + 1 + z) = fun z => z + (c + 1) by funext z; ring,
    show (fun z => c + z) = fun z => z + c by funext z; ring] at hQP
  exact (cluster_upper_reverse hq0 hq1 hε.le hQP (laplace_cluster_vis hε hc)).mono
    (Curve.approx_mono h le_rfl)

/-! ### B5: a real sampler -/

section Mask

variable {Ω : Type*} [MeasurableSpace Ω] {U : Type*} [Fintype U] [DecidableEq U]

/-- A bind over the mask with the bit of `u` forced to `b`, as an integral over the full
mask (as in `Core/Sampling.lean`). -/
private lemma maskSet_bind_apply (q : ℝ≥0∞) (u : U) (b : Bool) (K : Kernel (U → Bool) Ω)
    {S : Set Ω} (hS : MeasurableSet S) :
    (bernoulliMaskSet q u b).bind K S =
      ∫⁻ m, K (Function.update m u b) S ∂(bernoulliMask U q) := by
  rw [Measure.bind_apply hS K.aemeasurable, bernoulliMaskSet,
    lintegral_map (K.measurable_coe hS) (.of_discrete)]

/-- Mask-set binds of Markov kernels are probability measures. -/
private lemma maskSet_bind_isProb {q : ℝ≥0∞} (hq : q ≤ 1) (u : U) (b : Bool)
    (K : Kernel (U → Bool) Ω) [IsMarkovKernel K] :
    IsProbabilityMeasure ((bernoulliMaskSet q u b).bind K) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have : IsProbabilityMeasure (bernoulliMaskSet q u b) := by
    unfold bernoulliMaskSet
    infer_instance
  infer_instance

omit [DecidableEq U] in
/-- A pointwise pure-DP bound between two integrands gives the bound for the mask
integrals. -/
private lemma mask_lintegral_le {q : ℝ≥0∞} {a : ℝ} (f g : (U → Bool) → ℝ≥0∞)
    (hf : Measurable f) (h : ∀ m, g m ≤ ENNReal.ofReal (Real.exp a) * f m) :
    ∫⁻ m, g m ∂(bernoulliMask U q) ≤
      ENNReal.ofReal (Real.exp a) * ∫⁻ m, f m ∂(bernoulliMask U q) := by
  rw [← lintegral_const_mul _ hf]
  exact lintegral_mono h

/-- **B5: Poisson cluster sampling, a real sampler.** Unit `u` is the cluster of the
target record; each unit is included with probability `q`, independently. `K` is the
mechanism without the target record, `K'` with it. If `u` is excluded, both mechanisms
are the same (`hout`). If `u` is included, they are `ε`-pure DP close (`hin`). Then the
sampled mechanisms are `clusterEps q ε κ`-pure DP close (forward direction).

The visibility condition `hvis` is a real extra condition on the kernel `K` without the
target record. It says: for every mask `m`, the law with `u` forced in is at most `e^κ`
times the law with `u` forced out. The theorem does not derive `hvis` from `hin`. A
mechanism that also reveals the inclusion bit of `u` violates `hvis` for every finite `κ`.
To get `κ = n ε` for a cluster with `n` other records, one needs a compatible chain that
adds the `n` other records one by one, for every fixed mask outside `u` (as in
`cluster_chain`). The Laplace count satisfies `hvis` (`sampled_cluster_count`). -/
theorem Indist.sampled_cluster {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε κ : ℝ} (hε : 0 ≤ ε)
    (u : U) (K K' : Kernel (U → Bool) Ω) [IsMarkovKernel K] [IsMarkovKernel K']
    (hout : ∀ m, m u = false → K m = K' m)
    (hin : ∀ m, m u = true → Indist (Curve.pureDP ε) (K m) (K' m))
    (hvis : ∀ m, Indist (Curve.pureDP κ) (K (Function.update m u false))
      (K (Function.update m u true))) :
    Indist (Curve.pureDP (clusterEps q ε κ))
      ((bernoulliMask U (ENNReal.ofReal q)).bind K)
      ((bernoulliMask U (ENNReal.ofReal q)).bind K') := by
  have hq' : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  set q' := ENNReal.ofReal q
  -- the unsampled branches agree
  have e0 : (bernoulliMaskSet q' u false).bind K = (bernoulliMaskSet q' u false).bind K' := by
    ext S hS
    rw [maskSet_bind_apply q' u false K hS, maskSet_bind_apply q' u false K' hS]
    congr 1; funext m
    rw [hout _ (Function.update_self u false m)]
  have := maskSet_bind_isProb hq' u false K
  have := maskSet_bind_isProb hq' u true K
  have := maskSet_bind_isProb hq' u true K'
  rw [bernoulliMask_bind_eq_mix hq' u K, bernoulliMask_bind_eq_mix hq' u K', ← e0]
  refine cluster_upper hq0 hq1 hε ?_ ?_
  · -- one record inside the sampled cluster
    intro S hS
    rw [Curve.pureDP_apply, maskSet_bind_apply q' u true K hS,
      maskSet_bind_apply q' u true K' hS]
    exact mask_lintegral_le _ _ ((K.measurable_coe hS).comp .of_discrete)
      fun m => by simpa using hin _ (Function.update_self u true m) hS
  · -- the visibility of the cluster
    intro S hS
    rw [Curve.pureDP_apply, maskSet_bind_apply q' u true K hS,
      maskSet_bind_apply q' u false K hS]
    exact mask_lintegral_le _ _ ((K.measurable_coe hS).comp .of_discrete)
      fun m => by simpa using hvis m hS

/-- **B5, the Laplace count with a real sampler** (review findings 2 and 20). One cluster
(`U = Unit`) is sampled with probability `q` by the Bernoulli mask. If it is sampled, the
mechanism releases the count plus Laplace noise of scale `1 / ε`, with `ε > 0`. The cluster
holds `c ∈ ℕ` other records, so the count is `c` without the target record and `c + 1`
with it. If the cluster is not sampled, the output is the noise alone. Then for
`0 ≤ q ≤ 1` and every `ε₀`, the two sampled mechanisms are `ε₀`-pure DP close (forward
direction) if and only if `clusterEps q ε (c ε) ≤ ε₀`.

The "if" part uses `Indist.sampled_cluster`. So this kernel satisfies the visibility
condition `hvis` with `κ = c ε`. -/
theorem sampled_cluster_count {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (c : ℕ) (ε₀ : ℝ) :
    Indist (Curve.pureDP ε₀)
        ((bernoulliMask Unit (ENNReal.ofReal q)).bind
          (unitKernel () ((laplaceMeasure (1 / ε)).map fun z => z + (c : ℝ))
            (laplaceMeasure (1 / ε))))
        ((bernoulliMask Unit (ENNReal.ofReal q)).bind
          (unitKernel () ((laplaceMeasure (1 / ε)).map fun z => z + ((c : ℝ) + 1))
            (laplaceMeasure (1 / ε)))) ↔
      clusterEps q ε (c * ε) ≤ ε₀ := by
  set R := laplaceMeasure (1 / ε)
  set P := R.map fun z => z + (c : ℝ)
  set Q := R.map fun z => z + ((c : ℝ) + 1)
  have : IsProbabilityMeasure R := laplaceMeasure_isProbabilityMeasure (by positivity)
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  constructor
  · have h := ENNReal.ofReal_le_one.mpr hq1
    rw [bernoulliMask_bind_unitKernel h, bernoulliMask_bind_unitKernel h]
    exact (laplace_cluster_iff hq0 hq1 hε (Nat.cast_nonneg c) ε₀).mp
  · intro h
    refine (Indist.sampled_cluster hq0 hq1 hε.le () (unitKernel () P R) (unitKernel () Q R)
      ?_ ?_ ?_).mono (Curve.approx_mono h le_rfl)
    · intro m hm
      simp [unitKernel_apply, hm]
    · intro m hm
      simpa only [unitKernel_apply, hm, ↓reduceIte] using laplace_cluster_step hε (c : ℝ)
    · intro m
      simpa [unitKernel_apply, P, R] using laplace_cluster_vis hε (Nat.cast_nonneg c)

end Mask

/-! ### B7: `T` adaptive steps -/

section Steps

universe w

variable {Ω : Type w} [MeasurableSpace Ω]

/-- One cluster-sampled step from each state: if the step kernels are the mixtures
`mix q (R ω) (P ω)` and `mix q (R ω) (Q ω)` of finite measures that satisfy the hypotheses
of `cluster_upper`, the step kernels are `clusterEps q ε κ`-close from each state. -/
theorem cluster_step_indist {q ε κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (κ₁ η₁ : Kernel Ω Ω) (R P Q : Ω → Measure Ω) [∀ ω, IsFiniteMeasure (R ω)]
    [∀ ω, IsFiniteMeasure (P ω)] [∀ ω, IsFiniteMeasure (Q ω)]
    (hκ : ∀ ω, κ₁ ω = mix (ENNReal.ofReal q) (R ω) (P ω))
    (hη : ∀ ω, η₁ ω = mix (ENNReal.ofReal q) (R ω) (Q ω))
    (hPQ : ∀ ω, Indist (Curve.pureDP ε) (P ω) (Q ω))
    (hRP : ∀ ω, Indist (Curve.pureDP κ) (R ω) (P ω)) :
    ∀ ω, Indist (Curve.pureDP (clusterEps q ε κ)) (κ₁ ω) (η₁ ω) := fun ω => by
  rw [hκ ω, hη ω]
  exact cluster_upper hq0 hq1 hε (hPQ ω) (hRP ω)

/-- **B7: `T` adaptive steps.** A pipeline of pure-DP stages, each with parameter at most
`clusterEps q ε κ` (for example from `cluster_step_indist`), run from the same initial
distribution, is `T * clusterEps q ε κ`-pure DP close, where `T` is the number of stages.
This is basic composition (`pureDP_composes`). The theorem assumes a list of stages that
already satisfy the parameter bound. It is a forward composition upper bound. No
multi-step sharpness follows from it. -/
theorem cluster_steps {q ε κ : ℝ} (stages : List (Stage Ω Curve.pureDP))
    (hθ : ∀ s ∈ stages, s.θ ≤ clusterEps q ε κ) (P₀ : Measure Ω) [IsProbabilityMeasure P₀] :
    Indist (Curve.pureDP (stages.length * clusterEps q ε κ))
      (runStages P₀ (stages.map (·.κ))) (runStages P₀ (stages.map (·.η))) := by
  have h0 : Indist (Curve.pureDP 0) P₀ P₀ := by rw [Curve.pureDP_zero]; exact Indist.refl _
  have h := runStages_indist (fam := Curve.pureDP) (op := (· + ·))
    (fun a b => pureDP_composes.{w, w} a b) stages h0
  refine h.mono (Curve.approx_mono ?_ le_rfl)
  -- the fold is the sum of the stage parameters
  have key : ∀ (l : List (Stage Ω Curve.pureDP)) (a : ℝ), (∀ s ∈ l, s.θ ≤ clusterEps q ε κ) →
      l.foldl (fun acc s => acc + s.θ) a ≤ a + l.length * clusterEps q ε κ := by
    intro l
    induction l with
    | nil => intro a _; simp
    | cons s l ih =>
      intro a hl
      simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := ih (a + s.θ) (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      have h2 := hl s List.mem_cons_self
      linarith
  simpa using key stages 0 hθ

end Steps

end DPLean
