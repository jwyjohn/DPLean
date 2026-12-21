import DPLean.Core.Sampling

/-!
# Paper, Result 6: amplification depends on the sampling unit; the carrier effect

Source: "多重分组差分隐私", section "结果 6".

The protected group can be (1) a union of sampling units, (2) one sampling unit, or
(3) a proper part of a sampling unit. Case (3) has the *carrier effect*: the other
records of the sampling unit (the carrier) show if the unit was sampled.

* `prop6_upper`: the carrier bound `δ ≤ q δ_base` with the same `ε`.
* `visible_carrier_iff`: with a visible carrier this bound is exact. `ε` does not
  shrink.
* `prop6_no_carrier`: with no carrier the full amplification holds.
* `prop6_T_steps`: the closed form for `T` steps, `δ_T = E_{K ~ Bin(T, q)} [δ_K]`.
* `gdp_gap`: the factor `1 / sqrt q` between the two cases in the GDP approximation.
-/

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Paper

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition 6, upper bound (carrier bound).** The two output distributions are
mixtures with the same weights `(1 - q, q)` and the same unsampled branch `R`. If the
sampled branches are `(ε, δ)`-close, the mixtures are `(ε, q δ)`-close. -/
theorem prop6_upper {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} {P Q : Measure Ω}
    (h : Indist (Curve.approx ε δ) P Q) (q : ℝ≥0∞) (R : Measure Ω) :
    Indist (Curve.approx ε (q * δ)) (mix q R P) (mix q R Q) :=
  h.mix_common hε q R

/-- **Proposition 6, lower end (no carrier).** If the unsampled branch is the output for
the neighbouring data set, the full amplification holds:
`ε' = log (1 + q (e^ε - 1))` and `δ' = q δ`. -/
theorem prop6_no_carrier {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} {R Q : Measure Ω} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : Indist (Curve.approx ε δ) R Q) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
      R (mix (ENNReal.ofReal q) R Q) :=
  h.mix_amplify hε hq0 hq1

/-- The output with a *visible carrier*: with probability `1 - q` the observer sees the
mark "not sampled" (`Sum.inr ()`), with probability `q` the base output. -/
noncomputable def visible (q : ℝ≥0∞) (P : Measure Ω) : Measure (Ω ⊕ Unit) :=
  mix q (Measure.dirac (Sum.inr ())) (P.map Sum.inl)

/-- **The carrier bound is exact for a visible carrier.** The pair with a visible
carrier is `(ε, q δ)`-close if and only if the base pair is `(ε, δ)`-close. So the
parameter `ε` does not shrink at all. Only `δ` gets the factor `q`.

The statement holds for each `q > 0`. For a sampling rate, take `q ≤ 1` and probability
measures. -/
theorem visible_carrier_iff {q : ℝ} (hq0 : 0 < q) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (P Q : Measure Ω) :
    Indist (Curve.approx ε (ENNReal.ofReal q * δ)) (visible (ENNReal.ofReal q) P)
        (visible (ENNReal.ofReal q) Q) ↔
      Indist (Curve.approx ε δ) P Q := by
  constructor
  · intro h S hS
    have hm : MeasurableSet (Sum.inl '' S : Set (Ω ⊕ Unit)) :=
      measurableSet_inl_image.2 hS
    have h1 := h hm
    simp only [visible, Curve.approx_apply, mix_apply] at h1 ⊢
    have hd : Measure.dirac (Sum.inr () : Ω ⊕ Unit) (Sum.inl '' S) = 0 := by
      rw [Measure.dirac_apply' _ hm]; simp
    have hP : ∀ P : Measure Ω, (P.map Sum.inl) (Sum.inl '' S) = P S := fun P => by
      rw [Measure.map_apply measurable_inl hm, Set.preimage_image_eq _ Sum.inl_injective]
    rw [hd, hP, hP, mul_zero, zero_add, zero_add] at h1
    have hq : ENNReal.ofReal q ≠ 0 := by simp [hq0]
    rw [show ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal q * P S) + ENNReal.ofReal q * δ
      = ENNReal.ofReal q * (ENNReal.ofReal (Real.exp ε) * P S + δ) by ring] at h1
    exact (ENNReal.mul_le_mul_iff_right hq ENNReal.ofReal_ne_top).1 h1
  · intro h
    exact (h.map measurable_inl).mix_common hε _ _

/-- **No amplification of pure DP by a carrier unit.** With a visible carrier, the
sampled pair is `ε`-pure DP if and only if the base pair is `ε`-pure DP. -/
theorem visible_carrier_pure {q : ℝ} (hq0 : 0 < q) {ε : ℝ} (hε : 0 ≤ ε)
    (P Q : Measure Ω) :
    Indist (Curve.pureDP ε) (visible (ENNReal.ofReal q) P) (visible (ENNReal.ofReal q) Q) ↔
      Indist (Curve.pureDP ε) P Q := by
  have := visible_carrier_iff hq0 hε (δ := 0) P Q
  rw [mul_zero] at this
  exact this

/-- **Case 1: the protected group is a union of sampling units.** The output for the
data set with the group is a mixture over the patterns `k` of sampled units. If each
pattern is `(ε, δ k)`-bounded by the output `R` without the group, the mixture is
`(ε, Σ_k w_k δ_k)`-bounded. -/
theorem prop6_union {κ : Type*} {ε : ℝ} (s : Finset κ) (w δ : κ → ℝ≥0∞) (R : Measure Ω)
    (Q : κ → Measure Ω) (hw : ∑ k ∈ s, w k = 1)
    (h : ∀ k ∈ s, Indist (Curve.approx ε (δ k)) R (Q k)) :
    Indist (Curve.approx ε (∑ k ∈ s, w k * δ k)) R (∑ k ∈ s, w k • Q k) := by
  have := Indist.approx_sum s w δ (fun _ => R) Q h
  simpa only [← Finset.sum_smul, hw, one_smul] using this

/-! ### `T` steps with a visible carrier: the binomial closed form -/

section Steps

variable {T : ℕ}

/-- `T` independent steps, each with a visible carrier. -/
noncomputable def visibleSteps (q : ℝ≥0∞) (P : Fin T → Measure Ω) :
    Measure (Fin T → Ω ⊕ Unit) :=
  Measure.pi fun t => visible q (P t)

/-- The output when the carrier is sampled exactly in the steps of the set `A`: the
base output in these steps and the mark "not sampled" in the other steps. -/
noncomputable def onSteps (A : Finset (Fin T)) (P : Fin T → Measure Ω) :
    Measure (Fin T → Ω ⊕ Unit) :=
  Measure.pi fun t => if t ∈ A then (P t).map Sum.inl else Measure.dirac (Sum.inr ())

/-- The `T`-step output is the mixture over the sets `A` of sampled steps, with the
weight `q^|A| (1 - q)^(T - |A|)`. -/
theorem visibleSteps_eq_sum {q : ℝ≥0∞} (hq : q ≤ 1) (P : Fin T → Measure Ω)
    [∀ t, IsProbabilityMeasure (P t)] :
    visibleSteps q P =
      ∑ A : Finset (Fin T), (q ^ A.card * (1 - q) ^ (T - A.card)) • onSteps A P := by
  classical
  have : ∀ t, IsProbabilityMeasure (visible q (P t)) := fun t =>
    mix_isProbabilityMeasure q hq _ _
  have : ∀ (A : Finset (Fin T)) t, SigmaFinite
      (if t ∈ A then (P t).map Sum.inl else Measure.dirac (Sum.inr ()) : Measure (Ω ⊕ Unit)) :=
    fun A t => by split_ifs <;> infer_instance
  refine Measure.pi_eq fun s hs => ?_
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, onSteps,
    Measure.pi_pi, visible, mix_apply]
  simp_rw [add_comm ((1 - q) * _), Fintype.prod_add, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_compl, Fintype.card_fin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.prod_mul_prod_compl A]
  have h1 : ∏ t ∈ A, (if t ∈ A then (P t).map Sum.inl else Measure.dirac (Sum.inr ()) :
      Measure (Ω ⊕ Unit)) (s t) = ∏ t ∈ A, (P t).map Sum.inl (s t) :=
    Finset.prod_congr rfl fun t ht => by simp [ht]
  have h2 : ∏ t ∈ Aᶜ, (if t ∈ A then (P t).map Sum.inl else Measure.dirac (Sum.inr ()) :
      Measure (Ω ⊕ Unit)) (s t) = ∏ t ∈ Aᶜ, Measure.dirac (Sum.inr () : Ω ⊕ Unit) (s t) :=
    Finset.prod_congr rfl fun t ht => by simp [Finset.mem_compl.1 ht]
  rw [h1, h2]
  ring

/-- **Proposition 6, `T` steps (closed form).** Let `δ k` bound the pair of outputs
when the carrier is sampled in `k` steps (for the Gaussian mechanism:
`δ_Gauss(ε; a sqrt k / s)`). Then the `T`-step pair with a visible carrier is
`(ε, E_{K ~ Bin(T, q)} [δ K])`-close.

The bounds `δ k` are hypotheses, so this is an upper bound. With the best `δ k` of each
pattern it is the closed form of the paper. For Gaussian noise the profile of one
pattern is `deltaGauss ε (a sqrt k / s)` (`Core/GaussianProfile.lean`); this theorem
does not prove that instance. -/
theorem prop6_T_steps {q : ℝ≥0∞} (hq : q ≤ 1) {ε : ℝ} (δ : ℕ → ℝ≥0∞)
    (P Q : Fin T → Measure Ω)
    [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Q t)]
    (h : ∀ A : Finset (Fin T), Indist (Curve.approx ε (δ A.card)) (onSteps A P) (onSteps A Q)) :
    Indist (Curve.approx ε
        (∑ k ∈ range (T + 1), (T.choose k : ℝ≥0∞) * q ^ k * (1 - q) ^ (T - k) * δ k))
      (visibleSteps q P) (visibleSteps q Q) := by
  rw [visibleSteps_eq_sum hq P, visibleSteps_eq_sum hq Q]
  have := Indist.approx_sum Finset.univ
    (fun A : Finset (Fin T) => q ^ A.card * (1 - q) ^ (T - A.card)) (fun A => δ A.card)
    (fun A => onSteps A P) (fun A => onSteps A Q) (fun A _ => h A)
  convert this using 2
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun k => q ^ k * (1 - q) ^ (T - k) * δ k)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Steps

/-! ### The gap `1 / sqrt q` in the GDP approximation -/

/-- With a large carrier the fine unit has `μ ≈ a sqrt (q T) / s`. With no carrier it
has `μ ≈ a q sqrt T / s`. The two values differ by the factor `1 / sqrt q`. -/
theorem gdp_gap {a s q T : ℝ} (hq : 0 < q) :
    a * Real.sqrt (q * T) / s = (a * q * Real.sqrt T / s) / Real.sqrt q := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have h := Real.mul_self_sqrt hq.le
  rw [Real.sqrt_mul hq.le, eq_div_iff hs]
  simp only [div_eq_mul_inv]
  linear_combination (a * Real.sqrt T * s⁻¹) * h

/-- The value with a large carrier is the larger one (for `q ≤ 1`): the simple nested
accounting, which uses the value with no carrier, gives a too small `ε`.

This is an inequality between the two approximate `μ` values. It is not a comparison
of exact privacy profiles. -/
theorem gdp_gap_le {a s q T : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    a * q * Real.sqrt T / s ≤ a * Real.sqrt (q * T) / s := by
  have hsq : q ≤ Real.sqrt q := by
    have h1 := Real.mul_self_sqrt hq0
    have h2 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1
    nlinarith [Real.sqrt_nonneg q]
  have := Real.sqrt_nonneg T
  rw [Real.sqrt_mul hq0]
  gcongr ?_ / s
  calc a * q * Real.sqrt T = a * (q * Real.sqrt T) := by ring
    _ ≤ a * (Real.sqrt q * Real.sqrt T) := by gcongr

end DPLean.Paper
