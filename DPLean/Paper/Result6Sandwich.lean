import DPLean.Paper.Result6Tight

/-!
# Result 6: the sandwich of Proposition 6

Proposition 6 of the paper gives the sandwich
`δ_full-amp(ε) ≤ δ(ε) ≤ q · δ_Gauss(ε; a)` for a fine unit (shift `a`) inside a coarse
unit that is sampled with probability `q`. The left end is reached when there is no
carrier. The right end is the limit when the carrier is large.

Scope. The theorems here are for `0 < q ≤ 1`, `ε ≥ 0`, a real shift `a > 0`, and the
one-sided best `δ` (the infimum of the `δ` for which the second mixture is `(ε, δ)`-close
to the first one). The carrier and the fine unit have the same direction, in dimension
1, with noise scale 1. The paper takes the worst direction of the carrier; that step is
in `Paper/Result6Direction.lean`. No formula for the best `δ` at a finite carrier `c > 0`
is proved.

We use the family of `Paper/Result6Tight.lean` in dimension 1: the unsampled branch is
`N(0, 1)`, the sampled branches are `N(-c, 1)` (without the fine unit) and `N(-c - a, 1)`
(with it). Here `c ≥ 0` is the size of the carrier. Put
`b = log (1 + (e^ε - 1) / q)`: this is the parameter before amplification, so
`log (1 + q (e^b - 1)) = ε`. The full-amplification value is `δ_full-amp(ε) = q δ_Gauss(b; a)`.

* `deltaGauss_antitone`: the Gaussian profile is antitone in `ε`.
* `prop6_eps_le_amp`, `prop6_log_amp`: `ε ≤ b` and `log (1 + q (e^b - 1)) = ε`.
* `prop6_finite_carrier_lower`: for each carrier `c ≥ 0`, `q δ_Gauss(b; a) ≤ δ`.
* `prop6_zero_carrier_iff`: with no carrier (`c = 0`) the pair is `(ε, δ)`-close if and
  only if `q δ_Gauss(b; a) ≤ δ`.
* `prop6_sandwich`, `prop6_sandwich_summary`: the best `δ` lies between the two ends; it
  equals the left end at `c = 0` and tends to the right end as `c → ∞`.
* `prop6_no_carrier_gauss_symm_iff`: the two-sided form of `prop6_no_carrier_gauss_iff`.
* `prop6_T_steps_converse`, `prop6_T_steps_iff`: exact aggregation over the visible
  sampling patterns. The `T`-step pair is `(ε, δ')`-close if and only if the best values
  of `δ` of the patterns, weighted by the pattern probabilities, sum to at most `δ'`.
  Each pattern `A` has its own value `δA A`. `prop6_T_steps` uses one value `δ k` for
  all patterns with `k` steps. That form stays exact if, in each size class of positive
  probability, all patterns have the same best `δ` (for example, the same shift in each
  step). In the general case it can lose.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DPLean.Paper

/-! ### The Gaussian profile and the parameter before amplification -/

/-- **The Gaussian profile is antitone in `ε`.** For `μ ≥ 0`, if `ε ≤ ε'` then
`δ_Gauss(ε'; μ) ≤ δ_Gauss(ε; μ)`. -/
theorem deltaGauss_antitone {μ : ℝ} (hμ : 0 ≤ μ) : Antitone fun ε => deltaGauss ε μ := by
  intro ε ε' h
  rcases hμ.eq_or_lt with rfl | hμ
  · simp only [deltaGauss, div_zero, zero_div, add_zero, sub_zero]
    exact tsub_le_tsub_left
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)) _) _
  · exact (deltaGauss_exact hμ ε' _).1
      (((deltaGauss_exact hμ ε _).2 le_rfl).mono (Curve.approx_mono h le_rfl))

/-- For `0 < q ≤ 1` and `ε ≥ 0`, the parameter before amplification
`b = log (1 + (e^ε - 1) / q)` is at least `ε`. -/
theorem prop6_eps_le_amp {q ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) :
    ε ≤ Real.log (1 + (Real.exp ε - 1) / q) := by
  have h1 := sub_nonneg.2 (Real.one_le_exp hε)
  have h2 : Real.exp ε - 1 ≤ (Real.exp ε - 1) / q := le_div_self h1 hq hq1
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

/-- For `q > 0` and `ε ≥ 0`, amplification at the rate `q` maps
`b = log (1 + (e^ε - 1) / q)` back to `ε`: `log (1 + q (e^b - 1)) = ε`. -/
theorem prop6_log_amp {q ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε) :
    Real.log (1 + q * (Real.exp (Real.log (1 + (Real.exp ε - 1) / q)) - 1)) = ε := by
  have h1 := sub_nonneg.2 (Real.one_le_exp hε)
  rw [Real.exp_log (by positivity), add_sub_cancel_left, mul_div_cancel₀ _ hq.ne',
    add_sub_cancel, Real.log_exp]

/-! ### The left end of the sandwich -/

/-- The CDF of `N(m, 1)`. -/
private theorem cdf_shift (m t : ℝ) :
    gaussianReal m 1 (Set.Iic t) = Curve.stdNormalCDF (t - m) := by
  have h : (gaussianReal 0 1).map (fun x => x + m) = gaussianReal m 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [← h, Measure.map_apply (measurable_add_const _) measurableSet_Iic, Curve.stdNormalCDF]
  congr 1
  ext x
  change x + m ≤ t ↔ x ≤ t - m
  exact le_sub_iff_add_le.symm

/-- **Proposition 6, lower end, for each carrier.** The unsampled branch is `N(0, 1)`,
the sampled branches are `N(-c, 1)` and `N(-c - a, 1)`, with a carrier `c ≥ 0`. Let
`0 < q ≤ 1` and `ε ≥ 0`. If the mixtures are `(ε, δ)`-close, then
`q δ_Gauss(b; a) ≤ δ` with `b = log (1 + (e^ε - 1) / q)`. So no carrier can push `δ`
below the full-amplification value. The test set is the half-line
`(-∞, -c - b / a - a / 2]`. The statement has no hypothesis on `a`; the case of
interest is `a > 0` (for `a ≤ 0` the left side is small and the claim is weak). -/
theorem prop6_finite_carrier_lower {q ε c a : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (hc : 0 ≤ c) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ)
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1))) :
    ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) a ≤ δ := by
  set b := Real.log (1 + (Real.exp ε - 1) / q)
  set t := -b / a - a / 2
  have hS := prop6_lower_set hε h (measurableSet_Iic (a := t - c))
  rw [cdf_shift, cdf_shift, cdf_shift, sub_zero, sub_neg_eq_add, sub_add_cancel,
    show t - c - (-c - a) = -b / a + a / 2 by unfold t; ring] at hS
  -- the unsampled branch puts less mass on the test set than the sampled branch
  have hR := Curve.stdNormalCDF_mono (sub_le_self t hc)
  -- `q e^b = q e^ε + (1 - q) (e^ε - 1)`
  have hcoef : ENNReal.ofReal q * ENNReal.ofReal (Real.exp b) =
      ENNReal.ofReal q * ENNReal.ofReal (Real.exp ε) +
        (1 - ENNReal.ofReal q) * (ENNReal.ofReal (Real.exp ε) - 1) := by
    have hge := sub_nonneg.mpr (Real.one_le_exp hε)
    have h1 : 1 - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
      rw [ENNReal.ofReal_sub _ hq.le, ENNReal.ofReal_one]
    have h2 : ENNReal.ofReal (Real.exp ε) - 1 = ENNReal.ofReal (Real.exp ε - 1) := by
      rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
    rw [h1, h2, ← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_mul hq.le,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hq1),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sub_nonneg.mpr hq1) hge)]
    unfold b
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  rw [deltaGauss, ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top), tsub_le_iff_left,
    ← mul_assoc, hcoef, add_mul, mul_assoc, mul_assoc]
  exact hS.trans (by gcongr)

/-- A mixture of a measure with itself is the measure (for a weight `q ≤ 1`). -/
theorem mix_self {Ω : Type*} [MeasurableSpace Ω] {q : ℝ≥0∞} (hq : q ≤ 1) (R : Measure Ω) :
    mix q R R = R := by
  rw [mix, ← add_smul, tsub_add_cancel_of_le hq, one_smul]

/-- **Proposition 6, no carrier, exact.** The family of `prop6_finite_carrier_lower` at
the carrier size `c = 0`: the unsampled branch and the branch without the fine unit are
both `N(0, 1)` (so the first mixture is `N(0, 1)` itself), the branch with the fine unit is
`N(-a, 1)`. Let `0 < q ≤ 1`, `ε ≥ 0`, `a > 0`. The mixtures are `(ε, δ)`-close if and
only if `q δ_Gauss(b; a) ≤ δ` with `b = log (1 + (e^ε - 1) / q)`. So the lower end of the
sandwich is reached with no carrier. -/
theorem prop6_zero_carrier_iff {q ε a : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (ha : 0 < a) {δ : ℝ≥0∞} :
    Indist (Curve.approx ε δ)
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal 0 1))
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-a) 1)) ↔
      ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) a ≤ δ := by
  constructor
  · intro h
    refine prop6_finite_carrier_lower hq hq1 hε le_rfl (c := 0) (a := a) ?_
    simpa only [neg_zero, zero_sub] using h
  · intro h
    set b := Real.log (1 + (Real.exp ε - 1) / q)
    have hb : 0 ≤ b := hε.trans (prop6_eps_le_amp hq hq1 hε)
    have h0 := ((deltaGauss_exact ha b (deltaGauss b a)).2 le_rfl).mix_amplify hb hq.le hq1
    rw [prop6_log_amp hq hε] at h0
    rw [mix_self (ENNReal.ofReal_le_one.2 hq1)]
    exact h0.mono (Curve.approx_mono le_rfl h)

/-! ### The sandwich -/

/-- **Proposition 6, the sandwich.** Let `0 < q ≤ 1`, `ε ≥ 0`, `a > 0`, and let
`δopt c` be the smallest `δ` such that the mixtures of the family with carrier size `c`
are `(ε, δ)`-close. Then for each `c ≥ 0`:
`q δ_Gauss(b; a) ≤ δopt c ≤ q δ_Gauss(ε; a)` with `b = log (1 + (e^ε - 1) / q)`.
At `c = 0` (no carrier) the left end is reached: `δopt 0 = q δ_Gauss(b; a)`. -/
theorem prop6_sandwich {q ε a : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) (ha : 0 < a) :
    (∀ c : ℝ, 0 ≤ c →
      ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) a ≤
          sInf {δ : ℝ≥0∞ | Indist (Curve.approx ε δ)
            (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
            (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1))} ∧
        sInf {δ : ℝ≥0∞ | Indist (Curve.approx ε δ)
            (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
            (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1))} ≤
          ENNReal.ofReal q * deltaGauss ε a) ∧
    sInf {δ : ℝ≥0∞ | Indist (Curve.approx ε δ)
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-0) 1))
        (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-0 - a) 1))} =
      ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) a := by
  refine ⟨fun c hc => ⟨le_sInf fun δ hδ => prop6_finite_carrier_lower hq hq1 hε hc hδ,
    sInf_le (prop6_large_carrier_upper q hε ha c)⟩, le_antisymm (sInf_le ?_)
    (le_sInf fun δ hδ => prop6_finite_carrier_lower hq hq1 hε le_rfl hδ)⟩
  show Indist _ _ _
  rw [neg_zero, zero_sub]
  exact (prop6_zero_carrier_iff hq hq1 hε ha).2 le_rfl

/-- **Proposition 6, summary.** In the setting of `prop6_sandwich`, with
`δopt c` the smallest `δ` for the carrier size `c`:
1. `q δ_Gauss(b; a) ≤ δopt c ≤ q δ_Gauss(ε; a)` for each `c ≥ 0`;
2. `δopt 0 = q δ_Gauss(b; a)` (the left end is reached with no carrier);
3. `δopt c → q δ_Gauss(ε; a)` as `c → ∞` (the right end is reached in the limit). -/
theorem prop6_sandwich_summary {q ε a : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (ha : 0 < a) :
    let δopt : ℝ → ℝ≥0∞ := fun c => sInf {δ : ℝ≥0∞ | Indist (Curve.approx ε δ)
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c) 1))
      (mix (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal (-c - a) 1))}
    (∀ c : ℝ, 0 ≤ c →
      ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) a ≤ δopt c ∧
        δopt c ≤ ENNReal.ofReal q * deltaGauss ε a) ∧
    δopt 0 = ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) a ∧
    Filter.Tendsto δopt Filter.atTop (nhds (ENNReal.ofReal q * deltaGauss ε a)) := by
  have h := prop6_sandwich hq hq1 hε ha
  exact ⟨h.1, h.2, prop6_large_carrier_tendsto hq.le hq1 hε ha⟩

/-- **The two ends of the sandwich are in order.** For `0 < q ≤ 1`, `ε ≥ 0`, `a ≥ 0`:
`q δ_Gauss(b; a) ≤ q δ_Gauss(ε; a)` with `b = log (1 + (e^ε - 1) / q)`. -/
theorem prop6_sandwich_ends_le {q ε a : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) :
    ENNReal.ofReal q * deltaGauss (Real.log (1 + (Real.exp ε - 1) / q)) a ≤
      ENNReal.ofReal q * deltaGauss ε a := by
  gcongr
  exact deltaGauss_antitone ha (prop6_eps_le_amp hq hq1 hε)

/-! ### No carrier, both directions -/

section Symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 6, no carrier, exact, both directions (Gaussian).** Let `y ≠ y'`,
`0 < q ≤ 1`, `ε ≥ 0`. The pair `N(y, s² I)` and `(1 - q) N(y, s² I) + q N(y', s² I)` is
`(log (1 + q (e^ε - 1)), q δ)`-close in both directions if and only if
`δ_Gauss(ε; dist y y' / s) ≤ δ`. -/
theorem prop6_no_carrier_gauss_symm_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) {s : ℝ} (hs : 0 < s) {y y' : E} (hne : y ≠ y') {δ : ℝ≥0∞} :
    SymIndist
      (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
      (gaussOut s hs y) (mix (ENNReal.ofReal q) (gaussOut s hs y) (gaussOut s hs y')) ↔
      deltaGauss ε (dist y y' / s) ≤ δ := by
  refine ⟨fun h => (prop6_no_carrier_gauss_iff hq0 hq1 hε hs hne).mp h.1, fun h => ?_⟩
  have ht := prop6_no_carrier_gauss_symm hq0.le hq1 hε (dist_pos.mpr hne) hs
    (le_refl (dist y y'))
  have hm := Curve.approx_mono (le_refl (Real.log (1 + q * (Real.exp ε - 1))))
    (mul_le_mul_right h (ENNReal.ofReal q))
  exact ⟨ht.1.mono hm, ht.2.mono hm⟩

end Symm

/-! ### `T` steps with a visible carrier: the converse -/

/-- A sum of suprema is at most `c` if each sum with one choice per term is at most `c`. -/
private theorem sum_iSup_le_aux {α ι : Type*} [DecidableEq α] [Nonempty ι]
    (f : α → ι → ℝ≥0∞) (c : ℝ≥0∞) (s : Finset α) :
    ∀ x : ℝ≥0∞, (∀ σ : α → ι, x + ∑ a ∈ s, f a (σ a) ≤ c) →
      x + ∑ a ∈ s, ⨆ i, f a i ≤ c := by
  induction s using Finset.induction_on with
  | empty => intro x h; simpa using h (fun _ => Classical.arbitrary ι)
  | insert a s ha ih =>
    intro x h
    rw [Finset.sum_insert ha, ← add_assoc, ENNReal.add_iSup, ENNReal.iSup_add]
    refine iSup_le fun i => ih _ fun σ => ?_
    have := h (Function.update σ a i)
    rw [Finset.sum_insert ha, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl (g := fun b => f b (σ b)) (fun b hb => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)])] at this
    exact this

private theorem sum_iSup_le {α ι : Type*} [Nonempty ι] (f : α → ι → ℝ≥0∞) (c : ℝ≥0∞)
    (s : Finset α) (h : ∀ σ : α → ι, ∑ a ∈ s, f a (σ a) ≤ c) :
    ∑ a ∈ s, ⨆ i, f a i ≤ c := by
  classical
  simpa using sum_iSup_le_aux f c s 0 (by simpa using h)

section Steps

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}

/-- The outputs whose sampling pattern is `A`. -/
private def patSet (A : Finset (Fin T)) : Set (Fin T → Ω ⊕ Unit) :=
  Set.univ.pi fun t => if t ∈ A then Set.range Sum.inl else Set.range Sum.inr

private theorem measurableSet_patSet (A : Finset (Fin T)) :
    MeasurableSet (patSet (Ω := Ω) A) :=
  MeasurableSet.univ_pi fun t => by
    split_ifs
    · exact measurableSet_range_inl
    · exact measurableSet_range_inr

omit [MeasurableSpace Ω] in
private theorem patSet_disjoint {A B : Finset (Fin T)} {x : Fin T → Ω ⊕ Unit}
    (hA : x ∈ patSet A) (hB : x ∈ patSet B) : A = B := by
  ext t
  have h1 := hA t (Set.mem_univ t)
  have h2 := hB t (Set.mem_univ t)
  by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;> simp only [ha, hb, ite_true, ite_false] at h1 h2
  · simp [ha, hb]
  · obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2; rw [← hv] at hu; exact absurd hu Sum.inl_ne_inr
  · obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2; rw [← hv] at hu; exact absurd hu Sum.inr_ne_inl
  · simp [ha, hb]

private instance onSteps_comp_prob (A : Finset (Fin T)) (P : Fin T → Measure Ω)
    [∀ t, IsProbabilityMeasure (P t)] (t : Fin T) :
    IsProbabilityMeasure
      (if t ∈ A then (P t).map Sum.inl else Measure.dirac (Sum.inr ()) : Measure (Ω ⊕ Unit)) := by
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).2 inferInstance
  · infer_instance

private theorem onSteps_patSet_compl (A : Finset (Fin T)) (P : Fin T → Measure Ω)
    [∀ t, IsProbabilityMeasure (P t)] : onSteps A P (patSet A)ᶜ = 0 := by
  have : IsProbabilityMeasure (onSteps A P) := by unfold onSteps; infer_instance
  rw [prob_compl_eq_zero_iff (measurableSet_patSet A), onSteps, patSet, Measure.pi_pi]
  refine Finset.prod_eq_one fun t _ => ?_
  split_ifs
  · rw [Measure.map_apply measurable_inl measurableSet_range_inl, Set.preimage_range,
      measure_univ]
  · exact Measure.dirac_apply_of_mem ⟨(), rfl⟩

/-- On the union of the pieces `σ B ∩ patSet B`, the `T`-step output is the weighted sum
of the pattern outputs on `σ B`. -/
private theorem visibleSteps_union {q : ℝ≥0∞} (hq : q ≤ 1) (P : Fin T → Measure Ω)
    [∀ t, IsProbabilityMeasure (P t)] (σ : Finset (Fin T) → Set (Fin T → Ω ⊕ Unit)) :
    visibleSteps q P (⋃ B, σ B ∩ patSet B) =
      ∑ A : Finset (Fin T), (q ^ A.card * (1 - q) ^ (T - A.card)) * onSteps A P (σ A) := by
  rw [visibleSteps_eq_sum hq P]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  have hc := onSteps_patSet_compl A P
  rw [← measure_inter_conull hc, ← measure_inter_conull (s := σ A) hc]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨B, hB, hxB⟩, hxA⟩
    obtain rfl := patSet_disjoint hxB hxA
    exact ⟨hB, hxB⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨A, h1, h2⟩, h2⟩

/-- **Proposition 6, `T` steps, converse.** Let `q ≤ 1` and let the `T`-step pair with a
visible carrier be `(ε, δ')`-close. Then there are values `δA A`, one for each set `A` of
sampled steps, such that the pattern pair `onSteps A P`, `onSteps A Q` is
`(ε, δA A)`-close for each `A`, and `Σ_A q^|A| (1 - q)^(T - |A|) δA A ≤ δ'`.
(The value `δA A` is the best `δ` of the pattern pair. The patterns have disjoint
supports, because the sampling pattern is visible.) -/
theorem prop6_T_steps_converse {q : ℝ≥0∞} (hq : q ≤ 1) {ε : ℝ} {δ' : ℝ≥0∞}
    (P Q : Fin T → Measure Ω) [∀ t, IsProbabilityMeasure (P t)]
    [∀ t, IsProbabilityMeasure (Q t)]
    (h : Indist (Curve.approx ε δ') (visibleSteps q P) (visibleSteps q Q)) :
    ∃ δA : Finset (Fin T) → ℝ≥0∞,
      (∀ A, Indist (Curve.approx ε (δA A)) (onSteps A P) (onSteps A Q)) ∧
      ∑ A : Finset (Fin T), q ^ A.card * (1 - q) ^ (T - A.card) * δA A ≤ δ' := by
  set e := ENNReal.ofReal (Real.exp ε)
  let g : Finset (Fin T) → {S : Set (Fin T → Ω ⊕ Unit) // MeasurableSet S} → ℝ≥0∞ :=
    fun A S => onSteps A Q S - e * onSteps A P S
  have : Nonempty {S : Set (Fin T → Ω ⊕ Unit) // MeasurableSet S} := ⟨⟨∅, .empty⟩⟩
  refine ⟨fun A => ⨆ S, g A S, fun A S hS => ?_, ?_⟩
  · rw [Curve.approx_apply]
    exact le_add_tsub.trans (by gcongr; exact le_iSup (g A) ⟨S, hS⟩)
  simp_rw [ENNReal.mul_iSup]
  refine sum_iSup_le _ _ _ fun σ => ?_
  -- keep only the patterns where the test set gains
  classical
  let τ : Finset (Fin T) → Set (Fin T → Ω ⊕ Unit) := fun A =>
    if e * onSteps A P (σ A) < onSteps A Q (σ A) then σ A else ∅
  have hτm : ∀ A, MeasurableSet (τ A) := fun A => by
    simp only [τ]; split_ifs
    · exact (σ A).2
    · exact .empty
  have hg : ∀ A, g A (σ A) = onSteps A Q (τ A) - e * onSteps A P (τ A) := fun A => by
    simp only [g, τ]; split_ifs with hl
    · rfl
    · simp [tsub_eq_zero_of_le (not_lt.1 hl)]
  have hle : ∀ A, e * onSteps A P (τ A) ≤ onSteps A Q (τ A) := fun A => by
    simp only [τ]; split_ifs with hl
    · exact hl.le
    · simp
  have hS : MeasurableSet (⋃ B, τ B ∩ patSet (Ω := Ω) B) :=
    MeasurableSet.iUnion fun B => (hτm B).inter (measurableSet_patSet B)
  have h1 := h hS
  rw [Curve.approx_apply, visibleSteps_union hq, visibleSteps_union hq, Finset.mul_sum] at h1
  have hfin : ∑ A : Finset (Fin T), e * (q ^ A.card * (1 - q) ^ (T - A.card) *
      onSteps A P (τ A)) ≠ ⊤ := by
    rw [← Finset.mul_sum, ← visibleSteps_union hq]
    have : IsProbabilityMeasure (visibleSteps q P) := by
      have : ∀ t, IsProbabilityMeasure (visible q (P t)) := fun t =>
        mix_isProbabilityMeasure q hq _ _
      unfold visibleSteps; infer_instance
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [← Finset.sum_add_distrib, add_comm δ']
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun A _ => ?_)) h1
  rw [hg, mul_left_comm e, ← mul_add, tsub_add_cancel_of_le (hle A)]

/-- **Proposition 6, `T` steps, exact.** Let `q ≤ 1`. The `T`-step pair with a visible
carrier is `(ε, δ')`-close if and only if there are values `δA A` such that each pattern pair
`onSteps A P`, `onSteps A Q` is `(ε, δA A)`-close and
`Σ_A q^|A| (1 - q)^(T - |A|) δA A ≤ δ'`. So the aggregation over visible patterns is
exact, with a separate value of `δ` for each pattern `A`. (`prop6_T_steps` uses one value
for all patterns of the same size. That can lose: with `T = 2`, `ε ≥ 0`, disjoint laws in
step 0 and equal laws in step 1, the best total is `q`, and the best size-based bound is
`2q - q²`; the loss is strict for `0 < q < 1`.) -/
theorem prop6_T_steps_iff {q : ℝ≥0∞} (hq : q ≤ 1) {ε : ℝ} {δ' : ℝ≥0∞}
    (P Q : Fin T → Measure Ω) [∀ t, IsProbabilityMeasure (P t)]
    [∀ t, IsProbabilityMeasure (Q t)] :
    Indist (Curve.approx ε δ') (visibleSteps q P) (visibleSteps q Q) ↔
      ∃ δA : Finset (Fin T) → ℝ≥0∞,
        (∀ A, Indist (Curve.approx ε (δA A)) (onSteps A P) (onSteps A Q)) ∧
        ∑ A : Finset (Fin T), q ^ A.card * (1 - q) ^ (T - A.card) * δA A ≤ δ' := by
  refine ⟨prop6_T_steps_converse hq P Q, fun ⟨δA, hA, hsum⟩ => ?_⟩
  rw [visibleSteps_eq_sum hq P, visibleSteps_eq_sum hq Q]
  exact (Indist.approx_sum Finset.univ (fun A : Finset (Fin T) =>
    q ^ A.card * (1 - q) ^ (T - A.card)) δA (fun A => onSteps A P) (fun A => onSteps A Q)
    (fun A _ => hA A)).mono (Curve.approx_mono le_rfl hsum)

end Steps

end DPLean.Paper
