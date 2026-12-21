import DPLean.PostTraining.Tight
import DPLean.Core.GaussianComposition

/-!
# Post-training DP: more bounds are the best possible

This file shows that more upper bounds of `Coverage.lean`, `Pate.lean` and
`Pipeline.lean` are reached. It continues `Tight.lean`.

* **Coverage, Gaussian DP** (`coverage_chain_gdp_exact`). One record `(input, label)` of
  two bits and the output `N(μ_X x + μ_L l, 1)` (`gaussRecord`). It is label-only GDP with
  exactly `μ_L`, input-only GDP with exactly `μ_X`, and full-record GDP with exactly
  `μ_X + μ_L`. So the sum in `full_of_label_input_gdp` cannot be made smaller.
* **Coverage, `(ε, δ)`-DP** (`coverage_chain_approx_exact`). With probability `δ_X` the
  mechanism `leakRecord` shows the input bit in the clear; otherwise it gives randomized
  response on both bits. It is label-only `ε_L`-pure DP and input-only `(ε_X, δ_X)`-DP.
  For the full record, the `δ` of `full_of_label_input_approx` cannot be made smaller
  (with `ε = ε_X + ε_L`), and for `δ_X < 1` the `ε` cannot be made smaller (with
  `δ = δ_X`).
* **PATE, one ensemble for all groups** (`pate_blockOr_gdp_iff`,
  `pate_blockOr_group_exact`, `pate_blockOr_multi_exact`). Teacher `k` votes the OR of the
  bits of its block (`blockOr`). This one ensemble reaches the spread bound of `pate_gdp`
  and `pate_gdp_multi` for each group and each grouping at the same time.
* **Pipelines, Gaussian DP** (`pipeline_gdp_both_exact`, `pipeline_gdp_first_exact`). Two
  Gaussian stages on `ℝ × ℝ`. The group of both records has the exact parameter
  `sqrt (μ₁² + μ₂²)`, the group of record 0 has the exact parameter `μ₁`. These are the
  values of `pipeline_touched_gdp`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.PostTraining

/-! ### Coverage chain rule with Gaussian DP -/

/-- The bit as a real number: `true ↦ 1`, `false ↦ 0`. -/
private noncomputable abbrev bitR (b : Bool) : ℝ := if b then 1 else 0

/-- Two bits read as `0/1` differ by at most `1`. -/
private theorem abs_bitR_sub_le (a b : Bool) : |bitR a - bitR b| ≤ 1 := by
  cases a <;> cases b <;> norm_num [bitR]

/-- Two unit-variance normal distributions are `|m₂ - m₁|`-GDP close. -/
private theorem gaussianReal_one_indist (m₁ m₂ : ℝ) :
    Indist (Curve.gdp |m₂ - m₁|) (gaussianReal m₁ 1) (gaussianReal m₂ 1) := by
  have h := ((gaussianReal_isGDPNoise 1 one_ne_zero).shift (m₂ - m₁)).map
    (measurable_add_const m₁)
  simp only [one_pow, NNReal.coe_one, div_one, Real.norm_eq_abs] at h
  rw [gaussianReal_map_add_const, zero_add, Measure.map_map (measurable_add_const _)
    (measurable_add_const _)] at h
  have e : ((fun x => x + m₁) ∘ fun z => z + (m₂ - m₁)) = fun z => z + m₂ := by
    funext z; simp only [Function.comp_apply]; ring
  rwa [e, gaussianReal_map_add_const, zero_add] at h

/-- Two unit-variance normal distributions are `μ`-GDP close if and only if
`|m₂ - m₁| ≤ μ`. -/
private theorem gaussianReal_one_gdp_iff (m₁ m₂ μ : ℝ) :
    Indist (Curve.gdp μ) (gaussianReal m₁ 1) (gaussianReal m₂ 1) ↔ |m₂ - m₁| ≤ μ := by
  constructor
  · intro h
    have := gaussianReal_gdp_lower one_ne_zero h
    simpa using this
  · intro h
    exact (gaussianReal_one_indist m₁ m₂).mono (Curve.gdp_mono h)

/-- The Gaussian mechanism on one record `(input, label)` of two bits: the output is
`N(μ_X x + μ_L l, 1)`, where the bits `x` and `l` are read as `0` or `1`. -/
noncomputable def gaussRecord (μX μL : ℝ) (D : Unit → Bool × Bool) : Measure ℝ :=
  gaussianReal (μX * (if (D ()).1 then 1 else 0) + μL * (if (D ()).2 then 1 else 0)) 1

/-- Each two data sets of one record are adjacent at record level. -/
private theorem adj_unit {r : RecRel (fun _ : Unit => Bool × Bool)} {D D' : Unit → Bool × Bool}
    (h : r () (D ()) (D' ())) : (Grouping.record Unit).Adj r D D' :=
  ⟨(), fun _ => h, fun _ hi => (hi rfl).elim⟩

/-- **The coverage chain rule is exact for Gaussian DP.** Let `0 ≤ μ_X` and `0 ≤ μ_L`.
For one record `(input, label)` and the mechanism `gaussRecord μ_X μ_L`:

* it is `μ`-GDP for label-only changes if and only if `μ_L ≤ μ`;
* it is `μ`-GDP for input-only changes if and only if `μ_X ≤ μ`;
* it is `μ`-GDP for full-record changes if and only if `μ_X + μ_L ≤ μ`.

So the parameter `μ_X + μ_L` of `full_of_label_input_gdp` is reached. The upper bound of
the third item comes from `full_of_label_input_gdp`. -/
theorem coverage_chain_gdp_exact {μX μL : ℝ} (hX : 0 ≤ μX) (hL : 0 ≤ μL) (μ : ℝ) :
    (DP ((Grouping.record Unit).Adj
        (RecRel.labelOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
        (Curve.gdp μ) (gaussRecord μX μL) ↔ μL ≤ μ) ∧
    (DP ((Grouping.record Unit).Adj
        (RecRel.inputOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
        (Curve.gdp μ) (gaussRecord μX μL) ↔ μX ≤ μ) ∧
    (DP ((Grouping.record Unit).Adj (RecRel.replace (α := fun _ : Unit => Bool × Bool)))
        (Curve.gdp μ) (gaussRecord μX μL) ↔ μX + μL ≤ μ) := by
  have hLab : DP ((Grouping.record Unit).Adj
      (RecRel.labelOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
      (Curve.gdp μL) (gaussRecord μX μL) := by
    rintro D D' ⟨u, hall, -⟩
    have hx : (D ()).1 = (D' ()).1 := hall ()
    refine (gaussianReal_one_gdp_iff _ _ _).2 ?_
    rw [hx]
    have := abs_bitR_sub_le (D' ()).2 (D ()).2
    calc _ = μL * |bitR (D' ()).2 - bitR (D ()).2| := by
          rw [← abs_of_nonneg hL, ← abs_mul, abs_of_nonneg hL]; congr 1; ring
      _ ≤ μL * 1 := by gcongr
      _ = μL := mul_one _
  have hInp : DP ((Grouping.record Unit).Adj
      (RecRel.inputOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
      (Curve.gdp μX) (gaussRecord μX μL) := by
    rintro D D' ⟨u, hall, -⟩
    have hy : (D ()).2 = (D' ()).2 := hall ()
    refine (gaussianReal_one_gdp_iff _ _ _).2 ?_
    rw [hy]
    have := abs_bitR_sub_le (D' ()).1 (D ()).1
    calc _ = μX * |bitR (D' ()).1 - bitR (D ()).1| := by
          rw [← abs_of_nonneg hX, ← abs_mul, abs_of_nonneg hX]; congr 1; ring
      _ ≤ μX * 1 := by gcongr
      _ = μX := mul_one _
  refine ⟨⟨fun h => ?_, fun h => hLab.mono (Curve.gdp_mono h)⟩,
    ⟨fun h => ?_, fun h => hInp.mono (Curve.gdp_mono h)⟩,
    ⟨fun h => ?_, fun h => (full_of_label_input_gdp _ hLab hInp).mono (Curve.gdp_mono h)⟩⟩
  · have := (gaussianReal_one_gdp_iff _ _ _).1
      (h (adj_unit (D := fun _ => (false, false)) (D' := fun _ => (false, true)) rfl))
    simpa [abs_of_nonneg hL] using this
  · have := (gaussianReal_one_gdp_iff _ _ _).1
      (h (adj_unit (D := fun _ => (false, false)) (D' := fun _ => (true, false)) rfl))
    simpa [abs_of_nonneg hX] using this
  · have := (gaussianReal_one_gdp_iff _ _ _).1
      (h (adj_unit (D := fun _ => (false, false)) (D' := fun _ => (true, true)) trivial))
    simpa [abs_of_nonneg (add_nonneg hX hL)] using this

/-! ### Coverage chain rule with `(ε, δ)`-DP -/

/-- The probability of the true bit `b'`, from the probability under the bit `b`. -/
private theorem rr_self_eq (ε : ℝ) (b b' : Bool) :
    rr ε b' {b'} = ENNReal.ofReal (Real.exp (if b = b' then 0 else ε)) * rr ε b {b'} := by
  simp only [rr_singleton]
  by_cases hb : b = b'
  · simp [hb]
  · simp only [hb, ↓reduceIte, Ne.symm hb]
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le, mul_one_div]

/-- Randomized response gives each outcome a positive probability. -/
private theorem rr_singleton_ne_zero (ε : ℝ) (b a : Bool) : rr ε b {a} ≠ 0 := by
  rw [rr_singleton]
  split_ifs <;> simp <;> positivity

/-- A mechanism on one record `(input, label)` of two bits. With probability `δ_X` it
shows the input bit in the clear: the output is `(true, x, false)`. Otherwise it gives
randomized response with `ε_X` on the input bit and with `ε_L` on the label bit: the
output is `(false, a, b)`. The first bit of the output says which branch was used. For
`δ_X ≤ 1` it is a probability measure (`leakRecord_isProb`). -/
noncomputable def leakRecord (εX εL : ℝ) (δX : ℝ≥0∞) (D : Unit → Bool × Bool) :
    Measure (Bool × Bool × Bool) :=
  δX • Measure.dirac (true, (D ()).1, false) +
    (1 - δX) • (rrRecord εX εL D).map fun p => (false, p.1, p.2)

/-- For `δ_X ≤ 1`, `leakRecord` gives a probability measure. -/
theorem leakRecord_isProb (εX εL : ℝ) {δX : ℝ≥0∞} (hδ : δX ≤ 1) (D : Unit → Bool × Bool) :
    IsProbabilityMeasure (leakRecord εX εL δX D) := by
  constructor
  rw [leakRecord, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, measure_univ, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, rrRecord, measure_univ, mul_one, mul_one, add_tsub_cancel_of_le hδ]

/-- A measure is `(ε, 0)`-close to itself for `ε ≥ 0`. -/
private theorem pureDP_self {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (P : Measure Ω) : Indist (Curve.approx ε 0) P P := by
  intro S _
  simp only [Curve.approx_apply, add_zero]
  exact le_mul_of_one_le_left bot_le (by simpa using Real.one_le_exp hε)

/-- Two point masses are `(ε, 1)`-close. -/
private theorem dirac_approx_one {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (a b : Ω) :
    Indist (Curve.approx ε 1) (Measure.dirac a) (Measure.dirac b) := by
  intro S _
  simp only [Curve.approx_apply]
  exact prob_le_one.trans le_add_self

/-- The probability of a randomized output `(false, a, b)`. -/
theorem leakRecord_singleton_inr (εX εL : ℝ) (δX : ℝ≥0∞) (D : Unit → Bool × Bool)
    (a b : Bool) :
    leakRecord εX εL δX D {(false, a, b)} =
      (1 - δX) * (rr εX (D ()).1 {a} * rr εL (D ()).2 {b}) := by
  rw [leakRecord, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have : ((fun p : Bool × Bool => (false, p.1, p.2)) ⁻¹' {(false, a, b)}) = {(a, b)} := by
    ext ⟨x, y⟩; simp
  rw [this, rrRecord_singleton]
  simp

/-- The probability of a clear output `(true, a, false)`. -/
theorem leakRecord_singleton_inl (εX εL : ℝ) (δX : ℝ≥0∞) (D : Unit → Bool × Bool)
    (a : Bool) :
    leakRecord εX εL δX D {(true, a, false)} = if a = (D ()).1 then δX else 0 := by
  rw [leakRecord, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have : ((fun p : Bool × Bool => (false, p.1, p.2)) ⁻¹' {(true, a, false)}) = ∅ := by
    ext ⟨x, y⟩; simp
  rw [this]
  by_cases h : a = (D ()).1 <;> simp [h, Set.indicator, eq_comm]

/-- **The coverage chain rule is exact for `(ε, δ)`-DP.** Let `0 ≤ ε_X` and `0 ≤ ε_L`.
For one record `(input, label)` and the mechanism `leakRecord ε_X ε_L δ_X`:

* it is `ε_L`-pure DP for label-only changes;
* it is `(ε_X, δ_X)`-DP for input-only changes;
* for full-record changes it is `(ε_X + ε_L, δ)`-DP if and only if `δ_X ≤ δ`;
* if `δ_X < 1`, for full-record changes it is `(ε, δ_X)`-DP if and only if
  `ε_X + ε_L ≤ ε`.

So the parameter `(ε_X + ε_L, δ_X)` of `full_of_label_input_approx` is reached: its `δ`
cannot be made smaller at this `ε`, and for `δ_X < 1` its `ε` cannot be made smaller at
this `δ`. (For `δ_X = 1` each `ε` works.) The mechanism is a probability measure for
`δ_X ≤ 1` (`leakRecord_isProb`). The upper bounds of the last two items come from
`full_of_label_input_approx`. -/
theorem coverage_chain_approx_exact {εX εL : ℝ} (hX : 0 ≤ εX) (hL : 0 ≤ εL) (δX : ℝ≥0∞) :
    DP ((Grouping.record Unit).Adj
        (RecRel.labelOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
        (Curve.pureDP εL) (leakRecord εX εL δX) ∧
    DP ((Grouping.record Unit).Adj
        (RecRel.inputOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
        (Curve.approx εX δX) (leakRecord εX εL δX) ∧
    (∀ δ : ℝ≥0∞, DP ((Grouping.record Unit).Adj
        (RecRel.replace (α := fun _ : Unit => Bool × Bool))) (Curve.approx (εX + εL) δ)
        (leakRecord εX εL δX) ↔ δX ≤ δ) ∧
    (δX < 1 → ∀ ε : ℝ, DP ((Grouping.record Unit).Adj
        (RecRel.replace (α := fun _ : Unit => Bool × Bool)))
        (Curve.approx ε δX) (leakRecord εX εL δX) ↔ εX + εL ≤ ε) := by
  have hcov := coverage_chain_exact hX hL
  have hmeas : Measurable fun p : Bool × Bool => (false, p.1, p.2) := measurable_of_countable _
  have hLab : DP ((Grouping.record Unit).Adj
      (RecRel.labelOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
      (Curve.pureDP εL) (leakRecord εX εL δX) := by
    intro D D' hadj
    have hx : (D ()).1 = (D' ()).1 := by obtain ⟨u, hall, -⟩ := hadj; exact hall ()
    have h1 := (pureDP_self hL (Measure.dirac (true, (D ()).1, false))).approx_smul δX
    have h2 := (((hcov εL).1.2 le_rfl hadj).map hmeas).approx_smul (1 - δX)
    have := h1.approx_add h2
    rw [mul_zero, mul_zero, add_zero] at this
    rw [leakRecord, leakRecord, ← hx]
    exact this
  have hInp : DP ((Grouping.record Unit).Adj
      (RecRel.inputOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
      (Curve.approx εX δX) (leakRecord εX εL δX) := by
    intro D D' hadj
    have h1 := (dirac_approx_one εX (true, (D ()).1, false)
      (true, (D' ()).1, false)).approx_smul δX
    have h2 := (((hcov εX).2.1.2 le_rfl hadj).map hmeas).approx_smul (1 - δX)
    have := h1.approx_add h2
    rw [mul_zero, mul_one, add_zero] at this
    exact this
  have hFull := full_of_label_input_approx _ hLab hInp
  have hadj : (Grouping.record Unit).Adj (RecRel.replace (α := fun _ : Unit => Bool × Bool))
      (fun _ => (false, false)) (fun _ => (true, true)) := adj_unit trivial
  refine ⟨hLab, hInp, fun δ => ⟨fun h => ?_, fun h => hFull.mono (Curve.approx_mono le_rfl h)⟩,
    fun hδ ε => ⟨fun h => ?_, fun h => hFull.mono (Curve.approx_mono h le_rfl)⟩⟩
  · -- the clear output `true` of the input bit
    have := h hadj (measurableSet_singleton (true, true, false))
    rw [leakRecord_singleton_inl, leakRecord_singleton_inl] at this
    simpa using this
  · -- the clear output `true` and the randomized output `(true, true)`
    have hS : MeasurableSet ({(true, true, false)} ∪ {(false, true, true)} :
        Set (Bool × Bool × Bool)) := (measurableSet_singleton _).union (measurableSet_singleton _)
    have hdisj : Disjoint ({(true, true, false)} : Set (Bool × Bool × Bool))
        {(false, true, true)} := by simp
    have := h hadj hS
    rw [Curve.approx_apply, measure_union hdisj (measurableSet_singleton _),
      measure_union hdisj (measurableSet_singleton _), leakRecord_singleton_inl,
      leakRecord_singleton_inl, leakRecord_singleton_inr, leakRecord_singleton_inr] at this
    simp only [↓reduceIte, Bool.true_eq_false, zero_add] at this
    have hδt : δX ≠ ⊤ := (hδ.trans ENNReal.one_lt_top).ne
    have h1 : (1 - δX) ≠ 0 := (tsub_pos_of_lt hδ).ne'
    have h1t : (1 - δX) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    rw [add_comm δX, ENNReal.add_le_add_iff_right hδt, mul_left_comm (ENNReal.ofReal _),
      ENNReal.mul_le_mul_iff_right h1 h1t, rr_self_eq εX false true, rr_self_eq εL false true]
      at this
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    have hR0 : rr εX false {true} * rr εL false {true} ≠ 0 :=
      mul_ne_zero (rr_singleton_ne_zero _ _ _) (rr_singleton_ne_zero _ _ _)
    have hRt : rr εX false {true} * rr εL false {true} ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    have hb : ENNReal.ofReal (Real.exp (εX + εL)) * (rr εX false {true} * rr εL false {true}) ≤
        ENNReal.ofReal (Real.exp ε) * (rr εX false {true} * rr εL false {true}) := by
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      calc _ = _ := by ring
        _ ≤ _ := this
    have := (ENNReal.mul_le_mul_iff_left hR0 hRt).1 hb
    rwa [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at this

/-! ### PATE: one ensemble, exact for each group -/

section PateOr

variable {ι : Type*} {K : Type*}

/-- The OR teacher: teacher `k` votes `true` if and only if a record of block `k` is
`true`. -/
noncomputable def blockOr (π : ι → K) (k : K) (D : ι → Bool) : Bool :=
  by classical exact decide (∃ i, π i = k ∧ D i = true)

/-- Teacher `k` reads only block `k`. -/
theorem blockOr_readsOnly (π : ι → K) (k : K) :
    ReadsOnly (α := fun _ : ι => Bool) (block π k) (blockOr π k) := by
  classical
  intro D D' hDD
  simp only [blockOr, decide_eq_decide]
  exact exists_congr fun i => and_congr_right fun hk => by rw [hDD i hk]

/-- With all records `false`, no teacher votes `true`. -/
private theorem pateAgg_blockOr_false [Fintype K] (π : ι → K) :
    pateAgg (α := fun _ : ι => Bool) (blockOr π) (fun b : Bool => if b then (1 : ℝ) else 0)
      (fun _ => false) = 0 := by
  simp [pateAgg, blockOr]

/-- With the records of `R` `true` and the others `false`, exactly the teachers of the
blocks of `R` vote `true`. -/
private theorem pateAgg_blockOr_mem [Fintype K] [DecidableEq K] [DecidableEq ι] (π : ι → K)
    (R : Finset ι) :
    pateAgg (α := fun _ : ι => Bool) (blockOr π) (fun b : Bool => if b then (1 : ℝ) else 0)
      (fun i => decide (i ∈ R)) = (R.image π).card := by
  classical
  calc ∑ k, (if blockOr π k (fun i => decide (i ∈ R)) then (1 : ℝ) else 0)
      = ∑ k, if k ∈ R.image π then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun k _ => by
          simp only [blockOr, Finset.mem_image, decide_eq_true_eq]
          congr 1
          exact propext ⟨fun ⟨i, hk, hi⟩ => ⟨i, hi, hk⟩, fun ⟨i, hi, hk⟩ => ⟨i, hk, hi⟩⟩
    _ = (R.image π).card := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **PATE with the OR teachers: the spread bound is reached.** Let each group of `G` have
records in at most `τ > 0` blocks (the hypothesis of `pate_gdp`), and let some group have
a finite set `R` of records in exactly `τ` blocks. The OR ensemble (`blockOr`) with
Gaussian noise `σ` is `μ`-GDP for `G` (replace adjacency) if and only if `τ / σ ≤ μ`.
The ensemble does not depend on `G` or on `R`. -/
theorem pate_blockOr_gdp_iff [Fintype K] [DecidableEq K] {U : Type*} (G : Grouping ι U)
    (π : ι → K) {τ : ℕ} (hτ0 : 0 < τ)
    (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S)
    (hatt : ∃ u, ∃ R : Finset ι, (∀ i ∈ R, G.mem i u) ∧ (R.image π).card = τ)
    {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => Bool))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (pateAgg (α := fun _ : ι => Bool) (blockOr π)
            fun b : Bool => if b then (1 : ℝ) else 0)) ↔ (τ : ℝ) / σ ≤ μ := by
  classical
  obtain ⟨u, R, hRu, hRτ⟩ := hatt
  have hiff := pate_gdp_iff G (RecRel.replace (α := fun _ : ι => Bool)) π (blockOr π)
    (blockOr_readsOnly π) (fun b : Bool => if b then (1 : ℝ) else 0) zero_le_one
    (by intro c c'; cases c <;> cases c' <;> norm_num) hτ hσ
    (by rw [mul_one]; exact_mod_cast hτ0)
    ⟨fun _ => false, fun i => decide (i ∈ R),
      ⟨u, fun _ => trivial, fun i hi => by
        have : i ∉ R := fun h => hi (hRu i h)
        simp [this]⟩,
      by rw [pateAgg_blockOr_false, pateAgg_blockOr_mem, hRτ, dist_zero_left, mul_one,
        Real.norm_natCast]⟩ μ
  rwa [mul_one] at hiff

/-- **One ensemble is exact for each group.** Let `π` be a split. The OR ensemble with
Gaussian noise `σ` has this property for EACH nonempty finite set `R` of records: for the
grouping with the single group `R`, it is `μ`-GDP if and only if `spread / σ ≤ μ`, where
`spread` is the number of blocks that hold a record of `R`. In `pate_gdp_spread_exact` the
ensemble depends on `R`; here it does not. -/
theorem pate_blockOr_group_exact [Fintype K] [DecidableEq K] (π : ι → K) (R : Finset ι)
    (hR : R.Nonempty) {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    DP ((Grouping.ofSets fun i : ι => {_u : Unit | i ∈ R}).Adj
        (RecRel.replace (α := fun _ : ι => Bool))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg (α := fun _ : ι => Bool) (blockOr π)
          fun b : Bool => if b then (1 : ℝ) else 0)) ↔
      ((R.image π).card : ℝ) / σ ≤ μ :=
  pate_blockOr_gdp_iff _ π ((hR.image π).card_pos)
    (fun _ => ⟨R.image π, le_rfl, fun i hi => Finset.mem_image_of_mem π (by simpa using hi)⟩)
    ⟨(), R, fun i hi => by simpa using hi, rfl⟩ hσ μ

/-- **`pate_gdp_multi` is exact for all groupings at the same time.** Take a family of
groupings `𝒢`, and for each grouping `j` a spread bound `τ j > 0` as in `pate_gdp_multi`
(with `Δ₁ = 1`). Let `τ j` be reached: some group of grouping `j` has a finite set of
records in exactly `τ j` blocks. Then the one OR ensemble with Gaussian noise `σ` is
`μ`-GDP for grouping `j` if and only if `τ j / σ ≤ μ`, for each `j`. -/
theorem pate_blockOr_multi_exact [Fintype K] [DecidableEq K] {J : Type*}
    (𝒢 : MultiGrouping ι J) (π : ι → K) (τ : J → ℕ)
    (hτ0 : ∀ j, 0 < τ j)
    (hτ : ∀ j u, ∃ S : Finset K, S.card ≤ τ j ∧ ∀ i, (𝒢.grouping j).mem i u → π i ∈ S)
    (hatt : ∀ j, ∃ u, ∃ R : Finset ι,
      (∀ i ∈ R, (𝒢.grouping j).mem i u) ∧ (R.image π).card = τ j)
    {σ : ℝ} (hσ : 0 < σ) (j : J) (μ : ℝ) :
    DP ((𝒢.grouping j).Adj (RecRel.replace (α := fun _ : ι => Bool))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (pateAgg (α := fun _ : ι => Bool) (blockOr π)
            fun b : Bool => if b then (1 : ℝ) else 0)) ↔ (τ j : ℝ) / σ ≤ μ :=
  pate_blockOr_gdp_iff (𝒢.grouping j) π (hτ0 j) (hτ j) (hatt j) hσ μ

end PateOr

/-! ### Pipelines with Gaussian DP -/

/-- `|μ b' - μ b| ≤ μ` for bits read as `0/1` and `μ ≥ 0`. -/
private theorem abs_mul_bit_sub_le {μ : ℝ} (hμ : 0 ≤ μ) (a b : Bool) :
    |μ * (if a then 1 else 0) - μ * (if b then 1 else 0)| ≤ μ := by
  cases a <;> cases b <;> simp [abs_of_nonneg hμ, hμ]

/-- The lower bound for a shift of the standard normal distribution in the plane. -/
private theorem prod_gaussianReal_gdp_lower {a b μ : ℝ}
    (h : Indist (Curve.gdp μ) ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal a 1).prod (gaussianReal b 1))) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ μ := by
  have hQ : (gaussianReal a 1).prod (gaussianReal b 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ => (p.1 + a, p.2 + b) := by
    rw [show (fun p : ℝ × ℝ => (p.1 + a, p.2 + b)) = Prod.map (· + a) (· + b) from rfl,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_add_const,
      gaussianReal_map_add_const, zero_add, zero_add]
  rw [hQ] at h
  obtain ⟨S, hS, hPS, hQS⟩ := gaussianReal_prod_shift_halfplane a b 0
  have := h hS
  rw [hPS, hQS, Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff] at this
  linarith

/-- Stage 1: it reads record `0` (a bit `b`) and writes a sample of `N(μ₁ b, 1)` into
the first coordinate of the state. The second coordinate stays. The parameter is `μ₁`. -/
noncomputable def gaussStageFst (μ₁ : ℝ≥0) :
    DataStage (fun _ : Fin 2 => Bool) (ℝ × ℝ) ℝ≥0 where
  reads := {0}
  kernel D := Kernel.const (ℝ × ℝ) (gaussianReal (μ₁ * (if D 0 then 1 else 0)) 1) ×ₖ
    Kernel.deterministic Prod.snd measurable_snd
  readsOnly D D' h := by simp only; rw [h 0 rfl]
  θ := μ₁

/-- Stage 2: it reads record `1` (a bit `b`) and writes a sample of `N(μ₂ b, 1)` into
the second coordinate of the state. The first coordinate stays. The parameter is `μ₂`. -/
noncomputable def gaussStageSnd (μ₂ : ℝ≥0) :
    DataStage (fun _ : Fin 2 => Bool) (ℝ × ℝ) ℝ≥0 where
  reads := {1}
  kernel D := Kernel.deterministic Prod.fst measurable_fst ×ₖ
    Kernel.const (ℝ × ℝ) (gaussianReal (μ₂ * (if D 1 then 1 else 0)) 1)
  readsOnly D D' h := by simp only; rw [h 1 rfl]
  θ := μ₂

/-- Stage 1 from the state `ω`. -/
theorem gaussStageFst_apply (μ₁ : ℝ≥0) (D : Fin 2 → Bool) (ω : ℝ × ℝ) :
    (gaussStageFst μ₁).kernel D ω =
      (gaussianReal (μ₁ * (if D 0 then 1 else 0)) 1).map fun a => (a, ω.2) := by
  simp only [gaussStageFst]
  rw [Kernel.prod_apply, Kernel.const_apply, Kernel.deterministic_apply, Measure.prod_dirac]

/-- Stage 2 from the state `ω`. -/
theorem gaussStageSnd_apply (μ₂ : ℝ≥0) (D : Fin 2 → Bool) (ω : ℝ × ℝ) :
    (gaussStageSnd μ₂).kernel D ω =
      (gaussianReal (μ₂ * (if D 1 then 1 else 0)) 1).map fun b => (ω.1, b) := by
  simp only [gaussStageSnd]
  rw [Kernel.prod_apply, Kernel.const_apply, Kernel.deterministic_apply, Measure.dirac_prod]

/-- From the start state `(0, 0)`, the final state of the two Gaussian stages is the
product of `N(μ₁ D₀, 1)` and `N(μ₂ D₁, 1)`. -/
theorem gaussPipeline_eq (μ₁ μ₂ : ℝ≥0) (D : Fin 2 → Bool) :
    runPipeline (Measure.dirac (0, 0)) [gaussStageFst μ₁, gaussStageSnd μ₂] D =
      (gaussianReal (μ₁ * (if D 0 then 1 else 0)) 1).prod
        (gaussianReal (μ₂ * (if D 1 then 1 else 0)) 1) := by
  simp only [runPipeline, List.map_cons, List.map_nil, runStages_cons, runStages_nil]
  rw [Measure.dirac_bind (Kernel.measurable _), gaussStageFst_apply]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ (hs.prod ht)) (by fun_prop)]
  have hpt : ∀ a : ℝ, (gaussStageSnd μ₂).kernel D (a, 0) (s ×ˢ t) =
      s.indicator (fun _ => gaussianReal (μ₂ * (if D 1 then 1 else 0)) 1 t) a := by
    intro a
    rw [gaussStageSnd_apply, Measure.map_apply (by fun_prop) (hs.prod ht)]
    by_cases ha : a ∈ s
    · simp [ha, Set.preimage]
    · simp [ha, Set.preimage]
  simp only [hpt]
  rw [lintegral_indicator_const hs, mul_comm]

/-- Each of the two Gaussian stages is `μ_s`-GDP for each grouping, from each state. This
is the stage hypothesis of `pipeline_touched_gdp`. -/
theorem gaussStages_dp (μ₁ μ₂ : ℝ≥0) {U : Type*} (G : Grouping (Fin 2) U) :
    ∀ s ∈ [gaussStageFst μ₁, gaussStageSnd μ₂], ∀ D D',
      G.Adj (RecRel.replace (α := fun _ : Fin 2 => Bool)) D D' → ∀ ω,
      Indist (Curve.gdp s.θ) (s.kernel D ω) (s.kernel D' ω) := by
  intro s hs D D' _ ω
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [gaussStageFst_apply, gaussStageFst_apply]
    exact ((gaussianReal_one_indist _ _).map (by fun_prop)).mono
      (Curve.gdp_mono (abs_mul_bit_sub_le (NNReal.coe_nonneg μ₁) _ _))
  · rw [gaussStageSnd_apply, gaussStageSnd_apply]
    exact ((gaussianReal_one_indist _ _).map (by fun_prop)).mono
      (Curve.gdp_mono (abs_mul_bit_sub_le (NNReal.coe_nonneg μ₂) _ _))

/-- The sums of `pipeline_touched_gdp`. The group of both records touches both stages
(sum `μ₁² + μ₂²`). The group of record `0` touches stage 1 only (sum `μ₁²`). -/
theorem gaussPipeline_touched_sum (μ₁ μ₂ : ℝ≥0) :
    ((touchedStages (Grouping.ofFun fun _ : Fin 2 => ()) ()
        [gaussStageFst μ₁, gaussStageSnd μ₂]).map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum =
        (μ₁ : ℝ) ^ 2 + (μ₂ : ℝ) ^ 2 ∧
      ((touchedStages (Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}) ()
        [gaussStageFst μ₁, gaussStageSnd μ₂]).map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum =
        (μ₁ : ℝ) ^ 2 := by
  simp [touchedStages, Touches, gaussStageFst, gaussStageSnd]

/-- **The group of both records pays `sqrt (μ₁² + μ₂²)` exactly.** The two-stage
Gaussian pipeline is `μ`-GDP for the group of both records if and only if
`sqrt (μ₁² + μ₂²) ≤ μ`. The upper bound is `pipeline_touched_gdp`. -/
theorem pipeline_gdp_both_exact (μ₁ μ₂ : ℝ≥0) (μ : ℝ) :
    DP ((Grouping.ofFun fun _ : Fin 2 => ()).Adj (RecRel.replace (α := fun _ : Fin 2 => Bool)))
        (Curve.gdp μ)
        (runPipeline (Measure.dirac (0, 0)) [gaussStageFst μ₁, gaussStageSnd μ₂]) ↔
      Real.sqrt ((μ₁ : ℝ) ^ 2 + (μ₂ : ℝ) ^ 2) ≤ μ := by
  constructor
  · intro h
    have hadj : (Grouping.ofFun fun _ : Fin 2 => ()).Adj
        (RecRel.replace (α := fun _ : Fin 2 => Bool)) (fun _ => false) (fun _ => true) :=
      ⟨(), fun _ => trivial, fun i hi => (hi rfl).elim⟩
    have := h hadj
    rw [gaussPipeline_eq, gaussPipeline_eq] at this
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one] at this
    exact prod_gaussianReal_gdp_lower this
  · rintro h D D' ⟨⟨⟩, hr, hD⟩
    have := pipeline_touched_gdp _ _ _ (gaussStages_dp μ₁ μ₂ _) (Measure.dirac (0, 0)) () hr hD
    rw [(gaussPipeline_touched_sum μ₁ μ₂).1] at this
    exact this.mono (Curve.gdp_mono h)

/-- **The group of record `0` pays `μ₁` exactly.** The two-stage Gaussian pipeline is
`μ`-GDP for the grouping whose only group is record `0` if and only if `μ₁ ≤ μ`. The
upper bound is `pipeline_touched_gdp`. -/
theorem pipeline_gdp_first_exact (μ₁ μ₂ : ℝ≥0) (μ : ℝ) :
    DP ((Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}).Adj
        (RecRel.replace (α := fun _ : Fin 2 => Bool))) (Curve.gdp μ)
        (runPipeline (Measure.dirac (0, 0)) [gaussStageFst μ₁, gaussStageSnd μ₂]) ↔
      (μ₁ : ℝ) ≤ μ := by
  constructor
  · intro h
    have hadj : (Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}).Adj
        (RecRel.replace (α := fun _ : Fin 2 => Bool)) (fun _ => false)
        (fun i => decide (i = 0)) :=
      ⟨(), fun _ => trivial, fun i hi => by simp_all⟩
    have := h hadj
    rw [gaussPipeline_eq, gaussPipeline_eq] at this
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, decide_true,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, decide_false] at this
    have h2 := prod_gaussianReal_gdp_lower this
    rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (NNReal.coe_nonneg μ₁)] at h2
  · rintro h D D' ⟨u, hr, hD⟩
    have := pipeline_touched_gdp _ _ _ (gaussStages_dp μ₁ μ₂ _) (Measure.dirac (0, 0)) u hr hD
    rw [(gaussPipeline_touched_sum μ₁ μ₂).2, Real.sqrt_sq (NNReal.coe_nonneg μ₁)] at this
    exact this.mono (Curve.gdp_mono h)

end DPLean.PostTraining
