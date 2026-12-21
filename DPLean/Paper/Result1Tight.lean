import DPLean.Paper.Result1
import DPLean.Core.GaussianTight
import DPLean.Core.PureTight
import DPLean.Core.Discrete

/-!
# Paper, Result 1: the bounds of group privacy and of the weighted cover are exact

`DPLean/Paper/Tight.lean` shows that the GDP factor `k` of Proposition 1 is reached
(`prop1_gdp_tight`). This file gives witnesses for the other bounds of Result 1. Each
witness has conditions (stated below); outside these conditions a bound can be improved.

## Part A: `(ε, δ)` group privacy (`prop1_approx`)

`prop1_approx` gives `(k ε, δ Σ_{i<k} e^{iε})` for a group that `k` groups cover.

* `prop1_approx_pow`: the curve law behind it is an equality,
  `approx ε δ ^ k = approx (k ε) (δ Σ_{i<k} e^{iε})`, for each real `ε`.
* `approx_chain_tight`: a chain of `k + 1` probability measures on `Bool` (mass `p i` on
  `true`, `p 0 = 0`, `p (i + 1) = e^ε p i + δ`, so `p i = δ Σ_{j<i} e^{jε}`). It needs the
  normalization `p k ≤ 1` (the masses are probabilities). Each step is `(ε, δ)`-close. The end
  points are `(k ε, δ Σ_{i<k} e^{iε})`-close, and each `(ε', δ')` bound between them has
  `δ Σ_{i<k} e^{iε} ≤ δ'`, whatever `ε'` is.
* `chainMech_dp_iff`: under the normalization `p k ≤ 1`, the mechanism
  `D ↦ P (number of true records)` on `Fin k → Bool`
  is `(ε, δ)`-DP for the record grouping with replace adjacency if and only if
  `(e^{2ε} - 1) p i ≤ (e^ε - 1) (1 - δ)` for all `i < k`. This is the exact regime
  (for `ε > 0` it is `p i ≤ (1 - δ) / (e^ε + 1)`).
* `prop1_approx_tight`: under two conditions — the normalization `δ Σ_{i<k} e^{iε} ≤ 1`
  (the masses are probabilities) and the regime condition above — the mechanism is
  `(k ε, δ Σ_{i<k} e^{iε})`-DP for the grouping with one group of all `k` records, and
  each `(ε', δ')` guarantee for this grouping has `δ Σ_{i<k} e^{iε} ≤ δ'`. So the `δ` of
  `prop1_approx` cannot be smaller there.
* `chain_regime_of_small`, `chain_regime_exists`: both conditions hold for all `δ` up to
  the threshold `δ₀ = 1 / (1 + (e^ε + 1) Σ_{i<k} e^{iε})`. The threshold depends on `ε`
  and `k`; a small `δ` alone is not enough when `k ε` is large. The threshold is
  sufficient, not necessary: above it, check the two conditions directly (for `k = 1`,
  `e^ε = 2` the threshold is `1/4`, and the conditions still hold at `δ = 1/2`).
* `symm_chain_two_improves`: outside the regime, two-sided DP can give a better `δ`:
  for `k = 2`, `e^ε = 2`, `δ = 0.3` the chain bound is `0.9` (`chain_two_delta`), but two
  two-sided steps give `0.8`.

## Part B: the weighted cover (`cor_weighted_cover_gdp`, `cor_weighted_cover_pure`)

Records `Fin m → Bool`. Grouping `j` has one group: record `j` (`singletonGroupings`).

* `cover_gdp_tight`: the mechanism `N(Σ_j μ j · bit_j, 1)` is `μ j`-GDP for grouping `j`,
  and between "all bits false" and "all bits true" it is `μ'`-GDP close if and only if
  `Σ_j μ j ≤ μ'`. So the sum over the cover is reached.
* `cover_pure_tight`: the same for pure DP with independent randomized responses
  `rr (ε j)` on the bits: the sum `Σ_j ε j` is reached.
* `topic_guarantee_min_tight`: the bound `min (n μ₁) μ₂` of `topic_guarantee_min` is
  reached, with the same Gaussian mechanism and equal prices `min μ₁ (μ₂ / n)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.Paper

/-! ### Part A: `(ε, δ)` group privacy -/

/-- **The `(ε, δ)` group law is an equality.** `k` steps of the `(ε, δ)` curve are
exactly the `(k ε, δ Σ_{i<k} e^{iε})` curve (this is `Curve.approx_pow`). So the
transfer theorem loses nothing at the level of curves. -/
theorem prop1_approx_pow (ε : ℝ) (δ : ℝ≥0∞) (k : ℕ) :
    Curve.approx ε δ ^ k =
      Curve.approx (k * ε) (δ * ∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε))) :=
  Curve.approx_pow ε δ k

/-- The measure on `Bool` with mass `p` on `true` and `1 - p` on `false`. -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

open Classical in
/-- The mass of an event under `bern p`, for `0 ≤ p ≤ 1`. -/
theorem bern_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Set Bool) :
    bern p S =
      ENNReal.ofReal ((if true ∈ S then p else 0) + (if false ∈ S then 1 - p else 0)) := by
  rw [ENNReal.ofReal_add (by split_ifs <;> linarith) (by split_ifs <;> linarith)]
  simp only [bern, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;> simp [ht, hf]

/-- For `0 ≤ p ≤ 1`, `bern p` is a probability measure. -/
theorem bern_isProbabilityMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bern p) :=
  ⟨by rw [bern_apply hp0 hp1]; simp⟩

/-- Two conditions on the masses of `true` and `false` give an `(ε, δ)` bound. -/
private theorem bern_indist {p q ε δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h1 : q ≤ Real.exp ε * p + δ)
    (h2 : 1 - q ≤ Real.exp ε * (1 - p) + δ) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (bern p) (bern q) := by
  intro S _
  have he := Real.one_le_exp hε
  classical
  rw [Curve.approx_apply, bern_apply hp0 hp1, bern_apply hq0 hq1,
    ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ← ENNReal.ofReal_add (by split_ifs <;> nlinarith) hδ]
  apply ENNReal.ofReal_le_ofReal
  split_ifs <;> nlinarith

/-- The event `{true}` of an `(ε, δ)` bound. -/
private theorem bern_true_le {p q ε : ℝ} {δ : ℝ≥0∞} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : Indist (Curve.approx ε δ) (bern p) (bern q)) :
    ENNReal.ofReal q ≤ ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal p + δ := by
  have := h (measurableSet_singleton true)
  rw [bern_apply hp0 hp1, bern_apply hq0 hq1] at this
  simpa using this

/-- The event `{false}` of an `(ε, δ)` bound. -/
private theorem bern_false_le {p q ε δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) (bern p) (bern q)) :
    1 - q ≤ Real.exp ε * (1 - p) + δ := by
  have := h (measurableSet_singleton false)
  rw [bern_apply hp0 hp1, bern_apply hq0 hq1, Curve.approx_apply] at this
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, zero_add] at this
  rwa [← ENNReal.ofReal_mul (Real.exp_pos ε).le, ← ENNReal.ofReal_add
    (by nlinarith [Real.exp_pos ε]) hδ,
    ENNReal.ofReal_le_ofReal_iff (by nlinarith [Real.exp_pos ε])] at this

/-- The mass on `true` at step `n` of the chain: `δ Σ_{i<n} e^{iε}`. -/
noncomputable def chainMass (ε δ : ℝ) (n : ℕ) : ℝ :=
  δ * ∑ i ∈ Finset.range n, Real.exp (i * ε)

@[simp] theorem chainMass_zero (ε δ : ℝ) : chainMass ε δ 0 = 0 := by simp [chainMass]

/-- The recursion of the chain: `p (n + 1) = e^ε p n + δ`. -/
theorem chainMass_succ (ε δ : ℝ) (n : ℕ) :
    chainMass ε δ (n + 1) = Real.exp ε * chainMass ε δ n + δ := by
  simp only [chainMass, Finset.sum_range_succ', Finset.mul_sum]
  push_cast
  simp only [zero_mul, Real.exp_zero, add_mul, one_mul, Real.exp_add]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem chainMass_nonneg {ε δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : 0 ≤ chainMass ε δ n :=
  mul_nonneg hδ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem chainMass_mono {ε δ : ℝ} (hδ : 0 ≤ δ) {m n : ℕ} (h : m ≤ n) :
    chainMass ε δ m ≤ chainMass ε δ n :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 h) fun _ _ _ => (Real.exp_pos _).le) hδ

/-- The chain mass in `ℝ≥0∞` is the `δ` of `prop1_approx`. -/
theorem ofReal_chainMass {ε δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ENNReal.ofReal (chainMass ε δ n) =
      ENNReal.ofReal δ * ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (i * ε)) := by
  rw [chainMass, ENNReal.ofReal_mul hδ,
    ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le]

/-- A forward step of the chain is `(ε, δ)`-close. -/
private theorem chain_step {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {i : ℕ}
    (h1 : chainMass ε δ (i + 1) ≤ 1) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (bern (chainMass ε δ i))
      (bern (chainMass ε δ (i + 1))) := by
  have h0 := chainMass_nonneg (ε := ε) hδ i
  have hm := chainMass_mono (ε := ε) hδ (Nat.le_succ i)
  have he := Real.one_le_exp hε
  refine bern_indist h0 (hm.trans h1) (chainMass_nonneg hδ _) h1 hε hδ
    (chainMass_succ ε δ i).le ?_
  rw [chainMass_succ]; nlinarith

/-- A backward step of the chain is `(ε, δ)`-close under the regime condition. -/
private theorem chain_step_rev {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {i : ℕ}
    (h1 : chainMass ε δ (i + 1) ≤ 1)
    (hreg : (Real.exp ε ^ 2 - 1) * chainMass ε δ i ≤ (Real.exp ε - 1) * (1 - δ)) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (bern (chainMass ε δ (i + 1)))
      (bern (chainMass ε δ i)) := by
  have h0 := chainMass_nonneg (ε := ε) hδ i
  have hm := chainMass_mono (ε := ε) hδ (Nat.le_succ i)
  have he := Real.one_le_exp hε
  refine bern_indist (chainMass_nonneg hδ _) h1 h0 (hm.trans h1) hε hδ (by nlinarith) ?_
  rw [chainMass_succ]; nlinarith

/-- A backward step of the chain is `(ε, δ)`-close if and only if the regime condition
holds at this step. -/
private theorem chain_step_rev_iff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {i : ℕ}
    (h1 : chainMass ε δ (i + 1) ≤ 1) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (bern (chainMass ε δ (i + 1)))
      (bern (chainMass ε δ i)) ↔
      (Real.exp ε ^ 2 - 1) * chainMass ε δ i ≤ (Real.exp ε - 1) * (1 - δ) := by
  have h0 := chainMass_nonneg (ε := ε) hδ i
  have hm := chainMass_mono (ε := ε) hδ (Nat.le_succ i)
  refine ⟨fun h => ?_, chain_step_rev hε hδ h1⟩
  have := bern_false_le (chainMass_nonneg hδ _) h1 h0 (hm.trans h1) hδ h
  rw [chainMass_succ] at this
  nlinarith

/-- **Result 1, `(ε, δ)`: a chain that reaches the `δ` of the transfer theorem.**
Let `0 ≤ ε`, `0 ≤ δ` and `δ Σ_{i<k} e^{iε} ≤ 1`. The measures `P i = bern (p i)` on
`Bool`, with `p 0 = 0` and `p (i + 1) = e^ε p i + δ`, are probability measures for
`i ≤ k`. Each step `P i`, `P (i + 1)` is `(ε, δ)`-close. The end points are
`(k ε, δ Σ_{i<k} e^{iε})`-close. For all `ε'` and `δ'`, if the end points are
`(ε', δ')`-close, then `δ Σ_{i<k} e^{iε} ≤ δ'`. -/
theorem approx_chain_tight {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ}
    (hk : δ * ∑ i ∈ Finset.range k, Real.exp (i * ε) ≤ 1) :
    chainMass ε δ 0 = 0 ∧
    (∀ i, chainMass ε δ (i + 1) = Real.exp ε * chainMass ε δ i + δ) ∧
    (∀ i ≤ k, IsProbabilityMeasure (bern (chainMass ε δ i))) ∧
    (∀ i < k, Indist (Curve.approx ε (ENNReal.ofReal δ)) (bern (chainMass ε δ i))
      (bern (chainMass ε δ (i + 1)))) ∧
    Indist (Curve.approx (k * ε)
        (ENNReal.ofReal δ * ∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε))))
      (bern (chainMass ε δ 0)) (bern (chainMass ε δ k)) ∧
    ∀ (ε' : ℝ) (δ' : ℝ≥0∞), Indist (Curve.approx ε' δ') (bern (chainMass ε δ 0))
        (bern (chainMass ε δ k)) →
      ENNReal.ofReal δ * ∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε)) ≤ δ' := by
  have hk' : chainMass ε δ k ≤ 1 := hk
  have hle : ∀ i ≤ k, chainMass ε δ i ≤ 1 := fun i hi => (chainMass_mono hδ hi).trans hk'
  have hstep : ∀ i < k, Indist (Curve.approx ε (ENNReal.ofReal δ)) (bern (chainMass ε δ i))
      (bern (chainMass ε δ (i + 1))) := fun i hi => chain_step hε hδ (hle _ hi)
  refine ⟨chainMass_zero ε δ, chainMass_succ ε δ, fun i hi =>
    bern_isProbabilityMeasure (chainMass_nonneg hδ i) (hle i hi), hstep, ?_, fun ε' δ' h => ?_⟩
  · -- the chain rule along the `k` steps
    have := IndistSpace.close_pow_of_chain (Curve.approx ε (ENNReal.ofReal δ))
      (fun i => bern (chainMass ε δ i)) k hstep
    rwa [Curve.approx_pow] at this
  · -- the event `{true}` has mass `0` under `P 0`
    have := bern_true_le (le_refl 0) zero_le_one (chainMass_nonneg hδ k) hk'
      (by simpa using h)
    rw [ENNReal.ofReal_zero, mul_zero, zero_add, ofReal_chainMass hδ] at this
    exact this

/-- The number of records with value `true`. -/
def countTrue {k : ℕ} (D : Fin k → Bool) : ℕ := (Finset.univ.filter fun j => D j = true).card

theorem countTrue_le {k : ℕ} (D : Fin k → Bool) : countTrue D ≤ k :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Two data sets that agree outside one record have counts that differ by at most 1. -/
private theorem countTrue_adj {k : ℕ} {D D' : Fin k → Bool} {u : Fin k}
    (h : ∀ j, j ≠ u → D j = D' j) :
    countTrue D' = countTrue D ∨ countTrue D' = countTrue D + 1 ∨
      countTrue D = countTrue D' + 1 := by
  have e : ∀ E : Fin k → Bool, countTrue E =
      (if E u = true then 1 else 0) + ∑ j ∈ Finset.univ.erase u, if E j = true then 1 else 0 := by
    intro E
    rw [countTrue, Finset.card_filter]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  have hs : ∑ j ∈ Finset.univ.erase u, (if D j = true then 1 else 0) =
      ∑ j ∈ Finset.univ.erase u, (if D' j = true then 1 else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]
  rw [e D, e D', hs]
  cases D u <;> cases D' u <;> simp <;> omega

/-- The data set whose first `i` records are `true`. -/
def firstTrue (k i : ℕ) : Fin k → Bool := fun j => decide (j.val < i)

theorem countTrue_firstTrue {k i : ℕ} (hi : i ≤ k) : countTrue (firstTrue k i) = i := by
  simp only [countTrue, firstTrue, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt, min_eq_right hi]

/-- The chain mechanism: on `k` bits, release `bern (p c)` where `c` is the number of
`true` records and `p = chainMass ε δ`. -/
noncomputable def chainMech (ε δ : ℝ) {k : ℕ} (D : Fin k → Bool) : Measure Bool :=
  bern (chainMass ε δ (countTrue D))

/-- **The exact regime of the chain mechanism.** Let `0 ≤ ε`, `0 ≤ δ` and
`δ Σ_{i<k} e^{iε} ≤ 1`. The chain mechanism is `(ε, δ)`-DP for the record grouping with
replace adjacency (a symmetric relation, so both directions are required) if and only if
`(e^{2ε} - 1) p i ≤ (e^ε - 1) (1 - δ)` for all `i < k`. -/
theorem chainMech_dp_iff {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ}
    (hk : δ * ∑ i ∈ Finset.range k, Real.exp (i * ε) ≤ 1) :
    DP ((Grouping.record (Fin k)).Adj (RecRel.replace (α := fun _ => Bool)))
        (Curve.approx ε (ENNReal.ofReal δ)) (chainMech ε δ) ↔
      ∀ i < k, (Real.exp ε ^ 2 - 1) * chainMass ε δ i ≤ (Real.exp ε - 1) * (1 - δ) := by
  have hk' : chainMass ε δ k ≤ 1 := hk
  have hle : ∀ i ≤ k, chainMass ε δ i ≤ 1 := fun i hi => (chainMass_mono hδ hi).trans hk'
  constructor
  · intro h i hi
    -- the pair: first `i + 1` records `true`, then first `i` records `true`
    have hadj : (Grouping.record (Fin k)).Adj (RecRel.replace (α := fun _ => Bool))
        (firstTrue k (i + 1)) (firstTrue k i) := by
      refine ⟨⟨i, hi⟩, fun _ => trivial, fun j hj => ?_⟩
      have : j.val ≠ i := fun e => hj (Fin.ext e)
      simp only [firstTrue]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    have := h hadj
    have e1 : countTrue (firstTrue k (i + 1)) = i + 1 := countTrue_firstTrue hi
    have e0 : countTrue (firstTrue k i) = i := countTrue_firstTrue hi.le
    simp only [chainMech, e1, e0] at this
    exact (chain_step_rev_iff hε hδ (hle _ hi)).1 this
  · intro hreg D D' ⟨u, _, hout⟩
    have hD := countTrue_le D
    have hD' := countTrue_le D'
    rcases countTrue_adj (fun j hj => hout j hj) with e | e | e
    · simp only [chainMech, e]
      exact (Indist.refl _).mono (Curve.approx_inflationary hε _)
    · simp only [chainMech, e]
      exact chain_step hε hδ (hle _ (e ▸ hD'))
    · simp only [chainMech, e]
      exact chain_step_rev hε hδ (hle _ (e ▸ hD)) (hreg _ (by omega))

/-- The grouping of `k` records with one group that holds all records. -/
def allGrouping (k : ℕ) : Grouping (Fin k) Unit := Grouping.ofFun fun _ => ()

/-- **Result 1, `(ε, δ)`: the `δ` of `prop1_approx` is exact.** Let `0 ≤ ε`, `0 ≤ δ`,
`δ Σ_{i<k} e^{iε} ≤ 1`, and the regime condition `(e^{2ε} - 1) p i ≤ (e^ε - 1) (1 - δ)`
for all `i < k`. Then the chain mechanism on `k` bits

* is `(ε, δ)`-DP for the record grouping (replace adjacency);
* is `(k ε, δ Σ_{i<k} e^{iε})`-DP for the grouping with one group of all `k` records
  (this is what `prop1_approx` gives);
* and each `(ε', δ')`-DP guarantee for this grouping has `δ Σ_{i<k} e^{iε} ≤ δ'`. -/
theorem prop1_approx_tight {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ}
    (hk : δ * ∑ i ∈ Finset.range k, Real.exp (i * ε) ≤ 1)
    (hreg : ∀ i < k, (Real.exp ε ^ 2 - 1) * chainMass ε δ i ≤ (Real.exp ε - 1) * (1 - δ)) :
    DP ((Grouping.record (Fin k)).Adj (RecRel.replace (α := fun _ => Bool)))
        (Curve.approx ε (ENNReal.ofReal δ)) (chainMech ε δ) ∧
    DP ((allGrouping k).Adj (RecRel.replace (α := fun _ => Bool)))
        (Curve.approx (k * ε)
          (ENNReal.ofReal δ * ∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε))))
        (chainMech ε δ) ∧
    ∀ (ε' : ℝ) (δ' : ℝ≥0∞), DP ((allGrouping k).Adj (RecRel.replace (α := fun _ => Bool)))
        (Curve.approx ε' δ') (chainMech ε δ) →
      ENNReal.ofReal δ * ∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε)) ≤ δ' := by
  have hdp := (chainMech_dp_iff hε hδ hk).2 hreg
  refine ⟨hdp, fun D D' _ => ?_, fun ε' δ' h => ?_⟩
  · -- `prop1_approx` with the cover by all `k` records
    have := prop1_approx (Grouping.record (Fin k)) RecRel.replace_isRefl hdp (List.finRange k)
      (D := D) (D' := D') (fun _ => trivial)
      (fun i _ => ⟨i, List.mem_finRange i, rfl⟩)
    rwa [List.length_finRange] at this
  · -- the pair "all false" and "all true" is adjacent for the one group
    have hadj : (allGrouping k).Adj (RecRel.replace (α := fun _ => Bool))
        (fun _ => false) (fun _ => true) :=
      ⟨(), fun _ => trivial, fun i hi => absurd rfl hi⟩
    have e0 : countTrue (fun _ : Fin k => false) = 0 := by simp [countTrue]
    have ek : countTrue (fun _ : Fin k => true) = k := by simp [countTrue]
    have := h hadj
    simp only [chainMech, e0, ek] at this
    exact ((approx_chain_tight hε hδ hk).2.2.2.2.2) ε' δ' this

/-- **The regime holds for small `δ`.** If `δ ((e^ε + 1) Σ_{i<k} e^{iε} + 1) ≤ 1` and
`0 ≤ δ`, then both hypotheses of `prop1_approx_tight` hold. -/
theorem chain_regime_of_small {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ}
    (h : δ * ((Real.exp ε + 1) * ∑ i ∈ Finset.range k, Real.exp (i * ε) + 1) ≤ 1) :
    δ * ∑ i ∈ Finset.range k, Real.exp (i * ε) ≤ 1 ∧
      ∀ i < k, (Real.exp ε ^ 2 - 1) * chainMass ε δ i ≤ (Real.exp ε - 1) * (1 - δ) := by
  set s := ∑ i ∈ Finset.range k, Real.exp (i * ε) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have he := Real.one_le_exp hε
  have hds : 0 ≤ δ * s := mul_nonneg hδ hs0
  refine ⟨by nlinarith, fun i hi => ?_⟩
  have hm : chainMass ε δ i ≤ δ * s := chainMass_mono hδ hi.le
  have hm0 := chainMass_nonneg (ε := ε) hδ i
  -- `(e^ε + 1) p i ≤ (e^ε + 1) δ s ≤ 1 - δ`, then multiply by `e^ε - 1 ≥ 0`
  have h1 : (Real.exp ε + 1) * chainMass ε δ i ≤ 1 - δ := by nlinarith
  have h2 : 0 ≤ Real.exp ε - 1 := by linarith
  have : (Real.exp ε ^ 2 - 1) * chainMass ε δ i =
      (Real.exp ε - 1) * ((Real.exp ε + 1) * chainMass ε δ i) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h1 h2

/-- **The regime is not empty.** For each `ε ≥ 0` and `k` there is `δ₀ > 0` such that
each `δ ∈ [0, δ₀]` satisfies both hypotheses of `prop1_approx_tight`. -/
theorem chain_regime_exists {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ →
      δ * ∑ i ∈ Finset.range k, Real.exp (i * ε) ≤ 1 ∧
        ∀ i < k, (Real.exp ε ^ 2 - 1) * chainMass ε δ i ≤ (Real.exp ε - 1) * (1 - δ) := by
  set c := (Real.exp ε + 1) * ∑ i ∈ Finset.range k, Real.exp (i * ε) + 1 with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ (Real.exp ε + 1) * ∑ i ∈ Finset.range k, Real.exp (i * ε) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  have hc0 : 0 < c := by linarith
  refine ⟨1 / c, by positivity, fun δ hδ hδ₀ => chain_regime_of_small hε hδ ?_⟩
  calc δ * c ≤ 1 / c * c := mul_le_mul_of_nonneg_right hδ₀ hc0.le
    _ = 1 := by field_simp

/-- For `k = 2`, `e^ε = 2` and `δ = 0.3`, the `δ` of `prop1_approx` is
`0.3 (1 + 2) = 0.9`. -/
theorem chain_two_delta :
    ENNReal.ofReal 0.3 * ∑ i ∈ Finset.range 2, ENNReal.ofReal (Real.exp (i * Real.log 2)) =
      ENNReal.ofReal 0.9 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp [Finset.sum_range_succ, Real.exp_log]
  norm_num

/-- An `(ε, δ)` bound between finite measures, read in `ℝ`. -/
private theorem approx_toReal {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) P Q) {S : Set Ω} (hS : MeasurableSet S) :
    (Q S).toReal ≤ Real.exp ε * (P S).toReal + δ := by
  have h1 := h hS
  rw [Curve.approx_apply] at h1
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos ε).le, ENNReal.toReal_ofReal hδ] at h2

/-- **Outside the regime, two-sided DP gives a better `δ`.** Take `k = 2`, `e^ε = 2`,
`δ = 0.3`. Here `prop1_approx` gives `δ = 0.9` (`chain_two_delta`), and one-sided
steps can need it (`approx_chain_tight`). But if the steps `P₀, P₁` and `P₁, P₂` of three
probability measures are `(ε, 0.3)`-close in both directions, then `P₀, P₂` are
`(2 ε, 0.8)`-close. These parameters are outside the regime of `prop1_approx_tight`. -/
theorem symm_chain_two_improves {Ω : Type*} [MeasurableSpace Ω] {P₀ P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₀₁ : SymIndist (Curve.approx (Real.log 2) (ENNReal.ofReal 0.3)) P₀ P₁)
    (h₁₂ : SymIndist (Curve.approx (Real.log 2) (ENNReal.ofReal 0.3)) P₁ P₂) :
    Indist (Curve.approx (2 * Real.log 2) (ENNReal.ofReal 0.8)) P₀ P₂ := by
  intro S hS
  have e1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have e2 : Real.exp (2 * Real.log 2) = 4 := by
    rw [mul_comm, Real.exp_mul, e1]; norm_num
  -- `P₁ S ≤ 2 P₀ S + 0.3` and `1 - P₁ S ≤ 2 (1 - P₂ S) + 0.3`
  have a := approx_toReal (by norm_num) h₀₁.1 hS
  have b := approx_toReal (by norm_num) h₁₂.2 hS.compl
  rw [prob_compl_eq_one_sub hS, prob_compl_eq_one_sub hS,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top] at b
  rw [e1] at a b
  have h0 : 0 ≤ (P₀ S).toReal := ENNReal.toReal_nonneg
  rw [Curve.approx_apply, e2, ← ENNReal.ofReal_toReal (measure_ne_top P₂ S),
    ← ENNReal.ofReal_toReal (measure_ne_top P₀ S), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  simp only [ENNReal.toReal_one] at b
  linarith

/-! ### Part B: the weighted cover -/

/-- `m` groupings of `m` records: grouping `j` has one group, which holds record `j`. -/
def singletonGroupings (m : ℕ) : MultiGrouping (Fin m) (Fin m) where
  U _ := Unit
  grouping j := ⟨fun i _ => i = j⟩

theorem singletonGroupings_adj {m : ℕ} {j : Fin m} {D D' : Fin m → Bool} :
    ((singletonGroupings m).grouping j).Adj (RecRel.replace (α := fun _ => Bool)) D D' ↔
      ∀ i, i ≠ j → D i = D' i :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(), fun _ => trivial, h⟩⟩

/-- The cover of all records by the group of each grouping. -/
def fullCover (m : ℕ) : List (singletonGroupings m).Group :=
  (List.finRange m).map fun j => ⟨j, ()⟩

private theorem fullCover_covers {m : ℕ} (i : Fin m) :
    ∃ g ∈ fullCover m, (singletonGroupings m).memGroup i g :=
  ⟨⟨i, ()⟩, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, rfl⟩

/-- The price of the full cover is the sum of all prices. -/
theorem fullCover_sum {m : ℕ} (c : Fin m → ℝ) :
    ((fullCover m).map fun g => c g.1).sum = ∑ j, c j := by
  rw [fullCover, List.map_map, Fin.sum_univ_def]
  rfl

/-- `1` for `true`, `0` for `false`. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The weighted sum `Σ_j μ j · bit_j` of the bits. -/
noncomputable def bitSum {m : ℕ} (μ : Fin m → ℝ) (D : Fin m → Bool) : ℝ :=
  ∑ j, μ j * bit (D j)

/-- The real Gaussian noise `N(0, 1)` as a `ShiftNoise`. -/
noncomputable def gaussNoise : ShiftNoise ℝ :=
  ShiftNoise.ofGDP (gaussianReal 0 (1 ^ 2)) ((1 : ℝ≥0) : ℝ) (by simp)
    (gaussianReal_isGDPNoise 1 one_ne_zero)

/-- The Gaussian mechanism `D ↦ N(Σ_j μ j · bit_j, 1)`. -/
noncomputable def coverGaussMech {m : ℕ} (μ : Fin m → ℝ) : (Fin m → Bool) → Measure ℝ :=
  gaussNoise.mech (bitSum μ)

theorem coverGaussMech_apply {m : ℕ} (μ : Fin m → ℝ) (D : Fin m → Bool) :
    coverGaussMech μ D = gaussianReal (bitSum μ D) 1 := by
  simp [coverGaussMech, gaussNoise, ShiftNoise.mech, ShiftNoise.ofGDP, gaussianReal_map_const_add]

private theorem bitSum_sub {m : ℕ} (μ : Fin m → ℝ) {j : Fin m} {D D' : Fin m → Bool}
    (h : ∀ i, i ≠ j → D i = D' i) :
    bitSum μ D - bitSum μ D' = μ j * (bit (D j) - bit (D' j)) := by
  rw [bitSum, bitSum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j (fun i _ hi => by rw [h i hi, sub_self]) (by simp)]
  ring

/-- The Gaussian cover mechanism is `μ j`-GDP for grouping `j`. -/
theorem coverGaussMech_dp {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) (j : Fin m) :
    DP (((singletonGroupings m).grouping j).Adj (RecRel.replace (α := fun _ => Bool)))
      (Curve.gdp (μ j)) (coverGaussMech μ) := by
  have h := gaussian_mechanism_gdp (gaussianReal 0 (1 ^ 2)) ((1 : ℝ≥0) : ℝ) (by simp)
    (gaussianReal_isGDPNoise 1 one_ne_zero)
    (Adj := ((singletonGroupings m).grouping j).Adj (RecRel.replace (α := fun _ => Bool)))
    (Δ := μ j) (f := bitSum μ) (fun D D' hadj => by
      rw [Real.dist_eq, bitSum_sub μ (singletonGroupings_adj.1 hadj), abs_mul,
        abs_of_nonneg (hμ j)]
      have : |bit (D j) - bit (D' j)| ≤ 1 := by
        cases D j <;> cases D' j <;> simp [bit]
      nlinarith [hμ j, abs_nonneg (bit (D j) - bit (D' j))])
  have e : μ j / ((1 : ℝ≥0) : ℝ) = μ j := by simp
  rw [e] at h
  exact h

private theorem bitSum_false {m : ℕ} (μ : Fin m → ℝ) : bitSum μ (fun _ => false) = 0 := by
  simp [bitSum, bit]

private theorem bitSum_true {m : ℕ} (μ : Fin m → ℝ) :
    bitSum μ (fun _ => true) = ∑ j, μ j := by
  simp [bitSum, bit]

/-- **Weighted cover, GDP: the sum of the prices is reached.** Let `μ j ≥ 0`. The
mechanism `N(Σ_j μ j · bit_j, 1)` is `μ j`-GDP for grouping `j` (replace adjacency), for
each `j`. Between "all bits false" and "all bits true" (only the cover by all `m` groups
covers this pair) it is `μ'`-GDP close if and only if `Σ_j μ j ≤ μ'`. So the bound of
`cor_weighted_cover_gdp` cannot be made smaller. -/
theorem cover_gdp_tight {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    (∀ j, DP (((singletonGroupings m).grouping j).Adj (RecRel.replace (α := fun _ => Bool)))
      (Curve.gdp (μ j)) (coverGaussMech μ)) ∧
    ∀ μ' : ℝ, Indist (Curve.gdp μ') (coverGaussMech μ fun _ => false)
        (coverGaussMech μ fun _ => true) ↔ ∑ j, μ j ≤ μ' := by
  refine ⟨coverGaussMech_dp hμ, fun μ' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [coverGaussMech_apply, coverGaussMech_apply, bitSum_false, bitSum_true] at h
    have := gaussianReal_gdp_lower one_ne_zero h
    rwa [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => hμ j)] at this
  · have := cor_weighted_cover_gdp (singletonGroupings m) RecRel.replace_isRefl
      (coverGaussMech_dp hμ) (fullCover m) (D := fun _ => false) (D' := fun _ => true)
      (fun _ => trivial) (fun i _ => fullCover_covers i)
    rw [fullCover_sum] at this
    exact this.mono (Curve.gdp_mono h)

/-- Independent randomized responses: bit `j` goes through `rr (ε j)`. -/
noncomputable def rrProd {m : ℕ} (ε : Fin m → ℝ) (D : Fin m → Bool) :
    Measure (Fin m → Bool) :=
  Measure.pi fun j => rr (ε j) (D j)

theorem rrProd_singleton {m : ℕ} (ε : Fin m → ℝ) (D a : Fin m → Bool) :
    rrProd ε D {a} = ∏ i, rr (ε i) (D i) {a i} := by
  simp [rrProd]

/-- The randomized-response cover mechanism is `ε j`-pure DP for grouping `j`. -/
theorem rrProd_dp {m : ℕ} {ε : Fin m → ℝ} (hε : ∀ j, 0 ≤ ε j) (j : Fin m) :
    DP (((singletonGroupings m).grouping j).Adj (RecRel.replace (α := fun _ => Bool)))
      (Curve.pureDP (ε j)) (rrProd ε) := by
  intro D D' hadj
  have h := singletonGroupings_adj.1 hadj
  apply indist_pureDP_of_singleton
  intro a
  have e : ENNReal.ofReal (Real.exp (ε j)) =
      ∏ i, (if i = j then ENNReal.ofReal (Real.exp (ε j)) else 1) := by
    rw [Finset.prod_ite_eq']; simp
  rw [rrProd_singleton, rrProd_singleton, e, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  by_cases hi : i = j
  · subst hi
    simpa using (rr_indist (hε i) (D i) (D' i)).pureDP_singleton (a i)
  · simp [hi, h i hi]

/-- **Weighted cover, pure DP: the sum of the prices is reached.** Let `ε j ≥ 0`. The
mechanism that sends bit `j` through `rr (ε j)` (independently) is `ε j`-DP for
grouping `j` (replace adjacency), for each `j`. Between "all bits false" and "all bits
true" it is `ε'`-pure DP close if and only if `Σ_j ε j ≤ ε'`. So the bound of
`cor_weighted_cover_pure` cannot be made smaller. -/
theorem cover_pure_tight {m : ℕ} {ε : Fin m → ℝ} (hε : ∀ j, 0 ≤ ε j) :
    (∀ j, DP (((singletonGroupings m).grouping j).Adj (RecRel.replace (α := fun _ => Bool)))
      (Curve.pureDP (ε j)) (rrProd ε)) ∧
    ∀ ε' : ℝ, Indist (Curve.pureDP ε') (rrProd ε fun _ => false)
        (rrProd ε fun _ => true) ↔ ∑ j, ε j ≤ ε' := by
  refine ⟨rrProd_dp hε, fun ε' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- the singleton "all true"
    have hb := h.pureDP_singleton (fun _ => true)
    rw [rrProd_singleton, rrProd_singleton] at hb
    have key : ∀ i, rr (ε i) true {true} =
        ENNReal.ofReal (Real.exp (ε i)) * rr (ε i) false {true} := by
      intro i
      simp only [rr_singleton, Bool.true_eq_false, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_one_div]
    simp only [key] at hb
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum] at hb
    have hR0 : ∏ i, rr (ε i) false {true} ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [rr_singleton]
      simp only [Bool.true_eq_false, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have hRt : ∏ i, rr (ε i) false {true} ≠ ⊤ :=
      ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    have := (ENNReal.mul_le_mul_iff_left hR0 hRt).1 hb
    rwa [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at this
  · have := cor_weighted_cover_pure (singletonGroupings m) RecRel.replace_isRefl
      (rrProd_dp hε) (fullCover m) (D := fun _ => false) (D' := fun _ => true)
      (fun _ => trivial) (fun i _ => fullCover_covers i)
    rw [fullCover_sum] at this
    exact this.mono (Curve.approx_mono h le_rfl)

/-- The sum of `n` equal prices `min μ₁ (μ₂ / n)` is `min (n μ₁) μ₂`. -/
private theorem sum_topic_price {n : ℕ} (hn : 0 < n) (μ₁ μ₂ : ℝ) :
    ∑ _j : Fin n, min μ₁ (μ₂ / n) = min (n * μ₁) μ₂ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_min_of_nonneg _ _ hn'.le, mul_div_cancel₀ _ hn'.ne']

/-- **Mutual reinforcement: the bound `min (n μ₁) μ₂` of `topic_guarantee_min` is
reached.** A topic of `n ≥ 1` records, one record for each user (`Grouping.record`), and
one topic group with all records (`allGrouping n`). Let `μ₁, μ₂ ≥ 0`. The mechanism
`N(min μ₁ (μ₂ / n) · Σ_j bit_j, 1)` is `μ₁`-GDP for the users and `μ₂`-GDP for the topic
(replace adjacency). Between "all bits false" and "all bits true" (the whole topic
changes) it is `μ'`-GDP close if and only if `min (n μ₁) μ₂ ≤ μ'`. -/
theorem topic_guarantee_min_tight {n : ℕ} (hn : 0 < n) {μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁)
    (h₂ : 0 ≤ μ₂) :
    DP ((Grouping.record (Fin n)).Adj (RecRel.replace (α := fun _ => Bool))) (Curve.gdp μ₁)
        (coverGaussMech fun _ : Fin n => min μ₁ (μ₂ / n)) ∧
    DP ((allGrouping n).Adj (RecRel.replace (α := fun _ => Bool))) (Curve.gdp μ₂)
        (coverGaussMech fun _ : Fin n => min μ₁ (μ₂ / n)) ∧
    ∀ μ' : ℝ, Indist (Curve.gdp μ') (coverGaussMech (fun _ : Fin n => min μ₁ (μ₂ / n))
        fun _ => false) (coverGaussMech (fun _ : Fin n => min μ₁ (μ₂ / n)) fun _ => true) ↔
      min (n * μ₁) μ₂ ≤ μ' := by
  have hlam : 0 ≤ min μ₁ (μ₂ / n) := le_min h₁ (div_nonneg h₂ (Nat.cast_nonneg n))
  have hdp := coverGaussMech_dp (m := n) (μ := fun _ => min μ₁ (μ₂ / n)) fun _ => hlam
  refine ⟨fun D D' ⟨u, _, hout⟩ => ?_, fun D D' _ => ?_, fun μ' => ?_⟩
  · -- a user change is a change of the one-record group of the user
    exact (hdp u (singletonGroupings_adj.2 fun i hi => hout i hi)).mono
      (Curve.gdp_mono (min_le_left _ _))
  · -- the cover of the topic by all `n` users
    have := cor_weighted_cover_gdp (singletonGroupings n) RecRel.replace_isRefl hdp
      (fullCover n) (D := D) (D' := D') (fun _ => trivial) (fun i _ => fullCover_covers i)
    rw [fullCover_sum (fun _ => min μ₁ (μ₂ / n)), sum_topic_price hn] at this
    exact this.mono (Curve.gdp_mono (min_le_right _ _))
  · rw [← sum_topic_price hn]
    exact (cover_gdp_tight fun _ => hlam).2 μ'

end DPLean.Paper
