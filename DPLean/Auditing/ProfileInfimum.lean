import DPLean.Auditing.PrintedBound
import DPLean.Core.GaussianProfile
import DPLean.Core.NormalCDF

/-!
# The one-run privacy audit for a whole privacy profile

**The setting.** The model is the model of `DPLean.Auditing.OneRun`. There are `m` canaries with uniform independent secrets. The
neighbouring relation is the replacement of one secret. The auditor sees the output, makes at most `r` guesses, and `W` is the
number of correct guesses. For one pair with `ε, δ ≥ 0`, `K ≥ 2` and `1 ≤ v ≤ r ≤ m`, the exact maximum of `P[W ≥ v]` is
`min {1, auditBound m r K v ε δ}` (`oneRun_audit_upper`, `oneRun_audit_attained`). Here the mechanism has a whole curve of budgets:
it is `(ε, δ(ε))`-DP for each `ε` in a nonempty set `S ⊆ [0, ∞)` (`ProfileSecretDP`). An example is a Gaussian mechanism.
`profileBound` is the infimum over `ε ∈ S` of these one-pair values. `auditPowers` is the set of the values `P[W ≥ v]` of all
mechanisms that satisfy all the budgets and all auditors, for binary secrets.

**A word on "profile".** In this file a profile `δ(ε)` is a curve of upper budgets. A mechanism that satisfies the budgets can have a
smaller least `δ` at some `ε`. (In `PowerCeiling.lean` the definition `profile` is the least `δ`.)

**The results.**

* *The finite theorem.* `profile_audit_upper`: `P[W ≥ v] ≤ profileBound` for all `1 ≤ v ≤ r ≤ m` and each nonempty `S`. It needs no
  continuity and no monotonicity of the profile. For a fixed threshold `v` each budget bounds the probability of the same event. So
  the auditor can use the infimum over `ε` without a correction for multiple tests.
* *The infimum is not the exact maximum.* `profileBound_not_exact`: for binary secrets, `S = [0, ∞)`, `m = r = 2`, `v = 1` and the
  profile `δ(ε) = max {0, 3 - e^ε} / 8`, the exact maximum over all mechanisms and auditors is `29/32`. The mechanism `halfMech` attains it.
  The infimum bound is `15/16`, which is larger by `1/32`.
* *A counterexample to a limit claim.* An unpublished research note of this project claimed the following. If `r/m → ρ > 0` and
  `v/r → c` with `1/2 < c < 1`, then for each continuous profile the exact maximum and the infimum bound tend to
  `V = min {1, inf_{1 ≤ E < c/(1-c)} δ(log E) / (ρ (c - E (1 - c)))}` (`claimedLimit`). **This was a claim of our own research note.
  It is not a claim of a published paper.** `claimedLimit_fails` refutes it, for each `c` with `1/2 < c < 1`. The profile is the
  profile of randomized response with accuracy `c`, `δ(ε) = max {0, c - e^ε (1 - c)}`, with `r = m` and `v = ⌈c m⌉`. The exact
  maximum is attained and is equal to the infimum bound for each `m ≥ 1`. Both tend to `1/2`, but `V = 1`. So in this example the
  formula of the note fails, not the infimum bound.
* *The corrected limit for `r = m`.* `profile_limit_of_pos`: for binary secrets, `r = m` and `v/m → c` with `1/2 < c < 1`, the limit
  claim is true if the profile is also positive at the critical point `ε = log (c / (1 - c))`. The profile must be nonnegative and
  nonincreasing on `[0, ∞)`, and continuous at that point. The infimum bound and the supremum of `P[W ≥ v]` both tend to `V`.
* *Gaussian numbers.* `gauss_profileBound_two`: for binary secrets, `S = [0, ∞)`, `μ = 1`, `m = r = 2`, `v = 2`, the infimum bound is
  at most `11/20`. It is smaller than the bound at each fixed `ε ≥ log 3` by at least `1/80`, and smaller than the bound at `ε = 2` by
  more than `1/5`. (Inside the proof these two bounds are at least `9/16` and `49/64`.) `gdp_two_power_le`: for each `1`-GDP mechanism
  the probability of two correct guesses is at most `11/20`.

**The proof.** The finite theorem applies `oneRun_audit_upper` at each `ε`. For the counterexample, each pure `ε₀`-DP mechanism with
`e^ε₀ = c / (1 - c)` satisfies the budgets `max {0, c - e^ε (1 - c)}` of randomized response for all `ε ≥ 0` (a convex combination of
the DP inequalities for an event and for its complement). Conversely, the budget at `ε₀` is zero. So the exact maximum is the tail
`P[Bin(m, c) ≥ ⌈c m⌉]`. The central limit theorem of Mathlib gives `1/2`.
For two canaries, the profile at `ε = log 3` and at `ε = 0` gives two linear inequalities for the law of `W`. Together they are
stronger than each single bound. For the corrected limit, the upper side uses a fixed `ε`, Chebyshev's inequality and a geometric
series. The lower side is a mixture of randomized response with an accuracy `c' > c` and of an output without guesses. The positive
profile at the critical point leaves room for `c' > c`.

**Limits.** The threshold `v` is fixed before the audit. The mechanisms are mathematical mechanisms on secret bits. They are not
training algorithms. The limit theorem here has only `r = m`, and it is about the supremum of the attainable values. For finite `m` and
nonnegative budgets on `[0, ∞)` the maximum is attained. This follows from `audit_curve_tail_isGreatest` in `TradeoffAuditExact.lean`,
not from this file. The following results are proved on paper in the referee report `reviews/codex_scan8_audit_check.md`, and they are
**not formalised**. They assume binary secrets, `m → ∞`, `r/m → ρ > 0`, `v/r → c` with `1/2 < c < 1`, and a continuous, nonnegative,
nonincreasing profile on `[0, ∞)`. Here `V` is `claimedLimit ρ c δ`, with the factor `ρ` in the denominator:

* Section 4.3: the general limit, if the profile is positive at the critical point;
* Section 4.4: if the profile is zero at the critical point, then the exact maximum minus `V · P[Bin(r, c) ≥ v]` tends to `0`;
* Section 4.5: for the profile `max {0, 3 - e^ε} / 8`, `r = m` and `v = 3m/4` (`m` a multiple of `4`), the exact maximum tends to
  `1/4`, and the lower limit of the infimum bound is larger than `1/4`. So the infimum bound can be not exact also in the limit;
* Section 4.6: each Gaussian profile with `μ > 0` is positive at each finite `ε`, so it satisfies the positivity condition.

**Earlier work.** The verdicts are from the referee report (cutoff 24 December 2026). The one-run audit is from Steinke, Nasr and
Jagielski (arXiv 2305.08846). Mahloujifar, Melis and Chaudhuri (arXiv 2410.22235v1, Section 2) discuss audits at the single points
`(ε, δ)` of a privacy curve. They call the procedure that rejects if any one of these audits fails a naive approach. The finite infimum
here is for one fixed event `W ≥ v`. It *follows easily* from `oneRun_audit_upper`. For the counterexample to the limit claim and for the
corrected limit the verdict is *not found*: we did not find an earlier source. Among the sources that the report examined, the closest
ones are arXiv 2410.22235 (for the counterexample) and arXiv 2503.07199 (for the corrected limit).
-/

open MeasureTheory Finset ProbabilityTheory Filter
open scoped ENNReal Topology

namespace DPLean

/-! ### The binomial law -/

private lemma bp_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (r j : ℕ) : 0 ≤ binPoint r p j := by
  have : 0 ≤ 1 - p := by linarith
  unfold binPoint; positivity

private lemma bp_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r j : ℕ} (hj : j ≤ r) : 0 < binPoint r p j := by
  have : 0 < 1 - p := by linarith
  have := Nat.choose_pos hj
  unfold binPoint; positivity

private lemma bp_sum (r : ℕ) (p : ℝ) : ∑ j ∈ range (r + 1), binPoint r p j = 1 := by
  have := add_pow p (1 - p) r
  rw [show p + (1 - p) = 1 by ring, one_pow] at this
  rw [this]
  exact sum_congr rfl fun j _ => by unfold binPoint; ring

private lemma bt_eq (r : ℕ) (p : ℝ) (v : ℕ) :
    binTail r p v = ∑ j ∈ range (r + 1), if v ≤ j then binPoint r p j else 0 := by
  rw [binTail, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j; simp only [mem_Icc, mem_filter, mem_range]; omega

private lemma bt_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (r v : ℕ) : 0 ≤ binTail r p v :=
  sum_nonneg fun _ _ => bp_nonneg hp hp1 _ _

private lemma bt_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (r v : ℕ) : binTail r p v ≤ 1 := by
  rw [bt_eq, ← bp_sum r p]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact bp_nonneg hp hp1 _ _

/-! ### The central limit theorem at the mean -/

/-- The law of `n` standardized coins. -/
private noncomputable def coinLaw (p : ℝ) (n : ℕ) : Measure ℝ :=
  ∑ k ∈ range (n + 1), ENNReal.ofReal (binPoint n p k) •
    Measure.dirac ((√(n : ℝ))⁻¹ * ((k * (1 - p) - (n - k) * p) / √(p * (1 - p))))

private lemma coinLaw_prob {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    IsProbabilityMeasure (coinLaw p n) := by
  constructor
  rw [coinLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => bp_nonneg hp.le hp1.le _ _, bp_sum, ENNReal.ofReal_one]

private lemma coinLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) (f : ℝ → F) :
    ∫ x, f x ∂(coinLaw p n) = ∑ k ∈ range (n + 1), binPoint n p k •
      f ((√(n : ℝ))⁻¹ * ((k * (1 - p) - (n - k) * p) / √(p * (1 - p)))) := by
  rw [coinLaw, integral_finsetSum_measure]
  · refine sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (bp_nonneg hp.le hp1.le _ _)]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by simp)

private lemma coinLaw_charFun {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) (t : ℝ) :
    charFun (coinLaw p n) t = (charFun (coinLaw p 1) ((√(n : ℝ))⁻¹ * t)) ^ n := by
  rw [charFun_apply_real, charFun_apply_real, coinLaw_integral hp hp1, coinLaw_integral hp hp1]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  rw [add_comm (binPoint 1 p 0 • _), ← sum_range_succ, add_pow]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  simp only [binPoint, Complex.real_smul, mul_pow, ← Complex.exp_nat_mul]
  rw [show ∀ a b c d e : ℂ, a * b * (c * d) * e = (e * a * c) * (b * d) by intros; ring, ← Complex.exp_add]
  congr 1
  · push_cast; simp
  · congr 1
    push_cast [Nat.cast_sub hkn]
    simp
    ring

private lemma binTail_ceil_tendsto {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => binTail n p ⌈p * n⌉₊) atTop (𝓝 (1 / 2)) := by
  have hq : 0 < 1 - p := by linarith
  have hs : 0 < √(p * (1 - p)) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (by positivity)
  have hP := coinLaw_prob hp hp1
  have h0 : ∫ x, id x ∂(coinLaw p 1) = 0 := by
    rw [coinLaw_integral hp hp1]
    simp [sum_range_succ, binPoint]; field_simp; ring
  have h1 : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂(coinLaw p 1) = 1 := by
    rw [coinLaw_integral hp hp1]
    simp [sum_range_succ, binPoint]
    field_simp
    rw [hs2]; ring
  have hlim : Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨coinLaw p n, hP n⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    have h := tendsto_charFun_inv_sqrt_mul_pow (P := coinLaw p 1) (X := id) aemeasurable_id h0 h1 t
    simp only [Measure.map_id] at h
    have e : (fun n : ℕ => charFun (coinLaw p n) t) = fun n : ℕ => (charFun (coinLaw p 1) ((√(n : ℝ))⁻¹ * t)) ^ n :=
      funext fun n => coinLaw_charFun hp hp1 n t
    change Tendsto (fun n : ℕ => charFun (coinLaw p n) t) atTop (𝓝 (charFun (gaussianReal 0 1) t))
    rw [e, charFun_gaussianReal]
    simpa [neg_div] using h
  have hnull := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
    (E := Set.Ici 0) (by simp)
  have hhalf : (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
    have e1 : gaussianReal 0 1 (Set.Ici 0) = Curve.stdNormalCDF 0 := by
      have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
        rw [gaussianReal_map_neg, neg_zero]
      rw [← hmap, Measure.map_apply measurable_neg measurableSet_Ici, Curve.stdNormalCDF]
      congr 1; ext x; simp
    have e2 := Curve.stdNormalCDF_neg 0
    rw [neg_zero] at e2
    have e3 := congrArg ENNReal.toReal e2
    rw [ENNReal.toReal_sub_of_le (Curve.stdNormalCDF_le_one 0) ENNReal.one_ne_top, ENNReal.toReal_one] at e3
    rw [measureReal_def, e1]; linarith
  have key' := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Ici 0))).comp key
  change Tendsto _ _ (𝓝 ((gaussianReal 0 1).real (Set.Ici 0))) at key'
  rw [hhalf] at key'
  refine key'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn := Real.sqrt_pos.2 hn'
  simp only [Function.comp, ProbabilityMeasure.coe_mk]
  rw [coinLaw, Measure.finsetSum_apply, ENNReal.toReal_sum (fun k _ => by
    rw [Measure.smul_apply]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), bt_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply]
  have : ((√(n : ℝ))⁻¹ * ((k * (1 - p) - (n - k) * p) / √(p * (1 - p))) ∈ Set.Ici (0 : ℝ)) ↔ ⌈p * n⌉₊ ≤ k := by
    rw [Set.mem_Ici, Nat.ceil_le, mul_nonneg_iff_of_pos_left (by positivity), le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  by_cases h : ⌈p * n⌉₊ ≤ k
  · simp [this.2 h, h, bp_nonneg hp.le hp1.le]
  · simp [mt this.1 h, h]

/-! ### Chebyshev -/

private lemma bp_var (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (n * p - k) ^ 2 * binPoint n p k = n * p * (1 - p) := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ n)
  simp only [nsmul_eq_mul, bernsteinPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_one] at h
  rw [← h]
  exact sum_congr rfl fun k _ => by unfold binPoint; ring

private lemma cheb {p a : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) {n : ℕ} (hn : 0 < n) (T : ℕ → Prop)
    [DecidablePred T] (hT : ∀ k, T k → (a * n) ^ 2 ≤ (n * p - k) ^ 2) :
    (∑ k ∈ range (n + 1), if T k then binPoint n p k else 0) ≤ 1 / (a ^ 2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  have h : (∑ k ∈ range (n + 1), if T k then binPoint n p k else 0) * (a * n) ^ 2 ≤ n * p * (1 - p) := by
    rw [← bp_var, sum_mul]
    refine sum_le_sum fun k _ => ?_
    have hb := bp_nonneg hp hp1 n k
    split_ifs with h
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hT k h) hb
    · rw [zero_mul]; positivity
  have h2 : p * (1 - p) ≤ 1 := by nlinarith
  refine le_of_mul_le_mul_right ?_ hn'
  calc _ = (∑ k ∈ range (n + 1), if T k then binPoint n p k else 0) * (a * n) ^ 2 := by ring
    _ ≤ n * p * (1 - p) := h
    _ ≤ 1 * n := by nlinarith

private lemma bt_small {p a : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) {n v : ℕ} (hn : 0 < n)
    (hv : (p + a) * n ≤ v) : binTail n p v ≤ 1 / (a ^ 2 * n) := by
  rw [bt_eq]
  refine cheb hp hp1 ha hn _ fun k hk => ?_
  have : (v : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 ≤ a * n := by positivity
  nlinarith

private lemma bt_large {p a : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) {n v : ℕ} (hn : 0 < n)
    (hv : (v : ℝ) ≤ (p - a) * n) : 1 - 1 / (a ^ 2 * n) ≤ binTail n p v := by
  have h := cheb hp hp1 ha hn (fun k => ¬ v ≤ k) fun k hk => by
    have : (k : ℝ) ≤ v := by exact_mod_cast (not_le.1 hk).le
    have : 0 ≤ a * n := by positivity
    nlinarith
  have h2 : (∑ k ∈ range (n + 1), if ¬ v ≤ k then binPoint n p k else 0) + binTail n p v = 1 := by
    rw [bt_eq, ← sum_add_distrib, ← bp_sum n p]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp_all
  linarith

/-- The tail is at most a geometric series. -/
private lemma bt_geom {E q : ℝ} (hE : 0 < E) (hq0 : 0 ≤ q) {n v : ℕ} (hv : v ≤ n)
    (hq : E * (n - v) ≤ q * (v + 1)) :
    (1 - q) * binTail n (E / (E + 1)) v ≤ binPoint n (E / (E + 1)) v := by
  have hp : 0 < E / (E + 1) := by positivity
  have hp1 : E / (E + 1) < 1 := by rw [div_lt_one] <;> linarith
  set p := E / (E + 1) with hpd
  have hodds : p = E * (1 - p) := by rw [hpd]; field_simp; ring
  have step : ∀ j ∈ Icc v n, binPoint n p (j + 1) ≤ q * binPoint n p j := by
    intro j hj
    obtain ⟨hvj, hjn⟩ := mem_Icc.1 hj
    rcases hjn.eq_or_lt with rfl | hlt
    · have := bp_nonneg hp.le hp1.le j j
      simp only [binPoint, Nat.choose_succ_self, Nat.cast_zero, zero_mul]
      exact mul_nonneg hq0 this
    have hc : ((n.choose (j + 1) : ℕ) : ℝ) * (j + 1) = n.choose j * (n - j) := by
      have := Nat.choose_succ_right_eq n j
      rw [← Nat.cast_sub hjn]; exact_mod_cast this
    have hr : ((j : ℝ) + 1) * binPoint n p (j + 1) = E * (n - j) * binPoint n p j := by
      unfold binPoint
      obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
      rw [show j + 1 + d - (j + 1) = d by omega, show j + 1 + d - j = d + 1 by omega]
      calc _ = (((j + 1 + d).choose (j + 1) : ℕ) * ((j : ℝ) + 1)) * (p ^ j * p * (1 - p) ^ d) := by ring
        _ = _ := by rw [hc]; nth_rw 2 [hodds]; ring
    have hvj' : (v : ℝ) ≤ j := by exact_mod_cast hvj
    have hb := bp_nonneg hp.le hp1.le n j
    have h3 : E * (n - j) ≤ q * (j + 1) := by nlinarith
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < j + 1 by positivity)
    rw [hr]; nlinarith
  have hshift : binTail n p v = binPoint n p v + ∑ j ∈ Icc v n, binPoint n p (j + 1) := by
    have h1 : ∑ j ∈ Icc v n, binPoint n p (j + 1) = ∑ j ∈ Ico (v + 1) (n + 1 + 1), binPoint n p j :=
      sum_Ico_add' (fun i => binPoint n p i) v (n + 1) 1
    have h2 : binPoint n p (n + 1) = 0 := by simp [binPoint]
    rw [h1, sum_Ico_succ_top (by omega), h2, add_zero, binTail]
    exact (add_sum_Ioo_eq_sum_Ico (f := fun i => binPoint n p i) (by omega)).symm
  have := sum_le_sum step
  rw [← mul_sum] at this
  change _ ≤ q * binTail n p v at this
  linarith

/-! ### The infimum of the exact bounds over a privacy profile -/

/-- The privacy guarantee for a curve of budgets: `(ε, δ ε)`-DP for the replacement of one secret, for each `ε ∈ S`. The number `δ ε`
is an upper budget. It does not have to be the least possible value. -/
def ProfileSecretDP {ι κ Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] (S : Set ℝ) (δ : ℝ → ℝ)
    (M : (ι → κ) → Measure Ω) : Prop := ∀ ε ∈ S, SecretDP ε (δ ε) M

/-- The infimum over `ε ∈ S` of the one-pair bounds `min {1, auditBound m r K v ε (δ ε)}`. For `ε, δ ε ≥ 0` each of them is the exact
maximum for its pair. The set `S` must be nonempty: for the empty set the value in Lean is `0`, which is not a bound. -/
noncomputable def profileBound (m r K v : ℕ) (S : Set ℝ) (δ : ℝ → ℝ) : ℝ :=
  ⨅ ε : S, min 1 (auditBound m r K v ε (δ ε))

private lemma auditPower_le_one {ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (G : Ω → ι → Option κ) (v : ℕ) :
    auditPower M G v ≤ 1 := by
  unfold auditPower
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc _ ≤ ∑ _u : ι → κ, (1 : ℝ) := sum_le_sum fun u _ => measureReal_le_one
    _ = _ := by simp

/-- **The finite theorem.** Let the mechanism be `(ε, δ ε)`-DP for each `ε` in a nonempty set `S`. Let the auditor make at most `r`
guesses, and `1 ≤ v ≤ r ≤ m`. Then the probability of at least `v` correct guesses is at most the infimum over `ε ∈ S` of the
bounds for one pair. The profile `δ` can be any function: it does not have to be continuous or monotone. -/
theorem profile_audit_upper {ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    {S : Set ℝ} (hS : S.Nonempty) {δ : ℝ → ℝ} (hκ : 2 ≤ Fintype.card κ)
    (M : (ι → κ) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : ProfileSecretDP S δ M)
    (G : Ω → ι → Option κ) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r v : ℕ}
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hrm : r ≤ Fintype.card ι) (hv : 1 ≤ v) (hvr : v ≤ r) :
    auditPower M G v ≤ profileBound (Fintype.card ι) r (Fintype.card κ) v S δ := by
  have := hS.to_subtype
  exact le_ciInf fun ε => le_min (auditPower_le_one M G v)
    (oneRun_audit_upper hκ M (hM ε ε.2) G hG hr hrm hv hvr)

private lemma gp_eq (ε : ℝ) : guessProb ε 2 = Real.exp ε / (Real.exp ε + 1) := by
  unfold guessProb; push_cast; congr 1; ring

private lemma gp_mem (ε : ℝ) : 0 < guessProb ε 2 ∧ guessProb ε 2 < 1 := by
  have := Real.exp_pos ε
  rw [gp_eq]
  exact ⟨by positivity, by rw [div_lt_one] <;> linarith⟩

private lemma tail_le_auditBound {ε δ : ℝ} (hδ : 0 ≤ δ) (m r v : ℕ) :
    binTail r (guessProb ε 2) v ≤ auditBound m r 2 v ε δ := by
  obtain ⟨h0, h1⟩ := gp_mem ε
  have hb := bt_nonneg h0.le h1.le r v
  have hb1 := bt_le_one h0.le h1.le r v
  have hp := bp_nonneg h0.le h1.le r v
  have : 0 ≤ 1 - binTail r (guessProb ε 2) v := by linarith
  unfold auditBound
  exact le_add_of_nonneg_right (by positivity)

private lemma profileBound_bdd {S : Set ℝ} {δ : ℝ → ℝ} (hδ : ∀ ε ∈ S, 0 ≤ δ ε) (m r v : ℕ) :
    BddBelow (Set.range fun ε : S => min 1 (auditBound m r 2 v ε (δ ε))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ε, rfl⟩
  obtain ⟨h0, h1⟩ := gp_mem ε
  exact le_min zero_le_one ((bt_nonneg h0.le h1.le r v).trans (tail_le_auditBound (hδ ε ε.2) m r v))

/-- For binary secrets the infimum is at most the capped bound at each one `ε ∈ S`. -/
theorem profileBound_le {S : Set ℝ} {δ : ℝ → ℝ} (hδ : ∀ ε ∈ S, 0 ≤ δ ε) (m r v : ℕ) {ε : ℝ} (hε : ε ∈ S) :
    profileBound m r 2 v S δ ≤ min 1 (auditBound m r 2 v ε (δ ε)) :=
  ciInf_le (profileBound_bdd hδ m r v) ⟨ε, hε⟩

/-- The values `P[W ≥ v]` of all audits of `m` secret bits with at most `r` guesses, for all mechanisms with the profile `δ` on `S`
and all measurable auditors. The output space is any measurable space in `Type`. -/
def auditPowers (m r v : ℕ) (S : Set ℝ) (δ : ℝ → ℝ) : Set ℝ :=
  {x | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (M : (Fin m → Bool) → Measure Ω) (G : Ω → Fin m → Option Bool),
    (∀ u, IsProbabilityMeasure (M u)) ∧ ProfileSecretDP S δ M ∧ (∀ g, MeasurableSet (G ⁻¹' {g})) ∧
      (∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) ∧ x = auditPower M G v}

/-- The finite theorem for the set of all audits. -/
theorem auditPowers_le {m r v : ℕ} {S : Set ℝ} (hS : S.Nonempty) {δ : ℝ → ℝ} (hrm : r ≤ m) (hv : 1 ≤ v) (hvr : v ≤ r)
    {x : ℝ} (hx : x ∈ auditPowers m r v S δ) : x ≤ profileBound m r 2 v S δ := by
  obtain ⟨Ω, _, M, G, hM, hDP, hG, hr, rfl⟩ := hx
  simpa using profile_audit_upper hS (by simp) M hDP G hG hr (by simpa using hrm) hv hvr

/-! ### The counterexample to the limit claim of the research note -/

/-- The privacy profile of randomized response with accuracy `c`: `δ(ε) = max {0, c - e^ε (1 - c)}`. -/
noncomputable def rrAuditProfile (c ε : ℝ) : ℝ := max 0 (c - Real.exp ε * (1 - c))

/-- The limit that the research note of this project claimed, for `r/m → ρ` and `v/r → c`:
`V = min {1, inf_{1 ≤ E < c/(1-c)} δ(log E) / (ρ (c - E (1 - c)))}`. -/
noncomputable def claimedLimit (ρ c : ℝ) (δ : ℝ → ℝ) : ℝ :=
  min 1 (⨅ E : Set.Ico (1 : ℝ) (c / (1 - c)), δ (Real.log E) / (ρ * (c - E * (1 - c))))

theorem rrAuditProfile_continuous (c : ℝ) : Continuous (rrAuditProfile c) := by unfold rrAuditProfile; fun_prop

theorem rrAuditProfile_nonneg (c ε : ℝ) : 0 ≤ rrAuditProfile c ε := le_max_left _ _

theorem rrAuditProfile_antitone {c : ℝ} (hc : c ≤ 1) : Antitone (rrAuditProfile c) := by
  intro a b hab
  have := Real.exp_le_exp.2 hab
  unfold rrAuditProfile
  gcongr

/-- The budget of randomized response with accuracy `c`. -/
private lemma gp_log {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : guessProb (Real.log (c / (1 - c))) 2 = c := by
  have h1 : 0 < 1 - c := by linarith
  rw [gp_eq, Real.exp_log (by positivity)]
  field_simp; ring

/-- Pure DP at the parameter of randomized response implies all the budgets of randomized response, for each `ε ≥ 0`. -/
private lemma pure_profile {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] {c : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c < 1)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hM : SecretDP (Real.log (c / (1 - c))) 0 M) : ProfileSecretDP (Set.Ici 0) (rrAuditProfile c) M := by
  intro ε hε u i a A hA
  have h1 : 0 < 1 - c := by linarith
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have e1 := hM u i a A hA
  have e2 := hM (Function.update u i a) i (u i) Aᶜ hA.compl
  rw [Function.update_idem, Function.update_eq_self, probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at e2
  rw [Real.exp_log (by positivity), add_zero, div_mul_eq_mul_div, le_div_iff₀ h1] at e1 e2
  set x := (M u).real A
  set y := (M (Function.update u i a)).real A
  have hy : 0 ≤ y := measureReal_nonneg
  have hx1 : x ≤ 1 := measureReal_le_one
  set E := Real.exp ε
  rcases le_total (E * (1 - c)) c with h | h
  · refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
    -- a convex combination of the two inequalities
    rcases hc.eq_or_lt with rfl | hc'
    · nlinarith
    · have hd : 0 < 2 * c - 1 := by linarith
      have h3 : 0 ≤ E * c - (1 - c) := by nlinarith
      refine le_of_mul_le_mul_left ?_ (mul_pos hd h1)
      nlinarith [mul_le_mul_of_nonneg_left e1 h3, mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 h)]
  · refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
    rw [add_zero]
    refine le_of_mul_le_mul_right ?_ h1
    nlinarith

/-- For the profile of randomized response, `1/2 ≤ c < 1`, the infimum bound is the binomial tail, and it is attained. -/
theorem rr_isGreatest {c : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c < 1) {m r v : ℕ} (hrm : r ≤ m) (hv : 1 ≤ v) (hvr : v ≤ r) :
    profileBound m r 2 v (Set.Ici 0) (rrAuditProfile c) = binTail r c v ∧
      IsGreatest (auditPowers m r v (Set.Ici 0) (rrAuditProfile c)) (binTail r c v) := by
  have h1 : 0 < 1 - c := by linarith
  have hc0 : 0 < c := by linarith
  have hε : 0 ≤ Real.log (c / (1 - c)) := Real.log_nonneg (by rw [le_div_iff₀ h1]; linarith)
  have hz : rrAuditProfile c (Real.log (c / (1 - c))) = 0 := by
    rw [rrAuditProfile, Real.exp_log (by positivity)]
    have : c - c / (1 - c) * (1 - c) = 0 := by field_simp; simp
    rw [this, max_self]
  have hb : auditBound m r 2 v (Real.log (c / (1 - c))) 0 = binTail r c v := by simp [auditBound, gp_log hc0 hc1]
  have hup : profileBound m r 2 v (Set.Ici 0) (rrAuditProfile c) ≤ binTail r c v := by
    refine (profileBound_le (fun ε _ => rrAuditProfile_nonneg c ε) m r v hε).trans ?_
    rw [hz, hb]; exact min_le_right _ _
  have hmem : binTail r c v ∈ auditPowers m r v (Set.Ici 0) (rrAuditProfile c) := by
    let _ : MeasurableSpace (Fin m → Option Bool) := ⊤
    obtain ⟨M, hM, hdp, hr, hpow⟩ := oneRun_audit_attained (ι := Fin m) (κ := Bool) (δ := 0) hε le_rfl (by simp)
      (by simpa using hrm) hv hvr
    refine ⟨_, _, M, id, hM, pure_profile hc hc1 M hdp, fun _ => trivial, hr, ?_⟩
    rw [hpow, Fintype.card_fin, Fintype.card_bool, hb, min_eq_right (bt_le_one hc0.le hc1.le _ _)]
  have hle := fun x (hx : x ∈ auditPowers m r v (Set.Ici 0) (rrAuditProfile c)) => auditPowers_le ⟨0, Set.self_mem_Ici⟩ hrm hv hvr hx
  exact ⟨hup.antisymm (hle _ hmem), hmem, fun x hx => (hle x hx).trans hup⟩

/-- For the profile of randomized response, the formula of the research note has the value `1`. -/
theorem claimedLimit_rr {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) : claimedLimit 1 c (rrAuditProfile c) = 1 := by
  have h1 : 0 < 1 - c := by linarith
  have hC : 1 < c / (1 - c) := by rw [lt_div_iff₀ h1]; linarith
  have : Nonempty (Set.Ico (1 : ℝ) (c / (1 - c))) := ⟨⟨1, le_rfl, hC⟩⟩
  have h : ∀ E : Set.Ico (1 : ℝ) (c / (1 - c)), rrAuditProfile c (Real.log E) / (1 * (c - E * (1 - c))) = 1 := by
    rintro ⟨E, hE1, hE2⟩
    have hpos : 0 < c - E * (1 - c) := by have := (lt_div_iff₀ h1).1 hE2; linarith
    simp only [rrAuditProfile]
    rw [Real.exp_log (by linarith), max_eq_right hpos.le, one_mul, div_self hpos.ne']
  simp only [claimedLimit, h, ciInf_const, min_self]

/-- **The counterexample to the limit claim of our research note.** Let `1/2 < c < 1`, and let `δ` be the profile of randomized
response with accuracy `c`. It is continuous, nonnegative and nonincreasing. Take `r = m` and `v = ⌈c m⌉`, so `v / m → c`. For each
`m ≥ 1` the infimum bound is equal to the exact maximum over all mechanisms that satisfy these budgets. Both tend to `1/2`. The formula of
the note gives `1`. -/
theorem claimedLimit_fails {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) :
    (Continuous (rrAuditProfile c) ∧ Antitone (rrAuditProfile c) ∧ ∀ ε, 0 ≤ rrAuditProfile c ε) ∧
    Tendsto (fun m : ℕ => (⌈c * m⌉₊ : ℝ) / m) atTop (𝓝 c) ∧
    (∀ m : ℕ, 1 ≤ m → IsGreatest (auditPowers m m ⌈c * m⌉₊ (Set.Ici 0) (rrAuditProfile c))
      (profileBound m m 2 ⌈c * m⌉₊ (Set.Ici 0) (rrAuditProfile c))) ∧
    Tendsto (fun m : ℕ => profileBound m m 2 ⌈c * m⌉₊ (Set.Ici 0) (rrAuditProfile c)) atTop (𝓝 (1 / 2)) ∧
    claimedLimit 1 c (rrAuditProfile c) = 1 := by
  have hc0 : 0 < c := by linarith
  have hrange : ∀ m : ℕ, 1 ≤ m → 1 ≤ ⌈c * m⌉₊ ∧ ⌈c * m⌉₊ ≤ m := by
    intro m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne', Nat.ceil_le.2 (by nlinarith)⟩
  refine ⟨⟨rrAuditProfile_continuous c, rrAuditProfile_antitone hc1.le, rrAuditProfile_nonneg c⟩, ?_, ?_, ?_, claimedLimit_rr hc hc1⟩
  · exact (tendsto_nat_ceil_mul_div_atTop hc0.le).comp tendsto_natCast_atTop_atTop
  · intro m hm
    obtain ⟨e, h⟩ := rr_isGreatest hc.le hc1 le_rfl (hrange m hm).1 (hrange m hm).2
    rw [e]; exact h
  · refine (binTail_ceil_tendsto hc0 hc1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (rr_isGreatest hc.le hc1 le_rfl (hrange m hm).1 (hrange m hm).2).1.symm

/-! ### Two canaries: the infimum is not the exact maximum -/

/-- One half of the profile of randomized response with accuracy `3/4`: `δ(ε) = max {0, 3 - e^ε} / 8`. -/
noncomputable def halfProfile (ε : ℝ) : ℝ := rrAuditProfile (3 / 4) ε / 2

private lemma sum_two (F : (Fin 2 → Bool) → ℝ) :
    ∑ t, F t = F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm F]
  simp [Fintype.sum_prod_type, finTwoArrowEquiv]

private lemma halfProfile_zero : halfProfile 0 = 1 / 4 := by norm_num [halfProfile, rrAuditProfile]

private lemma halfProfile_log : halfProfile (Real.log 3) = 0 := by
  rw [halfProfile, rrAuditProfile, Real.exp_log (by norm_num)]; norm_num

/-- Each auditor of two secret bits has power at most `29/32`, if the mechanism is `(0, 1/4)`-DP and `(log 3, 0)`-DP. -/
private lemma two_upper {Ω : Type*} [MeasurableSpace Ω] (M : (Fin 2 → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (h0 : SecretDP 0 (1 / 4) M) (h3 : SecretDP (Real.log 3) 0 M) (G : Ω → Fin 2 → Option Bool)
    (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) : auditPower M G 1 ≤ 29 / 32 := by
  classical
  -- replace each abstention by the guess `true`
  let T : Ω → Fin 2 → Bool := fun ω i => (G ω i).getD true
  have hT : ∀ t, MeasurableSet (T ⁻¹' {t}) := by
    intro t
    have : T ⁻¹' {t} = ⋃ g ∈ univ.filter (fun g : Fin 2 → Option Bool => (fun i => (g i).getD true) = t), G ⁻¹' {g} := by
      ext ω; simp [T]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun g _ => hG g
  let N : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ := fun u t => (M u).real (T ⁻¹' {t})
  have hsum : ∀ u, ∑ t, N u t = 1 := by
    intro u
    have := sum_measureReal_preimage_singleton (μ := M u) (univ : Finset (Fin 2 → Bool)) (f := T) (fun t _ => hT t)
    simpa [N] using this
  have hpair : ∀ u (t t' : Fin 2 → Bool), t ≠ t' → (M u).real (T ⁻¹' {t} ∪ T ⁻¹' {t'}) = N u t + N u t' := by
    intro u t t' h
    refine measureReal_union ?_ (hT t')
    exact Disjoint.preimage _ (by simpa using h)
  have pure : ∀ u i a t, N u t ≤ 3 * N (Function.update u i a) t := by
    intro u i a t
    simpa [Real.exp_log] using h3 u i a _ (hT t)
  have tv : ∀ u i a (t t' : Fin 2 → Bool), t ≠ t' →
      N u t + N u t' ≤ N (Function.update u i a) t + N (Function.update u i a) t' + 1 / 4 := by
    intro u i a t t' h
    have := h0 u i a _ ((hT t).union (hT t'))
    rwa [hpair _ _ _ h, hpair _ _ _ h, Real.exp_zero, one_mul] at this
  have hpow : ∀ u, (M u).real {ω | 1 ≤ correctGuesses u (G ω)} ≤ 1 - N u (fun i => !u i) := by
    intro u
    rw [← probReal_compl_eq_one_sub (hT _)]
    refine measureReal_mono ?_
    intro ω hω hbad
    simp only [Set.mem_ofPred_eq, correctGuesses, one_le_card] at hω
    obtain ⟨i, hi⟩ := hω
    have h1 : G ω i = some (u i) := by simpa using hi
    have h2 : T ω i = !u i := congrFun hbad i
    simp [T, h1] at h2
  have hbad : 3 / 8 ≤ ∑ u, N u (fun i => !u i) := by
    have u0 : ∀ a b x : Bool, Function.update ![a, b] 0 x = ![x, b] := by decide
    have u1 : ∀ a b x : Bool, Function.update ![a, b] 1 x = ![a, x] := by decide
    have n0 : ∀ a b : Bool, (fun i => !(![a, b] : Fin 2 → Bool) i) = ![!a, !b] := by decide
    have p0 := fun a b : Bool => pure ![a, b] 0 (!a) ![a, !b]
    have p1 := fun a b : Bool => pure ![a, b] 1 (!b) ![!a, b]
    have q0 := fun a b : Bool => tv ![a, b] 0 (!a) ![a, true] ![a, false] (by cases a <;> decide)
    have q1 := fun a b : Bool => tv ![a, b] 1 (!b) ![true, b] ![false, b] (by cases b <;> decide)
    have s := fun a b : Bool => hsum ![a, b]
    simp only [u0, u1] at p0 p1 q0 q1
    simp only [sum_two] at s
    simp only [sum_two, n0]
    have := p0 true true; have := p0 true false; have := p0 false true; have := p0 false false
    have := p1 true true; have := p1 true false; have := p1 false true; have := p1 false false
    have := q0 true true; have := q0 true false; have := q0 false true; have := q0 false false
    have := q1 true true; have := q1 true false; have := q1 false true; have := q1 false false
    have := s true true; have := s true false; have := s false true; have := s false false
    simp only [Bool.not_true, Bool.not_false] at *
    linarith
  unfold auditPower
  have h := sum_le_sum fun u (_ : u ∈ univ) => hpow u
  rw [sum_sub_distrib] at h
  simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const, Fintype.card_fin, nsmul_eq_mul] at h ⊢
  rw [div_le_iff₀ (by norm_num)]
  push_cast at h ⊢
  linarith

/-- The mass of one vector of two guesses, as a function of the number of correct guesses: `3/32`, `9/32`, `11/32`. -/
noncomputable def halfMass : ℕ → ℝ
  | 0 => 3 / 32
  | 1 => 9 / 32
  | _ => 11 / 32

/-- The mass of the guess vector `t` for the secret bits `s`. -/
noncomputable def halfWeight (s t : Fin 2 → Bool) : ℝ :=
  halfMass ((if t 0 = s 0 then 1 else 0) + if t 1 = s 1 then 1 else 0)

/-- A best mechanism for two canaries, the profile `halfProfile` and the threshold `1`. -/
noncomputable def halfMech (s : Fin 2 → Bool) : Measure (Fin 2 → Bool) := tableLaw (halfWeight s)

private lemma halfWeight_nonneg (s t : Fin 2 → Bool) : 0 ≤ halfWeight s t := by
  unfold halfWeight halfMass; split <;> norm_num

private lemma table_real {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {w : α → ℝ}
    (hw : ∀ t, 0 ≤ w t) (S : Set α) [DecidablePred (· ∈ S)] :
    (tableLaw w).real S = ∑ t, if t ∈ S then w t else 0 := by
  rw [tableLaw, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun t _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : t ∈ S <;> simp [h, hw t]
  · intro t _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : t ∈ S <;> simp [h]

instance halfMech_prob (s : Fin 2 → Bool) : IsProbabilityMeasure (halfMech s) := by
  constructor
  rw [halfMech, tableLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => halfWeight_nonneg s t, ENNReal.ofReal_eq_one, sum_two]
  cases h0 : s 0 <;> cases h1 : s 1 <;> simp [halfWeight, halfMass, h0, h1] <;> norm_num

/-- `halfMech` satisfies the budgets `halfProfile`, for each `ε ≥ 0`. -/
theorem halfMech_dp : ProfileSecretDP (Set.Ici 0) halfProfile halfMech := by
  classical
  intro ε hε s i a S _
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [halfMech, halfMech, table_real (halfWeight_nonneg _), table_real (halfWeight_nonneg _), mul_sum,
    ← sub_le_iff_le_add', ← sum_sub_distrib]
  have h : ∑ t, max 0 (halfWeight s t - Real.exp ε * halfWeight (Function.update s i a) t) ≤ halfProfile ε := by
    rw [sum_two, halfProfile, rrAuditProfile]
    generalize Real.exp ε = E at hE
    have z1 : max 0 (3 / 32 - E * (9 / 32)) = 0 := max_eq_left (by linarith)
    have z2 : max 0 (9 / 32 - E * (11 / 32)) = 0 := max_eq_left (by linarith)
    have z3 : max 0 (3 / 32 - E * (3 / 32)) = 0 := max_eq_left (by linarith)
    have z4 : max 0 (9 / 32 - E * (9 / 32)) = 0 := max_eq_left (by linarith)
    have z5 : max 0 (11 / 32 - E * (11 / 32)) = 0 := max_eq_left (by linarith)
    have z6 : 0 ≤ max 0 (3 / 4 - E * (1 - 3 / 4)) := le_max_left _ _
    have z7 : max 0 (9 / 32 - E * (3 / 32)) + max 0 (11 / 32 - E * (9 / 32)) ≤ max 0 (3 / 4 - E * (1 - 3 / 4)) / 2 := by
      have := le_max_right 0 (3 / 4 - E * (1 - 3 / 4))
      rcases max_cases 0 (9 / 32 - E * (3 / 32)) with h | h <;> rcases max_cases 0 (11 / 32 - E * (9 / 32)) with h' | h' <;>
        linarith
    fin_cases i <;> cases a <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
      simp [halfWeight, halfMass, h0, h1, z1, z2, z3, z4, z5] <;> linarith
  refine le_trans (sum_le_sum fun t _ => ?_) h
  split_ifs
  · exact le_max_right _ _
  · simp

theorem halfMech_power : auditPower halfMech guessAll 1 = 29 / 32 := by
  classical
  have h : ∀ s, (halfMech s).real {t | 1 ≤ correctGuesses s (guessAll t)} = 29 / 32 := by
    intro s
    have hc : ∀ t : Fin 2 → Bool,
        correctGuesses s (guessAll t) = (if t 0 = s 0 then 1 else 0) + if t 1 = s 1 then 1 else 0 := fun t => by
      rw [correctGuesses, card_filter, Fin.sum_univ_two]
      simp only [guessAll, Option.some.injEq]
    rw [halfMech, table_real (halfWeight_nonneg s), sum_two]
    cases h0 : s 0 <;> cases h1 : s 1 <;> simp [halfWeight, halfMass, h0, h1, hc] <;> norm_num
  simp [auditPower, h]

/-- **The exact maximum for two canaries**, `m = r = 2`, `v = 1`, and the profile `halfProfile`: it is `29/32`, and `halfMech`
attains it. -/
theorem half_isGreatest : IsGreatest (auditPowers 2 2 1 (Set.Ici 0) halfProfile) (29 / 32) := by
  constructor
  · refine ⟨_, _, halfMech, guessAll, inferInstance, halfMech_dp, fun _ => .of_discrete, fun u => ?_, halfMech_power.symm⟩
    exact .of_forall fun t => (guessCount_guessAll t).le
  · rintro _ ⟨Ω, _, M, G, hM, hdp, hG, -, rfl⟩
    refine two_upper M ?_ ?_ G hG
    · rw [← halfProfile_zero]; exact hdp 0 Set.self_mem_Ici
    · rw [← halfProfile_log]; exact hdp _ (Real.log_nonneg (by norm_num))

private lemma auditBound_two_one (ε δ : ℝ) :
    auditBound 2 2 2 1 ε δ = (Real.exp ε + 2) * (Real.exp ε + δ) / (Real.exp ε + 1) ^ 2 := by
  have := Real.exp_pos ε
  have h : Real.exp ε + 1 ≠ 0 := by positivity
  have e : Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
  have h2 : 1 - Real.exp ε / (Real.exp ε + 1) = 1 / (Real.exp ε + 1) := by field_simp; ring
  rw [auditBound, gp_eq, binTail, e, sum_pair (by norm_num)]
  simp only [binPoint, h2]
  norm_num
  field_simp
  ring

/-- **The infimum bound for two canaries** and the same profile is `15/16`. The infimum is attained at `ε = 0`. -/
theorem half_profileBound : profileBound 2 2 2 1 (Set.Ici 0) halfProfile = 15 / 16 := by
  have hn : ∀ ε, 0 ≤ halfProfile ε := fun ε => div_nonneg (rrAuditProfile_nonneg _ _) (by norm_num)
  refine le_antisymm ?_ ?_
  · refine (profileBound_le (fun ε _ => hn ε) 2 2 1 (ε := 0) Set.self_mem_Ici).trans ((min_le_right _ _).trans ?_)
    rw [auditBound_two_one, halfProfile_zero, Real.exp_zero]; norm_num
  · have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.self_mem_Ici⟩⟩
    refine le_ciInf ?_
    rintro ⟨ε, hε⟩
    have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have h1 : (3 - Real.exp ε) / 8 ≤ halfProfile ε := by
      have := le_max_right 0 (3 / 4 - Real.exp ε * (1 - 3 / 4))
      unfold halfProfile rrAuditProfile; linarith
    have h0 := hn ε
    refine le_min (by norm_num) ?_
    simp only [auditBound_two_one]
    rw [le_div_iff₀ (by positivity)]
    rcases le_total (Real.exp ε) 3 with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.exp ε + 2 by linarith),
        mul_nonneg (sub_nonneg.2 hE) (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg h0 (show 0 ≤ Real.exp ε + 2 by linarith)]

/-- **The infimum bound is not exact for a finite number of canaries.** The profile `halfProfile` is continuous. For `m = r = 2` and
`v = 1` the exact maximum is `29/32`, and the infimum bound is `15/16 = 29/32 + 1/32`. -/
theorem profileBound_not_exact :
    IsGreatest (auditPowers 2 2 1 (Set.Ici 0) halfProfile) (29 / 32) ∧
      profileBound 2 2 2 1 (Set.Ici 0) halfProfile = 29 / 32 + 1 / 32 :=
  ⟨half_isGreatest, by rw [half_profileBound]; norm_num⟩

/-! ### The Gaussian profile -/

/-- The Gaussian profile `δ(ε; μ)` of the library as a real number. -/
noncomputable def gaussProfile (μ ε : ℝ) : ℝ := (deltaGauss ε μ).toReal

private lemma deltaGauss_ne_top (ε μ : ℝ) : deltaGauss ε μ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans (Curve.stdNormalCDF_le_one _))

/-- A `μ`-GDP mechanism (for the replacement of one secret) has the Gaussian profile, for each `ε ≥ 0`. The theorem
`gaussian_mechanism_gdp_iso` of the library gives the hypothesis for the Gaussian mechanism with `μ = Δ / σ`. -/
theorem profileSecretDP_of_gdp {ι κ Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] {μ : ℝ} (hμ : 0 < μ)
    (M : (ι → κ) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hM : DP (fun u' u : ι → κ => ∃ i a, u' = Function.update u i a) (Curve.gdp μ) M) :
    ProfileSecretDP (Set.Ici 0) (gaussProfile μ) M := by
  intro ε hε u i a A hA
  have h := dp_iff.1 (DP.approx_of_gdp hμ hε hM) (Function.update u i a) u ⟨i, a, rfl⟩ hA
  rw [Curve.approx_apply] at h
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), deltaGauss_ne_top ε μ⟩) h
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (deltaGauss_ne_top ε μ),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at h'

/-- `δ(0; 1) = Φ(1/2) - Φ(-1/2) ≤ 2/5`. -/
theorem gaussProfile_zero_le : gaussProfile 1 0 ≤ 2 / 5 := by
  have hpdf : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (2 / 5) := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi : (5 / 2 : ℝ) ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])
    have he : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := sq_nonneg (x - 0)
      simp only [NNReal.coe_one]; linarith
    calc gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := by
          simp [gaussianPDFReal]
      _ ≤ (5 / 2 : ℝ)⁻¹ * 1 := by gcongr
      _ = 2 / 5 := by norm_num
  have h : deltaGauss 0 1 ≤ ENNReal.ofReal (2 / 5) := by
    unfold deltaGauss
    rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, Curve.stdNormalCDF, Curve.stdNormalCDF,
      ← measure_sdiff (Set.Iic_subset_Iic.2 (by norm_num)) measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      Set.Iic_sdiff_Iic, gaussianReal_apply 0 one_ne_zero]
    refine (lintegral_mono hpdf).trans ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    norm_num
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h

/-- **Numbers for the Gaussian profile**, `μ = 1`, `m = r = 2`, `v = 2` (both guesses are correct). The infimum bound is at most
`11/20`. The bound at one fixed `ε ≥ log 3` is at least `9/16`, so the infimum is smaller by at least `1/80`. At `ε = 2` the bound
is at least `49/64`, so the infimum is smaller by more than `1/5`. -/
theorem gauss_profileBound_two :
    profileBound 2 2 2 2 (Set.Ici 0) (gaussProfile 1) ≤ 11 / 20 ∧
    (∀ ε, Real.log 3 ≤ ε → profileBound 2 2 2 2 (Set.Ici 0) (gaussProfile 1) + 1 / 80 ≤
      min 1 (auditBound 2 2 2 2 ε (gaussProfile 1 ε))) ∧
    profileBound 2 2 2 2 (Set.Ici 0) (gaussProfile 1) + 1 / 5 < min 1 (auditBound 2 2 2 2 2 (gaussProfile 1 2)) := by
  have hn : ∀ ε, 0 ≤ gaussProfile 1 ε := fun ε => ENNReal.toReal_nonneg
  have h0 : profileBound 2 2 2 2 (Set.Ici 0) (gaussProfile 1) ≤ 11 / 20 := by
    refine (profileBound_le (fun ε _ => hn ε) 2 2 2 (ε := 0) Set.self_mem_Ici).trans ((min_le_right _ _).trans ?_)
    rw [auditBound_all (by norm_num) le_rfl, gp_eq, Real.exp_zero]
    have := gaussProfile_zero_le
    norm_num; linarith
  have hlow : ∀ ε x : ℝ, 0 ≤ x → x ≤ Real.exp ε →
      (x / (x + 1)) ^ 2 ≤ min 1 (auditBound 2 2 2 2 ε (gaussProfile 1 ε)) := by
    intro ε x hx hxE
    obtain ⟨g0, g1⟩ := gp_mem ε
    have h1 : x / (x + 1) ≤ guessProb ε 2 := by
      rw [gp_eq, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have h2 : (x / (x + 1)) ^ 2 ≤ guessProb ε 2 ^ 2 := by gcongr
    have h3 : guessProb ε 2 ^ 2 ≤ 1 := pow_le_one₀ g0.le g1.le
    refine le_min (h2.trans h3) (h2.trans ?_)
    rw [auditBound_all (by norm_num) le_rfl]
    nlinarith [mul_nonneg (hn ε) (sub_nonneg.2 h3)]
  refine ⟨h0, fun ε hε => ?_, ?_⟩
  · have := hlow ε 3 (by norm_num) ((Real.log_le_iff_le_exp (by norm_num)).1 hε)
    rw [show ((3 : ℝ) / (3 + 1)) ^ 2 = 9 / 16 by norm_num] at this
    linarith
  · have he : (7 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have := hlow 2 7 (by norm_num) he
    rw [show ((7 : ℝ) / (7 + 1)) ^ 2 = 49 / 64 by norm_num] at this
    linarith

/-- For two secret bits and a `1`-GDP mechanism, no auditor guesses both bits correctly with probability more than `11/20`. -/
theorem gdp_two_power_le {Ω : Type*} [MeasurableSpace Ω] (M : (Fin 2 → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hM : DP (fun u' u : Fin 2 → Bool => ∃ i a, u' = Function.update u i a) (Curve.gdp 1) M)
    (G : Ω → Fin 2 → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) : auditPower M G 2 ≤ 11 / 20 := by
  refine le_trans ?_ gauss_profileBound_two.1
  simpa using profile_audit_upper (r := 2) (v := 2) ⟨0, Set.self_mem_Ici⟩ (by simp) M (profileSecretDP_of_gdp one_pos M hM) G hG
    (fun u => .of_forall fun ω => by simpa [guessCount] using card_filter_le (univ : Finset (Fin 2)) _) (by simp) (by norm_num) le_rfl

/-! ### The corrected limit, when the profile is positive at the critical point -/

/-- The bound at one fixed `E = e^ε < c / (1 - c)` has a limit that is at most the term of `claimedLimit`. -/
private lemma eventually_bound_lt {c : ℝ} (hc1 : c < 1) {v : ℕ → ℕ}
    (hv : Tendsto (fun m : ℕ => (v m : ℝ) / m) atTop (𝓝 c)) {E d b : ℝ} (hE : 1 ≤ E) (hEc : E < c / (1 - c)) (hd : 0 ≤ d)
    (hb : d / (1 * (c - E * (1 - c))) < b) : ∀ᶠ m : ℕ in atTop, auditBound m m 2 (v m) (Real.log E) d < b := by
  have h1c : 0 < 1 - c := by linarith
  have hE0 : 0 < E := by linarith
  have hgap : 0 < c - E * (1 - c) := by have := (lt_div_iff₀ h1c).1 hEc; linarith
  have hc0 : 0 < c := by nlinarith
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  set p := E / (E + 1) with hpd
  have hpc : p < c := by rw [hpd, div_lt_iff₀ (by linarith)]; linarith
  have hp : 0 < p := by positivity
  have hp1 : p < 1 := by linarith
  set a := (c - p) / 2 with had
  have ha : 0 < a := by linarith
  let x : ℕ → ℝ := fun m => (v m : ℝ) / m
  let q : ℕ → ℝ := fun m => E * (1 - x m) / (x m + 1 / m)
  have hq : Tendsto q atTop (𝓝 (E * (1 - c) / (c + 0))) :=
    ((hv.const_sub 1).const_mul E).div (hv.add hinv) (by linarith)
  rw [add_zero] at hq
  have hqc : E * (1 - c) / c < 1 := by rw [div_lt_one hc0]; linarith
  have hlim : Tendsto (fun m : ℕ => 1 / a ^ 2 * (1 / (m : ℝ)) + d / x m * (1 / (1 - q m))) atTop
      (𝓝 (1 / a ^ 2 * 0 + d / c * (1 / (1 - E * (1 - c) / c)))) :=
    (hinv.const_mul _).add ((tendsto_const_nhds.div hv hc0.ne').mul (tendsto_const_nhds.div (hq.const_sub 1) (by linarith)))
  have hval : 1 / a ^ 2 * 0 + d / c * (1 / (1 - E * (1 - c) / c)) = d / (1 * (c - E * (1 - c))) := by
    have : 1 - E * (1 - c) / c = (c - E * (1 - c)) / c := by field_simp
    rw [this]; field_simp; simp
  rw [hval] at hlim
  filter_upwards [hlim.eventually_lt_const hb, hv.eventually_lt_const hc1, hv.eventually_const_lt (show p + a < c by linarith),
    hq.eventually_lt_const hqc, eventually_gt_atTop 0] with m h1 h2 h3 h4 hm
  refine lt_of_le_of_lt ?_ h1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hvm : (v m : ℝ) < m := by rwa [div_lt_one hm'] at h2
  have hvm' : v m ≤ m := by exact_mod_cast hvm.le
  have hx : (p + a) * m < v m := by rwa [lt_div_iff₀ hm'] at h3
  have hv0 : (0 : ℝ) < v m := lt_of_le_of_lt (by positivity) hx
  have hq0 : 0 ≤ q m := by
    have : 0 ≤ 1 - x m := by simp only [x]; linarith
    have : 0 ≤ x m := by simp only [x]; positivity
    simp only [q]; positivity
  have hqe : E * (m - v m) ≤ q m * (v m + 1) := by
    simp only [q, x]
    refine le_of_eq ?_
    field_simp
  have hgeo := bt_geom hE0 hq0 hvm' hqe
  have hsmall := bt_small (p := p) hp.le hp1.le ha hm hx.le
  have hB0 := bt_nonneg hp.le hp1.le m (v m)
  have hB1 := bt_le_one hp.le hp1.le m (v m)
  have hb0 := bp_pos hp hp1 hvm'
  rw [← hpd] at hgeo
  have hgp : guessProb (Real.log E) 2 = p := by rw [gp_eq, Real.exp_log hE0]
  have h1q : 0 < 1 - q m := by linarith
  have hratio : binTail m p (v m) * (1 - binTail m p (v m)) / binPoint m p (v m) ≤ 1 / (1 - q m) := by
    rw [div_le_div_iff₀ hb0 h1q]
    nlinarith [mul_nonneg h1q.le (mul_nonneg hB0 hB0)]
  rw [auditBound, hgp]
  refine add_le_add (hsmall.trans_eq (by field_simp)) ?_
  have : (m : ℝ) * d / v m = d / x m := by simp only [x]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hratio (by simp only [x]; positivity)

private lemma tail_tendsto_one {c c' : ℝ} (hc : 0 < c) (hcc : c < c') (hc1 : c' < 1) {v : ℕ → ℕ}
    (hv : Tendsto (fun m : ℕ => (v m : ℝ) / m) atTop (𝓝 c)) : Tendsto (fun m : ℕ => binTail m c' (v m)) atTop (𝓝 1) := by
  set a := (c' - c) / 2 with had
  have ha : 0 < a := by linarith
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (hinv.const_mul (1 / a ^ 2)).const_sub 1
  rw [mul_zero, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (.of_forall fun m => bt_le_one (by linarith) hc1.le _ _)
  filter_upwards [hv.eventually_lt_const (show c < c' - a by linarith), eventually_gt_atTop 0] with m h1 hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_lt_iff₀ hm'] at h1
  refine le_trans (le_of_eq (by field_simp)) (bt_large (by linarith) hc1.le ha hm h1.le)

/-- A mixture of randomized response and no guess. -/
private lemma mixture_power {l c' : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hc : 1 / 2 ≤ c') (hc1 : c' < 1) {δ : ℝ → ℝ}
    (hδ : ∀ ε, 0 ≤ ε → l * rrAuditProfile c' ε ≤ δ ε) {m v : ℕ} (hv : 1 ≤ v) (hvm : v ≤ m) :
    ∃ x ∈ auditPowers m m v (Set.Ici 0) δ, l * binTail m c' v ≤ x := by
  have h1c : 0 < 1 - c' := by linarith
  have hc0 : 0 < c' := by linarith
  have hlog : 0 ≤ Real.log (c' / (1 - c')) := Real.log_nonneg (by rw [le_div_iff₀ h1c]; linarith)
  let _ : MeasurableSpace (Fin m → Option Bool) := ⊤
  obtain ⟨M, hM, hdp, hr, hpow⟩ := oneRun_audit_attained (ι := Fin m) (κ := Bool) (δ := 0) hlog le_rfl (by simp)
    (by simp : m ≤ _) hv hvm
  have hprof := pure_profile hc hc1 M hdp
  let D : Measure (Fin m → Option Bool) := Measure.dirac fun _ => none
  let M' : (Fin m → Bool) → Measure (Fin m → Option Bool) := fun u => ENNReal.ofReal l • M u + ENNReal.ofReal (1 - l) • D
  have hreal : ∀ u A, (M' u).real A = l * (M u).real A + (1 - l) * D.real A := by
    intro u A
    simp only [M']
    rw [measureReal_add_apply (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hl0,
      ENNReal.toReal_ofReal (by linarith)]
  have hprob : ∀ u, IsProbabilityMeasure (M' u) := by
    intro u
    constructor
    simp only [M', D, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hl0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  refine ⟨_, ⟨_, _, M', id, hprob, ?_, fun _ => trivial, ?_, rfl⟩, ?_⟩
  · intro ε hε u i a A hA
    have h1 := mul_le_mul_of_nonneg_left (hprof ε hε u i a A hA) hl0
    have h2 := hδ ε hε
    have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have h3 : 0 ≤ (1 - l) * D.real A := mul_nonneg (by linarith) measureReal_nonneg
    rw [hreal, hreal]
    nlinarith
  · intro u
    simp only [M']
    rw [ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure (hr u) _, Measure.ae_smul_measure ?_ _⟩
    rw [ae_dirac_eq]
    simp [guessCount]
  · have hb : auditPower M id v = binTail m c' v := by
      rw [hpow, Fintype.card_fin, Fintype.card_bool]
      simp only [auditBound, gp_log hc0 hc1, mul_zero, zero_div, zero_mul, add_zero]
      exact min_eq_right (bt_le_one hc0.le hc1.le _ _)
    rw [← hb]
    unfold auditPower
    rw [← mul_div_assoc, mul_sum]
    gcongr with u _
    rw [hreal]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) measureReal_nonneg)

/-- The accuracy `c' > c` for the lower bound. This step needs `δ (log (c / (1 - c))) > 0`. -/
private lemma exists_accuracy {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) {δ : ℝ → ℝ} (h0 : ∀ ε, 0 ≤ ε → 0 ≤ δ ε)
    (hanti : AntitoneOn δ (Set.Ici 0)) (hcont : ContinuousWithinAt δ (Set.Ici 0) (Real.log (c / (1 - c))))
    (hpos : 0 < δ (Real.log (c / (1 - c)))) {l V : ℝ} (hl : 0 < l) (hlV : l < V)
    (hV : ∀ ε, 0 ≤ ε → Real.exp ε < c / (1 - c) → V * (c - Real.exp ε * (1 - c)) ≤ δ ε) :
    ∃ c', c < c' ∧ c' < 1 ∧ ∀ ε, 0 ≤ ε → l * rrAuditProfile c' ε ≤ δ ε := by
  have h1c : 0 < 1 - c := by linarith
  have hC : 1 < c / (1 - c) := by rw [lt_div_iff₀ h1c]; linarith
  set C := c / (1 - c) with hCd
  have hCc : C * (1 - c) = c := by rw [hCd]; field_simp
  set d := δ (Real.log C) with hdd
  have hVpos : 0 < V := hl.trans hlV
  set k := min (d / 2) ((1 - l / V) * d) with hk
  have hk0 : 0 < k := lt_min (by linarith) (mul_pos (by rw [sub_pos, div_lt_one hVpos]; exact hlV) hpos)
  have hodds : ContinuousAt (fun x : ℝ => x / (1 - x)) c := by fun_prop (disch := linarith)
  have f1 : ∀ᶠ x in 𝓝[>] c, l * ((x - c) * (1 + x / (1 - x))) < k := by
    have : ContinuousAt (fun x : ℝ => l * ((x - c) * (1 + x / (1 - x)))) c := by fun_prop (disch := linarith)
    refine (this.tendsto.eventually_lt_const ?_).filter_mono nhdsWithin_le_nhds
    simpa using hk0
  have f2 : ∀ᶠ x in 𝓝[>] c, d / 2 < δ (Real.log (x / (1 - x))) := by
    have hlogc : ContinuousAt (fun x : ℝ => Real.log (x / (1 - x))) c := hodds.log (by rw [← hCd]; linarith)
    have ht : Tendsto (fun x : ℝ => Real.log (x / (1 - x))) (𝓝[>] c) (𝓝[Set.Ici 0] (Real.log C)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hlogc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [(hodds.tendsto.eventually_const_lt hC).filter_mono nhdsWithin_le_nhds] with x hx
      exact Real.log_nonneg hx.le
    exact (hcont.tendsto.comp ht).eventually_const_lt (show d / 2 < d by linarith)
  have f3 : ∀ᶠ x in 𝓝[>] c, x < 1 := (gt_mem_nhds hc1).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, ⟨h1, h2, h3⟩, hx⟩ := ((f1.and (f2.and f3)).and self_mem_nhdsWithin).exists
  have hx : c < x := hx
  refine ⟨x, hx, h3, fun ε hε => ?_⟩
  have h1x : 0 < 1 - x := by linarith
  have hE : 0 < Real.exp ε := Real.exp_pos ε
  rcases le_or_gt (x - Real.exp ε * (1 - x)) 0 with h | h
  · rw [rrAuditProfile, max_eq_left h, mul_zero]; exact h0 ε hε
  rw [rrAuditProfile, max_eq_right h.le]
  have hEx : Real.exp ε < x / (1 - x) := by rw [lt_div_iff₀ h1x]; linarith
  have e : x - Real.exp ε * (1 - x) = (c - Real.exp ε * (1 - c)) + (x - c) * (1 + Real.exp ε) := by ring
  have hsmall : l * ((x - c) * (1 + Real.exp ε)) < k := by
    refine lt_of_le_of_lt ?_ h1
    have : 0 ≤ x - c := by linarith
    gcongr
  rw [e, mul_add]
  rcases lt_or_ge (Real.exp ε) C with hEC | hEC
  · have h4 : d ≤ δ ε := hanti hε (Real.log_nonneg hC.le) ((Real.le_log_iff_exp_le (by linarith)).2 hEC.le)
    have h5 := hV ε hε hEC
    have hr0 : 0 < l / V := by positivity
    have hr1 : l / V < 1 := by rw [div_lt_one hVpos]; exact hlV
    have h6 := mul_le_mul_of_nonneg_left h5 hr0.le
    have h7 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hr1.le)
    have h8 : l / V * (V * (c - Real.exp ε * (1 - c))) = l * (c - Real.exp ε * (1 - c)) := by field_simp
    have h9 := min_le_right (d / 2) ((1 - l / V) * d)
    linarith
  · have h4 : δ (Real.log (x / (1 - x))) ≤ δ ε :=
      hanti hε (hε.trans ((Real.le_log_iff_exp_le (hE.trans hEx)).2 hEx.le)) ((Real.le_log_iff_exp_le (hE.trans hEx)).2 hEx.le)
    have h5 : c - Real.exp ε * (1 - c) ≤ 0 := by nlinarith
    have h6 := mul_nonpos_of_nonneg_of_nonpos hl.le h5
    have h9 := min_le_left (d / 2) ((1 - l / V) * d)
    linarith

/-- **The corrected limit, for `r = m`.** Let `1/2 < c < 1` and `v m / m → c`. Let the profile `δ` be nonnegative and nonincreasing
on `[0, ∞)`, and continuous and **positive** at the critical point `log (c / (1 - c))`. Then the infimum bound and the supremum of
the audit power both tend to the formula `claimedLimit 1 c δ`. The referee report proves the case `r / m → ρ > 0`; this theorem is
only the case in which the auditor can guess all secrets. -/
theorem profile_limit_of_pos {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) {v : ℕ → ℕ}
    (hv : Tendsto (fun m : ℕ => (v m : ℝ) / m) atTop (𝓝 c)) {δ : ℝ → ℝ} (h0 : ∀ ε, 0 ≤ ε → 0 ≤ δ ε)
    (hanti : AntitoneOn δ (Set.Ici 0)) (hcont : ContinuousWithinAt δ (Set.Ici 0) (Real.log (c / (1 - c))))
    (hpos : 0 < δ (Real.log (c / (1 - c)))) :
    Tendsto (fun m => profileBound m m 2 (v m) (Set.Ici 0) δ) atTop (𝓝 (claimedLimit 1 c δ)) ∧
      Tendsto (fun m => sSup (auditPowers m m (v m) (Set.Ici 0) δ)) atTop (𝓝 (claimedLimit 1 c δ)) := by
  have h1c : 0 < 1 - c := by linarith
  have hc0 : 0 < c := by linarith
  have hC : 1 < c / (1 - c) := by rw [lt_div_iff₀ h1c]; linarith
  have hne : Nonempty (Set.Ico (1 : ℝ) (c / (1 - c))) := ⟨⟨1, le_rfl, hC⟩⟩
  have hgap : ∀ E : Set.Ico (1 : ℝ) (c / (1 - c)), 0 < c - E * (1 - c) := by
    rintro ⟨E, h1, h2⟩
    have := (lt_div_iff₀ h1c).1 h2
    simp only; linarith
  have hterm : ∀ E : Set.Ico (1 : ℝ) (c / (1 - c)),
      δ (Real.log (c / (1 - c))) ≤ δ (Real.log E) / (1 * (c - E * (1 - c))) := by
    intro E
    have hE1 := E.2.1
    have h2 : δ (Real.log (c / (1 - c))) ≤ δ (Real.log E) :=
      hanti (Real.log_nonneg hE1) (Real.log_nonneg hC.le) (Real.log_le_log (by linarith) E.2.2.le)
    rw [one_mul, le_div_iff₀ (hgap E)]
    have : c - E * (1 - c) ≤ 1 := by nlinarith
    nlinarith [hgap E]
  have hbdd : BddBelow (Set.range fun E : Set.Ico (1 : ℝ) (c / (1 - c)) => δ (Real.log E) / (1 * (c - E * (1 - c)))) :=
    ⟨_, by rintro _ ⟨E, rfl⟩; exact hterm E⟩
  set V := claimedLimit 1 c δ with hVd
  have hVpos : 0 < V := lt_min one_pos (hpos.trans_le (le_ciInf hterm))
  have hV1 : V ≤ 1 := min_le_left _ _
  have hV : ∀ ε, 0 ≤ ε → Real.exp ε < c / (1 - c) → V * (c - Real.exp ε * (1 - c)) ≤ δ ε := by
    intro ε hε hE
    let E : Set.Ico (1 : ℝ) (c / (1 - c)) := ⟨Real.exp ε, Real.one_le_exp hε, hE⟩
    have h : V ≤ δ (Real.log E) / (1 * (c - E * (1 - c))) := (min_le_right _ _).trans (ciInf_le hbdd E)
    rwa [one_mul, le_div_iff₀ (hgap E), Real.log_exp] at h
  -- the range of the threshold
  have hrange : ∀ᶠ m in atTop, 1 ≤ v m ∧ v m ≤ m := by
    filter_upwards [hv.eventually_lt_const hc1, hv.eventually_const_lt hc0, eventually_gt_atTop 0] with m h1 h2 hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_lt_one hm'] at h1
    refine ⟨Nat.one_le_iff_ne_zero.2 fun h => ?_, by exact_mod_cast h1.le⟩
    rw [h] at h2; simp at h2
  -- the upper side
  have hup : ∀ b, V < b → ∀ᶠ m in atTop, profileBound m m 2 (v m) (Set.Ici 0) δ < b := by
    intro b hb
    rcases min_lt_iff.1 hb with h | h
    · exact .of_forall fun m => ((profileBound_le h0 m m (v m) (ε := 0) Set.self_mem_Ici).trans (min_le_left _ _)).trans_lt h
    · obtain ⟨E, hE⟩ := exists_lt_of_ciInf_lt h
      have hl : 0 ≤ Real.log E := Real.log_nonneg E.2.1
      filter_upwards [eventually_bound_lt hc1 hv E.2.1 E.2.2 (h0 _ hl) hE] with m hm
      exact ((profileBound_le h0 m m (v m) (ε := Real.log E) hl).trans (min_le_right _ _)).trans_lt hm
  have hle : ∀ᶠ m in atTop, sSup (auditPowers m m (v m) (Set.Ici 0) δ) ≤ profileBound m m 2 (v m) (Set.Ici 0) δ := by
    filter_upwards [hrange] with m hm
    refine Real.sSup_le (fun x hx => auditPowers_le ⟨0, Set.self_mem_Ici⟩ le_rfl hm.1 hm.2 hx) ?_
    refine Real.iInf_nonneg fun ε => le_min zero_le_one ?_
    obtain ⟨g0, g1⟩ := gp_mem ε
    exact (bt_nonneg g0.le g1.le m (v m)).trans (tail_le_auditBound (h0 ε ε.2) m m (v m))
  -- the lower side
  have hlow : ∀ a, a < V → ∀ᶠ m in atTop, a < sSup (auditPowers m m (v m) (Set.Ici 0) δ) := by
    intro a ha
    obtain ⟨l, hl1, hl2⟩ := exists_between (max_lt ha hVpos)
    have hla : a < l := (le_max_left _ _).trans_lt hl1
    have hl0 : 0 < l := (le_max_right _ _).trans_lt hl1
    obtain ⟨c', hcc, hc1', hδ⟩ := exists_accuracy hc hc1 h0 hanti hcont hpos hl0 hl2 hV
    have ht := (tail_tendsto_one hc0 hcc hc1' hv).const_mul l
    rw [mul_one] at ht
    filter_upwards [ht.eventually_const_lt hla, hrange] with m h1 hm
    obtain ⟨x, hx, hlx⟩ := mixture_power hl0.le (hl2.le.trans hV1) (by linarith) hc1' hδ hm.1 hm.2
    refine (h1.trans_le hlx).trans_le (le_csSup ⟨1, ?_⟩ hx)
    rintro _ ⟨Ω, _, M, G, hM, -, -, -, rfl⟩
    exact auditPower_le_one M G _
  constructor
  · refine tendsto_order.2 ⟨fun a ha => ?_, hup⟩
    filter_upwards [hlow a ha, hle] with m h1 h2 using h1.trans_le h2
  · refine tendsto_order.2 ⟨hlow, fun b hb => ?_⟩
    filter_upwards [hup b hb, hle] with m h1 h2 using h2.trans_lt h1

end DPLean
