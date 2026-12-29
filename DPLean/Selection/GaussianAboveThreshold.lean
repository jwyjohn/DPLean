import DPLean.OneDirection.CrossingRange
import DPLean.Noise.ClassicalGaussianRange

/-!
# AboveThreshold with Gaussian noise: the price of the number of checks

## The setting

A run makes `T` checks. The threshold has one noise value `z ~ N(0, sT²)`. Check `t` has a fresh noise value `y_t ~ N(0, sq²)`. All noise
values are independent, and `sT`, `sq` are standard deviations. The output is only the least `t` with `v t + y_t ≥ z`, or "never". Here
`v t` is the query value minus the public threshold. Two data sets give the values `v` and `v'`. There are two relations.

* *Mixed directions*: `|v t - v' t| ≤ 1` for each check `t`.
* *One direction*: all queries move up by at most one, or all queries move down by at most one. An example is a list of counts when one
  person is added.

`prob sT sq v S` is the probability that the output is in the set `S`. `deltaGauss ε μ` is the profile of the Gaussian mechanism,
`δ_μ(ε) = Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2)`.

## The results

All results are for `sT > 0` and `sq > 0`, and for one run that stops at the first positive check.

*Each number `T` of checks, each pair, each set `S` of outcomes.*

* `prob_le_mixed`: `P(S) ≤ e^ε P'(S) + T δ_{μ0}(ε) + δ_{1/sT}(ε)` with `μ0² = 1/sT² + 4/sq²`, for mixed directions and each real `ε`.
* `prob_le_same`: the same with `μ1² = 1/sT² + 1/sq²`, for one direction and each `ε ≥ 0`.
* `approx_mixed`, `approx_same`: for `0 < δ ≤ 1` the guarantee `(ε, δ)` holds if `ε ≥ μ²/2 + μ √(2 ln ((T+1)/δ))`, with `μ = μ0` or `μ = μ1`.
* The scales `sT = 2/ε₀` and `sq = 4/ε₀`, with `ε₀ > 0` and `0 < δ ≤ 1/(T+1)`:
  `approx_same_scales`: one direction, `(ε, δ)` holds for each `ε ≥ 5ε₀²/32 + (√5/2) ε₀ √(ln (1/δ))`;
  `approx_mixed_scales`: mixed directions, `(ε, δ)` holds for each `ε ≥ ε₀²/4 + √2 ε₀ √(ln (1/δ))`.

*The number of checks is not bounded, and the query values are not bounded below.*

* `exists_separation`: for each `η > 0` there are a number `T`, a pair with `v t - 1 ≤ v' t ≤ v t` for each `t`, and a set `A` of outcomes
  with `P(A) ≥ 1 - η` and `P'(A) ≤ η`.
* `exists_collapse`: so for each `ε` and each `η > 0` some `T`, pair and set have `P(A) - e^ε P'(A) ≥ 1 - η`.
* `one_le_of_forall_checks`: if one pair `(ε, δ)` is valid for all `T` and all such pairs, then `δ ≥ 1`.

*The constants of one direction and mixed directions, scales `2/ε₀` and `4/ε₀`.*

* `same_scales_fail_mixed`: for each `ε₀ > 0` there is `N₀` such that for each even `N ≥ N₀` the bound of `approx_same_scales` with `T = N`
  and `δ = 1/(N+1)` fails for some pair with mixed directions. The theorem gives no value of `N₀`.

**Rule.** With Gaussian noise, pay for one Gaussian mechanism with the parameter `μ0` (or `μ1` for one direction) at the level `δ/(T+1)`.
In this rule the budget depends on `T` only through the square root of a logarithm. For fixed scales, no `ε` and `δ < 1` are
valid for all `T` and all pairs with one direction, if the values `v t` are not bounded below (`one_le_of_forall_checks`). For Laplace noise a bound free of `T` is known (not in Lean here).

## The proof

*Upper bound.* Add `1` to the threshold noise and `2` to the noise of check `t`. This shift maps the event "the output is `t`" for `v` into
the same event for `v'`. In units of the noise the shift has the norm `μ0`. For one direction the second number is `1`; if the queries move
down, the threshold noise does not move. For "never" only the threshold noise moves. Then sum over the outcomes. The explicit constants use
`δ_μ(ε) ≤ exp (-(ε - μ²/2)²/(2μ²))` for `μ > 0` and `ε ≥ μ²/2` (`deltaGauss_le_exp`) and the monotonicity in `μ` (`deltaGauss_mono`).

*Collapse.* The largest of `n` query noise values is close to a number `sq b_n`. So a block of `n` checks with the value `ℓ - sq b_n` tests
if `z` is below `ℓ`, with a small error for large `n`. The levels `ℓ` are the integers from `-K` to `K`, in increasing order. Each level
has two blocks for `v`. For `v'` the first block of each pair is one lower. If `|z| < K` and `z` is not near an integer, then for `v` the
run stops in a first block, and for `v'` it stops in a second block. The proof takes `K` large, then the distance to the integers small,
then `n` large.

*Mixed directions.* Two blocks of `N/2` checks. For `v'` the first block moves up by one and the second block moves down by one. `A` is the
event that the run stops in the second block.

## The bound without the number of checks: conditions

`exists_collapse` uses values `v t` (query minus public threshold) that go to `-∞` with `T`. For non-negative queries, a threshold `≥ 0` and `sq ≥ √3 sT` a bound free of
`T` is known (arXiv 2402.06137, Theorem 7). This is no contradiction. The collapse is very slow. Numerical (not in Lean): for `sT = sq = 1`,
blocks of `10⁴` checks and integer levels from `-6` to `6`, the probabilities of `A` are approximately `0.84` and `0.16`.

## A printed theorem

arXiv 2509.08804v1, Theorem 1, for the algorithm SVT-Gauss with `N` queries. As printed: for `ε₀ > 0` and `0 < δ ≤ 1/(1+N)` the algorithm is
`(ε, δ)`-DP for each `ε ≥ 5ε₀²/32 + (√5/2) ε₀ √(ln (1/δ))`. The paper gives no proof; it says that the theorem follows from the results of
Zhu and Wang. We read only version v1 on arXiv, not the proceedings version. The reading in this file:

| Item | In this file |
|---|---|
| Noise | `2/ε₀` (threshold) and `4/ε₀` (queries) are standard deviations, as in Section 2 of the paper |
| Neighbours | the printed relation `|q₁[i] - q₂[i]| ≤ 1` for each `i`; mixed directions are allowed |
| Query values | real numbers; `v t` is the query minus the public threshold. The verification language of the paper has a finite set of rational inputs |
| Output | the index of the first positive answer, or "never"; this is the same information as the printed vector of bits |
| Tie `v t + y_t = z` | counts as a positive answer; it has probability zero |

* *What stays valid.* The constants `5/32` and `√5/2` are exactly those of `approx_same_scales`. So the theorem is true when all queries move
  in the same direction (for example counts, one person added).
* *Mixed directions.* The inequality as printed fails for these parameters and this reading: `same_scales_fail_mixed`, for each `ε₀ > 0`,
  `δ = 1/(N+1)`, each large even `N`, and `ε` equal to the least printed budget. Numerical (not in Lean): `ε₀ = 8` and two blocks of `400`
  checks, with the values `-0.776` and `-1.040` for `v`, and `0.224` and `-2.040` for `v'`. The least printed budget is `≈ 33.13`, and the
  event "stop in the second block" has `P(A) - e^ε P'(A) ≈ 1.09 δ`. The failing pairs of the theorem have real query values, some of them
  below the threshold by several units for large `N`.
* *Queries in `{0,1}`, mixed directions.* `same_scales_fail_mixed` does not treat this case. Numerical (not in Lean): the inequality as
  printed also fails for some parameters of this case. Take the public threshold `3`, `ε₀ = 4`, a first block of `10⁸` checks (query `0`
  against `1`), a second block of `10⁵` checks (query `1` against `0`), `N = 100100000` and `δ = 1/(N+1)`. The least printed budget is
  `≈ 21.69`, and the event "stop in the second block" has `P(A) ≈ 3.87e-8`, `P'(A) ≈ 4.89e-18` and `P(A) - e^ε P'(A) ≈ 2.58 δ`. The
  threshold `3` is above the range of the query values, and these parameters are far from the experiments of the paper. The file
  `DPLean/Selection/GaussianThresholdBinary.lean` proves the failure for queries in `{0,1}`, each `ε₀ > 0`, all large `N` and a public
  threshold above `1` that grows with `N` (`same_scales_fail_binary`). The file
  `DPLean/Selection/GaussianThresholdInRange.lean` treats a public threshold `τ` in the range of the queries: it proves a failure for
  `√10 - 3 < τ ≤ 1` and very large `ε₀` (`same_scales_fail_inRange`), and it proves the printed inequality for queries in `[0,1]`,
  `τ ≥ 0`, `τ ε₀ ≤ 1/10` and `δ ≤ 1/2` (`inRange_failure_requires`), so also for the threshold `0`.
  Numerical (not in Lean): the inequality as printed also fails for the public threshold `1` (`ε₀ = 12`, blocks of `10⁹` and `10³`
  checks: excess about `1.49 δ`) and for the threshold `1/2` (`ε₀ = 32`, blocks of `5 * 10¹⁴` and `3` checks: about `5.2 δ`).
  OPEN here: queries in `{0,1}` with a threshold `0 < τ ≤ √10 - 3` and `τ ε₀ > 1/10`, and moderate `ε₀` with a threshold
  in `(√10 - 3, 1]`.
* *A valid replacement* for mixed directions is `approx_mixed_scales`, with the constants `1/4` and `√2`.
* At the parameters of the SVT-Gauss runs of that paper (`ε₀ = 0.5`, `δ = 0.01`, `N ≤ 25`) the printed inequality is true, also for
  mixed directions: for `N = 25` the bound of `prob_le_mixed` is approximately `0.00093` at the least printed budget `1.2387`, and
  `0.00092` at the budget `1.24` of the runs (numerical, not in Lean). The runs use inputs in `{0,1}`: all pairs up to `N = 5`, and one
  pair, with one direction, up to `N = 25`. The budget `1.24` is the least printed budget, rounded up, but the verification algorithm does not use the theorem.

## Limits

* The query values are fixed numbers. A query that is chosen from the earlier outputs and from independent public randomness needs no other
  argument, if the pair keeps its relation, because the only earlier output at check `t` is "not stopped". A query that uses the hidden
  noisy values is outside the file. This remark is not a Lean theorem.
* The bounds `prob_le_mixed` and `prob_le_same` are not tight for small `T`. For `T = 1` only the difference of the two noises matters, so
  the largest excess over all pairs is `δ_μ(ε)` with `μ = 1/√(sT² + sq²)` (by hand, not in Lean).
* The file has no lower bound that shows a logarithmic growth in `T`. It proves only this: for fixed scales and values `v t` without a
  lower bound, a bound free of `T` with `δ < 1` is not possible.

## Earlier work

* KNOWN: a Rényi bound with a moment of the conditional mean of the stopping time, given the threshold noise (Zhu and Wang, NeurIPS 2020,
  as restated in arXiv 2402.06137v2, Theorem 6). We read only this restatement and the abstract of the NeurIPS paper. We did not read its
  body or its appendix, so they can contain a remark on the statements of this file. `approx_mixed` FOLLOWS EASILY from this bound: the
  conditional mean is at most `T + 1`; let the order of the moment go to infinity and use the usual conversion (by hand, not in Lean).
  We did not find the sum of Gaussian profiles of `prob_le_mixed` in this form.
* FOLLOWS from a general lower bound: for fixed scales `sT`, `sq` there is a constant `δ₀ > 0` such that no guarantee `(ε, δ₀)` with
  `ε ≤ 1/2` holds for all `T`. The source is arXiv 2403.00028v2, Theorems 7 (`ε = 0.1`) and 13 (`ε = 1/2`), on the threshold monitor
  problem. The step to this mechanism is ours and is not in Lean: the queries are the running counts, and the public threshold is `3k/4`
  for the parameter `k` of that problem.
* We did not find: the limit `δ → 1` for each `ε` and each pair of scales (`exists_collapse`), or a comment on the printed theorem above.
  The search is not complete.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

namespace GaussAT

/-! ### The mechanism -/

/-- The law of the noise. The coordinate `none` is the noise `z ~ N(0, sT²)` of the threshold. The coordinate `some t` is the noise
`y_t ~ N(0, sq²)` of check `t`. All coordinates are independent. `sT` and `sq` are standard deviations. -/
noncomputable def noise (sT sq : ℝ≥0) (T : ℕ) : Measure (Option (Fin T) → ℝ) :=
  noisePi fun o => o.elim sT fun _ => sq

/-- The output of AboveThreshold for the noise `ω`: the least `t` with `v t + y_t ≥ z`, or `none` ("never"). The value `v t` is the
query value minus the public threshold. -/
noncomputable def stop {T : ℕ} (v : Fin T → ℝ) (ω : Option (Fin T) → ℝ) : Option (Fin T) :=
  Fin.find? fun t => decide (ω none ≤ v t + ω (some t))

/-- The probability that the output is in the set `S` of outcomes. -/
noncomputable def prob (sT sq : ℝ≥0) {T : ℕ} (v : Fin T → ℝ) (S : Set (Option (Fin T))) : ℝ≥0∞ :=
  noise sT sq T {ω | stop v ω ∈ S}

theorem stop_eq_some_iff {T : ℕ} {v : Fin T → ℝ} {ω : Option (Fin T) → ℝ} {t : Fin T} :
    stop v ω = some t ↔ ω none ≤ v t + ω (some t) ∧ ∀ i < t, v i + ω (some i) < ω none := by
  simp [stop]

theorem stop_eq_none_iff {T : ℕ} {v : Fin T → ℝ} {ω : Option (Fin T) → ℝ} :
    stop v ω = none ↔ ∀ i, v i + ω (some i) < ω none := by
  simp [stop]

instance (sT sq : ℝ≥0) (T : ℕ) : IsProbabilityMeasure (noise sT sq T) := by
  unfold noise noisePi; infer_instance

theorem measurableSet_stop_eq {T : ℕ} (v : Fin T → ℝ) (o : Option (Fin T)) :
    MeasurableSet {ω | stop v ω = o} := by
  cases o with
  | none =>
    simp only [stop_eq_none_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)
  | some t =>
    simp only [stop_eq_some_iff, Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurableSet_stop_mem {T : ℕ} (v : Fin T → ℝ) (S : Set (Option (Fin T))) :
    MeasurableSet {ω | stop v ω ∈ S} := by
  have : {ω | stop v ω ∈ S} = ⋃ o ∈ S, {ω | stop v ω = o} := by ext ω; simp
  rw [this]
  exact S.toFinite.measurableSet_biUnion fun o _ => measurableSet_stop_eq v o

open Classical in
/-- The probability of a set of outcomes is the sum over its outcomes. -/
theorem prob_eq_sum (sT sq : ℝ≥0) {T : ℕ} (v : Fin T → ℝ) (S : Set (Option (Fin T))) :
    prob sT sq v S = ∑ o, if o ∈ S then prob sT sq v {o} else 0 := by
  have : {ω | stop v ω ∈ S} = ⋃ o ∈ Finset.univ.filter (· ∈ S), {ω | stop v ω = o} := by ext ω; simp
  rw [prob, this, measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_left.2 fun ω h1 h2 => hab (h1.symm.trans h2))
    fun o _ => measurableSet_stop_eq v o, Finset.sum_filter]
  rfl

/-! ### The shift bound -/

/-- If the shift by `a` maps the event `E` into the event `E'`, then the Gaussian profile of the whitened shift bounds the cost. -/
private lemma shift_event {ι : Type*} [Fintype ι] (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) (a : ι → ℝ) {E E' : Set (ι → ℝ)}
    (hE' : MeasurableSet E') (h : ∀ ω ∈ E, ω + a ∈ E') (ε : ℝ) :
    noisePi s E ≤ ENNReal.ofReal (Real.exp ε) * noisePi s E' + gdpProfile ε √(∑ i, (a i / s i) ^ 2) := by
  have h1 : shiftMix (Measure.dirac a) s = (noisePi s).map (fun x => x + a) := by
    rw [shiftMix, Measure.dirac_bind (measurable_pi_gaussian _), noisePi]
    have h2 : ∀ i, (gaussianReal 0 (s i ^ 2)).map (fun x => x + a i) = gaussianReal (a i) (s i ^ 2) := by
      intro i; rw [gaussianReal_map_add_const, zero_add]
    have h3 : ∀ i, SigmaFinite ((gaussianReal 0 (s i ^ 2)).map (fun x => x + a i)) := by
      intro i; rw [h2]; infer_instance
    have h4 := Measure.pi_map_pi (μ := fun i => gaussianReal 0 (s i ^ 2)) (f := fun i x => x + a i)
      (fun i => by fun_prop)
    simp only [h2] at h4
    exact h4.symm
  have h2 : noisePi s E ≤ shiftMix (Measure.dirac a) s E' := by
    rw [h1, Measure.map_apply (by fun_prop) hE']
    exact measure_mono h
  refine h2.trans ((apply_le_hockeyStick ε _ (noisePi s) hE').trans (le_of_eq ?_))
  rw [curve_dirac a s hs, EuclideanSpace.norm_eq]
  simp [div_pow]

/-- The shift that adds `a` to the threshold noise and `c` to the noise of check `t`. -/
private def shiftAt {T : ℕ} (a c : ℝ) (t : Fin T) : Option (Fin T) → ℝ :=
  fun o => o.elim a fun i => if i = t then c else 0

private lemma sum_shiftAt {T : ℕ} (sT sq : ℝ≥0) (a c : ℝ) (t : Fin T) :
    ∑ i, (shiftAt a c t i / ((i.elim sT fun _ => sq : ℝ≥0) : ℝ)) ^ 2 = (a / sT) ^ 2 + (c / sq) ^ 2 := by
  rw [Fintype.sum_option, Finset.sum_eq_single t]
  · simp [shiftAt]
  · intro b _ hb; simp [shiftAt, hb]
  · simp

private lemma scales_ne {T : ℕ} {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) (o : Option (Fin T)) :
    (o.elim sT fun _ => sq : ℝ≥0) ≠ 0 := by
  cases o <;> simp [hT.ne', hq.ne']

/-- The cost of one outcome `some t`: move the threshold noise by `a` and the noise of check `t` by `c`. -/
private lemma prob_some_le {T : ℕ} {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) {v v' : Fin T → ℝ} {a c : ℝ} (t : Fin T)
    (h1 : ∀ i, v' i ≤ v i + a) (h2 : v t + a ≤ v' t + c) (ε : ℝ) :
    prob sT sq v {some t} ≤ ENNReal.ofReal (Real.exp ε) * prob sT sq v' {some t}
      + gdpProfile ε √((a / sT) ^ 2 + (c / sq) ^ 2) := by
  rw [← sum_shiftAt sT sq a c t]
  refine shift_event _ (scales_ne hT hq) (shiftAt a c t) (measurableSet_stop_mem v' _) (fun ω hω => ?_) ε
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, stop_eq_some_iff] at hω ⊢
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [shiftAt, Pi.add_apply, Option.elim, ite_true]; linarith [hω.1]
  · simp only [shiftAt, Pi.add_apply, Option.elim, ite_eq_right hi.ne]; linarith [hω.2 i hi, h1 i]

/-- The cost of the outcome "never": move only the threshold noise. -/
private lemma prob_none_le {T : ℕ} {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) {v v' : Fin T → ℝ} {a : ℝ}
    (h1 : ∀ i, v' i ≤ v i + a) (ε : ℝ) :
    prob sT sq v {none} ≤ ENNReal.ofReal (Real.exp ε) * prob sT sq v' {none} + gdpProfile ε √((a / sT) ^ 2) := by
  have hsum : ∑ i : Option (Fin T), ((i.elim a fun _ => 0 : ℝ) / ((i.elim sT fun _ => sq : ℝ≥0) : ℝ)) ^ 2 = (a / sT) ^ 2 := by
    rw [Fintype.sum_option]; simp
  rw [← hsum]
  refine shift_event _ (scales_ne hT hq) (fun i => i.elim a fun _ => 0) (measurableSet_stop_mem v' _) (fun ω hω => ?_) ε
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, stop_eq_none_iff] at hω ⊢
  intro i
  simp only [Pi.add_apply, Option.elim]; linarith [hω i, h1 i]

/-- The sum over the outcomes. -/
private lemma prob_le_of_outcomes {T : ℕ} {sT sq : ℝ≥0} {v v' : Fin T → ℝ} {c d d' : ℝ≥0∞}
    (h1 : ∀ t, prob sT sq v {some t} ≤ c * prob sT sq v' {some t} + d)
    (h2 : prob sT sq v {none} ≤ c * prob sT sq v' {none} + d') (S : Set (Option (Fin T))) :
    prob sT sq v S ≤ c * prob sT sq v' S + T * d + d' := by
  classical
  rw [prob_eq_sum sT sq v, prob_eq_sum sT sq v']
  have h3 : ∀ o : Option (Fin T), (if o ∈ S then prob sT sq v {o} else 0) ≤
      c * (if o ∈ S then prob sT sq v' {o} else 0) + o.elim d' fun _ => d := by
    intro o
    split_ifs
    · cases o with
      | none => exact h2
      | some t => exact h1 t
    · exact zero_le
  refine (Finset.sum_le_sum fun o _ => h3 o).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_option (fun o : Option (Fin T) => (o.elim d' fun _ => d : ℝ≥0∞))]
  simp [add_assoc, add_comm]

private lemma gdpProfile_mono (ε : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : gdpProfile ε a ≤ gdpProfile ε b :=
  (gdpProfile_strictMonoOn ε).monotoneOn ha (ha.trans hab) hab

/-- **The finite bound, mixed directions.** `T` checks, `|v t - v' t| ≤ 1` for each check. For each budget `ε` and each set `S` of
outcomes, the cost is at most `T` times the profile of one Gaussian mechanism with `μ0² = 1/sT² + 4/sq²`, plus the profile of the
threshold noise. -/
theorem prob_le_mixed {T : ℕ} {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) {v v' : Fin T → ℝ} (h : ∀ t, |v t - v' t| ≤ 1)
    (ε : ℝ) (S : Set (Option (Fin T))) :
    prob sT sq v S ≤ ENNReal.ofReal (Real.exp ε) * prob sT sq v' S
      + T * deltaGauss ε √(1 / sT ^ 2 + 4 / sq ^ 2) + deltaGauss ε (1 / sT) := by
  have hT' : (0 : ℝ) < sT := hT
  have hq' : (0 : ℝ) < sq := hq
  have h' := fun t => abs_le.1 (h t)
  refine prob_le_of_outcomes (fun t => ?_) ?_ S
  · have := prob_some_le hT hq (v := v) (v' := v') (a := 1) (c := 2) t (fun i => by linarith [h' i])
      (by linarith [h' t]) ε
    rwa [gdpProfile_of_pos (by positivity), div_pow, div_pow, one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  · have := prob_none_le hT hq (v := v) (v' := v') (a := 1) (fun i => by linarith [h' i]) ε
    rwa [Real.sqrt_sq (by positivity), gdpProfile_of_pos (by positivity)] at this

/-- **The finite bound, one direction.** `T` checks. All queries move up by at most one, or all queries move down by at most one.
Then the parameter is `μ1² = 1/sT² + 1/sq²`. -/
theorem prob_le_same {T : ℕ} {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) {v v' : Fin T → ℝ}
    (h : (∀ t, v t ≤ v' t ∧ v' t ≤ v t + 1) ∨ ∀ t, v' t ≤ v t ∧ v t ≤ v' t + 1) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Set (Option (Fin T))) :
    prob sT sq v S ≤ ENNReal.ofReal (Real.exp ε) * prob sT sq v' S
      + T * deltaGauss ε √(1 / sT ^ 2 + 1 / sq ^ 2) + deltaGauss ε (1 / sT) := by
  have hT' : (0 : ℝ) < sT := hT
  have hq' : (0 : ℝ) < sq := hq
  rcases h with h | h
  · refine prob_le_of_outcomes (fun t => ?_) ?_ S
    · have := prob_some_le hT hq (v := v) (v' := v') (a := 1) (c := 1) t (fun i => (h i).2) (by linarith [h t]) ε
      rwa [gdpProfile_of_pos (by positivity), div_pow, div_pow, one_pow] at this
    · have := prob_none_le hT hq (v := v) (v' := v') (a := 1) (fun i => (h i).2) ε
      rwa [Real.sqrt_sq (by positivity), gdpProfile_of_pos (by positivity)] at this
  · refine prob_le_of_outcomes (fun t => ?_) ?_ S
    · refine (prob_some_le hT hq (v := v) (v' := v') (a := 0) (c := 1) t (fun i => by linarith [h i])
        (by linarith [h t]) ε).trans ?_
      rw [← gdpProfile_of_pos (by positivity)]
      gcongr
      refine gdpProfile_mono ε (by positivity) (Real.sqrt_le_sqrt ?_)
      rw [div_pow, div_pow, one_pow]
      simp
    · refine (prob_none_le hT hq (v := v) (v' := v') (a := 0) (fun i => by linarith [h i]) ε).trans ?_
      rw [show gdpProfile ε √((0 / (sT : ℝ)) ^ 2) = 0 by simp [gdpProfile, hε]]
      gcongr
      exact zero_le

/-! ### Explicit constants -/

private lemma Phi_neg_le_exp {z : ℝ} (hz : 0 ≤ z) : Phi (-z) ≤ Real.exp (-(z ^ 2) / 2) := by
  have hi : Integrable (fun x : ℝ => Real.exp (-z * x)) (gaussianReal 0 1) := integrable_exp_mul_gaussianReal _
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x : ℝ => x) (-z) (neg_nonpos.2 hz) hi
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [NNReal.coe_one]
  ring

/-- A simple bound of the Gaussian profile: `δ_μ(ε) ≤ exp (-(ε - μ²/2)² / (2μ²))` for `ε ≥ μ²/2`. -/
theorem deltaGauss_le_exp {μ ε : ℝ} (hμ : 0 < μ) (hε : μ ^ 2 / 2 ≤ ε) :
    deltaGauss ε μ ≤ ENNReal.ofReal (Real.exp (-(ε - μ ^ 2 / 2) ^ 2 / (2 * μ ^ 2))) := by
  rw [deltaGauss, ← ofReal_Phi]
  refine tsub_le_self.trans (ENNReal.ofReal_le_ofReal ?_)
  have h := Phi_neg_le_exp (z := (ε - μ ^ 2 / 2) / μ) (div_nonneg (by linarith) hμ.le)
  have e1 : -ε / μ + μ / 2 = -((ε - μ ^ 2 / 2) / μ) := by field_simp; ring
  have e2 : -(ε - μ ^ 2 / 2) ^ 2 / (2 * μ ^ 2) = -(((ε - μ ^ 2 / 2) / μ) ^ 2) / 2 := by field_simp
  rwa [e1, e2]

/-- The Gaussian profile increases with the parameter. -/
theorem deltaGauss_mono (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : deltaGauss ε a ≤ deltaGauss ε b := by
  rw [← gdpProfile_of_pos ha, ← gdpProfile_of_pos (ha.trans_le hab)]
  exact gdpProfile_mono ε ha.le hab

/-- A budget that gives the level `δ / (T + 1)` for one Gaussian mechanism. -/
private lemma deltaGauss_le_div {T : ℕ} {μ ε δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : μ ^ 2 / 2 + μ * √(2 * Real.log ((T + 1) / δ)) ≤ ε) :
    deltaGauss ε μ ≤ ENNReal.ofReal (δ / (T + 1)) := by
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hL : 0 ≤ Real.log ((T + 1) / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith [T.cast_nonneg (α := ℝ)])
  set L := Real.log ((T + 1) / δ) with hLd
  have h0 : 0 ≤ μ * √(2 * L) := by positivity
  refine (deltaGauss_le_exp hμ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : δ / (T + 1) = Real.exp (-L) := by
    rw [hLd, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [h1, Real.exp_le_exp, div_le_iff₀ (by positivity)]
  have h2 : (μ * √(2 * L)) ^ 2 ≤ (ε - μ ^ 2 / 2) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  linarith

private lemma total_le {T : ℕ} {δ : ℝ} (hδ : 0 < δ) {x a b : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (δ / (T + 1)))
    (hb : b ≤ a) : x + T * a + b ≤ x + ENNReal.ofReal δ := by
  rw [add_assoc]
  gcongr
  calc T * a + b ≤ T * ENNReal.ofReal (δ / (T + 1)) + ENNReal.ofReal (δ / (T + 1)) := by gcongr; exact hb.trans ha
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp

private lemma inv_le_sqrt {sT : ℝ} {x : ℝ} (hx : 0 ≤ x) : 1 / sT ≤ √(1 / sT ^ 2 + x) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, one_pow]; linarith

/-- **The rule for practice, mixed directions.** `T` checks, any two scales, `0 < δ ≤ 1`: the guarantee `(ε, δ)` holds for each
`ε ≥ μ0²/2 + μ0 √(2 ln ((T+1)/δ))` with `μ0² = 1/sT² + 4/sq²`. -/
theorem approx_mixed {T : ℕ} {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) {v v' : Fin T → ℝ} (h : ∀ t, |v t - v' t| ≤ 1)
    {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : (1 / sT ^ 2 + 4 / sq ^ 2 : ℝ) / 2 + √(1 / sT ^ 2 + 4 / sq ^ 2) * √(2 * Real.log ((T + 1) / δ)) ≤ ε)
    (S : Set (Option (Fin T))) :
    prob sT sq v S ≤ ENNReal.ofReal (Real.exp ε) * prob sT sq v' S + ENNReal.ofReal δ := by
  have hT' : (0 : ℝ) < sT := hT
  have hμ : 0 < √(1 / (sT : ℝ) ^ 2 + 4 / sq ^ 2) := by positivity
  refine (prob_le_mixed hT hq h ε S).trans (total_le hδ (deltaGauss_le_div hμ hδ hδ1 ?_)
    (deltaGauss_mono ε (by positivity) (inv_le_sqrt (by positivity))))
  rwa [Real.sq_sqrt (by positivity)]

/-- **The rule for practice, one direction**, with `μ1² = 1/sT² + 1/sq²`. -/
theorem approx_same {T : ℕ} {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) {v v' : Fin T → ℝ}
    (h : (∀ t, v t ≤ v' t ∧ v' t ≤ v t + 1) ∨ ∀ t, v' t ≤ v t ∧ v t ≤ v' t + 1) {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : (1 / sT ^ 2 + 1 / sq ^ 2 : ℝ) / 2 + √(1 / sT ^ 2 + 1 / sq ^ 2) * √(2 * Real.log ((T + 1) / δ)) ≤ ε)
    (S : Set (Option (Fin T))) :
    prob sT sq v S ≤ ENNReal.ofReal (Real.exp ε) * prob sT sq v' S + ENNReal.ofReal δ := by
  have hT' : (0 : ℝ) < sT := hT
  have hμ : 0 < √(1 / (sT : ℝ) ^ 2 + 1 / sq ^ 2) := by positivity
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  refine (prob_le_same hT hq h hε0 S).trans (total_le hδ (deltaGauss_le_div hμ hδ hδ1 ?_)
    (deltaGauss_mono ε (by positivity) (inv_le_sqrt (by positivity))))
  rwa [Real.sq_sqrt (by positivity)]

/-- For `δ ≤ 1/(T+1)` the logarithm of `(T+1)/δ` is at most `2 ln (1/δ)`. -/
private lemma sqrt_log_le {T : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / (T + 1)) :
    √(2 * Real.log ((T + 1) / δ)) ≤ 2 * √(Real.log (1 / δ)) := by
  have hT : (0 : ℝ) < T + 1 := by positivity
  have h1 : (T + 1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hT] at hδ1; rw [le_div_iff₀ hδ]; linarith
  have h2 : Real.log ((T + 1) / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_eq_mul_one_div]
    gcongr
  calc √(2 * Real.log ((T + 1) / δ)) ≤ √(2 ^ 2 * Real.log (1 / δ)) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 * √(Real.log (1 / δ)) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma le_one_of_le_inv {T : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1 / (T + 1)) : δ ≤ 1 :=
  hδ1.trans (div_le_one_of_le₀ (by linarith [T.cast_nonneg (α := ℝ)]) (by positivity))

/-- **The scales `2/ε₀` and `4/ε₀`, one direction.** `T` checks and `0 < δ ≤ 1/(T+1)`. The constants are `5/32` and `√5/2`. -/
theorem approx_same_scales {T : ℕ} {ε₀ : ℝ≥0} (h0 : 0 < ε₀) {v v' : Fin T → ℝ}
    (h : (∀ t, v t ≤ v' t ∧ v' t ≤ v t + 1) ∨ ∀ t, v' t ≤ v t ∧ v t ≤ v' t + 1) {ε δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / (T + 1)) (hε : 5 * ε₀ ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log (1 / δ)) ≤ ε)
    (S : Set (Option (Fin T))) :
    prob (2 / ε₀) (4 / ε₀) v S ≤ ENNReal.ofReal (Real.exp ε) * prob (2 / ε₀) (4 / ε₀) v' S + ENNReal.ofReal δ := by
  have h0' : (0 : ℝ) < ε₀ := h0
  refine approx_same (by positivity) (by positivity) h hδ (le_one_of_le_inv hδ1) (le_trans ?_ hε) S
  have e : (1 / ((2 / ε₀ : ℝ≥0) : ℝ) ^ 2 + 1 / ((4 / ε₀ : ℝ≥0) : ℝ) ^ 2) = 5 * (ε₀ / 4) ^ 2 := by
    push_cast; field_simp; ring
  rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have := mul_le_mul_of_nonneg_left (sqrt_log_le hδ hδ1) (by positivity : 0 ≤ √5 * (ε₀ / 4 : ℝ))
  linarith

/-- **The scales `2/ε₀` and `4/ε₀`, mixed directions.** `T` checks and `0 < δ ≤ 1/(T+1)`. The constants are `1/4` and `√2`. -/
theorem approx_mixed_scales {T : ℕ} {ε₀ : ℝ≥0} (h0 : 0 < ε₀) {v v' : Fin T → ℝ} (h : ∀ t, |v t - v' t| ≤ 1)
    {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / (T + 1)) (hε : ε₀ ^ 2 / 4 + √2 * ε₀ * √(Real.log (1 / δ)) ≤ ε)
    (S : Set (Option (Fin T))) :
    prob (2 / ε₀) (4 / ε₀) v S ≤ ENNReal.ofReal (Real.exp ε) * prob (2 / ε₀) (4 / ε₀) v' S + ENNReal.ofReal δ := by
  have h0' : (0 : ℝ) < ε₀ := h0
  refine approx_mixed (by positivity) (by positivity) h hδ (le_one_of_le_inv hδ1) (le_trans ?_ hε) S
  have e : (1 / ((2 / ε₀ : ℝ≥0) : ℝ) ^ 2 + 4 / ((4 / ε₀ : ℝ≥0) : ℝ) ^ 2) = 2 * (ε₀ / 2) ^ 2 := by
    push_cast; field_simp; ring
  rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have := mul_le_mul_of_nonneg_left (sqrt_log_le hδ hδ1) (by positivity : 0 ≤ √2 * (ε₀ / 2 : ℝ))
  linarith

/-! ### Blocks of equal queries -/

/-- The normal tail decreases fast: `Φ(-(b + s)) ≤ e^{-sb} Φ(-b)`. -/
private lemma tail_shift {s : ℝ} (hs : 0 < s) (b : ℝ) : Phi (-(b + s)) ≤ Real.exp (-(s * b)) * Phi (-b) := by
  have h := gaussCall_nonneg s (Real.exp (s * (b + s) - s ^ 2 / 2))
  rw [gaussCall_eq hs] at h
  have e1 : -(s * (b + s) - s ^ 2 / 2) / s + s / 2 = -b := by field_simp; ring
  have e2 : -(s * (b + s) - s ^ 2 / 2) / s - s / 2 = -(b + s) := by field_simp; ring
  rw [e1, e2] at h
  have h1 : Real.exp (s * b) * Phi (-(b + s)) ≤ Phi (-b) := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Phi_pos _).le) (sub_nonneg.1 h)
    nlinarith [sq_nonneg s]
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

/-- The numbers `b n` with `n Φ(-b n) = 1`. They tend to infinity. -/
private lemma exists_level : ∃ b : ℕ → ℝ, (∀ n, 2 ≤ n → Phi (-b n) = 1 / n) ∧ Tendsto b atTop atTop := by
  have hex : ∀ n : ℕ, ∃ b, 2 ≤ n → Phi (-b) = 1 / n := by
    intro n
    by_cases hn : 2 ≤ n
    · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (1 : ℝ) / n < 1 := by rw [div_lt_one (by linarith)]; linarith
      have h2 : (0 : ℝ) < 1 / n := by positivity
      obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge continuous_Phi
        ((tendsto_Phi_atBot.eventually (gt_mem_nhds h2)).exists.imp fun _ h => h.le)
        ((tendsto_Phi_atTop.eventually (lt_mem_nhds h1)).exists.imp fun _ h => h.le)
      exact ⟨-x, fun _ => by rw [neg_neg, hx]⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose b hb using hex
  refine ⟨b, hb, tendsto_atTop.2 fun M => ?_⟩
  filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (Phi_pos (-M))),
    eventually_ge_atTop 2] with n hn h2
  rw [← hb n h2] at hn
  linarith [Phi_strictMono.lt_iff_lt.1 hn]

/-- The largest of `n` standard normal variables concentrates at `b n`: the upper side. -/
private lemma one_sub_le_pow {b s : ℝ} {n : ℕ} (hn : 2 ≤ n) (hb : Phi (-b) = 1 / n) (hs : 0 < s) :
    1 - Real.exp (-(s * b)) ≤ Phi (b + s) ^ n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 := tail_shift hs b
  rw [hb, mul_one_div, le_div_iff₀ hn0, Phi_neg] at h1
  have h2 := one_add_mul_le_pow (a := Phi (b + s) - 1) (by linarith [Phi_pos (b + s)]) n
  rw [add_sub_cancel] at h2
  linarith

/-- The largest of `n` standard normal variables concentrates at `b n`: the lower side. -/
private lemma pow_le_exp {b s : ℝ} {n : ℕ} (hn : 2 ≤ n) (hb : Phi (-b) = 1 / n) (hs : 0 < s) :
    Phi (b - s) ^ n ≤ Real.exp (-Real.exp (s * (b - s))) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 := tail_shift hs (b - s)
  rw [sub_add_cancel, hb, Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ hn0 (Real.exp_pos _), one_mul, Phi_neg] at h1
  calc Phi (b - s) ^ n ≤ Real.exp (-(1 - Phi (b - s))) ^ n := by
        refine pow_le_pow_left₀ (Phi_pos _).le ?_ n
        have := Real.add_one_le_exp (-(1 - Phi (b - s)))
        linarith
    _ = Real.exp (-((1 - Phi (b - s)) * n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg h1)

private lemma tendsto_pow_one {b : ℕ → ℝ} (hb : ∀ n, 2 ≤ n → Phi (-b n) = 1 / n) (hbt : Tendsto b atTop atTop) {s : ℝ}
    (hs : 0 < s) : Tendsto (fun n => Phi (b n + s) ^ n) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n => 1 - Real.exp (-(s * b n))) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hbt.const_mul_atTop hs)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le)
  filter_upwards [eventually_ge_atTop 2] with n hn using one_sub_le_pow hn (hb n hn) hs

private lemma tendsto_pow_zero {b : ℕ → ℝ} (hb : ∀ n, 2 ≤ n → Phi (-b n) = 1 / n) (hbt : Tendsto b atTop atTop) {s : ℝ}
    (hs : 0 < s) : Tendsto (fun n => Phi (b n - s) ^ n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => s * (b n - s)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-s) hbt).const_mul_atTop hs
  have hup : Tendsto (fun n => Real.exp (-Real.exp (s * (b n - s)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp h1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => pow_nonneg (Phi_pos _).le _) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn using pow_le_exp hn (hb n hn) hs

/-- The normal law with standard deviation `s`, on a half line. -/
private lemma gauss_Iic {s : ℝ≥0} (hs : 0 < s) (c : ℝ) :
    gaussianReal 0 (s ^ 2) (Iic (s * c)) = ENNReal.ofReal (Phi c) := by
  have hs' : (0 : ℝ) < s := hs
  have h : (gaussianReal 0 1).map (fun x => (s : ℝ) * x) = gaussianReal 0 (s ^ 2) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iic, Phi, ofReal_measureReal]
  congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Iic]; exact mul_le_mul_iff_right₀ hs'

/-- The threshold noise and the noise of the checks are independent. `m` blocks of `n` checks, and one set for each block. -/
private lemma noise_block (sT sq : ℝ≥0) {m n : ℕ} (A : Set ℝ) (B : Fin m → Set ℝ) :
    noise sT sq (m * n) {ω | ω none ∈ A ∧ ∀ t : Fin (m * n), ω (some t) ∈ B t.divNat}
      = gaussianReal 0 (sT ^ 2) A * ∏ k, gaussianReal 0 (sq ^ 2) (B k) ^ n := by
  have h : {ω : Option (Fin (m * n)) → ℝ | ω none ∈ A ∧ ∀ t : Fin (m * n), ω (some t) ∈ B t.divNat}
      = Set.pi univ fun o : Option (Fin (m * n)) => o.elim A fun t => B t.divNat := by
    ext ω; simp [Set.mem_pi, Option.forall]
  rw [h, noise, noisePi, Measure.pi_pi, Fintype.prod_option]
  congr 1
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  have : ∀ i : Fin n, (finProdFinEquiv (k, i)).divNat = k := fun i =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k, i))
  simp [this]

/-- All noise values of block `k` are at most `sq c`. -/
private def low (sq : ℝ≥0) {m n : ℕ} (k : Fin m) (c : ℝ) : Set (Option (Fin (m * n)) → ℝ) :=
  {ω | ∀ t : Fin (m * n), t.divNat = k → ω (some t) ≤ sq * c}

private lemma measurableSet_low (sq : ℝ≥0) {m n : ℕ} (k : Fin m) (c : ℝ) : MeasurableSet (low sq (n := n) k c) := by
  simp only [low, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)

private lemma noise_low (sT : ℝ≥0) {sq : ℝ≥0} (hq : 0 < sq) {m n : ℕ} (k : Fin m) (c : ℝ) :
    noise sT sq (m * n) (low sq k c) = ENNReal.ofReal (Phi c ^ n) := by
  classical
  have h := noise_block sT sq (n := n) univ (fun j : Fin m => if j = k then Iic (sq * c) else univ)
  have e : {ω : Option (Fin (m * n)) → ℝ | ω none ∈ univ ∧
      ∀ t : Fin (m * n), ω (some t) ∈ (if t.divNat = k then Iic (sq * c) else univ : Set ℝ)} = low sq k c := by
    ext ω
    simp only [mem_univ, true_and, low, Set.mem_ofPred_eq]
    refine forall_congr' fun t => ?_
    split_ifs with h <;> simp [h]
  rw [← e, h, measure_univ, one_mul, Finset.prod_eq_single k, ite_eq_left rfl, gauss_Iic hq, ENNReal.ofReal_pow (Phi_pos _).le]
  · intro j _ hj; simp [hj]
  · simp

/-- Which block stops the run. The checks of block `k` have the value `L k - sq b`. The largest noise of each block is close to `sq b`.
Block `k₀` is the least block with a level above `z`. -/
private lemma stop_in_block {sq : ℝ≥0} {m n : ℕ} {L : Fin m → ℝ} {b s : ℝ} {ω : Option (Fin (m * n)) → ℝ}
    (h1 : ∀ k, ω ∈ low sq k (b + s)) (h2 : ∀ k, ω ∉ low sq k (b - s)) {k₀ : Fin m} (hk : ω none ≤ L k₀ - sq * s)
    (hlt : ∀ k < k₀, L k + sq * s < ω none) :
    ∃ t, stop (fun t : Fin (m * n) => L t.divNat - sq * b) ω = some t ∧ t.divNat = k₀ := by
  have h3 := h2 k₀
  simp only [low, Set.mem_ofPred_eq, not_forall, not_le] at h3
  obtain ⟨t₁, ht₁, h3⟩ := h3
  have hfire : ω none ≤ L t₁.divNat - sq * b + ω (some t₁) := by rw [ht₁]; linarith
  cases h : stop (fun t : Fin (m * n) => L t.divNat - sq * b) ω with
  | none => exact absurd (stop_eq_none_iff.1 h t₁) (not_lt.2 hfire)
  | some t =>
    obtain ⟨h4, h5⟩ := stop_eq_some_iff.1 h
    refine ⟨t, rfl, ?_⟩
    have h6 : t ≤ t₁ := not_lt.1 fun hlt => absurd (h5 t₁ hlt) (not_lt.2 hfire)
    have h7 : t.divNat ≤ k₀ := by
      rw [← ht₁]; exact Nat.div_le_div_right (c := n) h6
    refine h7.eq_of_not_lt fun h8 => ?_
    have := h1 t.divNat t rfl
    linarith [hlt _ h8]

/-! ### The collapse without a bound on the number of checks -/

/-- The values of the threshold noise that are not near an integer and not large. -/
private def goodZ (K : ℕ) : Set ℝ := {z | |z| < K ∧ 1 / (K + 1 : ℝ) < Int.fract z ∧ Int.fract z < 1 - 1 / (K + 1 : ℝ)}

private lemma measurableSet_goodZ (K : ℕ) : MeasurableSet (goodZ K) := by
  have h1 : MeasurableSet {z : ℝ | |z| < K} := measurableSet_lt (by fun_prop) measurable_const
  have h2 : MeasurableSet {z : ℝ | 1 / (K + 1 : ℝ) < Int.fract z} := measurableSet_lt measurable_const measurable_fract
  have h3 : MeasurableSet {z : ℝ | Int.fract z < 1 - 1 / (K + 1 : ℝ)} := measurableSet_lt measurable_fract measurable_const
  exact h1.inter (h2.inter h3)

private lemma tendsto_goodZ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Tendsto (fun K => ν (goodZ K)) atTop (𝓝 1) := by
  have hmono : Monotone goodZ := by
    intro K K' h z hz
    have h' : (K : ℝ) ≤ K' := by exact_mod_cast h
    have h2 : 1 / (K' + 1 : ℝ) ≤ 1 / (K + 1) := by gcongr
    exact ⟨hz.1.trans_le h', h2.trans_lt hz.2.1, hz.2.2.trans_le (by linarith)⟩
  have h := tendsto_measure_iUnion_atTop (μ := ν) hmono
  have h1 : ν (⋃ K, goodZ K) = 1 := by
    have hc : (range ((↑) : ℤ → ℝ))ᶜ ⊆ ⋃ K, goodZ K := by
      intro z hz
      have h0 : 0 < Int.fract z := by
        refine (Int.fract_nonneg z).lt_of_ne fun h0 => hz ?_
        exact ⟨⌊z⌋, by linarith [Int.floor_add_fract z]⟩
      have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      obtain ⟨K, h2, h3, h4⟩ := ((tendsto_natCast_atTop_atTop.eventually_gt_atTop |z|).and
        ((ht.eventually (gt_mem_nhds h0)).and (ht.eventually (gt_mem_nhds (sub_pos.2 (Int.fract_lt_one z)))))).exists
      exact mem_iUnion.2 ⟨K, h2, h3, by linarith⟩
    refine le_antisymm prob_le_one (le_trans (le_of_eq ?_) (measure_mono hc))
    exact ((prob_compl_eq_one_iff (countable_range _).measurableSet).2 ((countable_range _).measure_zero ν)).symm
  rwa [h1] at h

/-- **The collapse, one direction.** For all scales and each `η > 0` there are a number `T` of checks, query values `v` and `v'` with
`v t - 1 ≤ v' t ≤ v t`, and a set `A` of outcomes that has probability at least `1 - η` for `v` and at most `η` for `v'`. -/
theorem exists_separation {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) {η : ℝ} (hη : 0 < η) :
    ∃ (T : ℕ) (v v' : Fin T → ℝ) (A : Set (Option (Fin T))), (∀ t, v t - 1 ≤ v' t ∧ v' t ≤ v t) ∧
      1 - η ≤ (prob sT sq v A).toReal ∧ (prob sT sq v' A).toReal ≤ η := by
  have hq' : (0 : ℝ) < sq := hq
  -- the threshold noise
  have : NullSingletonClass (gaussianReal 0 (sT ^ 2)) := nullSingletonClass_gaussianReal (pow_ne_zero 2 hT.ne')
  obtain ⟨K, hK⟩ := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (tendsto_goodZ (gaussianReal 0 (sT ^ 2)))).eventually (lt_mem_nhds (by simp [hη] : 1 - η / 2 < (1 : ℝ≥0∞).toReal)) |>.exists
  simp only [Function.comp] at hK
  set d : ℝ := 1 / (K + 1) with hd
  have hd0 : 0 < d := by positivity
  set s : ℝ := d / sq with hs
  have hs0 : 0 < s := by positivity
  have hsd : sq * s = d := by rw [hs]; field_simp
  -- the length of the blocks
  obtain ⟨b, hb, hbt⟩ := exists_level
  set m := 2 * (2 * K + 1) with hm
  have hlim : Tendsto (fun n => (m : ℝ) * ((1 - Phi (b n + s) ^ n) + Phi (b n - s) ^ n)) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_one hb hbt hs0).const_sub 1).add (tendsto_pow_zero hb hbt hs0)).const_mul (m : ℝ)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hη))).exists
  -- the good event
  set G : Set (Option (Fin (m * n)) → ℝ) :=
    {ω | ω none ∈ goodZ K} ∩ ⋂ k : Fin m, (low sq k (b n + s) ∩ (low sq k (b n - s))ᶜ) with hG
  have hZ : MeasurableSet {ω : Option (Fin (m * n)) → ℝ | ω none ∈ goodZ K} :=
    (by fun_prop : Measurable fun ω : Option (Fin (m * n)) → ℝ => ω none) (measurableSet_goodZ K)
  have hGm : MeasurableSet G := hZ.inter
    (MeasurableSet.iInter fun k => (measurableSet_low _ _ _).inter (measurableSet_low _ _ _).compl)
  have hGc : (noise sT sq (m * n)).real Gᶜ ≤ η := by
    have h1 : Gᶜ ⊆ {ω | ω none ∈ goodZ K}ᶜ ∪ ⋃ k : Fin m, ((low sq k (b n + s))ᶜ ∪ low sq k (b n - s)) := by
      rw [hG, compl_inter, compl_iInter]
      simp only [compl_inter, compl_compl, subset_rfl]
    have h2 : (noise sT sq (m * n)).real {ω | ω none ∈ goodZ K} = (gaussianReal 0 (sT ^ 2) (goodZ K)).toReal := by
      have h := noise_block sT sq (n := n) (goodZ K) (fun _ : Fin m => univ)
      simp only [mem_univ, implies_true, and_true, measure_univ, one_pow, Finset.prod_const_one, mul_one] at h
      rw [measureReal_def, h]
    have h3 : ∀ (k : Fin m) c, (noise sT sq (m * n)).real (low sq k c) = Phi c ^ n := fun k c => by
      rw [measureReal_def, noise_low sT hq, ENNReal.toReal_ofReal (pow_nonneg (Phi_pos _).le _)]
    calc _ ≤ _ := measureReal_mono h1
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ (1 - (gaussianReal 0 (sT ^ 2) (goodZ K)).toReal) + ∑ _k : Fin m, ((1 - Phi (b n + s) ^ n) + Phi (b n - s) ^ n) := by
          rw [probReal_compl_eq_one_sub hZ, h2]
          gcongr
          refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (measureReal_union_le _ _).trans (le_of_eq ?_)
          rw [probReal_compl_eq_one_sub (measurableSet_low _ _ _), h3, h3]
      _ ≤ η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith
  -- the levels of the blocks for the two data sets
  set L : Fin m → ℝ := fun k => ((k.val / 2 : ℕ) : ℝ) - K with hL
  set L' : Fin m → ℝ := fun k => ((k.val / 2 : ℕ) : ℝ) - K - if Even k.val then 1 else 0 with hL'
  have hz : ∀ ω ∈ G, ∃ j : ℕ, j < 2 * K ∧ (j : ℝ) - K + d < ω none ∧ ω none < (j : ℝ) + 1 - K - d := by
    intro ω hω
    obtain ⟨h1, h2, h3⟩ := hω.1
    have h4 := abs_lt.1 h1
    have h5 := Int.floor_add_fract (ω none)
    have h6 : -(K : ℤ) ≤ ⌊ω none⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h7 : ⌊ω none⌋ < (K : ℤ) := Int.floor_lt.2 (by push_cast; linarith)
    have h8 : ((⌊ω none⌋ + K).toNat : ℝ) = ⌊ω none⌋ + K := by
      have : ((⌊ω none⌋ + K).toNat : ℤ) = ⌊ω none⌋ + K := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    exact ⟨(⌊ω none⌋ + K).toNat, by omega, by rw [h8]; linarith, by rw [h8]; linarith⟩
  refine ⟨m * n, fun t => L t.divNat - sq * b n, fun t => L' t.divNat - sq * b n,
    {o | ∃ t : Fin (m * n), o = some t ∧ Even t.divNat.val}, fun t => ?_, ?_, ?_⟩
  · simp only [hL, hL']; split_ifs <;> constructor <;> linarith
  · have h1 : G ⊆ {ω | stop (fun t : Fin (m * n) => L t.divNat - sq * b n) ω ∈
        {o | ∃ t : Fin (m * n), o = some t ∧ Even t.divNat.val}} := by
      intro ω hω
      obtain ⟨j, hj, h2, h3⟩ := hz ω hω
      have h4 := fun k => mem_iInter.1 hω.2 k
      obtain ⟨t, ht, ht'⟩ := stop_in_block (L := L) (fun k => (h4 k).1) (fun k => (h4 k).2) (k₀ := ⟨2 * (j + 1), by omega⟩)
        (by simp only [hL, hsd, Nat.mul_div_cancel_left _ two_pos]; push_cast; linarith) (fun k hk => by
          have h5 : k.val / 2 ≤ j := by have : k.val < 2 * (j + 1) := hk; omega
          have h6 : ((k.val / 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast h5
          simp only [hL, hsd]; linarith)
      exact ⟨t, ht, by rw [ht']; exact even_two_mul _⟩
    have h2 := measureReal_mono (μ := noise sT sq (m * n)) h1
    rw [probReal_compl_eq_one_sub hGm] at hGc
    exact le_trans (by linarith) h2
  · have h1 : {ω | stop (fun t : Fin (m * n) => L' t.divNat - sq * b n) ω ∈
        {o | ∃ t : Fin (m * n), o = some t ∧ Even t.divNat.val}} ⊆ Gᶜ := by
      intro ω hmem hω
      obtain ⟨j, hj, h2, h3⟩ := hz ω hω
      have h4 := fun k => mem_iInter.1 hω.2 k
      obtain ⟨t, ht, ht'⟩ := stop_in_block (L := L') (fun k => (h4 k).1) (fun k => (h4 k).2)
        (k₀ := ⟨2 * (j + 1) + 1, by omega⟩)
        (by
          have h5 : (2 * (j + 1) + 1) / 2 = j + 1 := by omega
          have h6 : ¬ Even (2 * (j + 1) + 1) := by simp
          simp only [hL', hsd, h5, h6, ite_false]; push_cast; linarith) (fun k hk => by
          have hk' : k.val < 2 * (j + 1) + 1 := hk
          simp only [hL', hsd]
          split_ifs with he
          · have h5 : k.val / 2 ≤ j + 1 := by omega
            have h6 : ((k.val / 2 : ℕ) : ℝ) ≤ j + 1 := by exact_mod_cast h5
            linarith
          · have h5 : k.val / 2 ≤ j := by rw [Nat.not_even_iff_odd] at he; obtain ⟨r, hr⟩ := he; omega
            have h6 : ((k.val / 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast h5
            linarith)
      obtain ⟨t', h5, h6⟩ := hmem
      rw [ht, Option.some.injEq] at h5
      subst h5
      rw [ht'] at h6
      exact absurd h6 (by simp)
    exact (measureReal_mono h1).trans hGc

/-- **No bound free of `T`.** For all scales, each budget `ε` and each `η > 0` there are `T`, a pair with one direction, and a set `A`
of outcomes with `P_v(A) - e^ε P_{v'}(A) ≥ 1 - η`. -/
theorem exists_collapse {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) (ε : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (T : ℕ) (v v' : Fin T → ℝ), (∀ t, v t - 1 ≤ v' t ∧ v' t ≤ v t) ∧ ∃ A : Set (Option (Fin T)),
      1 - η ≤ (prob sT sq v A).toReal - Real.exp ε * (prob sT sq v' A).toReal := by
  have hc : 0 < 1 + Real.exp ε := by positivity
  obtain ⟨T, v, v', A, h, h1, h2⟩ := exists_separation hT hq (div_pos hη hc)
  refine ⟨T, v, v', h, A, ?_⟩
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
  have h4 : η / (1 + Real.exp ε) + Real.exp ε * (η / (1 + Real.exp ε)) = η := by field_simp
  linarith

/-- The same as a statement about a guarantee: if `(ε, δ)` holds for all `T` and all pairs with one direction, then `δ ≥ 1`. -/
theorem one_le_of_forall_checks {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq) {ε δ : ℝ}
    (h : ∀ (T : ℕ) (v v' : Fin T → ℝ), (∀ t, v t - 1 ≤ v' t ∧ v' t ≤ v t) → ∀ S : Set (Option (Fin T)),
      (prob sT sq v S).toReal ≤ Real.exp ε * (prob sT sq v' S).toReal + δ) : 1 ≤ δ := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨T, v, v', h1, A, h2⟩ := exists_collapse hT hq ε hη
  linarith [h T v v' h1 A]
/-! ### Mixed directions need larger constants than one direction -/

/-- Two blocks of `n` checks: the probability of a condition on the threshold noise, a condition on block `0`, and "one noise value of
block `1` is above `sq c`". -/
private lemma noise_two (sT : ℝ≥0) {sq : ℝ≥0} (hq : 0 < sq) {n : ℕ} {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (c : ℝ) : (noise sT sq (2 * n)).real {ω | (ω none ∈ A ∧ ∀ t : Fin (2 * n), t.divNat = 0 → ω (some t) ∈ B) ∧ ω ∉ low sq 1 c}
      = (gaussianReal 0 (sT ^ 2)).real A * (gaussianReal 0 (sq ^ 2)).real B ^ n * (1 - Phi c ^ n) := by
  set X : Set (Option (Fin (2 * n)) → ℝ) := {ω | ω none ∈ A ∧ ∀ t : Fin (2 * n), t.divNat = 0 → ω (some t) ∈ B} with hX
  have hXm : MeasurableSet X := by
    simp only [hX, Set.ofPred_and, Set.ofPred_forall]
    exact ((by fun_prop : Measurable fun ω : Option (Fin (2 * n)) → ℝ => ω none) hA).inter
      (MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
        (by fun_prop : Measurable fun ω : Option (Fin (2 * n)) → ℝ => ω (some t)) hB)
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have h1 : (noise sT sq (2 * n)).real X = (gaussianReal 0 (sT ^ 2)).real A * (gaussianReal 0 (sq ^ 2)).real B ^ n := by
    have h := noise_block sT sq (n := n) A (fun k : Fin 2 => if k = 0 then B else univ)
    have e : X = {ω : Option (Fin (2 * n)) → ℝ | ω none ∈ A ∧
        ∀ t : Fin (2 * n), ω (some t) ∈ (if t.divNat = 0 then B else univ : Set ℝ)} := by
      ext ω
      simp only [hX, Set.mem_ofPred_eq]
      refine and_congr_right fun _ => forall_congr' fun t => ?_
      split_ifs with h <;> simp [h]
    rw [measureReal_def, e, h, Fin.prod_univ_two]
    simp [measureReal_def]
  have h2 : (noise sT sq (2 * n)).real (X ∩ low sq 1 c)
      = (gaussianReal 0 (sT ^ 2)).real A * (gaussianReal 0 (sq ^ 2)).real B ^ n * Phi c ^ n := by
    have h := noise_block sT sq (n := n) A (fun k : Fin 2 => if k = 0 then B else Iic (sq * c))
    have e : X ∩ low sq 1 c = {ω : Option (Fin (2 * n)) → ℝ | ω none ∈ A ∧
        ∀ t : Fin (2 * n), ω (some t) ∈ (if t.divNat = 0 then B else Iic (sq * c) : Set ℝ)} := by
      ext ω
      simp only [hX, low, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc, ← forall_and]
      refine and_congr_right fun _ => forall_congr' fun t => ?_
      rcases two t.divNat with h | h <;> simp [h]
    rw [measureReal_def, e, h, Fin.prod_univ_two]
    simp [measureReal_def, gauss_Iic hq, (Phi_pos c).le, mul_assoc]
  have h3 := measureReal_inter_add_sdiff (μ := noise sT sq (2 * n)) (s := X) (measurableSet_low sq (n := n) (1 : Fin 2) c)
  have h4 : {ω | ω ∈ X ∧ ω ∉ low sq 1 c} = X \ low sq 1 c := rfl
  change (noise sT sq (2 * n)).real {ω | ω ∈ X ∧ ω ∉ low sq 1 c} = _
  rw [h4]
  linarith

/-- The six conditions on the level `b`; all are true for large `b`. -/
private lemma eventually_level {s : ℝ} (hs : 0 < s) : ∀ᶠ b : ℝ in atTop, 30 ≤ b ∧ Real.exp (-(s / 50 * (9 / 10 * b))) ≤ 1 / 4 ∧
    Real.exp (-(s / 200 * b)) ≤ 1 / 4 ∧ Real.exp (-Real.exp (s / 100 * (b - s / 100))) ≤ 1 / 4 ∧
    Real.exp (5 / 2 * s ^ 2 + 332 / 100 * s * b) * Real.exp (-(3472 / 1000 * s * b)) ≤ 1 / 16 ∧
    Real.exp (5 / 2 * s ^ 2 + 332 / 100 * s * b) * Real.exp (-Real.exp (s / 10 * (b - s / 10)))
      ≤ 1 / 4 * Real.exp (-(55 / 100 * b ^ 2)) := by
  have key : ∀ {f : ℝ → ℝ}, Tendsto f atTop atTop → ∀ {c : ℝ}, 0 < c → ∀ᶠ b in atTop, Real.exp (-f b) ≤ c :=
    fun hf c hc => ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hf).eventually (gt_mem_nhds hc)).mono fun _ h => h.le
  have lin : ∀ {a : ℝ}, 0 < a → Tendsto (fun b : ℝ => a * b) atTop atTop := fun ha => tendsto_id.const_mul_atTop ha
  have h1 := key (f := fun b => s / 50 * (9 / 10 * b)) ((lin (by norm_num)).const_mul_atTop (by positivity)) (c := 1 / 4) (by norm_num)
  have h2 := key (f := fun b => s / 200 * b) (lin (by positivity)) (c := 1 / 4) (by norm_num)
  have h3 := key (f := fun b => Real.exp (s / 100 * (b - s / 100)))
    (Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right _ (-(s / 100)) tendsto_id).const_mul_atTop (by positivity)))
    (c := 1 / 4) (by norm_num)
  have h4 := key (f := fun b => 152 / 1000 * s * b) (lin (by positivity)) (c := 1 / 16 * Real.exp (-(5 / 2 * s ^ 2))) (by positivity)
  -- the double exponential is larger than each multiple of `b ^ 2`
  set C : ℝ := 55 / 100 + 332 / 100 * s + 5 / 2 * s ^ 2 + 4 with hC
  have hC0 : 0 < C := by positivity
  have h5 := (isLittleO_pow_exp_pos_mul_atTop (k := 2) (b := s / 10) (by positivity)).def
    (c := Real.exp (-(s / 10 * (s / 10))) / C) (by positivity)
  filter_upwards [eventually_ge_atTop 30, h1, h2, h3, h4, h5] with b hb h1 h2 h3 h4 h5
  refine ⟨hb, h1, h2, h3, ?_, ?_⟩
  · calc _ = Real.exp (5 / 2 * s ^ 2) * Real.exp (-(152 / 1000 * s * b)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (5 / 2 * s ^ 2) * (1 / 16 * Real.exp (-(5 / 2 * s ^ 2))) := by gcongr
      _ = 1 / 16 := by rw [mul_left_comm, ← Real.exp_add]; simp
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hC0, ← Real.exp_add,
      show -(s / 10 * (s / 10)) + s / 10 * b = s / 10 * (b - s / 10) by ring] at h5
    have h6 : 5 / 2 * s ^ 2 + 332 / 100 * s * b + 55 / 100 * b ^ 2 + 4 ≤ b ^ 2 * C := by
      have h7 : b ≤ b ^ 2 := by nlinarith
      have h8 : 1 ≤ b ^ 2 := by nlinarith
      have h9 : s * b ≤ s * b ^ 2 := by gcongr
      have h10 : s ^ 2 * 1 ≤ s ^ 2 * b ^ 2 := by gcongr
      rw [hC]; nlinarith
    have h7 : Real.exp (-4) ≤ 1 / 4 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
    calc _ = Real.exp (5 / 2 * s ^ 2 + 332 / 100 * s * b - Real.exp (s / 10 * (b - s / 10))) := by
          rw [← Real.exp_add]; congr 1
      _ ≤ Real.exp (-4 + -(55 / 100 * b ^ 2)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-4) * Real.exp (-(55 / 100 * b ^ 2)) := Real.exp_add _ _
      _ ≤ _ := by gcongr

/-- A lower bound of the normal tail that is enough for `ln (1/Φ(-b)) ≤ 0.55 b²`. -/
private lemma tail_ge {b : ℝ} (hb : 30 ≤ b) : 4 * Real.exp (-(55 / 100 * b ^ 2)) ≤ Phi (-b) := by
  refine le_trans ?_ (mills_lt_Phi_neg (by linarith : 0 < b)).le
  have hpi : √(2 * Real.pi) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have hpi0 : 0 < √(2 * Real.pi) := by positivity
  have h1 : 24 * b ≤ Real.exp (5 / 100 * b ^ 2) := by
    have h := Real.pow_div_factorial_le_exp (5 / 100 * b ^ 2) (by positivity) 2
    refine le_trans ?_ h
    have h3 : (27000 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hb 3; norm_num at this; exact this
    have : 24 * b ≤ b * b ^ 3 / 800 := by nlinarith
    simp only [Nat.factorial]
    push_cast
    nlinarith
  have h2 : (24 * b)⁻¹ * 4 ≤ b / (1 + b ^ 2) * (√(2 * Real.pi))⁻¹ := by
    rw [inv_mul_eq_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 + b ^ 2) * √(2 * Real.pi) ≤ (1 + b ^ 2) * 3 := by gcongr
    nlinarith
  calc 4 * Real.exp (-(55 / 100 * b ^ 2)) = (Real.exp (5 / 100 * b ^ 2))⁻¹ * 4 * Real.exp (-b ^ 2 / 2) := by
        rw [← Real.exp_neg, mul_right_comm, ← Real.exp_add, mul_comm]; congr 2; ring
    _ ≤ (24 * b)⁻¹ * 4 * Real.exp (-b ^ 2 / 2) := by gcongr
    _ ≤ b / (1 + b ^ 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) := by gcongr
    _ = _ := by rw [phi_eq, mul_assoc]

/-- **The constants of one direction fail for mixed directions.** Scales `2/ε₀` and `4/ε₀`. For each `ε₀ > 0` there is `N₀` such that
for each even number `N ≥ N₀` of checks the bound of `approx_same_scales` with `δ = 1/(N+1)` fails for a pair `v`, `v'` with
`|v t - v' t| ≤ 1` and one set `A` of outcomes. -/
theorem same_scales_fail_mixed {ε₀ : ℝ≥0} (h0 : 0 < ε₀) : ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∃ v v' : Fin N → ℝ, (∀ t, |v t - v' t| ≤ 1) ∧ ∃ A : Set (Option (Fin N)),
      Real.exp (5 * ε₀ ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log (1 / (1 / (N + 1 : ℝ))))) * (prob (2 / ε₀) (4 / ε₀) v' A).toReal
        + 1 / (N + 1 : ℝ) < (prob (2 / ε₀) (4 / ε₀) v A).toReal := by
  have h0' : (0 : ℝ) < ε₀ := h0
  set sT : ℝ≥0 := 2 / ε₀ with hsT
  set sq : ℝ≥0 := 4 / ε₀ with hsq
  have hT : 0 < sT := by positivity
  have hq : 0 < sq := by positivity
  have hq' : (0 : ℝ) < sq := hq
  have hTq : (sq : ℝ) = 2 * sT := by rw [hsT, hsq]; push_cast; ring
  -- one query step in units of the query noise
  set s : ℝ := ε₀ / 4 with hs
  have hs0 : 0 < s := by positivity
  have hstep : sq * s = 1 := by rw [hsq, hs]; push_cast; field_simp
  obtain ⟨b', hb', hbt⟩ := exists_level
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hbt.eventually (eventually_level hs0))
  refine ⟨2 * max n₀ 2, fun N hN hev => ?_⟩
  obtain ⟨n, rfl⟩ := even_iff_two_dvd.1 hev
  have hn : max n₀ 2 ≤ n := by omega
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨hb30, c1, c2, c3, c4, c5⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hbn := hb' n hn2
  set b := b' n
  clear_value b
  set G := Phi (-(9 / 10 * b)) with hG
  have hG0 : 0 < G := Phi_pos _
  -- sizes of the tails
  have hGb : 4 * Real.exp (-(55 / 100 * b ^ 2)) ≤ 1 / n := hbn ▸ tail_ge hb30
  have hGn : 8 * (1 / n) ≤ G := by
    have h1 := tail_shift one_pos (b - 1)
    rw [sub_add_cancel, hbn, one_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)] at h1
    have h2 : Phi (-(b - 1)) ≤ G := Phi_strictMono.monotone (by linarith)
    have h3 : 8 ≤ Real.exp (b - 1) := by linarith [Real.add_one_le_exp (b - 1)]
    have h4 : 1 / (n : ℝ) * 8 ≤ 1 / n * Real.exp (b - 1) := by gcongr
    linarith
  -- the values
  set m : ℝ := 45 / 100 * b - s / 100 with hm
  set v : Fin (2 * n) → ℝ := fun t => if t.divNat = 0 then sq * (m - b) else sq * (m - b + 3 / 100 * s) with hv
  set v' : Fin (2 * n) → ℝ := fun t => if t.divNat = 0 then sq * (m - b + s) else sq * (m - b + 3 / 100 * s - s) with hv'
  have one_of : ∀ {k : Fin 2}, k ≠ 0 → k = 1 := by decide
  refine ⟨v, v', fun t => ?_, {o | ∃ t : Fin (2 * n), o = some t ∧ t.divNat = 1}, ?_⟩
  · simp only [hv, hv']
    split_ifs
    · rw [show sq * (m - b) - sq * (m - b + s) = -(sq * s) by ring, hstep]; simp
    · rw [show sq * (m - b + 3 / 100 * s) - sq * (m - b + 3 / 100 * s - s) = sq * s by ring, hstep]; simp
  -- half lines of the threshold noise
  have hIic : ∀ c, (gaussianReal 0 (sT ^ 2)).real (Iic (sT * c)) = Phi c := fun c => by
    rw [measureReal_def, gauss_Iic hT, ENNReal.toReal_ofReal (Phi_pos _).le]
  have hIicq : ∀ c, (gaussianReal 0 (sq ^ 2)).real (Iic (sq * c)) = Phi c := fun c => by
    rw [measureReal_def, gauss_Iic hq, ENNReal.toReal_ofReal (Phi_pos _).le]
  -- the lower bound for `v`
  have hP : 1 / 4 * G ≤ (prob sT sq v {o | ∃ t : Fin (2 * n), o = some t ∧ t.divNat = 1}).toReal := by
    have hsub : {ω : Option (Fin (2 * n)) → ℝ | (ω none ∈ Ioc (sT * (9 / 10 * b)) (sT * (9 / 10 * b + s / 50)) ∧
        ∀ t : Fin (2 * n), t.divNat = 0 → ω (some t) ∈ Iic (sq * (b + s / 200))) ∧ ω ∉ low sq 1 (b - s / 100)} ⊆
        {ω | stop v ω ∈ {o | ∃ t : Fin (2 * n), o = some t ∧ t.divNat = 1}} := by
      rintro ω ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      simp only [low, Set.mem_ofPred_eq, not_forall, not_le] at h4
      obtain ⟨t₁, ht₁, h4⟩ := h4
      have e1 : (sT : ℝ) * (9 / 10 * b) = sq * (m + s / 100) := by rw [hTq, hm]; ring
      have e2 : (sT : ℝ) * (9 / 10 * b + s / 50) = sq * (m + s / 50) := by rw [hTq, hm]; ring
      rw [e1] at h1
      rw [e2] at h2
      have hsilent : ∀ t : Fin (2 * n), t.divNat = 0 → v t + ω (some t) < ω none := fun t ht => by
        have := h3 t ht
        simp only [Set.mem_Iic] at this
        simp only [hv, ht, ite_true]
        have : 0 < sq * s := by positivity
        linarith
      have hfire : ω none ≤ v t₁ + ω (some t₁) := by
        simp only [hv, ht₁, one_ne_zero, ite_false]; linarith
      change ∃ t, stop v ω = some t ∧ t.divNat = 1
      cases h : stop v ω with
      | none => exact absurd (stop_eq_none_iff.1 h t₁) (not_lt.2 hfire)
      | some t =>
        refine ⟨t, rfl, one_of fun h5 => ?_⟩
        exact absurd (stop_eq_some_iff.1 h).1 (not_le.2 (hsilent t h5))
    have h1 := measureReal_mono (μ := noise sT sq (2 * n)) hsub
    rw [noise_two sT hq measurableSet_Ioc measurableSet_Iic, hIicq] at h1
    refine le_trans ?_ h1
    have h2 : (gaussianReal 0 (sT ^ 2)).real (Ioc (sT * (9 / 10 * b)) (sT * (9 / 10 * b + s / 50)))
        = G - Phi (-(9 / 10 * b + s / 50)) := by
      have hle : (sT : ℝ) * (9 / 10 * b) ≤ sT * (9 / 10 * b + s / 50) := by gcongr; linarith
      rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hle) measurableSet_Iic, hIic, hIic, hG, Phi_neg, Phi_neg]
      ring
    have h3 : 3 / 4 * G ≤ G - Phi (-(9 / 10 * b + s / 50)) := by
      have h := tail_shift (by positivity : 0 < s / 50) (9 / 10 * b)
      have := mul_le_mul_of_nonneg_right c1 hG0.le
      linarith
    have h4 : 3 / 4 ≤ Phi (b + s / 200) ^ n := by
      linarith [one_sub_le_pow hn2 hbn (by positivity : 0 < s / 200)]
    have h5 : 3 / 4 ≤ 1 - Phi (b - s / 100) ^ n := by
      linarith [pow_le_exp hn2 hbn (by positivity : 0 < s / 100)]
    rw [h2]
    calc 1 / 4 * G ≤ 3 / 4 * G * (3 / 4) * (3 / 4) := by linarith
      _ ≤ _ := mul_le_mul (mul_le_mul h3 h4 (by norm_num) (by linarith)) h5 (by norm_num)
          (mul_nonneg (by linarith) (by linarith))
  -- the upper bound for `v'`
  have hQ : (prob sT sq v' {o | ∃ t : Fin (2 * n), o = some t ∧ t.divNat = 1}).toReal ≤
      Real.exp (-Real.exp (s / 10 * (b - s / 10))) + G * Real.exp (-(3472 / 1000 * s * b)) := by
    have hsub : {ω | stop v' ω ∈ {o | ∃ t : Fin (2 * n), o = some t ∧ t.divNat = 1}} ⊆ low sq 0 (b - s / 10) ∪
        {ω : Option (Fin (2 * n)) → ℝ | (ω none ∈ (Iic (sT * (9 / 10 * b + 178 / 100 * s)))ᶜ ∧
          ∀ t : Fin (2 * n), t.divNat = 0 → ω (some t) ∈ (univ : Set ℝ)) ∧ ω ∉ low sq 1 (b + 187 / 100 * s)} := by
      rintro ω ⟨t, ht, ht1⟩
      obtain ⟨h1, h2⟩ := stop_eq_some_iff.1 ht
      have e1 : (sT : ℝ) * (9 / 10 * b + 178 / 100 * s) = sq * (m + 9 / 10 * s) := by rw [hTq, hm]; ring
      rw [e1]
      by_cases hz : ω none ≤ sq * (m + 9 / 10 * s)
      · refine Or.inl fun i hi => ?_
        have hit : i < t := by
          refine not_le.1 fun hle => ?_
          have : t.divNat ≤ i.divNat := Nat.div_le_div_right (c := n) hle
          rw [hi, ht1] at this
          exact absurd this (by decide)
        have := h2 i hit
        simp only [hv', hi, ite_true] at this
        linarith
      · refine Or.inr ⟨⟨hz, fun _ _ => mem_univ _⟩, fun hlow => ?_⟩
        have h3 := hlow t ht1
        simp only [hv', ht1, one_ne_zero, ite_false] at h1
        linarith [not_le.1 hz]
    refine (measureReal_mono (μ := noise sT sq (2 * n)) hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [noise_two sT hq measurableSet_Iic.compl MeasurableSet.univ, probReal_univ, one_pow, mul_one,
      probReal_compl_eq_one_sub measurableSet_Iic, hIic, ← Phi_neg, measureReal_def, noise_low sT hq,
      ENNReal.toReal_ofReal (pow_nonneg (Phi_pos _).le _)]
    refine add_le_add (pow_le_exp hn2 hbn (by positivity)) ?_
    have h1 := tail_shift (by positivity : 0 < 178 / 100 * s) (9 / 10 * b)
    have h2 := one_sub_le_pow hn2 hbn (by positivity : 0 < 187 / 100 * s)
    calc _ ≤ Real.exp (-(178 / 100 * s * (9 / 10 * b))) * G * Real.exp (-(187 / 100 * s * b)) :=
          mul_le_mul h1 (by linarith) (sub_nonneg.2 (pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le)) (by positivity)
      _ = G * (Real.exp (-(178 / 100 * s * (9 / 10 * b))) * Real.exp (-(187 / 100 * s * b))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  -- the budget
  have hbud : 5 * (ε₀ : ℝ) ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log (1 / (1 / ((2 * n : ℕ) + 1 : ℝ)))) ≤
      5 / 2 * s ^ 2 + 332 / 100 * s * b := by
    have h1 : Real.log (1 / (1 / ((2 * n : ℕ) + 1 : ℝ))) ≤ 55 / 100 * b ^ 2 := by
      rw [one_div_one_div, Real.log_le_iff_le_exp (by positivity)]
      have h2 : 4 * (n : ℝ) ≤ Real.exp (55 / 100 * b ^ 2) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hn0] at hGb
        linarith
      have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      push_cast
      linarith
    have h4 : √5 * √(Real.log (1 / (1 / ((2 * n : ℕ) + 1 : ℝ)))) ≤ 166 / 100 * b := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * s)
    have e : (ε₀ : ℝ) = 4 * s := by rw [hs]; ring
    rw [e]
    linarith
  -- the end
  have hM := mul_le_mul (Real.exp_le_exp.2 hbud) hQ ENNReal.toReal_nonneg (Real.exp_pos _).le
  have h1 := mul_le_mul_of_nonneg_left c4 hG0.le
  have h2 : 1 / ((2 * n : ℕ) + 1 : ℝ) < 1 / n := by
    refine one_div_lt_one_div_of_lt hn0 ?_
    push_cast; linarith
  rw [mul_add] at hM
  have h3 : 0 < 1 / (n : ℝ) := by positivity
  linarith
end GaussAT

end DPLean
