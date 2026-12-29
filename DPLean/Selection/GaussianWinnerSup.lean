import DPLean.Selection.GaussianVote
import DPLean.Selection.BoxNoDominatingPair
import DPLean.Auditing.ProfileInfimum
import DPLean.OneDirection.ImpliedGDP
import DPLean.Core.GaussianTight

/-!
# Release only the winner of a noisy vote histogram: the exact worst case

## The setting

There are `K ≥ 1` candidates with the counts `n : Fin K → ℝ`, and `σ > 0`. The mechanism adds independent noise `N(0, σ²)` to each count.
It releases only the index of a largest noisy count. `winProb σ n j` (from `DPLean/Selection/GaussianVote.lean`) is the probability that
`j` wins. `argmax_law_eq_winProb` proves that each measurable rule for the selection of a maximum has this law.

`winnerDelta σ ε n n'` is the hockey-stick divergence with the multiplier `e^ε` of the winner for `n` from the winner for `n'`. It is
the largest value of `P(T) - e^ε P'(T)` over the sets `T` of candidates (`winnerDelta_isGreatest`). The comparison is with the release
of the complete noisy count vector. If the count vector changes by a nonzero vector of the Euclidean norm `d`, the complete noisy vector has
the profile `gaussProfile μ ε = Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2)` (`gaussProfile_eq_Phi`, for `μ > 0`) with `μ = d/σ`. Below, `δ(ε; μ)` is
this value.

**The adjacency decides the constant and the answer.** The file uses three relations.

* *One count changes* (`OneCountAdj Δ`): one entry changes by at most `Δ`, in one of the two directions. For `Δ = 1` this contains one
  added or removed vote (`VoteAdj`, `oneCountAdj_of_voteAdj`). The parameter is `μ = Δ/σ`, so `μ = 1/σ` for one added or removed vote.
* *One moved vote*: a voter takes a vote from one candidate and gives it to a different candidate. Two counts change by `1`, and the norm
  of the change is `√2`. The parameter is `μ = √2/σ`.
* *A general change* (`L2Adj Δ`): the count vector changes by a vector of Euclidean norm at most `Δ`. The parameter is `μ = Δ/σ`. The
  first relation is a special case (`OneCountAdj.l2Adj`).

All theorems below are for `σ > 0`, `Δ > 0` and each `ε ≥ 0`.

## The results

*Upper bound.* `winnerDelta_le_gaussProfile`: for each `K` and a general change of norm at most `Δ`, the profile of the winner is at most
`δ(ε; Δ/σ)`.

*One real count changes by at most `Δ`.*

* `exists_uniform_gap`, `sSup_oneCountValues_lt`: for each fixed `K` the supremum over all real counts is strictly below `δ(ε; Δ/σ)`.
* `winnerDelta_le_gaussProfile_centered`: for each fixed `K ≥ 2` the profile of the winner is at most `δ(ε; (Δ/σ) √(1 - 1/K))`. This is
  strictly below `δ(ε; Δ/σ)` (`gaussProfile_centered_lt`). `winnerDelta_le_mean_outerGain` is a different explicit bound for `K ≥ 2`. It is
  weaker at the parameters of the numerical values below.
* `oneCountValues_isLUB`: the least upper bound over all `K` and all real counts is `δ(ε; Δ/σ)`, and it is not attained.
  `tendsto_winnerProfile`: the supremum for `K` candidates and real counts converges to `δ(ε; Δ/σ)` for `K → ∞`.
* `oneCountValues_two_isGreatest`: for `K = 2` and real counts the maximum is `δ(ε; Δ/(√2 σ))`, and it is attained. This is the centred
  bound for `K = 2` (`oneCountValues_two_isGreatest_centered`), so the centred bound is sharp there.

*One vote is added or removed, integer histograms.*

* `sSup_voteValues_lt`: for each fixed `K` the supremum over all histograms is strictly below `δ(ε; 1/σ)`. `winnerDelta_le_of_voteAdj`: for
  `K ≥ 2` it is at most `δ(ε; (1/σ) √(1 - 1/K))`. `winner_dp_fixed`: for each fixed `K` a number below `δ(ε; 1/σ)` is valid.
* `voteValues_isLUB`: the least upper bound over all `K` and all histograms is `δ(ε; 1/σ)`, and it is not attained. `added_vote_isLUB` and
  `removed_vote_isLUB`: for one added vote alone, and for one removed vote alone, the least upper bound is the same.
* `winner_dp_iff`: a number `δ` is valid for all `K` and all histograms with one added or removed vote if and only if `δ(ε; 1/σ) ≤ δ`. So
  the winner has a smaller `δ` for each fixed `K`, but the bound that is uniform in `K` is equal to the bound for the complete histogram.

*A general change of real counts of norm at most `Δ`.* Here there is no strict gap for `K ≥ 2`.

* `l2Values_two_isGreatest`: two candidates attain `δ(ε; Δ/σ)`. One count increases by `Δ/√2` and the other count decreases by `Δ/√2`.
* `l2Values_isLUB_of_two_le`: for each fixed `K ≥ 2` the supremum over the real count vectors is `δ(ε; Δ/σ)`. The proof for `K > 2` uses
  more candidates with counts that go to `-∞`. The file proves attainment only for `K = 2`.
* `l2Values_isGreatest`: so the Gaussian profile is the maximum over all `K`.

*One moved vote.* `moved_vote_le`: the bound is `δ(ε; √2/σ)` for each `K`. `moved_vote_attained`: the two real count vectors `(1, ε σ²)` and
`(0, 1 + ε σ²)` attain it. If `ε σ²` is an integer, these are integer histograms, and `added_bound_lt_moved_vote` says that their
divergence is larger than the bound `δ(ε; 1/σ)` for one added or removed vote.

## Numerical values (not Lean theorems)

All values are approximate, for `σ = 2` and `ε = 1/2`. The audit report `reviews/codex_scan10_lean_audit_d4.md` computed them again.

* Complete histogram, one added or removed vote: `δ(ε; 1/σ) ≈ 0.0524403233`.
* Winner, one added or removed vote, the family "one candidate has `a` votes and the other `K - 1` candidates have no vote": the largest
  value over the integers `0 ≤ a ≤ 40` and the two directions is approximately `0.0150915043` for `K = 2`, `0.0421434085` for `K = 100`,
  `0.0456651162` for `K = 2000` and `0.0485074617` for `K = 10^6`. The exact values of this family are lower bounds for the supremum over
  all histograms; the rounded decimals are approximations.
* Winner, two real counts, one count changes by at most `1`: the exact maximum is `δ(ε; 1/(√2 σ)) ≈ 0.0159541212`.
* The bound of `winnerDelta_le_mean_outerGain`, one count changes by at most `1`: approximately `0.0434109897` for `K = 2` and `0.0522662876`
  for `K = 10`. The centred bound: approximately `0.0159541212` for `K = 2` and `0.0449070856` for `K = 10`.
* One moved vote: `δ(ε; √2/σ) ≈ 0.1237248796`. Here `ε σ² = 2`, so the integer histograms `(1, 2)` and `(0, 3)` attain it.

## The proof

*Upper bound.* The winner is a function of the complete noisy count vector (data processing).

*Centred bound for one changed count.* The winner does not change if the same number is added to all counts. Choose this number such that
the change of the count vector has the coordinate sum `0`. A change of one count by `d` then has the norm `|d| √(1 - 1/K)`.

*One count changes.* Let one count change by `d` with `0 ≤ d ≤ Δ`, and put `μ = Δ/σ`. Fix the noise of the other candidates, and let `M` be
their largest noisy count. Candidate `a` wins with the probability `Φ(t)`, where `t = (n a - M)/σ` (`margin`). After the change it wins with
the probability `Φ(t + d/σ)`. The two directed divergences are at most the means of the positive part of
`cutGain ε μ t = Φ(t + μ) - e^ε Φ(t)` at `t` and at the reflected threshold `-t - Δ/σ`.

*Strictness by anti-concentration.* `cutGain` increases strictly up to `-ε/μ - μ/2`, decreases strictly after this point, and has the
maximum `δ(ε; μ)` there. For `K ≥ 2`, the threshold `t` is in an interval of length `2η` with the probability at most
`2η (K - 1)/√(2π)`, for all counts. So it is not concentrated at the best point. For `K = 1` the winner is constant.

*Sharpness for one changed count.* One candidate has `a` votes of the weight `Δ` and `m` candidates have no vote. Put `x = Δ a/σ - t` for the
wanted threshold `t`, and take `m = ⌈1/Φ(-x)⌉`. The largest of `m` standard normal variables minus `x` converges to `0` in probability for
`a → ∞`. This follows from `Φ(-(x + s)) ≤ e^(-s x) Φ(-x)` for `s ≥ 0`. So the random threshold converges to `t`. The two directions use
different thresholds `t`. No limit theorem for extreme values is necessary.

*Two candidates.* The difference of the two noisy counts has the variance `2σ²`, so candidate `0` wins with the probability
`Φ((n 0 - n 1)/(√2 σ))` (`winProb_two_zero`).

## Limits

* For one added or removed vote, the file has no formula for the exact supremum over the integer histograms at a fixed `K ≥ 2`. For one
  changed real count it has a formula for `K = 2`, and only bounds for `K ≥ 3`. For `K ≥ 3` see `oneCountValues_isGreatest` in
  `DPLean/Selection/FixedNoisyReference.lean`.
* `tendsto_winnerProfile` is about real counts. For integer histograms the file proves the least upper bound over all `K`, but not a limit
  for `K → ∞`.
* For `K = 0` there is no mechanism. The sets of values are then empty, and the value of `sSup` is `0`.
* The supremum statements are for one fixed `ε` and one release. The number of candidates, the histogram and the best event can depend on
  `ε`. The statements say nothing about a composition of many releases, or about one pair that attains the Gaussian trade-off curve at all
  points. A saving at a fixed Rényi order (see `bitMoment_le_gaussian` and `vote_moment_le` in `DPLean/Selection/GaussianVote.lean`) can
  exist together with these theorems. This remark is not in Lean.
* For one moved vote, integer histograms and `ε σ²` not an integer, the file proves only the upper bound.

## Earlier work

The verdicts are from the audit report `reviews/codex_scan10_lean_audit_d4.md`, Section 4.9. The referee report
`reviews/codex_scan9_synth_check.md`, Section 4, has the verdict PARTLY KNOWN for one added or removed vote.

| Result | Verdict |
|---|---|
| Upper bound by the complete noisy vector, general change | KNOWN |
| Conditioning on the other noisy counts, one changed count | PARTLY KNOWN |
| Law of the difference of two noisy counts | KNOWN |
| Maximum for `K = 2`, one changed real count | FOLLOWS EASILY from the test of two Gaussian laws |
| Maximum for `K = 2`, general change | FOLLOWS EASILY from the best Gaussian half-space test |
| Supremum for each fixed `K ≥ 2`, general change | FOLLOWS EASILY from the case `K = 2` and a limit |
| Upper bound with `√2/σ`, one moved vote | KNOWN |
| Attainment with `ε σ²` an integer, one moved vote | FOLLOWS EASILY from the calculation for two candidates |
| Strict gap for each fixed `K`, one changed count | FOLLOWS EASILY from centred counts and the Gaussian sensitivity bound |
| The explicit bound `winnerDelta_le_mean_outerGain`, one changed count | NOT FOUND in the inspected sources |
| Unattained supremum over all integer histograms, one added or removed vote | NOT FOUND in the inspected sources |
| The same supremum for an added vote alone and for a removed vote alone | NOT FOUND in the inspected sources |

The audit report also did not find the centred bound for a fixed `K` as an explicit statement, but its proof is easy.

The audit report names these sources:

* arXiv 2402.06137v2 (On the Privacy of Selection Mechanisms with Gaussian Noise, by Lebensold, Precup and Balle), Theorem 8: a pure-DP
  analysis of the noisy maximum with Gaussian noise for queries with a bounded range.
* arXiv 2402.06701 (Privacy Profiles for Private Selection), Theorems 3.2 and 3.3: upper bounds for the hockey-stick divergence for more
  general selection problems.
* arXiv 2506.12553v2 (Beyond Laplace and Gaussian), Theorem 2 and Appendix C.3: the private argmax with generalized Gaussian noise, with a
  guarantee that does not depend on the dimension, for counts that change monotonically under addition and by a bounded amount.
* arXiv 1802.08908v1 (Scalable Private Learning with PATE), Proposition 8: a Rényi bound for the noisy vote winner if a teacher changes two
  counts.
* arXiv 2305.01639v2 (Privacy-Preserving In-Context Learning for Large Language Models, by Wu et al.), Theorem 3: Gaussian noisy voting
  through the complete noisy histogram, with the sensitivity `√2` for one moved vote.
* arXiv 2511.13502v1 (Tight and Practical Privacy Auditing for Differentially Private In-Context Learning, by Xia, Liu and Xiong),
  Lemma III.1 and Appendix D: the law of the difference of two noisy counts and the winner probabilities for the counts `(k, T - k)` and
  `(k - b, T - k + b)`. The case `b = 1` is the experiment with one moved vote and two candidates. In this file the background counts
  depend on `ε`, so that the winner event is the best Gaussian test.
* arXiv 2403.05598 (Privacy Amplification for the Gaussian Mechanism via Bounded Support): sign compression of a Gaussian output.
* arXiv 1805.06530v2 (Balle and Wang), Theorems 5 and 8, and arXiv 1905.02383 (Dong, Roth and Su), Theorem 2.7 and Section 3: the exact
  Gaussian profile, Gaussian tests, sensitivity and composition.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### The gain of a threshold test between two shifted normal laws -/

/-- The gain `Φ(t + μ) - e^ε Φ(t)` of the test with the threshold `t`. -/
noncomputable def cutGain (ε μ t : ℝ) : ℝ := Phi (t + μ) - Real.exp ε * Phi t

/-- The best threshold `-ε/μ - μ/2`. -/
noncomputable def bestThreshold (ε μ : ℝ) : ℝ := -ε / μ - μ / 2

/-- The closed form of the Gaussian profile `δ(ε; μ) = Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2)`. -/
theorem gaussProfile_eq_Phi {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    gaussProfile μ ε = Phi (-ε / μ + μ / 2) - Real.exp ε * Phi (-ε / μ - μ / 2) := by
  rw [gaussProfile, ← ofReal_gaussCall hμ, ENNReal.toReal_ofReal (gaussCall_nonneg _ _), gaussCall_eq hμ]

theorem gaussProfile_pos {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) : 0 < gaussProfile μ ε := by
  rw [gaussProfile, ← ofReal_gaussCall hμ, ENNReal.toReal_ofReal (gaussCall_nonneg _ _)]
  exact (gaussCall_nonneg (μ / 2) _).trans_lt (gaussCall_strictMono (Real.exp_pos ε) (by linarith) (by linarith))

/-- The best threshold reaches the Gaussian profile. -/
theorem cutGain_best {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) : cutGain ε μ (bestThreshold ε μ) = gaussProfile μ ε := by
  rw [gaussProfile_eq_Phi hμ, cutGain, bestThreshold]
  congr 2
  ring

private lemma hasDerivAt_cutGain (ε μ t : ℝ) :
    HasDerivAt (cutGain ε μ) (phi (t + μ) - Real.exp ε * phi t) t :=
  ((hasDerivAt_Phi (t + μ)).comp_add_const t μ).sub ((hasDerivAt_Phi t).const_mul _)

private lemma phi_shift_eq (μ t : ℝ) : phi (t + μ) = Real.exp (-(μ * t) - μ ^ 2 / 2) * phi t := by
  rw [phi_eq, phi_eq, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma continuous_cutGain (ε μ : ℝ) : Continuous (cutGain ε μ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_cutGain ε μ t).continuousAt

/-- The gain is strictly increasing below the best threshold. -/
private lemma cutGain_strictMonoOn {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    StrictMonoOn (cutGain ε μ) (Set.Iic (bestThreshold ε μ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_cutGain ε μ).continuousOn fun t ht => ?_
  rw [interior_Iic] at ht
  rw [(hasDerivAt_cutGain ε μ t).deriv, phi_shift_eq, ← sub_mul]
  refine mul_pos (sub_pos.2 (Real.exp_lt_exp.2 ?_)) (phi_pos t)
  have h1 : μ * t < μ * bestThreshold ε μ := mul_lt_mul_of_pos_left ht hμ
  have h2 : μ * bestThreshold ε μ = -ε - μ ^ 2 / 2 := by rw [bestThreshold]; field_simp
  linarith

/-- The gain is strictly decreasing above the best threshold. -/
private lemma cutGain_strictAntiOn {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    StrictAntiOn (cutGain ε μ) (Set.Ici (bestThreshold ε μ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_cutGain ε μ).continuousOn fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_cutGain ε μ t).deriv, phi_shift_eq, ← sub_mul]
  refine mul_neg_of_neg_of_pos (sub_neg.2 (Real.exp_lt_exp.2 ?_)) (phi_pos t)
  have h1 : μ * bestThreshold ε μ < μ * t := mul_lt_mul_of_pos_left ht hμ
  have h2 : μ * bestThreshold ε μ = -ε - μ ^ 2 / 2 := by rw [bestThreshold]; field_simp
  linarith

/-- **The scalar bound**: no threshold has a gain above the Gaussian profile. -/
theorem cutGain_le {μ : ℝ} (hμ : 0 < μ) (ε t : ℝ) : cutGain ε μ t ≤ gaussProfile μ ε := by
  rw [← cutGain_best hμ]
  rcases le_total t (bestThreshold ε μ) with h | h
  · exact (cutGain_strictMonoOn hμ ε).monotoneOn h Set.self_mem_Iic h
  · exact (cutGain_strictAntiOn hμ ε).antitoneOn Set.self_mem_Ici h h

/-- The positive part of the gain. -/
private noncomputable def posGain (ε μ t : ℝ) : ℝ := max (cutGain ε μ t) 0

private lemma continuous_posGain (ε μ : ℝ) : Continuous (posGain ε μ) := (continuous_cutGain ε μ).max continuous_const

private lemma posGain_nonneg (ε μ t : ℝ) : 0 ≤ posGain ε μ t := le_max_right _ _

private lemma posGain_le {μ : ℝ} (hμ : 0 < μ) (ε t : ℝ) : posGain ε μ t ≤ gaussProfile μ ε :=
  max_le (cutGain_le hμ ε t) (gaussProfile_pos hμ ε).le

/-- The largest gain (or `0`) at the two thresholds with the distance `η` from the best threshold. -/
noncomputable def outerGain (ε μ η : ℝ) : ℝ :=
  max (max (cutGain ε μ (bestThreshold ε μ - η)) (cutGain ε μ (bestThreshold ε μ + η))) 0

theorem outerGain_lt {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) {η : ℝ} (hη : 0 < η) : outerGain ε μ η < gaussProfile μ ε := by
  refine max_lt (max_lt ?_ ?_) (gaussProfile_pos hμ ε)
  · rw [← cutGain_best hμ]
    exact cutGain_strictMonoOn hμ ε (Set.mem_Iic.2 (by linarith)) Set.self_mem_Iic (by linarith)
  · rw [← cutGain_best hμ]
    exact cutGain_strictAntiOn hμ ε Set.self_mem_Ici (Set.mem_Ici.2 (by linarith)) (by linarith)

/-- At the distance `η` or more from the best threshold, the gain is at most `outerGain`. -/
private lemma posGain_le_outerGain {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) {η t : ℝ} (hη : 0 < η) (ht : η ≤ |t - bestThreshold ε μ|) :
    posGain ε μ t ≤ outerGain ε μ η := by
  refine max_le_max ?_ le_rfl
  rcases le_abs.1 ht with h | h
  · refine le_max_of_le_right ((cutGain_strictAntiOn hμ ε).antitoneOn ?_ ?_ ?_)
    · exact Set.mem_Ici.2 (by linarith)
    · exact Set.mem_Ici.2 (by linarith)
    · linarith
  · refine le_max_of_le_left ((cutGain_strictMonoOn hμ ε).monotoneOn ?_ ?_ ?_)
    · exact Set.mem_Iic.2 (by linarith)
    · exact Set.mem_Iic.2 (by linarith)
    · linarith

/-- The normal distribution function has slope at most `1/√(2π)`. -/
private lemma Phi_sub_le {a b : ℝ} (hab : a ≤ b) : Phi b - Phi a ≤ (√(2 * Real.pi))⁻¹ * (b - a) := by
  have hd : ∀ x, HasDerivAt (fun x => (√(2 * Real.pi))⁻¹ * x - Phi x) ((√(2 * Real.pi))⁻¹ * 1 - phi x) x := fun x =>
    ((hasDerivAt_id x).const_mul _).sub (hasDerivAt_Phi x)
  have hm : Monotone fun x => (√(2 * Real.pi))⁻¹ * x - Phi x := by
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv, phi_eq, ← mul_sub]
    refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
    nlinarith [sq_nonneg x]
  have := hm hab
  simp only at this
  linarith

/-- The normal tail decreases fast: `Φ(-(b + s)) ≤ e^{-s b} Φ(-b)`. -/
private lemma Phi_neg_add_le {s : ℝ} (hs : 0 ≤ s) (b : ℝ) : Phi (-(b + s)) ≤ Real.exp (-(s * b)) * Phi (-b) := by
  have h1 : Phi (-(b + s)) = ∫ x in Set.Ioi b, Real.exp (-s * x - (-s) ^ 2 / 2) ∂(gaussianReal 0 1) := by
    rw [show -(b + s) = -s - b by ring, ← gaussianReal_real_Ioi, measureReal_def, gaussianReal_eq_withDensity,
      withDensity_apply _ measurableSet_Ioi, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop)]
  have h2 : Real.exp (-(s * b)) * Phi (-b) = ∫ _ in Set.Ioi b, Real.exp (-(s * b)) ∂(gaussianReal 0 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, gaussianReal_real_Ioi, zero_sub]
  rw [h1, h2]
  refine setIntegral_mono_on (integrable_gstep (-s)).integrableOn (integrable_const _) measurableSet_Ioi
    fun x hx => Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (Set.mem_Ioi.1 hx).le hs
  nlinarith [sq_nonneg s]

/-! ### The winner given the noise of the other candidates -/

/-- The event that candidate `j` wins. -/
private def winEvent {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (j : Fin K) : Set (Fin K → ℝ) :=
  {z | ∀ i, i ≠ j → n i + σ * z i < n j + σ * z j}

/-- The law of the noise vector: independent standard normal variables. -/
private noncomputable abbrev stdNoise (K : ℕ) : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K => gaussianReal 0 1

private lemma winProb_eq_event {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (j : Fin K) :
    winProb σ n j = (stdNoise K).real (winEvent σ n j) := rfl

private lemma measurableSet_winEvent {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (j : Fin K) : MeasurableSet (winEvent σ n j) := by
  have : winEvent σ n j = ⋂ i, ⋂ _ : i ≠ j, {z | n i + σ * z i < n j + σ * z j} := by
    ext z; simp [winEvent]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)

private lemma disjoint_winEvent {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (winEvent σ n i) (winEvent σ n j) :=
  Set.disjoint_left.2 fun _ hi hj => lt_asymm (hi j hij.symm) (hj i hij)

/-- The winner is in the set `T` with the probability `∑ j ∈ T, winProb σ n j`. -/
private lemma sum_winProb_eq {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (T : Finset (Fin K)) :
    ∑ j ∈ T, winProb σ n j = (stdNoise K).real (⋃ j ∈ T, winEvent σ n j) := by
  rw [measureReal_biUnion_finset (fun i _ j _ hij => disjoint_winEvent σ n hij)
    fun j _ => measurableSet_winEvent σ n j]
  rfl

/-- The noise of candidate `a` and the noise of the other candidates are independent. -/
private lemma stdNoise_split {m : ℕ} (a : Fin (m + 1)) {S : Set (ℝ × (Fin m → ℝ))} (hS : MeasurableSet S) :
    (stdNoise (m + 1)).real {z | (z a, fun i => z (a.succAbove i)) ∈ S} =
      ∫ y, (gaussianReal 0 1).real {x | (x, y) ∈ S} ∂(stdNoise m) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) a).measure_preimage
    hS.nullMeasurableSet
  rw [Measure.prod_apply_symm hS] at h
  rw [measureReal_def]
  refine (congrArg ENNReal.toReal h).trans ?_
  exact (integral_toReal (measurable_measure_prodMk_right hS).aemeasurable (ae_of_all _ fun y => measure_lt_top _ _)).symm

/-- The largest noisy count of the other candidates. -/
private noncomputable def topOther {m : ℕ} (σ : ℝ) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) (y : Fin (m + 1) → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j => n (a.succAbove j) + σ * y j

/-- The threshold `(n a - M) / σ` for candidate `a`, where `M` is the largest noisy count of the other candidates. -/
private noncomputable def margin {m : ℕ} (σ : ℝ) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) (y : Fin (m + 1) → ℝ) : ℝ :=
  (n a - topOther σ n a y) / σ

private lemma continuous_margin {m : ℕ} (σ : ℝ) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) : Continuous (margin σ n a) := by
  have : Continuous (topOther σ n a) :=
    Continuous.finset_sup'_apply univ_nonempty fun j _ => by fun_prop
  unfold margin
  fun_prop

/-- Candidate `a` wins with the probability `E Φ(margin)`. -/
private lemma winProb_self_eq {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) :
    winProb σ n a = ∫ y, Phi (margin σ n a y) ∂(stdNoise (m + 1)) := by
  have hS : MeasurableSet {p : ℝ × (Fin (m + 1) → ℝ) | ∀ j, n (a.succAbove j) + σ * p.2 j < n a + σ * p.1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  have hset : winEvent σ n a = {z | (z a, fun i => z (a.succAbove i)) ∈
      {p : ℝ × (Fin (m + 1) → ℝ) | ∀ j, n (a.succAbove j) + σ * p.2 j < n a + σ * p.1}} := by
    ext z
    simp only [winEvent, Set.mem_ofPred_eq]
    constructor
    · exact fun h j => h _ (Fin.succAbove_ne a j)
    · intro h i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact h j
  rw [winProb_eq_event, hset, stdNoise_split a hS]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : {x : ℝ | (x, y) ∈ {p : ℝ × (Fin (m + 1) → ℝ) | ∀ j, n (a.succAbove j) + σ * p.2 j < n a + σ * p.1}} =
      Set.Ioi (-margin σ n a y) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, margin]
    have h1 : (∀ j, n (a.succAbove j) + σ * y j < n a + σ * x) ↔ topOther σ n a y < n a + σ * x := by
      rw [topOther, sup'_lt_iff]; simp
    rw [h1, ← neg_div, div_lt_iff₀ hσ]
    constructor <;> intro h <;> linarith
  simp only [e]
  rw [gaussianReal_real_Ioi, zero_sub, neg_neg]

/-- Another candidate wins if it is the largest of the others and candidate `a` is below it. -/
private lemma winProb_other_eq {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) (j : Fin (m + 1)) :
    winProb σ n (a.succAbove j) = ∫ y, (winEvent σ (fun i => n (a.succAbove i)) j).indicator
      (fun y => Phi (-margin σ n a y)) y ∂(stdNoise (m + 1)) := by
  set W := winEvent σ (fun i => n (a.succAbove i)) j
  have hW : MeasurableSet W := measurableSet_winEvent _ _ _
  have hS : MeasurableSet {p : ℝ × (Fin (m + 1) → ℝ) | p.2 ∈ W ∧ n a + σ * p.1 < n (a.succAbove j) + σ * p.2 j} :=
    (measurable_snd hW).inter (measurableSet_lt (f := fun p : ℝ × (Fin (m + 1) → ℝ) => n a + σ * p.1)
      (g := fun p => n (a.succAbove j) + σ * p.2 j) (by fun_prop) (by fun_prop))
  have hset : winEvent σ n (a.succAbove j) = {z | (z a, fun i => z (a.succAbove i)) ∈
      {p : ℝ × (Fin (m + 1) → ℝ) | p.2 ∈ W ∧ n a + σ * p.1 < n (a.succAbove j) + σ * p.2 j}} := by
    ext z
    simp only [winEvent, Set.mem_ofPred_eq, W]
    constructor
    · intro h
      exact ⟨fun i hi => h _ fun h' => hi (Fin.succAbove_right_injective h'), h a (Fin.succAbove_ne a j).symm⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases eq_or_ne i a with rfl | hia
      · exact h2
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hia
        exact h1 i fun h => hi (by rw [h])
  rw [winProb_eq_event, hset, stdNoise_split a hS]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ W
  · have htop : topOther σ n a y = n (a.succAbove j) + σ * y j := by
      refine le_antisymm (sup'_le _ _ fun i _ => ?_) (le_sup' (fun j => n (a.succAbove j) + σ * y j) (mem_univ j))
      rcases eq_or_ne i j with rfl | hij
      · exact le_rfl
      · exact (hy i hij).le
    have e : {x : ℝ | (x, y) ∈ {p : ℝ × (Fin (m + 1) → ℝ) | p.2 ∈ W ∧ n a + σ * p.1 < n (a.succAbove j) + σ * p.2 j}} =
        Set.Iio (-margin σ n a y) := by
      ext x
      simp only [hy, true_and, Set.mem_ofPred_eq, Set.mem_Iio, margin, htop]
      rw [← neg_div, lt_div_iff₀ hσ]
      constructor <;> intro h <;> linarith
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    simp only [e, Set.indicator_of_mem hy]
    exact measureReal_congr Iio_ae_eq_Iic
  · simp [hy]

/-- **Anti-concentration of the threshold.** It is in an interval of length `2η` with the probability at most
`2 η (m + 1) / √(2π)`, for all counts. -/
private lemma margin_anticoncentration {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) (s : ℝ) {η : ℝ}
    (hη : 0 ≤ η) : (stdNoise (m + 1)).real {y | |margin σ n a y - s| < η} ≤ (m + 1) * ((√(2 * Real.pi))⁻¹ * (2 * η)) := by
  set c : Fin (m + 1) → ℝ := fun j => (n a - n (a.succAbove j)) / σ - s
  have hsub : {y | |margin σ n a y - s| < η} ⊆ ⋃ j, (fun y : Fin (m + 1) → ℝ => y j) ⁻¹' Set.Ioc (c j - η) (c j + η) := by
    intro y hy
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty fun j => n (a.succAbove j) + σ * y j
    have hm : margin σ n a y - s = c j - y j := by
      rw [margin, topOther, hj]; simp only [c]; field_simp; ring
    have hy' : |margin σ n a y - s| < η := hy
    rw [hm, abs_lt] at hy'
    exact Set.mem_iUnion.2 ⟨j, Set.mem_Ioc.2 ⟨by linarith, by linarith⟩⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hj : ∀ j, (stdNoise (m + 1)).real ((fun y : Fin (m + 1) → ℝ => y j) ⁻¹' Set.Ioc (c j - η) (c j + η)) ≤
      (√(2 * Real.pi))⁻¹ * (2 * η) := by
    intro j
    rw [measureReal_def, (measurePreserving_eval (fun _ : Fin (m + 1) => gaussianReal 0 1) j).measure_preimage
      measurableSet_Ioc.nullMeasurableSet, ← measureReal_def, ← Set.Iic_sdiff_Iic,
      measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]
    refine (Phi_sub_le (by linarith : c j - η ≤ c j + η)).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
  simp

/-- **The privacy profile of the winner for one ordered pair of count vectors.** This is the hockey-stick divergence, with the
multiplier `e^ε`, of the law of the winner for the counts `n` from the law of the winner for the counts `n'`. -/
noncomputable def winnerDelta {K : ℕ} (σ ε : ℝ) (n n' : Fin K → ℝ) : ℝ :=
  finHockeyStick (Real.exp ε) (winProb σ n) (winProb σ n')

/-- `winnerDelta` is the largest value of `P(T) - e^ε P'(T)` over all sets `T` of candidates, and a set attains it. -/
theorem winnerDelta_isGreatest {K : ℕ} (σ ε : ℝ) (n n' : Fin K → ℝ) :
    IsGreatest {x | ∃ T : Finset (Fin K), x = ∑ j ∈ T, winProb σ n j - Real.exp ε * ∑ j ∈ T, winProb σ n' j}
      (winnerDelta σ ε n n') := by
  refine ⟨⟨_, finHockeyStick_eq_sum _ _ _⟩, ?_⟩
  rintro x ⟨T, rfl⟩
  exact le_finHockeyStick _ _ _ T

private lemma winnerDelta_nonneg {K : ℕ} (σ ε : ℝ) (n n' : Fin K → ℝ) : 0 ≤ winnerDelta σ ε n n' := by
  unfold winnerDelta finHockeyStick
  exact sum_nonneg fun _ _ => le_max_right _ _

/-! ### One count changes -/

private lemma margin_add {m : ℕ} (σ : ℝ) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) (d : ℝ) (y : Fin (m + 1) → ℝ) :
    margin σ (n + Pi.single a d) a y = margin σ n a y + d / σ := by
  have : topOther σ (n + Pi.single a d) a y = topOther σ n a y := by simp [topOther]
  rw [margin, margin, this, Pi.add_apply, Pi.single_eq_same]
  ring

private lemma others_add {m : ℕ} (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) (d : ℝ) :
    (fun i => (n + Pi.single a d : Fin (m + 2) → ℝ) (a.succAbove i)) = fun i => n (a.succAbove i) := by
  ext i; simp

private lemma integrable_of_cont {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) (C : ℝ) (h : ∀ y, |f y| ≤ C) :
    Integrable f (stdNoise m) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)

private lemma abs_Phi_le (x : ℝ) : |Phi x| ≤ 1 := by
  rw [abs_of_pos (Phi_pos x)]; exact (Phi_lt_one x).le

private lemma posGain_le_one (ε μ t : ℝ) : |posGain ε μ t| ≤ 1 := by
  rw [abs_of_nonneg (posGain_nonneg _ _ _)]
  refine max_le ?_ zero_le_one
  have := mul_pos (Real.exp_pos ε) (Phi_pos t)
  have := Phi_lt_one (t + μ)
  unfold cutGain; linarith

/-- **One count increases, the direction of the larger count.** -/
private lemma winnerDelta_add_le {m : ℕ} {σ Δ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ Δ) :
    winnerDelta σ ε (n + Pi.single a d) n ≤ ∫ y, posGain ε (Δ / σ) (margin σ n a y) ∂(stdNoise (m + 1)) := by
  have hc := continuous_margin σ n a
  have hdσ : d / σ ≤ Δ / σ := div_le_div_of_nonneg_right hd hσ.le
  have hdσ0 : 0 ≤ d / σ := div_nonneg hd0 hσ.le
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have i1 : ∀ s, Integrable (fun y => Phi (margin σ n a y + s)) (stdNoise (m + 1)) := fun s =>
    integrable_of_cont (continuous_Phi.comp (hc.add continuous_const)) 1 fun _ => abs_Phi_le _
  have i0 : Integrable (fun y => Phi (margin σ n a y)) (stdNoise (m + 1)) := by simpa using i1 0
  have i2 : Integrable (fun y => posGain ε (Δ / σ) (margin σ n a y)) (stdNoise (m + 1)) :=
    integrable_of_cont ((continuous_posGain _ _).comp hc) 1 fun _ => posGain_le_one _ _ _
  have hself : max (winProb σ (n + Pi.single a d) a - Real.exp ε * winProb σ n a) 0 ≤
      ∫ y, posGain ε (Δ / σ) (margin σ n a y) ∂(stdNoise (m + 1)) := by
    refine max_le ?_ (integral_nonneg fun _ => posGain_nonneg _ _ _)
    rw [winProb_self_eq hσ, winProb_self_eq hσ, ← integral_const_mul]
    simp only [margin_add]
    rw [← integral_sub (i1 _) (i0.const_mul _)]
    refine integral_mono ((i1 _).sub (i0.const_mul _)) i2 fun y => ?_
    refine le_trans ?_ (le_max_left _ _)
    exact sub_le_sub_right (Phi_strictMono.monotone (by linarith)) _
  have hother : ∀ j, max (winProb σ (n + Pi.single a d) (a.succAbove j) - Real.exp ε * winProb σ n (a.succAbove j)) 0 = 0 := by
    intro j
    refine max_eq_right (sub_nonpos.2 ?_)
    have h1 : winProb σ (n + Pi.single a d) (a.succAbove j) ≤ winProb σ n (a.succAbove j) := by
      refine measureReal_mono fun z hz i hi => ?_
      have h := hz i hi
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne (Fin.succAbove_ne a j), add_zero] at h
      refine lt_of_le_of_lt ?_ h
      rcases eq_or_ne i a with rfl | hia
      · rw [Pi.single_eq_same]; linarith
      · rw [Pi.single_eq_of_ne hia, add_zero]
    exact h1.trans (le_mul_of_one_le_left measureReal_nonneg hE)
  rw [winnerDelta, finHockeyStick, Fin.sum_univ_succAbove _ a]
  simp only [hother, sum_const_zero, add_zero]
  exact hself

/-- **One count increases, the direction of the smaller count.** -/
private lemma winnerDelta_remove_le {m : ℕ} {σ Δ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ Δ) :
    winnerDelta σ ε n (n + Pi.single a d) ≤
      ∫ y, posGain ε (Δ / σ) (-margin σ n a y - Δ / σ) ∂(stdNoise (m + 1)) := by
  have hc := continuous_margin σ n a
  have hdσ : d / σ ≤ Δ / σ := div_le_div_of_nonneg_right hd hσ.le
  have hdσ0 : 0 ≤ d / σ := div_nonneg hd0 hσ.le
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have i1 : ∀ s, Integrable (fun y => Phi (margin σ n a y + s)) (stdNoise (m + 1)) := fun s =>
    integrable_of_cont (continuous_Phi.comp (hc.add continuous_const)) 1 fun _ => abs_Phi_le _
  have i0 : Integrable (fun y => Phi (margin σ n a y)) (stdNoise (m + 1)) := by simpa using i1 0
  have j1 : ∀ s, Integrable (fun y => Phi (-(margin σ n a y + s))) (stdNoise (m + 1)) := fun s =>
    integrable_of_cont (continuous_Phi.comp (hc.add continuous_const).neg) 1 fun _ => abs_Phi_le _
  have j0 : Integrable (fun y => Phi (-margin σ n a y)) (stdNoise (m + 1)) := by simpa using j1 0
  have i2 : Integrable (fun y => posGain ε (Δ / σ) (-margin σ n a y - Δ / σ)) (stdNoise (m + 1)) :=
    integrable_of_cont ((continuous_posGain _ _).comp (hc.neg.sub continuous_const)) 1 fun _ => posGain_le_one _ _ _
  have hself : max (winProb σ n a - Real.exp ε * winProb σ (n + Pi.single a d) a) 0 = 0 := by
    refine max_eq_right (sub_nonpos.2 ?_)
    have h1 : winProb σ n a ≤ winProb σ (n + Pi.single a d) a := by
      rw [winProb_self_eq hσ, winProb_self_eq hσ]
      simp only [margin_add]
      exact integral_mono i0 (i1 _) fun y => Phi_strictMono.monotone (by linarith)
    exact h1.trans (le_mul_of_one_le_left measureReal_nonneg hE)
  set W : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := winEvent σ fun i => n (a.succAbove i)
  have hW : ∀ j, MeasurableSet (W j) := fun j => measurableSet_winEvent _ _ _
  have hother : ∀ j, max (winProb σ n (a.succAbove j) - Real.exp ε * winProb σ (n + Pi.single a d) (a.succAbove j)) 0 ≤
      ∫ y, (W j).indicator (fun y => posGain ε (Δ / σ) (-margin σ n a y - Δ / σ)) y ∂(stdNoise (m + 1)) := by
    intro j
    refine max_le ?_ (integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => posGain_nonneg _ _ _) y)
    rw [winProb_other_eq hσ, winProb_other_eq hσ, others_add, ← integral_const_mul]
    simp only [margin_add]
    rw [← integral_sub (j0.indicator (hW j)) (((j1 _).indicator (hW j)).const_mul _)]
    refine integral_mono ((j0.indicator (hW j)).sub (((j1 _).indicator (hW j)).const_mul _)) (i2.indicator (hW j)) fun y => ?_
    by_cases hy : y ∈ W j
    · simp only [W] at hy
      simp only [W, Set.indicator_of_mem hy]
      refine le_trans ?_ (le_max_left _ _)
      rw [cutGain, sub_add_cancel]
      refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Phi_strictMono.monotone (by linarith)) (Real.exp_pos ε).le) _
    · simp only [W] at hy
      simp only [W, Set.indicator_of_notMem hy, mul_zero, sub_zero, le_refl]
  rw [winnerDelta, finHockeyStick, Fin.sum_univ_succAbove _ a, hself, zero_add]
  refine (sum_le_sum fun j _ => hother j).trans ?_
  rw [← integral_finsetSum _ fun j _ => i2.indicator (hW j)]
  refine integral_mono (integrable_finsetSum _ fun j _ => i2.indicator (hW j)) i2 fun y => ?_
  -- at most one of the other candidates wins
  change ∑ j, (W j).indicator (fun y => posGain ε (Δ / σ) (-margin σ n a y - Δ / σ)) y ≤ _
  by_cases h : ∃ j, y ∈ W j
  · obtain ⟨j, hj⟩ := h
    rw [sum_eq_single j (fun i _ hij => Set.indicator_of_notMem
      (fun hi => Set.disjoint_left.1 (disjoint_winEvent σ _ hij) hi hj) _) (fun h => absurd (mem_univ j) h),
      Set.indicator_of_mem hj]
  · push Not at h
    rw [sum_eq_zero fun j _ => Set.indicator_of_notMem (h j) _]
    exact posGain_nonneg _ _ _

/-- The mean of the positive gain, if the threshold is close to the best threshold with the probability at most `1/2`. -/
private lemma integral_posGain_le {m : ℕ} {μ ε η : ℝ} (hμ : 0 < μ) (hη : 0 < η) {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (hmass : (stdNoise m).real {y | |f y - bestThreshold ε μ| < η} ≤ 1 / 2) :
    ∫ y, posGain ε μ (f y) ∂(stdNoise m) ≤ (gaussProfile μ ε + outerGain ε μ η) / 2 := by
  set B := {y | |f y - bestThreshold ε μ| < η}
  set c := gaussProfile μ ε - outerGain ε μ η with hc
  have hc0 : 0 < c := sub_pos.2 (outerGain_lt hμ ε hη)
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hi : Integrable (B.indicator fun _ => c) (stdNoise m) := (integrable_const c).indicator hB
  calc ∫ y, posGain ε μ (f y) ∂(stdNoise m) ≤ ∫ y, (outerGain ε μ η + B.indicator (fun _ => c) y) ∂(stdNoise m) := by
        refine integral_mono (integrable_of_cont ((continuous_posGain _ _).comp hf) 1 fun _ => posGain_le_one _ _ _)
          ((integrable_const _).add hi) fun y => ?_
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy, hc, add_sub_cancel]; exact posGain_le hμ _ _
        · rw [Set.indicator_of_notMem hy, add_zero]
          exact posGain_le_outerGain hμ ε hη (not_lt.1 hy)
    _ = outerGain ε μ η + (stdNoise m).real B * c := by
        rw [integral_add (integrable_const _) hi, integral_indicator hB, setIntegral_const, smul_eq_mul]
        simp
    _ ≤ outerGain ε μ η + 1 / 2 * c := by gcongr
    _ = _ := by rw [hc]; ring

/-- **One count changes by at most `Δ`.** `n'` and `n` differ in at most one count, and the change is at most `Δ`. For `Δ = 1` this
contains one added or removed vote. -/
def OneCountAdj {K : ℕ} (Δ : ℝ) (n n' : Fin K → ℝ) : Prop := ∃ (a : Fin K) (d : ℝ), |d| ≤ Δ ∧ n' = n + Pi.single a d

private lemma OneCountAdj.cases {K : ℕ} {Δ : ℝ} {n n' : Fin K → ℝ} (h : OneCountAdj Δ n n') :
    ∃ (a : Fin K) (d : ℝ), 0 ≤ d ∧ d ≤ Δ ∧ (n' = n + Pi.single a d ∨ n = n' + Pi.single a d) := by
  obtain ⟨a, d, hd, rfl⟩ := h
  rcases le_total 0 d with h | h
  · exact ⟨a, d, h, by rwa [abs_of_nonneg h] at hd, Or.inl rfl⟩
  · refine ⟨a, -d, by linarith, by rwa [abs_of_nonpos h] at hd, Or.inr ?_⟩
    rw [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero]

/-- **An explicit bound for `K = m + 2` candidates.** One count changes by at most `Δ`. Then the profile of the winner is at most the
mean of the Gaussian profile and the smaller number `outerGain ε (Δ/σ) η` with `η = √(2π) / (4 (K - 1))`. -/
theorem winnerDelta_le_mean_outerGain {m : ℕ} {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) {n n' : Fin (m + 2) → ℝ}
    (h : OneCountAdj Δ n n') : winnerDelta σ ε n n' ≤
      (gaussProfile (Δ / σ) ε + outerGain ε (Δ / σ) (√(2 * Real.pi) / (4 * (m + 1)))) / 2 := by
  have hμ : 0 < Δ / σ := div_pos hΔ hσ
  set η : ℝ := √(2 * Real.pi) / (4 * (m + 1)) with hη
  have hpi : 0 < √(2 * Real.pi) := by positivity
  have hη0 : 0 < η := by positivity
  have hmass : ∀ (n : Fin (m + 2) → ℝ) (a : Fin (m + 2)) (s : ℝ),
      (stdNoise (m + 1)).real {y | |margin σ n a y - s| < η} ≤ 1 / 2 := by
    intro n a s
    refine (margin_anticoncentration hσ n a s hη0.le).trans (le_of_eq ?_)
    rw [hη]; field_simp; norm_num
  obtain ⟨a, d, hd0, hd, rfl | rfl⟩ := h.cases
  · refine (winnerDelta_remove_le hσ hε n a hd0 hd).trans
      (integral_posGain_le hμ hη0 ((continuous_margin σ n a).neg.sub continuous_const) ?_)
    refine le_trans (le_of_eq ?_) (hmass n a (-bestThreshold ε (Δ / σ) - Δ / σ))
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [← abs_neg]
    congr! 2
    ring
  · exact (winnerDelta_add_le hσ hε n' a hd0 hd).trans (integral_posGain_le hμ hη0 (continuous_margin σ n' a) (hmass n' a _))

/-- **Strictness for each fixed number of candidates.** One count changes by at most `Δ`. Then the profile of the winner is below
the Gaussian profile by an amount `c > 0` that does not depend on the counts. -/
theorem exists_uniform_gap (K : ℕ) {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    ∃ c, 0 < c ∧ ∀ n n' : Fin K → ℝ, OneCountAdj Δ n n' → winnerDelta σ ε n n' ≤ gaussProfile (Δ / σ) ε - c := by
  have hμ : 0 < Δ / σ := div_pos hΔ hσ
  obtain _ | _ | m := K
  · exact ⟨1, one_pos, fun _ _ ⟨a, _⟩ => a.elim0⟩
  · -- one candidate: the winner is constant
    refine ⟨gaussProfile (Δ / σ) ε, gaussProfile_pos hμ ε, fun n n' _ => ?_⟩
    have h1 := sum_winProb le_rfl hσ n
    have h2 := sum_winProb le_rfl hσ n'
    rw [Fin.sum_univ_one] at h1 h2
    rw [winnerDelta, finHockeyStick, Fin.sum_univ_one, h1, h2, sub_self]
    exact max_le (by linarith [Real.one_le_exp hε]) le_rfl
  · have hη : 0 < √(2 * Real.pi) / (4 * ((m : ℝ) + 1)) := by positivity
    refine ⟨_, half_pos (sub_pos.2 (outerGain_lt hμ ε hη)), fun n n' h => ?_⟩
    refine (winnerDelta_le_mean_outerGain hσ hΔ hε h).trans (le_of_eq ?_)
    ring

/-! ### Sharpness: one candidate against many candidates with the count `0` -/

/-- Candidate `0` has the count `σ u` and the other `m` candidates have the count `0`. -/
private lemma winProb_single_eq {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (u : ℝ) :
    winProb σ (Pi.single 0 (σ * u) : Fin (m + 1) → ℝ) 0 = ∫ x, Phi (u + x) ^ m ∂(gaussianReal 0 1) := by
  have hS : MeasurableSet {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < u + p.1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  have hset : winEvent σ (Pi.single 0 (σ * u) : Fin (m + 1) → ℝ) 0 =
      {z | (z 0, fun i => z ((0 : Fin (m + 1)).succAbove i)) ∈ {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < u + p.1}} := by
    ext z
    simp only [winEvent, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.succ_ne_zero, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, true_and, not_false_eq_true, forall_const, Pi.single_eq_same, Fin.zero_succAbove,
      Pi.single_eq_of_ne, zero_add]
    refine forall_congr' fun j => ?_
    rw [← mul_add, mul_lt_mul_iff_right₀ hσ]
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0).measure_preimage
    hS.nullMeasurableSet
  rw [Measure.prod_apply hS] at h
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hsec : ∀ x : ℝ, (Measure.pi fun _ : Fin m => gaussianReal 0 1)
      (Prod.mk x ⁻¹' {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < u + p.1}) = ENNReal.ofReal (Phi (u + x) ^ m) := by
    intro x
    have e : Prod.mk x ⁻¹' {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < u + p.1} =
        Set.pi Set.univ fun _ : Fin m => Set.Iio (u + x) := by
      ext y; simp
    rw [e, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin, measure_congr Iio_ae_eq_Iic,
      ENNReal.ofReal_pow (Phi_pos _).le, Phi, ofReal_measureReal]
  simp_rw [hsec] at h
  rw [winProb_eq_event, hset, measureReal_def]
  refine (congrArg ENNReal.toReal h).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => pow_nonneg (Phi_pos _).le _)]
  exact ((continuous_Phi.comp (continuous_const.add continuous_id)).pow m).aestronglyMeasurable

section Concentration

variable {ι : Type*} {l : Filter ι} {x : ι → ℝ} {m : ι → ℕ}

/-- **The largest of `m` standard normal variables concentrates at `x`**, if `1 ≤ m Φ(-x) ≤ 2` and `x → ∞`: the upper side. -/
private lemma tendsto_pow_one (hx : Tendsto x l atTop) (h2 : ∀ᶠ i in l, m i * Phi (-x i) ≤ 2) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => Phi (x i + s) ^ m i) l (𝓝 1) := by
  have hlow : Tendsto (fun i => 1 - 2 * Real.exp (-(s * x i))) l (𝓝 1) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (hx.const_mul_atTop hs)).const_mul 2).const_sub 1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun i => pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le)
  filter_upwards [h2] with i hi
  have h1 := Phi_neg_add_le hs.le (x i)
  have h3 := one_add_mul_le_pow (a := Phi (x i + s) - 1) (by linarith [Phi_pos (x i + s)]) (m i)
  rw [add_sub_cancel] at h3
  rw [Phi_neg] at h1
  have h4 : (m i : ℝ) * (1 - Phi (x i + s)) ≤ 2 * Real.exp (-(s * x i)) := by
    calc (m i : ℝ) * (1 - Phi (x i + s)) ≤ m i * (Real.exp (-(s * x i)) * Phi (-x i)) := by gcongr
      _ = m i * Phi (-x i) * Real.exp (-(s * x i)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- The largest of `m` standard normal variables concentrates at `x`: the lower side. -/
private lemma tendsto_pow_zero (hx : Tendsto x l atTop) (h1 : ∀ᶠ i in l, 1 ≤ m i * Phi (-x i)) {s : ℝ} (hs : s < 0) :
    Tendsto (fun i => Phi (x i + s) ^ m i) l (𝓝 0) := by
  have hs' : 0 < -s := by linarith
  have hup : Tendsto (fun i => Real.exp (-Real.exp (-s * (x i + s)))) l (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp
      ((tendsto_atTop_add_const_right _ s hx).const_mul_atTop hs'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun i => pow_nonneg (Phi_pos _).le _) ?_
  filter_upwards [h1] with i hi
  have h2 := Phi_neg_add_le hs'.le (x i + s)
  rw [add_neg_cancel_right] at h2
  have h3 : Real.exp (-s * (x i + s)) ≤ m i * Phi (-(x i + s)) := by
    have e : Real.exp (-s * (x i + s)) * Real.exp (-(-s * (x i + s))) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-s * (x i + s)) = Real.exp (-s * (x i + s)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-s * (x i + s)) * (m i * (Real.exp (-(-s * (x i + s))) * Phi (-(x i + s)))) := by
          gcongr
          exact hi.trans (by gcongr)
      _ = (Real.exp (-s * (x i + s)) * Real.exp (-(-s * (x i + s)))) * (m i * Phi (-(x i + s))) := by ring
      _ = _ := by rw [e, one_mul]
  calc Phi (x i + s) ^ m i ≤ Real.exp (-Phi (-(x i + s))) ^ m i := by
        refine pow_le_pow_left₀ (Phi_pos _).le ?_ _
        have := Real.add_one_le_exp (-Phi (-(x i + s)))
        rw [Phi_neg] at this ⊢
        linarith
    _ = Real.exp (-(m i * Phi (-(x i + s)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg h3)

/-- Candidate `0` has the count `σ (x + t)` against `m` candidates with the count `0`. It wins with a probability that
converges to `Φ(t)`. -/
private lemma tendsto_winProb_single [l.IsCountablyGenerated] {σ : ℝ} (hσ : 0 < σ) (hx : Tendsto x l atTop)
    (h1 : ∀ᶠ i in l, 1 ≤ m i * Phi (-x i)) (h2 : ∀ᶠ i in l, m i * Phi (-x i) ≤ 2) (t : ℝ) :
    Tendsto (fun i => winProb σ (Pi.single 0 (σ * (x i + t)) : Fin (m i + 1) → ℝ) 0) l (𝓝 (Phi t)) := by
  simp only [winProb_single_eq hσ]
  have hlim : Phi t = ∫ v, (Set.Ioi (-t)).indicator (fun _ => (1 : ℝ)) v ∂(gaussianReal 0 1) := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, gaussianReal_real_Ioi]
    simp
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun i => ?_)
    (Eventually.of_forall fun i => ae_of_all _ fun v => ?_) (integrable_const _) ?_
  · exact ((continuous_Phi.comp (continuous_const.add continuous_id)).pow _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Phi_pos _).le _)]
    exact pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le
  · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hne : ∀ᵐ v ∂(gaussianReal 0 1), v ≠ -t := by
      rw [ae_iff]; simp
    filter_upwards [hne] with v hv
    simp_rw [add_assoc]
    rcases lt_or_gt_of_ne hv with h | h
    · rw [Set.indicator_of_notMem (by simpa using h.le)]
      exact tendsto_pow_zero hx h1 (by linarith)
    · rw [Set.indicator_of_mem (by exact h)]
      exact tendsto_pow_one hx h2 (by linarith)

/-- The two directed gains of the event "candidate `0` wins" (addition) and of its complement (removal). -/
private lemma tendsto_gains [l.IsCountablyGenerated] {σ Δ : ℝ} (hσ : 0 < σ) (hx : Tendsto x l atTop)
    (h1 : ∀ᶠ i in l, 1 ≤ m i * Phi (-x i)) (h2 : ∀ᶠ i in l, m i * Phi (-x i) ≤ 2) (ε t : ℝ) :
    Tendsto (fun i => winProb σ (Pi.single 0 (σ * (x i + t)) + Pi.single 0 Δ : Fin (m i + 1) → ℝ) 0 -
        Real.exp ε * winProb σ (Pi.single 0 (σ * (x i + t)) : Fin (m i + 1) → ℝ) 0) l (𝓝 (cutGain ε (Δ / σ) t)) ∧
    Tendsto (fun i => (1 - winProb σ (Pi.single 0 (σ * (x i + t)) : Fin (m i + 1) → ℝ) 0) -
        Real.exp ε * (1 - winProb σ (Pi.single 0 (σ * (x i + t)) + Pi.single 0 Δ : Fin (m i + 1) → ℝ) 0)) l
      (𝓝 (cutGain ε (Δ / σ) (-t - Δ / σ))) := by
  have hadd : ∀ i, (Pi.single 0 (σ * (x i + t)) + Pi.single 0 Δ : Fin (m i + 1) → ℝ) =
      Pi.single 0 (σ * (x i + (t + Δ / σ))) := by
    intro i
    rw [← Pi.single_add]; congr 1; field_simp; ring
  simp only [hadd]
  have hP := tendsto_winProb_single hσ hx h1 h2 t
  have hP' := tendsto_winProb_single hσ hx h1 h2 (t + Δ / σ)
  refine ⟨hP'.sub (hP.const_mul _), ?_⟩
  have h := (hP.const_sub 1).sub ((hP'.const_sub 1).const_mul (Real.exp ε))
  rw [← Phi_neg, ← Phi_neg] at h
  rw [cutGain, sub_add_cancel, show -t - Δ / σ = -(t + Δ / σ) by ring]
  exact h

end Concentration

private lemma win_zero_le_winnerDelta {m : ℕ} (σ ε : ℝ) (n n' : Fin (m + 1) → ℝ) :
    winProb σ n 0 - Real.exp ε * winProb σ n' 0 ≤ winnerDelta σ ε n n' := by
  simpa [winnerDelta] using le_finHockeyStick (Real.exp ε) (winProb σ n) (winProb σ n') {0}

private lemma lose_zero_le_winnerDelta {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) (n n' : Fin (m + 1) → ℝ) :
    (1 - winProb σ n 0) - Real.exp ε * (1 - winProb σ n' 0) ≤ winnerDelta σ ε n n' := by
  have h := le_finHockeyStick (Real.exp ε) (winProb σ n) (winProb σ n') (univ.erase 0)
  rwa [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), sum_winProb (Nat.le_add_left 1 m) hσ,
    sum_winProb (Nat.le_add_left 1 m) hσ] at h

/-- The number of candidates `⌈1/Φ(-x)⌉` for the level `x`. -/
private lemma ceil_bounds (x : ℝ) : 1 ≤ (⌈1 / Phi (-x)⌉₊ : ℝ) * Phi (-x) ∧ (⌈1 / Phi (-x)⌉₊ : ℝ) * Phi (-x) ≤ 2 := by
  have h0 := Phi_pos (-x)
  have h1 := Phi_lt_one (-x)
  constructor
  · have := Nat.le_ceil (1 / Phi (-x))
    rwa [div_le_iff₀ h0] at this
  · have := Nat.ceil_lt_add_one (a := 1 / Phi (-x)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right this.le h0.le
    rw [add_mul, one_div_mul_cancel h0.ne', one_mul] at h2
    linarith

/-- **Sharpness with integer votes.** Candidate `0` has `a` votes and the other `m` candidates have no vote. Each vote has the
weight `Δ`. If `a` and `m` are suitable, then the profile is almost the Gaussian profile, for one added vote and also for one
removed vote. -/
theorem exists_votes_gt {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (ε : ℝ) {η : ℝ} (hη : 0 < η) :
    (∃ m a : ℕ, gaussProfile (Δ / σ) ε - η <
      winnerDelta σ ε (Pi.single 0 (Δ * a) + Pi.single 0 Δ : Fin (m + 1) → ℝ) (Pi.single 0 (Δ * a))) ∧
    ∃ m a : ℕ, gaussProfile (Δ / σ) ε - η <
      winnerDelta σ ε (Pi.single 0 (Δ * a) : Fin (m + 1) → ℝ) (Pi.single 0 (Δ * a) + Pi.single 0 Δ) := by
  have hμ : 0 < Δ / σ := div_pos hΔ hσ
  have key : ∀ t : ℝ, Tendsto (fun a : ℕ => Δ * a / σ - t) atTop atTop := fun t =>
    tendsto_atTop_add_const_right _ (-t) ((tendsto_natCast_atTop_atTop.const_mul_atTop hΔ).atTop_div_const hσ)
  have e : ∀ (a : ℕ) (t : ℝ), σ * (Δ * a / σ - t + t) = Δ * a := fun a t => by field_simp; ring
  have hb := cutGain_best hμ ε
  constructor
  · set t := bestThreshold ε (Δ / σ)
    have h := (tendsto_gains (Δ := Δ) hσ (key t) (Eventually.of_forall fun a => (ceil_bounds _).1)
      (Eventually.of_forall fun a => (ceil_bounds _).2) ε t).1
    rw [hb] at h
    obtain ⟨a, ha⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ hη))).exists
    simp only [e] at ha
    exact ⟨_, a, ha.trans_le (win_zero_le_winnerDelta σ ε _ _)⟩
  · set t := -bestThreshold ε (Δ / σ) - Δ / σ with ht
    have h := (tendsto_gains (Δ := Δ) hσ (key t) (Eventually.of_forall fun a => (ceil_bounds _).1)
      (Eventually.of_forall fun a => (ceil_bounds _).2) ε t).2
    rw [show -t - Δ / σ = bestThreshold ε (Δ / σ) by rw [ht]; ring, hb] at h
    obtain ⟨a, ha⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ hη))).exists
    simp only [e] at ha
    exact ⟨_, a, ha.trans_le (lose_zero_le_winnerDelta hσ ε _ _)⟩

/-! ### The argmax of the noisy counts -/

/-- **`winProb` is the law of the argmax.** Let `sel` be a measurable rule that selects an index with a largest entry. Ties can be
broken in any way. Then `sel` returns the index `j` for the noisy counts `n i + σ z i` with the probability `winProb σ n j`. -/
theorem argmax_law_eq_winProb {K : ℕ} (hK : 1 ≤ K) {σ : ℝ} (hσ : 0 < σ) {sel : (Fin K → ℝ) → Fin K} (hsel : Measurable sel)
    (hmax : ∀ (y : Fin K → ℝ) (i : Fin K), y i ≤ y (sel y)) (n : Fin K → ℝ) (j : Fin K) :
    (Measure.pi fun _ : Fin K => gaussianReal 0 1).real {z | sel (fun i => n i + σ * z i) = j} = winProb σ n j := by
  have hm : ∀ j, MeasurableSet {z : Fin K → ℝ | sel (fun i => n i + σ * z i) = j} := fun j =>
    (hsel.comp (by fun_prop : Measurable fun z : Fin K → ℝ => fun i => n i + σ * z i)) (measurableSet_singleton j)
  have hle : ∀ j, winProb σ n j ≤ (stdNoise K).real {z | sel (fun i => n i + σ * z i) = j} := by
    intro j
    refine measureReal_mono fun z hz => ?_
    by_contra hne
    exact absurd (hmax (fun i => n i + σ * z i) j) (not_le.2 (hz _ hne))
  have hsum : ∑ j, (stdNoise K).real {z | sel (fun i => n i + σ * z i) = j} = 1 := by
    rw [← measureReal_iUnion_fintype (fun i j hij => Set.disjoint_left.2 fun z hi hj => hij (hi.symm.trans hj)) hm]
    have : (⋃ j, {z : Fin K → ℝ | sel (fun i => n i + σ * z i) = j}) = Set.univ := by ext z; simp
    rw [this, probReal_univ]
  have h := (sum_eq_sum_iff_of_le fun j _ => hle j).1 ((sum_winProb hK hσ n).trans hsum.symm) j (mem_univ j)
  exact h.symm

/-! ### A general change of the count vector -/

/-- **A change of the count vector with Euclidean norm at most `Δ`.** All counts can change. -/
def L2Adj {K : ℕ} (Δ : ℝ) (n n' : Fin K → ℝ) : Prop := √(∑ i, (n i - n' i) ^ 2) ≤ Δ

/-- **The upper bound for each number of candidates and a general change of norm at most `Δ`**: the profile of the winner is at most
the profile of the complete noisy count vector. -/
theorem winnerDelta_le_gaussProfile {K : ℕ} {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) {n n' : Fin K → ℝ}
    (h : L2Adj Δ n n') : winnerDelta σ ε n n' ≤ gaussProfile (Δ / σ) ε := by
  set v : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun i => n i - n' i with hv
  have hnorm : ‖v‖ ≤ Δ := by
    rw [EuclideanSpace.norm_eq]
    simpa [hv, L2Adj] using h
  have hpair := (((isoGaussian_isGDPNoise (E := EuclideanSpace ℝ (Fin K)) hσ).shift v).mono
    (Curve.gdp_mono (div_le_div_of_nonneg_right hnorm hσ.le))).approx_of_gdp (div_pos hΔ hσ) hε
  obtain ⟨T, hT⟩ := (winnerDelta_isGreatest σ ε n n').1
  rw [hT, sum_winProb_eq, sum_winProb_eq]
  set S : Set (EuclideanSpace ℝ (Fin K)) := ⋃ j ∈ T, {y | ∀ i, i ≠ j → n' i + y i < n' j + y j}
  have hS : MeasurableSet S := by
    refine Finset.measurableSet_biUnion _ fun j _ => ?_
    have : {y : EuclideanSpace ℝ (Fin K) | ∀ i, i ≠ j → n' i + y i < n' j + y j} =
        ⋂ i, ⋂ _ : i ≠ j, {y | n' i + y i < n' j + y j} := by ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)
  have h1 : isoGaussian (EuclideanSpace ℝ (Fin K)) σ S = stdNoise K (⋃ j ∈ T, winEvent σ n' j) := by
    rw [isoGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_apply (by fun_prop) hS]
    congr 1
    ext z
    simp [S, winEvent]
  have h2 : (isoGaussian (EuclideanSpace ℝ (Fin K)) σ).map (fun z => z + v) S = stdNoise K (⋃ j ∈ T, winEvent σ n j) := by
    rw [isoGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_apply (by fun_prop) hS]
    congr 1
    ext z
    have e : ∀ i, n' i + (σ * z i + (n i - n' i)) = n i + σ * z i := fun i => by ring
    simp [S, winEvent, hv, e]
  have h3 := hpair hS
  rw [h1, h2, Curve.approx_apply] at h3
  have htop : deltaGauss ε (Δ / σ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans (Curve.stdNormalCDF_le_one _))
  have hmul : ENNReal.ofReal (Real.exp ε) * stdNoise K (⋃ j ∈ T, winEvent σ n' j) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hmul, htop⟩) h3
  rw [ENNReal.toReal_add hmul htop, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at h4
  rw [sub_le_iff_le_add']
  exact h4

/-! ### Two candidates -/

/-- The normal distribution function, averaged over an independent standard normal shift. -/
private lemma integral_Phi_sub (u : ℝ) : ∫ x, Phi (u - x) ∂(gaussianReal 0 1) = Phi (u / √2) := by
  -- the law of the sum of two independent standard normal variables
  have hconv : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      (gaussianReal 0 1).map (fun x => √2 * x) := by
    have h1 := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 1)
    rw [Measure.conv] at h1
    rw [h1, gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; norm_num
  have h2 : (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 + p.2)).real (Set.Iic u) =
      ∫ x, Phi (u - x) ∂(gaussianReal 0 1) := by
    have hS : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic u) := measurableSet_Iic.preimage (by fun_prop)
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, measureReal_def, Measure.prod_apply hS,
      ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable (ae_of_all _ fun y => measure_lt_top _ _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Phi, measureReal_def]
    congr 2
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  rw [← h2, hconv, map_measureReal_apply (by fun_prop) measurableSet_Iic, Phi]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [le_div_iff₀ (by positivity), mul_comm]

private lemma integral_Phi_add (u : ℝ) : ∫ x, Phi (u + x) ∂(gaussianReal 0 1) = Phi (u / √2) := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  have hm : AEStronglyMeasurable (fun x => Phi (u + x)) ((gaussianReal 0 1).map fun x => -x) :=
    (continuous_Phi.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  rw [← integral_Phi_sub]
  conv_lhs => rw [← h]
  rw [integral_map (by fun_prop) hm]
  simp only [sub_eq_add_neg]

/-- **Two candidates**: candidate `0` wins with the probability `Φ((n 0 - n 1) / (√2 σ))`. -/
theorem winProb_two_zero {σ : ℝ} (hσ : 0 < σ) (n : Fin 2 → ℝ) : winProb σ n 0 = Phi ((n 0 - n 1) / (√2 * σ)) := by
  have h : winProb σ n 0 = winProb σ (Pi.single 0 (σ * ((n 0 - n 1) / σ)) : Fin 2 → ℝ) 0 := by
    rw [winProb_eq_event, winProb_eq_event]
    congr 1
    ext z
    simp only [winEvent, Set.mem_ofPred_eq, Fin.forall_fin_two]
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, one_ne_zero, not_false_eq_true, forall_const, true_and,
      Pi.single_eq_same, Pi.single_eq_of_ne, mul_div_cancel₀ _ hσ.ne']
    constructor <;> intro h <;> linarith
  rw [h, winProb_single_eq hσ 1]
  simp only [pow_one]
  rw [integral_Phi_add, div_div, mul_comm]

theorem winProb_two_one {σ : ℝ} (hσ : 0 < σ) (n : Fin 2 → ℝ) : winProb σ n 1 = Phi ((n 1 - n 0) / (√2 * σ)) := by
  have h := sum_winProb one_le_two hσ n
  rw [Fin.sum_univ_two, winProb_two_zero hσ] at h
  rw [show (n 1 - n 0) / (√2 * σ) = -((n 0 - n 1) / (√2 * σ)) by ring, Phi_neg]
  linarith

/-- Two candidates: the profile is at most the Gaussian profile for the change of the difference of the two counts. -/
private lemma winnerDelta_two_le {σ ε ν : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hν : 0 < ν) {n n' : Fin 2 → ℝ}
    (h : |(n 0 - n 1) - (n' 0 - n' 1)| ≤ ν * (√2 * σ)) : winnerDelta σ ε n n' ≤ gaussProfile ν ε := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hs : 0 < √2 * σ := by positivity
  -- one threshold test
  have key : ∀ x x' : ℝ, x ≤ x' + ν → x' ≤ x + ν →
      max (Phi x - Real.exp ε * Phi x') 0 + max (Phi (-x) - Real.exp ε * Phi (-x')) 0 ≤ gaussProfile ν ε := by
    have aux : ∀ x x' : ℝ, x' ≤ x → x ≤ x' + ν →
        max (Phi x - Real.exp ε * Phi x') 0 + max (Phi (-x) - Real.exp ε * Phi (-x')) 0 ≤ gaussProfile ν ε := by
      intro x x' h1 h2
      have h3 : Phi (-x) - Real.exp ε * Phi (-x') ≤ 0 := by
        have h4 : Phi (-x) ≤ Phi (-x') := Phi_strictMono.monotone (by linarith)
        have := le_mul_of_one_le_left (Phi_pos (-x')).le hE
        linarith
      rw [max_eq_right h3, add_zero]
      refine max_le ?_ (gaussProfile_pos hν ε).le
      exact (sub_le_sub_right (Phi_strictMono.monotone h2) _).trans (cutGain_le hν ε x')
    intro x x' h1 h2
    rcases le_total x' x with h | h
    · exact aux x x' h h1
    · have := aux (-x) (-x') (by linarith) (by linarith)
      rw [neg_neg, neg_neg] at this
      linarith
  rw [abs_le] at h
  have e : ∀ n : Fin 2 → ℝ, (n 1 - n 0) / (√2 * σ) = -((n 0 - n 1) / (√2 * σ)) := fun n => by ring
  rw [winnerDelta, finHockeyStick, Fin.sum_univ_two, winProb_two_zero hσ, winProb_two_zero hσ, winProb_two_one hσ,
    winProb_two_one hσ, e, e]
  refine key _ _ ?_ ?_
  · rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']; linarith
  · rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']; linarith

/-- Two candidates: the count vectors for which the bound is attained. -/
private lemma winnerDelta_two_ge {σ ε ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) {n n' : Fin 2 → ℝ}
    (h' : n' 0 - n' 1 = bestThreshold ε ν * (√2 * σ)) (h : n 0 - n 1 = (bestThreshold ε ν + ν) * (√2 * σ)) :
    gaussProfile ν ε ≤ winnerDelta σ ε n n' := by
  have hs : √2 * σ ≠ 0 := by positivity
  refine le_trans (le_of_eq ?_) (win_zero_le_winnerDelta σ ε n n')
  rw [winProb_two_zero hσ, winProb_two_zero hσ, h, h', mul_div_cancel_right₀ _ hs, mul_div_cancel_right₀ _ hs,
    ← cutGain_best hν, cutGain]

/-! ### The main theorems: one count changes -/

/-- All values of the profile of the winner for `K` candidates with real counts, if one count changes by at most `Δ`. Both directions
are in the set, because `OneCountAdj` is symmetric. -/
def oneCountValues (K : ℕ) (σ Δ ε : ℝ) : Set ℝ := {x | ∃ n n' : Fin K → ℝ, OneCountAdj Δ n n' ∧ x = winnerDelta σ ε n n'}

theorem OneCountAdj.symm {K : ℕ} {Δ : ℝ} {n n' : Fin K → ℝ} (h : OneCountAdj Δ n n') : OneCountAdj Δ n' n := by
  obtain ⟨a, d, hd, rfl⟩ := h
  exact ⟨a, -d, by rwa [abs_neg], by rw [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero]⟩

/-- One added or removed vote is a change of one count by `1`. -/
theorem oneCountAdj_of_voteAdj {K : ℕ} {n n' : Fin K → ℝ} (h : VoteAdj n n') : OneCountAdj 1 n n' := by
  obtain ⟨a, h | h⟩ := h
  · exact ⟨a, 1, by simp, h⟩
  · exact OneCountAdj.symm ⟨a, 1, by simp, h⟩

/-- A change of one count by at most `Δ` is a change of norm at most `Δ`. -/
theorem OneCountAdj.l2Adj {K : ℕ} {Δ : ℝ} {n n' : Fin K → ℝ} (h : OneCountAdj Δ n n') : L2Adj Δ n n' := by
  obtain ⟨a, d, hd, rfl⟩ := h
  have : ∑ i, (n i - (n + Pi.single a d : Fin K → ℝ) i) ^ 2 = d ^ 2 := by
    rw [sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (fun h => absurd (mem_univ a) h)]
    simp
  rw [L2Adj, this, Real.sqrt_sq_eq_abs]
  exact hd

private lemma sSup_lt_of_gap {S : Set ℝ} {G : ℝ} (hG : 0 < G) (h : ∃ c, 0 < c ∧ ∀ x ∈ S, x ≤ G - c) : sSup S < G := by
  obtain ⟨c, hc, h⟩ := h
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rwa [Real.sSup_empty]
  · exact (csSup_le hne h).trans_lt (by linarith)

/-- **For each fixed number `K` of candidates the supremum over all counts is strictly below the Gaussian profile**, if one count
changes by at most `Δ`. -/
theorem sSup_oneCountValues_lt (K : ℕ) {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    sSup (oneCountValues K σ Δ ε) < gaussProfile (Δ / σ) ε := by
  obtain ⟨c, hc, h⟩ := exists_uniform_gap K hσ hΔ hε
  exact sSup_lt_of_gap (gaussProfile_pos (div_pos hΔ hσ) ε) ⟨c, hc, by rintro x ⟨n, n', ha, rfl⟩; exact h n n' ha⟩

/-- **The supremum over the number of candidates is the Gaussian profile, and it is not attained** (one count changes by at most
`Δ`, real counts). -/
theorem oneCountValues_isLUB {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsLUB (⋃ K, oneCountValues K σ Δ ε) (gaussProfile (Δ / σ) ε) ∧
      gaussProfile (Δ / σ) ε ∉ ⋃ K, oneCountValues K σ Δ ε := by
  refine ⟨⟨?_, fun B hB => ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨K, n, n', h, rfl⟩ := Set.mem_iUnion.1 hx
    exact winnerDelta_le_gaussProfile hσ hΔ hε h.l2Adj
  · refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨m, a, h⟩ := (exists_votes_gt hσ hΔ ε hη).2
    exact sub_lt_iff_lt_add.1 (h.trans_le (hB (Set.mem_iUnion.2 ⟨m + 1, _, _, ⟨0, Δ, (abs_of_pos hΔ).le, rfl⟩, rfl⟩)))
  · intro hx
    obtain ⟨K, n, n', h, hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨c, hc, hgap⟩ := exists_uniform_gap K hσ hΔ hε
    have := hgap n n' h
    linarith

/-- The profile of the winner for `K` candidates, as the supremum over all real counts and a change of one count by at most `Δ`. For
`K = 0` the set of values is empty, and the value of `sSup` is `0`. -/
noncomputable def winnerProfile (K : ℕ) (σ Δ ε : ℝ) : ℝ := sSup (oneCountValues K σ Δ ε)

/-- **The profile for `K` candidates converges to the Gaussian profile for `K → ∞`** (real counts, one count changes by at most `Δ`). -/
theorem tendsto_winnerProfile {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    Tendsto (fun K => winnerProfile K σ Δ ε) atTop (𝓝 (gaussProfile (Δ / σ) ε)) := by
  have hμ : 0 < Δ / σ := div_pos hΔ hσ
  set x : ℕ → ℝ := fun m => -probit (1 / m)
  have hΦ : ∀ᶠ m : ℕ in atTop, Phi (-x m) = 1 / m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [x, neg_neg]
    exact Phi_probit (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
  have hmul : ∀ᶠ m : ℕ in atTop, (m : ℝ) * Phi (-x m) = 1 := by
    filter_upwards [hΦ, eventually_ge_atTop 1] with m hm h1
    have : (m : ℝ) ≠ 0 := by positivity
    rw [hm]; field_simp
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hΦ, tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (Phi_pos (-M)))] with m h1 h2
    rw [← h1] at h2
    have := Phi_strictMono.lt_iff_lt.1 h2
    linarith
  have hlow := (tendsto_gains (Δ := Δ) hσ hx (hmul.mono fun m h => h.ge) (hmul.mono fun m h => by rw [h]; norm_num) ε
    (bestThreshold ε (Δ / σ))).1
  rw [cutGain_best hμ] at hlow
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m => ?_) fun m => ?_
  · have hb : BddAbove (oneCountValues (m + 1) σ Δ ε) :=
      ⟨gaussProfile (Δ / σ) ε, by rintro y ⟨n, n', h, rfl⟩; exact winnerDelta_le_gaussProfile hσ hΔ hε h.l2Adj⟩
    exact (win_zero_le_winnerDelta σ ε _ _).trans
      (le_csSup hb ⟨_, _, OneCountAdj.symm ⟨0, Δ, (abs_of_pos hΔ).le, rfl⟩, rfl⟩)
  · exact (sSup_oneCountValues_lt (m + 1) hσ hΔ hε).le

/-- **Two candidates, one count changes by at most `Δ`: the exact profile** is the Gaussian profile with the smaller parameter
`Δ / (√2 σ)`, and it is attained. -/
theorem oneCountValues_two_isGreatest {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (oneCountValues 2 σ Δ ε) (gaussProfile (Δ / (√2 * σ)) ε) := by
  have hs : 0 < √2 * σ := by positivity
  have hν : 0 < Δ / (√2 * σ) := div_pos hΔ hs
  have hup : ∀ n n' : Fin 2 → ℝ, OneCountAdj Δ n n' → winnerDelta σ ε n n' ≤ gaussProfile (Δ / (√2 * σ)) ε := by
    rintro n n' ⟨a, d, hd, rfl⟩
    refine winnerDelta_two_le hσ hε hν ?_
    rw [div_mul_cancel₀ _ hs.ne']
    refine le_trans (le_of_eq ?_) hd
    fin_cases a
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne]
      rw [← abs_neg]; congr 1; ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne]
      congr 1; ring
  refine ⟨?_, by rintro x ⟨n, n', h, rfl⟩; exact hup n n' h⟩
  set s := bestThreshold ε (Δ / (√2 * σ)) * (√2 * σ) with hsdef
  have hadj : OneCountAdj Δ (![s, 0] + Pi.single 0 Δ : Fin 2 → ℝ) ![s, 0] :=
    OneCountAdj.symm ⟨0, Δ, (abs_of_pos hΔ).le, rfl⟩
  refine ⟨_, _, hadj, le_antisymm (winnerDelta_two_ge hσ hν ?_ ?_) (hup _ _ hadj)⟩
  · simp [hsdef]
  · rw [add_mul, div_mul_cancel₀ _ hs.ne', ← hsdef]; simp

/-! ### The main theorems: integer votes -/

/-- All values of the profile of the winner for histograms of `K` candidates (natural numbers), if one vote is added or removed. -/
def voteValues (K : ℕ) (σ ε : ℝ) : Set ℝ :=
  {x | ∃ h h' : Fin K → ℕ, VoteAdj (fun i => (h i : ℝ)) (fun i => (h' i : ℝ)) ∧
    x = winnerDelta σ ε (fun i => (h i : ℝ)) fun i => (h' i : ℝ)}

private lemma voteValues_subset (K : ℕ) (σ ε : ℝ) : voteValues K σ ε ⊆ oneCountValues K σ 1 ε := by
  rintro x ⟨h, h', ha, rfl⟩
  exact ⟨_, _, oneCountAdj_of_voteAdj ha, rfl⟩

/-- **For each fixed number of candidates the supremum over all integer histograms with one added or removed vote is strictly below the
Gaussian profile `δ(ε; 1/σ)`.** -/
theorem sSup_voteValues_lt (K : ℕ) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    sSup (voteValues K σ ε) < gaussProfile (1 / σ) ε := by
  obtain ⟨c, hc, h⟩ := exists_uniform_gap K hσ one_pos hε
  refine sSup_lt_of_gap (gaussProfile_pos (div_pos one_pos hσ) ε) ⟨c, hc, fun x hx => ?_⟩
  obtain ⟨n, n', ha, rfl⟩ := voteValues_subset K σ ε hx
  exact h n n' ha

/-- **One added vote.** The larger histogram is the first argument of the divergence. The supremum over the number of candidates and
over the histograms is the Gaussian profile `δ(ε; 1/σ)`. -/
theorem added_vote_isLUB {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    IsLUB {x | ∃ (K : ℕ) (h : Fin K → ℕ) (a : Fin K),
      x = winnerDelta σ ε ((fun i => (h i : ℝ)) + Pi.single a 1) fun i => (h i : ℝ)} (gaussProfile (1 / σ) ε) := by
  refine ⟨?_, fun B hB => le_of_forall_pos_lt_add fun η hη => ?_⟩
  · rintro x ⟨K, h, a, rfl⟩
    exact winnerDelta_le_gaussProfile hσ one_pos hε (OneCountAdj.symm ⟨a, 1, by simp, rfl⟩).l2Adj
  · obtain ⟨m, a, h⟩ := (exists_votes_gt hσ one_pos ε hη).1
    have e : (Pi.single 0 (1 * (a : ℝ)) : Fin (m + 1) → ℝ) = fun i => ((Pi.single 0 a : Fin (m + 1) → ℕ) i : ℝ) := by
      ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
    rw [e] at h
    exact sub_lt_iff_lt_add.1 (h.trans_le (hB ⟨m + 1, _, 0, rfl⟩))

/-- **One removed vote.** The smaller histogram is the first argument of the divergence. The supremum over the number of candidates and
over the histograms is the same, `δ(ε; 1/σ)`. -/
theorem removed_vote_isLUB {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    IsLUB {x | ∃ (K : ℕ) (h : Fin K → ℕ) (a : Fin K),
      x = winnerDelta σ ε (fun i => (h i : ℝ)) ((fun i => (h i : ℝ)) + Pi.single a 1)} (gaussProfile (1 / σ) ε) := by
  refine ⟨?_, fun B hB => le_of_forall_pos_lt_add fun η hη => ?_⟩
  · rintro x ⟨K, h, a, rfl⟩
    exact winnerDelta_le_gaussProfile hσ one_pos hε (OneCountAdj.l2Adj ⟨a, 1, by simp, rfl⟩)
  · obtain ⟨m, a, h⟩ := (exists_votes_gt hσ one_pos ε hη).2
    have e : (Pi.single 0 (1 * (a : ℝ)) : Fin (m + 1) → ℝ) = fun i => ((Pi.single 0 a : Fin (m + 1) → ℕ) i : ℝ) := by
      ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
    rw [e] at h
    exact sub_lt_iff_lt_add.1 (h.trans_le (hB ⟨m + 1, _, 0, rfl⟩))

/-- **Integer votes, one added or removed vote: the least upper bound over the number of candidates and the histograms is the Gaussian
profile `δ(ε; 1/σ)` of the complete noisy histogram, and no histogram attains it.** -/
theorem voteValues_isLUB {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    IsLUB (⋃ K, voteValues K σ ε) (gaussProfile (1 / σ) ε) ∧ gaussProfile (1 / σ) ε ∉ ⋃ K, voteValues K σ ε := by
  have hsub : (⋃ K, voteValues K σ ε) ⊆ ⋃ K, oneCountValues K σ 1 ε := Set.iUnion_mono fun K => voteValues_subset K σ ε
  have hone := oneCountValues_isLUB hσ one_pos hε
  refine ⟨⟨fun x hx => hone.1.1 (hsub hx), fun B hB => (added_vote_isLUB hσ hε).2 ?_⟩, fun hx => hone.2 (hsub hx)⟩
  rintro x ⟨K, h, a, rfl⟩
  have e : ((fun i => (h i : ℝ)) + Pi.single a 1 : Fin K → ℝ) = fun i => ((h + Pi.single a 1 : Fin K → ℕ) i : ℝ) := by
    ext i; rcases eq_or_ne i a with rfl | hi <;> simp [*]
  exact hB (Set.mem_iUnion.2 ⟨K, h + Pi.single a 1, h, ⟨a, Or.inr e.symm⟩, by rw [e]⟩)

/-- **No uniform saving from the release of the winner only.** A number `δ` is valid at the level `ε` for the winner, for all numbers
of candidates and all histograms with one added or removed vote, if and only if `δ` is at least the Gaussian profile `δ(ε; 1/σ)`.
The same condition holds for the release of the complete noisy histogram (`isoGaussian_approx_iff` in `DPLean/Core/GaussianTight.lean`). -/
theorem winner_dp_iff {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (δ : ℝ) :
    (∀ (K : ℕ) (h h' : Fin K → ℕ), VoteAdj (fun i => (h i : ℝ)) (fun i => (h' i : ℝ)) → ∀ T : Finset (Fin K),
      ∑ j ∈ T, winProb σ (fun i => (h i : ℝ)) j ≤ Real.exp ε * ∑ j ∈ T, winProb σ (fun i => (h' i : ℝ)) j + δ) ↔
      gaussProfile (1 / σ) ε ≤ δ := by
  have hlub := (voteValues_isLUB hσ hε).1
  constructor
  · intro H
    refine hlub.2 fun x hx => ?_
    obtain ⟨K, h, h', ha, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨T, hT⟩ := (winnerDelta_isGreatest σ ε (fun i => (h i : ℝ)) fun i => (h' i : ℝ)).1
    rw [hT]
    linarith [H K h h' ha T]
  · intro hδ K h h' ha T
    have h1 := (winnerDelta_isGreatest σ ε (fun i => (h i : ℝ)) fun i => (h' i : ℝ)).2 ⟨T, rfl⟩
    have h2 := hlub.1 (Set.mem_iUnion.2 ⟨K, h, h', ha, rfl⟩)
    linarith

/-- **A saving for each fixed number of candidates.** For `K` candidates, some `δ` below the Gaussian profile `δ(ε; 1/σ)` is valid for all
histograms with one added or removed vote. For `K ≥ 2` the theorems `winnerDelta_le_of_voteAdj` and `winnerDelta_le_mean_outerGain` give
formulas for such a number. -/
theorem winner_dp_fixed (K : ℕ) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    ∃ δ < gaussProfile (1 / σ) ε, ∀ h h' : Fin K → ℕ, VoteAdj (fun i => (h i : ℝ)) (fun i => (h' i : ℝ)) →
      ∀ T : Finset (Fin K),
        ∑ j ∈ T, winProb σ (fun i => (h i : ℝ)) j ≤ Real.exp ε * ∑ j ∈ T, winProb σ (fun i => (h' i : ℝ)) j + δ := by
  obtain ⟨c, hc, h⟩ := exists_uniform_gap K hσ one_pos hε
  refine ⟨_, sub_lt_self _ hc, fun n n' ha T => ?_⟩
  have h1 := (winnerDelta_isGreatest σ ε (fun i => (n i : ℝ)) fun i => (n' i : ℝ)).2 ⟨T, rfl⟩
  have h2 := h _ _ (oneCountAdj_of_voteAdj ha)
  linarith

/-! ### The main theorems: a general change of the count vector -/

/-- All values of the profile of the winner for `K` candidates with real counts, if the change of the count vector has the Euclidean
norm at most `Δ`. -/
def l2Values (K : ℕ) (σ Δ ε : ℝ) : Set ℝ := {x | ∃ n n' : Fin K → ℝ, L2Adj Δ n n' ∧ x = winnerDelta σ ε n n'}

/-- The two count vectors `(s + Δ/√2, -Δ/√2)` and `(s, 0)` have the distance `Δ`. -/
private lemma l2_pair (Δ s : ℝ) : (s + Δ / √2 - s) ^ 2 + (-(Δ / √2) - 0) ^ 2 = Δ ^ 2 := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  field_simp
  rw [h2]; ring

private lemma mul_sqrt_two (Δ : ℝ) {σ : ℝ} (hσ : 0 < σ) : Δ / σ * (√2 * σ) = 2 * (Δ / √2) := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  field_simp
  rw [h2]

/-- **A general change of norm at most `Δ`: two candidates already attain the Gaussian profile.** One count increases by `Δ/√2` and the
other count decreases by `Δ/√2`. So for this adjacency there is no gap, not even for a fixed number of candidates. -/
theorem l2Values_two_isGreatest {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (l2Values 2 σ Δ ε) (gaussProfile (Δ / σ) ε) := by
  have hμ : 0 < Δ / σ := div_pos hΔ hσ
  refine ⟨?_, by rintro x ⟨n, n', h, rfl⟩; exact winnerDelta_le_gaussProfile hσ hΔ hε h⟩
  set s := bestThreshold ε (Δ / σ) * (√2 * σ) with hs
  have hadj : L2Adj Δ ![s + Δ / √2, -(Δ / √2)] ![s, 0] := by
    have := l2_pair Δ s
    simp only [L2Adj, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, this]
    rw [Real.sqrt_sq hΔ.le]
  refine ⟨_, _, hadj, le_antisymm (winnerDelta_two_ge hσ hμ ?_ ?_) (winnerDelta_le_gaussProfile hσ hΔ hε hadj)⟩
  · simp [hs]
  · rw [add_mul, ← hs, mul_sqrt_two Δ hσ]; simp; ring

/-- Over all numbers of candidates, the Gaussian profile is the maximum for a general change of norm at most `Δ`. -/
theorem l2Values_isGreatest {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (⋃ K, l2Values K σ Δ ε) (gaussProfile (Δ / σ) ε) := by
  refine ⟨Set.mem_iUnion.2 ⟨2, (l2Values_two_isGreatest hσ hΔ hε).1⟩, fun x hx => ?_⟩
  obtain ⟨K, n, n', h, rfl⟩ := Set.mem_iUnion.1 hx
  exact winnerDelta_le_gaussProfile hσ hΔ hε h

/-- Two candidates with the counts `x 0`, `x 1`, and `m` more candidates with the count `-L`. -/
private noncomputable def farCounts {m : ℕ} (x : Fin 2 → ℝ) (L : ℝ) : Fin (m + 2) → ℝ := Fin.cons (x 0) (Fin.cons (x 1) fun _ => -L)

/-- If the other counts go to `-∞`, only the first two candidates matter. -/
private lemma tendsto_winProb_far (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (x : Fin 2 → ℝ) :
    Tendsto (fun L => winProb σ (farCounts x L : Fin (m + 2) → ℝ) 0) atTop (𝓝 (Phi ((x 0 - x 1) / (√2 * σ)))) := by
  have hlim : Phi ((x 0 - x 1) / (√2 * σ)) = ∫ y, Phi ((x 0 - x 1) / σ - y 0) ∂(stdNoise (m + 1)) := by
    have hmp := measurePreserving_eval (fun _ : Fin (m + 1) => gaussianReal 0 1) 0
    have hm : AEStronglyMeasurable (fun v => Phi ((x 0 - x 1) / σ - v))
        ((stdNoise (m + 1)).map (Function.eval (0 : Fin (m + 1)))) :=
      (continuous_Phi.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have h := integral_map hmp.measurable.aemeasurable hm
    rw [hmp.map_eq, integral_Phi_sub, div_div, mul_comm σ] at h
    exact h
  rw [hlim]
  simp only [winProb_self_eq hσ]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun L => (continuous_Phi.comp (continuous_margin σ _ 0)).aestronglyMeasurable)
    (Eventually.of_forall fun L => ae_of_all _ fun y => abs_Phi_le _) (integrable_const _) (ae_of_all _ fun y => ?_)
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ L : ℝ in atTop, ∀ j : Fin m, -L + σ * y j.succ ≤ x 1 + σ * y 0 :=
    eventually_all.2 fun j => by
      filter_upwards [eventually_ge_atTop (σ * y j.succ - (x 1 + σ * y 0))] with L hL
      linarith
  filter_upwards [hev] with L hL
  have htop : topOther σ (farCounts x L : Fin (m + 2) → ℝ) 0 y = x 1 + σ * y 0 := by
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) ?_
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [farCounts]
      · simpa [farCounts] using hL j
    · refine le_trans (le_of_eq ?_) (le_sup' (fun j => (farCounts x L : Fin (m + 2) → ℝ) ((0 : Fin (m + 2)).succAbove j) + σ * y j)
        (mem_univ 0))
      simp [farCounts]
  rw [margin, htop]
  congr 1
  simp only [farCounts, Fin.cons_zero]
  field_simp
  ring

/-- **A general change of norm at most `Δ`: no gap for each fixed number `K ≥ 2` of candidates.** The supremum over the real count
vectors is the Gaussian profile. -/
theorem l2Values_isLUB_of_two_le {K : ℕ} (hK : 2 ≤ K) {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsLUB (l2Values K σ Δ ε) (gaussProfile (Δ / σ) ε) := by
  have hμ : 0 < Δ / σ := div_pos hΔ hσ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  refine ⟨by rintro x ⟨n, n', h, rfl⟩; exact winnerDelta_le_gaussProfile hσ hΔ hε h, fun B hB => ?_⟩
  set s := bestThreshold ε (Δ / σ) * (√2 * σ) with hs
  have h0 : √2 * σ ≠ 0 := by positivity
  have h1 := tendsto_winProb_far m hσ ![s + Δ / √2, -(Δ / √2)]
  have h2 := tendsto_winProb_far m hσ ![s, 0]
  have h3 := h1.sub (h2.const_mul (Real.exp ε))
  have e1 : (![s + Δ / √2, -(Δ / √2)] 0 - ![s + Δ / √2, -(Δ / √2)] 1) / (√2 * σ) = bestThreshold ε (Δ / σ) + Δ / σ := by
    rw [div_eq_iff h0, add_mul, ← hs, mul_sqrt_two Δ hσ]; simp; ring
  have e2 : (![s, 0] 0 - ![s, 0] 1) / (√2 * σ) = bestThreshold ε (Δ / σ) := by
    rw [div_eq_iff h0, ← hs]; simp
  rw [e1, e2] at h3
  have h4 : gaussProfile (Δ / σ) ε = Phi (bestThreshold ε (Δ / σ) + Δ / σ) - Real.exp ε * Phi (bestThreshold ε (Δ / σ)) := by
    rw [← cutGain_best hμ, cutGain]
  rw [h4]
  refine le_of_tendsto h3 (Eventually.of_forall fun L => ?_)
  refine (win_zero_le_winnerDelta σ ε _ _).trans (hB ⟨_, _, ?_, rfl⟩)
  have := l2_pair Δ s
  simp only [L2Adj, farCounts, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_const_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, this]
  rw [Real.sqrt_sq hΔ.le]

/-! ### One voter moves one vote -/

/-- **One moved vote, upper bound.** One voter moves a vote from candidate `b` to candidate `a`. The change has the norm `√2`, so the
Gaussian parameter is `√2/σ`. -/
theorem moved_vote_le {K : ℕ} {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (n : Fin K → ℝ) {a b : Fin K} (hab : a ≠ b) :
    winnerDelta σ ε (n + Pi.single a 1) (n + Pi.single b 1) ≤ gaussProfile (√2 / σ) ε := by
  refine winnerDelta_le_gaussProfile hσ (by positivity) hε (Real.sqrt_le_sqrt (le_of_eq ?_))
  have h : ∀ i, ((n + Pi.single a 1 : Fin K → ℝ) i - (n + Pi.single b 1 : Fin K → ℝ) i) ^ 2 =
      (Pi.single a 1 : Fin K → ℝ) i + (Pi.single b 1 : Fin K → ℝ) i := by
    intro i
    rcases eq_or_ne i a with rfl | ha
    · simp [Pi.single_eq_of_ne hab]
    · rcases eq_or_ne i b with rfl | hb <;> simp [*]
  simp only [h, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
  norm_num

/-- **One moved vote, attained.** Two candidates with the counts `(1, ε σ²)` and `(0, 1 + ε σ²)`: one voter moves a vote from candidate
`1` to candidate `0`. The profile is exactly the Gaussian profile with the parameter `√2/σ`. The counts are integers if `ε σ²` is an
integer. -/
theorem moved_vote_attained {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    winnerDelta σ ε ![1, ε * σ ^ 2] ![0, 1 + ε * σ ^ 2] = gaussProfile (√2 / σ) ε := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  refine le_antisymm ?_ (winnerDelta_two_ge hσ (by positivity) ?_ ?_)
  · have e1 : (![1, ε * σ ^ 2] : Fin 2 → ℝ) = ![0, ε * σ ^ 2] + Pi.single 0 1 := by ext i; fin_cases i <;> simp
    have e2 : (![0, 1 + ε * σ ^ 2] : Fin 2 → ℝ) = ![0, ε * σ ^ 2] + Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [add_comm]
    rw [e1, e2]
    exact moved_vote_le hσ hε _ (by decide)
  · simp only [bestThreshold, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    rw [h2]; ring
  · simp only [bestThreshold, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    rw [h2]; ring

/-- The Gaussian profile is strictly increasing in the parameter. -/
theorem gaussProfile_lt {μ₁ μ₂ : ℝ} (h1 : 0 < μ₁) (h12 : μ₁ < μ₂) (ε : ℝ) : gaussProfile μ₁ ε < gaussProfile μ₂ ε := by
  rw [gaussProfile, gaussProfile, ← ofReal_gaussCall h1, ← ofReal_gaussCall (h1.trans h12),
    ENNReal.toReal_ofReal (gaussCall_nonneg _ _), ENNReal.toReal_ofReal (gaussCall_nonneg _ _)]
  exact gaussCall_strictMono (Real.exp_pos ε) h1 h12

/-- **The bound for one added or removed vote is not valid for one moved vote.** If `ε σ² = q` is a natural number, the histograms
`(1, q)` and `(0, q + 1)` differ by one moved vote, and their profile is larger than the Gaussian profile `δ(ε; 1/σ)` for one added or
removed vote. -/
theorem added_bound_lt_moved_vote {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) {q : ℕ} (hq : ε * σ ^ 2 = q) :
    gaussProfile (1 / σ) ε <
      winnerDelta σ ε (fun i => ((![1, q] : Fin 2 → ℕ) i : ℝ)) (fun i => ((![0, q + 1] : Fin 2 → ℕ) i : ℝ)) := by
  have e1 : (fun i => ((![1, q] : Fin 2 → ℕ) i : ℝ)) = ![1, ε * σ ^ 2] := by ext i; fin_cases i <;> simp [hq]
  have e2 : (fun i => ((![0, q + 1] : Fin 2 → ℕ) i : ℝ)) = ![0, 1 + ε * σ ^ 2] := by
    ext i; fin_cases i <;> simp [hq, add_comm]
  rw [e1, e2, moved_vote_attained hσ hε]
  refine gaussProfile_lt (by positivity) (div_lt_div_of_pos_right ?_ hσ) ε
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-! ### A stronger bound for a fixed number of candidates: centred counts -/

/-- **One count changes by at most `Δ`, and there are `K ≥ 2` candidates: the profile of the winner is at most the Gaussian profile with
the smaller parameter `(Δ/σ) √(1 - 1/K)`.** The proof: the winner does not change if the same number is added to all counts. Choose this
number such that the change of the count vector has the coordinate sum `0`. A change of one count by `d` then has the Euclidean norm
`|d| √(1 - 1/K)`, and the bound for a general change (`winnerDelta_le_gaussProfile`) applies.

The argument and its first Lean proof come from the audit report `reviews/codex_scan10_lean_audit_d4.md`, Section 4.4. The bound follows
easily from the translation invariance of the winner and the Gaussian sensitivity bound. It is sharp for `K = 2` and real counts
(`oneCountValues_two_isGreatest_centered`). The file has no statement about sharpness for `K ≥ 3`. -/
theorem winnerDelta_le_gaussProfile_centered {K : ℕ} (hK : 2 ≤ K) {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    {n n' : Fin K → ℝ} (h : OneCountAdj Δ n n') :
    winnerDelta σ ε n n' ≤ gaussProfile (Δ / σ * √(1 - 1 / (K : ℝ))) ε := by
  obtain ⟨a, d, hd, rfl⟩ := h
  have hK1 : 1 < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hpos : 0 < 1 - 1 / (K : ℝ) := sub_pos.2 ((div_lt_one (by linarith)).2 hK1)
  have heq : winProb σ n = winProb σ (fun i => n i + d / K) := by
    funext j
    unfold winProb
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    constructor <;> intro hlt <;> linarith
  rw [winnerDelta, heq, div_mul_eq_mul_div]
  refine winnerDelta_le_gaussProfile hσ (by positivity) hε ?_
  rw [L2Adj, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e (i : Fin K) : (n i + d / K - (n + Pi.single a d : Fin K → ℝ) i) ^ 2 =
      (d / K) ^ 2 + (Pi.single a (d ^ 2 - 2 * d * (d / K)) : Fin K → ℝ) i := by
    rcases eq_or_ne i a with rfl | hi
    · simp only [Pi.add_apply, Pi.single_eq_same]; ring
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; ring
  simp only [e, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_pi_single', mem_univ, ite_true,
    mul_pow, Real.sq_sqrt hpos.le]
  have hsq : d ^ 2 ≤ Δ ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg d) hd 2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsq hpos.le)
  field_simp
  ring

/-- The parameter of the centred bound is smaller, so the bound is strictly below the Gaussian profile `δ(ε; Δ/σ)`. With
`winnerDelta_le_gaussProfile_centered` this gives a second and shorter proof of the strict gap for each fixed `K ≥ 2`, if one count
changes by at most `Δ`. -/
theorem gaussProfile_centered_lt {K : ℕ} (hK : 2 ≤ K) {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (ε : ℝ) :
    gaussProfile (Δ / σ * √(1 - 1 / (K : ℝ))) ε < gaussProfile (Δ / σ) ε := by
  have hK1 : 1 < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hpos : 0 < 1 - 1 / (K : ℝ) := sub_pos.2 ((div_lt_one (by linarith)).2 hK1)
  have hμ : 0 < Δ / σ := div_pos hΔ hσ
  refine gaussProfile_lt (mul_pos hμ (Real.sqrt_pos.2 hpos)) (mul_lt_of_lt_one_right hμ ?_) ε
  rw [Real.sqrt_lt' one_pos]
  have : 0 < 1 / (K : ℝ) := by positivity
  linarith

/-- **One added or removed vote, `K ≥ 2` candidates**: the profile of the winner is at most the Gaussian profile with the parameter
`(1/σ) √(1 - 1/K)`. This is the case `Δ = 1` of `winnerDelta_le_gaussProfile_centered`. It is not valid for one moved vote. -/
theorem winnerDelta_le_of_voteAdj {K : ℕ} (hK : 2 ≤ K) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) {n n' : Fin K → ℝ} (h : VoteAdj n n') :
    winnerDelta σ ε n n' ≤ gaussProfile (1 / σ * √(1 - 1 / (K : ℝ))) ε :=
  winnerDelta_le_gaussProfile_centered hK hσ one_pos hε (oneCountAdj_of_voteAdj h)

/-- **The centred bound is sharp for `K = 2` and real counts**: it is the largest value of the profile of the winner if one count changes
by at most `Δ`. This is `oneCountValues_two_isGreatest`, because `(Δ/σ) √(1 - 1/2) = Δ / (√2 σ)`. -/
theorem oneCountValues_two_isGreatest_centered {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (oneCountValues 2 σ Δ ε) (gaussProfile (Δ / σ * √(1 - 1 / ((2 : ℕ) : ℝ))) ε) := by
  have e : Δ / σ * √(1 - 1 / ((2 : ℕ) : ℝ)) = Δ / (√2 * σ) := by
    rw [show (1 - 1 / ((2 : ℕ) : ℝ)) = 2⁻¹ by norm_num, Real.sqrt_inv]
    field_simp
  rw [e]
  exact oneCountValues_two_isGreatest hσ hΔ hε

end DPLean
