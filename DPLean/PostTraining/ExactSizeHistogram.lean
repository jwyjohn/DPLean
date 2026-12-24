import DPLean.Auditing.PowerCeiling
import DPLean.Core.GaussianComposition
import DPLean.Core.GaussianMulti
import DPLean.Core.GaussianProfile
import DPLean.Core.GaussianTight
import DPLean.OneDirection.ImpliedParameter

/-!
# A noisy histogram that is truncated with the exact number of records

**Read this first.**

PE-means (arXiv 2606.00342), Theorem III.1 in version 1 (29 May 2026) and Theorem 3.1 in version 2 (2 July 2026), is a theorem about the
**final centres** that Algorithm 1 returns. This file studies the **truncated histogram** that Algorithm 2 returns. The printed proof uses a
privacy guarantee for this histogram as an intermediate step. Both versions declare the dataset size public, and both define adjacency by
adding or removing one record. The two statements need an interpretation: add/remove neighbours have different sizes, so among data sets
of one fixed public size there are no neighbours. We take the add/remove relation, and the size can differ between neighbours. If the
size is public and fixed and one record is replaced, the exact size is the same for neighbours, and the raw histogram has the sensitivity
`√2` if two records can vote for different candidates.

Algorithm 2 adds Gaussian noise to a vote histogram. Then it sorts the noisy counts, keeps the shortest prefix with a sum larger than the
exact number `N` of private records, and puts `0` in the later entries.

* **The reading.** Adjacency is add/remove of one record. The observer sees the truncated histogram, that is, the return value of
  Algorithm 2. The noise `σ` is a standard deviation, as in the privacy proofs of the paper. If no prefix crosses the threshold, all entries
  stay (or no entry stays; the theorems cover the two completions). The pseudocode has no instruction for this event.
* **Under this reading, the intermediate histogram guarantee that the printed proof uses fails for `ε = 1`, `δ = 10⁻⁵`** and the noise of
  the printed calibration for `T = 1` or `T = 16` releases (`printed_one_delta_gt`, `printed_sixteen_fails`). For each `ε > 0` and each
  integer `T ≥ 1`, one released histogram fails the calibrated target for all sufficiently small `δ > 0`
  (`exactSize_printed_fails_small_delta`). The reason: the threshold `N` is a second private statistic without noise.
* **This file does not prove a statement about the final centres.** The histogram is an internal value of Algorithm 1. The printed proof
  treats everything after the noise addition as post-processing, and the truncation with the exact size is not post-processing under
  add/remove adjacency. The referee report `reviews/codex_scan9_synth_check.md` has a separate analysis of the final centres.
* **What stays valid.** The raw noisy histogram has the stated add/remove guarantee (`noisyHist_gdp`). Each loop in the class that this file
  formalizes satisfies the target at the printed calibration, if the initial law does not depend on the private data and the thresholds
  are functions of the public state (`runLoop_public_dp`). A noisy size that is released separately can also give the threshold
  (`runLoop_noisySize_gdp`). Its privacy cost is a part of the composition, so a target guarantee needs a joint calibration.
* The values `(1, 10⁻⁵)` with sixteen releases are an illustrative calibration. The experiments of the paper use `δ = N^(-1.1)`. The data
  sets of the examples are constructed (all records vote for the same candidate), and they are not data sets of the paper. This file says
  nothing about the measured clustering losses.

## The setting

`voteCounts vote D` is the vote histogram of the multiset `D` of records; `vote` is an arbitrary map from the records to the candidates, for
example the nearest neighbour. `noisyHist vote σ D` adds independent noise `N(0, σ²)`. `truncate fill H h` is the truncation of the counts
`h` with the threshold `H`; `fill` is the completion. It keeps the original candidate indices and selects the shortest descending prefix
with a sum larger than the threshold. `truncate_sort` proves the sorted-position formula of the pseudocode for the keep-all completion
(`fill = id`). The two completions use the same crossing rule. The displayed pseudocode returns the counts in the sorted order. The event
of this file depends only on the released sum and on the existence of a zero entry, so it is the same for a histogram in the sorted order.
`truncRelease fill vote σ H D` is the release with the threshold `H`, and `exactSizeRelease fill vote σ D` has `H = card D`.
`PrintedNoise ε δ T σ` is the printed calibration: `σ = √T/μ`, where `μ` solves `δ_Gauss(ε; μ) = δ`; it exists and is unique
for `ε ≥ 0` and `0 < δ < 1` (`existsUnique_printedNoise`).

`Iteration` and `runLoop` formalize a class of adaptive histogram procedures. The number of candidates of each iteration is prescribed. The
voting rule can depend on the public state. A Markov kernel without access to the private data makes the new state from the old state and
the truncated histogram. **This is not the complete Algorithm 1**: the file does not contain its rule for the population size, which
depends on the state, or its weighted clustering step.

## The results

The failure. `leakEvent ι N` is the event "at least one released entry is exactly `0`, and the sum of the released entries is in
`(N, N + 1]`".

* `truncRelease_leakEvent_eq_zero`: with a threshold of at least `N + 1` the event has the probability `0`, for each data set.
* `le_exactSizeRelease_leakEvent`: with `N` equal records and `m` candidates it has at least the probability
  `(Φ(1/σ) - 1/2) Φ(N/σ)^(m-1)`.
* `exactSizeRelease_two_leakEvent`: for two candidates the exact probability is `Φ(1/σ) Φ((N+1)/σ) - Φ(N/σ)/2`.
* `delta_ge_of_dp`: **if the released histogram is `(ε, δ)`-DP for add/remove adjacency, for any real `ε`, then `δ ≥ Φ(1/σ) - 1/2`**, for
  each fixed noise `σ > 0`, each nonempty type of records and each vote map to at least two candidates. The proof uses multisets of
  unbounded size. A noise that depends on the number of records needs a separate analysis. We do not claim that this lower bound is the
  best one.
* `exactSize_printed_fails_one` (one release): for each `ε > 0` and each `μ > 0` with `3 μ² ≤ 2 ε`, the printed noise `1/μ` for the target
  `(ε, δ_Gauss(ε; μ))` is not sufficient. `exactSize_printed_fails`: for `T ≥ 1` releases, the additional condition
  `√T ≤ exp(((ε/μ - μ/2)² - μ²)/2)` is sufficient for the failure. `exactSize_printed_fails_small_delta`: for each `ε > 0` and `T ≥ 1`, the
  failure holds for all targets `0 < δ ≤ δ_Gauss(ε; min 1 (ε/(√T+1)))`.
* `calibration_bounds`, `printedNoise_sixteen_bounds`: at `(1, 10⁻⁵)`, `0.265 < μ < 0.27`, and `14.8 < σ < 15.1` for `T = 16`.
* `printed_one_delta_gt`: at `(1, 10⁻⁵)` and `T = 1`, the released histogram needs `δ' > 1/10`, for each `ε'`.
* `printed_sixteen_delta_gt`: at `T = 16` one released histogram needs `δ' > 0.026`. `printed_sixteen_three_delta_gt`: `δ' > 0.027` for
  three candidates, from `exactSizeRelease_three_leakEvent_gt` with `N = 5000`.
* `runLoop_record_fails`, `runLoop_exactSize_fails`: a loop with sixteen iterations stores the first truncated histogram with the exact
  threshold and keeps it for the other fifteen iterations. Its final state is not `(1, 10⁻⁵)`-DP at the calibration for sixteen
  iterations. This is an example of a released histogram. It has no weighted clustering and no final centre.
* `small_example`: noise `5`, two candidates, one record against two records. The raw histogram and the histogram with a public threshold
  are `(1, 10⁻⁵)`-DP, but the histogram with the exact threshold needs `δ' > 2/25`.

The repairs.

* `noisyHist_postprocess_gdp`, `truncRelease_public_gdp`: with a public threshold the truncation is post-processing, so the release is
  `1/σ`-GDP. `truncRelease_noisyTotal_gdp`: the same with the sum of the noisy counts as threshold; it costs no additional budget.
* `runLoop_gdp`: if the initial state is `μ₀`-GDP, each vote histogram has a sensitivity of at most `Δ`, and the threshold functions are
  equal on adjacent data sets, the formalized loop with `T` iterations is `√(μ₀² + T (Δ/σ)²)`-GDP.
* `runLoop_public_dp`: **the printed noise gives the printed `(ε, δ)` for each formalized loop with public thresholds and an initial law
  that does not depend on the private data** (add/remove adjacency).
* `runLoop_noisySize_gdp`: with one independent noisy number of records (standard deviation `σ₀`) for all thresholds, the formalized loop is
  `√(1/σ₀² + T/σ²)`-GDP for add/remove adjacency.
* `voteCounts_sens_replace`, `dist_voteCounts_replace`: for replacement adjacency the `ℓ²` sensitivity is at most `√2`. It is equal to `√2`
  if two records can vote for different candidates. `noisyHist_replace_gdp_iff`: under this hypothesis the raw noisy histogram is `μ`-GDP
  if and only if `μ ≥ √2/σ`. For a constant vote map the histogram does not change.
* `runLoop_replace_dp`: with a public size and replacement adjacency, the formalized loop can use the exact threshold, and the noise `√2 σ`
  gives `(ε, δ)`, where `σ` is the printed noise.

## The proof

With `N + 1` records, a crossing gives a released sum larger than `N + 1`. Without a crossing, the keep-all completion almost surely has no
zero entry, and the keep-none completion has the sum `0`. So the event has the probability `0`. With `N` records that vote for one
candidate, noise in `(0, 1]` on this candidate and noise of at most `N` on the other candidates are sufficient for the event. For three
candidates the proof adds disjoint cases in which the second entry causes the first crossing: the top count is at most `N`, the top two
counts together are in `(N, N + 1]`, and the third count becomes `0`. A sum over `26` disjoint boxes gives a lower bound for these cases.

For the comparison with the target the proof uses `δ_Gauss(ε; μ) ≤ μ φ(ε/μ - μ/2)` for `μ > 0` and `μ² ≤ 2 ε`, and
`Φ(t) - 1/2 > t φ(t)` for `t > 0`. The first inequality is not valid for all `μ`.

## Numerical values (not in Lean)

These values come from a working script that is not in the repository, and the audit report `reviews/codex_scan10_lean_audit_d4.md`
computed them again. At `(1, 10⁻⁵)`: `μ ≈ 0.268051`, `σ ≈ 3.7306` for `T = 1` and `σ ≈ 14.9225` for `T = 16`. The limits
`Φ(1/σ) - 1/2` are approximately `0.10567` and `0.026714`. For three candidates and large `N` the event has a probability of approximately
`0.03978` at `T = 16`. With the printed noise and replacement adjacency, the worst-case Gaussian transcript has `δ ≈ 0.000798` at `ε = 1`,
or `ε ≈ 1.4652` at `δ = 10⁻⁵`. These two values are upper bounds for each later processing of the transcript.

## Verdicts for each version (from the referee report, Section 2.1, with the corrections of the audit report)

| Version and example | Verdict |
|---|---|
| v1 and v2, Algorithm 2, varying size, add/remove, released histogram | The intermediate histogram guarantee fails for the keep-all and the keep-none completion. DEPENDS ON A READING, because the text also declares the size public |
| v1 and v2, final centre, a specified implementation and initialization | DEPENDS ON A READING: the referee report gives a separate counterexample with an extremely high dimension. It is not in this file |
| v1 and v2, final centre, one round, two candidates, all votes in one bin, `N = 5000`, keep-all | NOT CONFIRMED: the referee report obtains a small bound for the privacy loss of the final centre |
| v1 and v2, public fixed size and replacement of one record (an alternative reading; the paper uses add/remove) | The sensitivity `1` fails if a replacement moves a vote to a different candidate |
| v1 and v2, fixed public size and the printed add/remove relation | NOT CONFIRMED: there are no adjacent pairs |

## Modelling choices (from the referee report, Section 2.3, with the corrections of the audit report)

| Choice | Verdict and what this file takes |
|---|---|
| Add or remove one record; the size can differ | MATCHES THE PAPER. `AddRemoveAdj` on multisets of records |
| The exact size as public information | The paper declares it. It DIFFERS from add/remove adjacency. With replacement adjacency it is possible: `runLoop_replace_dp` |
| Noise of the standard deviation `σ` | MATCHES the privacy proofs of the two versions. Algorithm 2 displays the covariance `σ I`; for that reading put `√σ` in `delta_ge_of_dp` |
| No prefix crosses the threshold | CANNOT TELL (no instruction in the pseudocode). We take two completions: all entries stay (`fill = id`), or all entries become `0` |
| The order of the released counts | The pseudocode returns the sorted counts. This file keeps the candidate indices. The event of this file is the same for the two forms |
| The observer sees the truncated histogram | MATCHES Algorithm 2 (its return value); DIFFERS from Algorithm 1, which returns centres |
| Two or three candidates | Permitted by the theorem of the paper. For one cluster, two initial candidates are `L = 2` in version 1 and `L = 1` in version 2 |
| The number of candidates in the loop | Prescribed for each iteration. In version 2 of Algorithm 1 it depends on the noisy histogram; this rule is not in the file. Version 1 also uses the exact size in its population update |
| Votes | An arbitrary map from the records to the candidates. Nearest-neighbour votes are a special case |
| Equal records | The data sets of the lower bounds are `N` and `N + 1` copies of one record. Only the votes matter, not the records |
| Ties in the sorted order | The index breaks ties. (Ties have the probability `0` for `σ > 0`; this is not a theorem of this file.) |

## Limits

The final-centre construction, the literal covariance reading at the printed calibration, and the high-dimensional variant (a sum release in
addition to the histograms) are not in Lean. The complete population update and the weighted clustering of Algorithm 1 are not in Lean. The
dependence of the public parameters on `N` in the experiments is not modelled.

## Earlier work (verdicts from the referee report and the audit report)

* The failure of the truncated histogram: NOT FOUND. We did not find an earlier public report of this truncation event.
* The sensitivity `√2` of hard votes for a replaced record: KNOWN. The audit report names these sources. Scalable Private Learning with PATE
  (arXiv 1802.08908, version 1), Proposition 8, and the Gaussian voting analysis of Wu et al. (arXiv 2305.01639, version 2), Theorem 3,
  use the change of two counts. Soft Voting (arXiv 2610.11285, version 1), Corollary 5.3, has the exact criterion: the sensitivity is `√2`
  if a protected edge crosses a voting boundary, and `0` if not; Lemma 5.1 there is the related identity for linear queries. Zero-Budget Denoising (arXiv 2612.29134, version 1), Section 3, uses the
  reading with a fixed public size for private evolution, and cites PE-means. In this library, `DPLean.Literature.Alignment` has the bound
  for vote histograms with a fixed number of voters.
* The threshold repairs: FOLLOWS EASILY from the Gaussian composition theorem and post-processing, which are standard.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

namespace DPLean

namespace ExactSize

section Truncation

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `before h j i`: in the sorted order (decreasing count, ties by the index) the candidate `j` comes before the candidate `i`. -/
def before (h : ι → ℝ) (j i : ι) : Prop := h i < h j ∨ (h j = h i ∧ j < i)

open Classical in
/-- The sum of the shortest prefix of the sorted counts that contains the candidate `l`: the sum of `h j` over `l` and over all
candidates `j` before `l`. -/
noncomputable def sortedPrefixSum (h : ι → ℝ) (l : ι) : ℝ := ∑ j, if before h j l ∨ j = l then h j else 0

open Classical in
/-- **The truncation step of Algorithm 2.** Sort the noisy counts `h` in decreasing order. Take the shortest prefix with a sum
larger than the threshold `H`. Keep the entries of this prefix and put `0` in the later entries. So the candidate `i` stays if and
only if no shorter prefix has a sum larger than `H`. If no prefix has a sum larger than `H`, the output is `fill h`: the
pseudocode has no instruction for this event. `fill = id` keeps all entries and `fill = fun _ => 0` keeps no entry. -/
noncomputable def truncate (fill : (ι → ℝ) → ι → ℝ) (H : ℝ) (h : ι → ℝ) (i : ι) : ℝ :=
  if ∃ l, H < sortedPrefixSum h l then (if ∀ l, before h l i → sortedPrefixSum h l ≤ H then h i else 0) else fill h i

/-! ### The sorted order -/

omit [Fintype ι] in
private lemma before_iff_key (h : ι → ℝ) (j i : ι) :
    before h j i ↔ (toLex (-h j, j) : ℝ ×ₗ ι) < toLex (-h i, i) := by
  rw [Prod.Lex.toLex_lt_toLex, before]
  simp only [neg_lt_neg_iff, neg_inj]

omit [Fintype ι] in
private lemma before_irrefl (h : ι → ℝ) (i : ι) : ¬ before h i i := by simp [before]

omit [Fintype ι] in
private lemma before_trans {h : ι → ℝ} {i j k : ι} (h1 : before h i j) (h2 : before h j k) : before h i k := by
  rw [before_iff_key] at *; exact h1.trans h2

omit [Fintype ι] in
private lemma before_total (h : ι → ℝ) (i j : ι) : before h i j ∨ i = j ∨ before h j i := by
  rw [before_iff_key, before_iff_key]
  rcases lt_trichotomy (toLex (-h i, i) : ℝ ×ₗ ι) (toLex (-h j, j)) with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by simpa using congrArg (fun p => (ofLex p).2) h1))
  · exact Or.inr (Or.inr h1)

/-- If a prefix crosses the threshold, there is a shortest one. -/
private lemma exists_first {H : ℝ} {h : ι → ℝ} (hc : ∃ l, H < sortedPrefixSum h l) :
    ∃ l₀, H < sortedPrefixSum h l₀ ∧ ∀ l, before h l l₀ → sortedPrefixSum h l ≤ H := by
  classical
  obtain ⟨l, hl⟩ := hc
  obtain ⟨l₀, h1, h2⟩ := Finset.exists_min_image (Finset.univ.filter fun l => H < sortedPrefixSum h l)
    (fun l => (toLex (-h l, l) : ℝ ×ₗ ι)) ⟨l, by simpa using hl⟩
  refine ⟨l₀, by simpa using h1, fun l hb => ?_⟩
  by_contra hcon
  exact absurd ((before_iff_key h l l₀).1 hb) (not_lt.2 (h2 l (by simpa using hcon)))

/-- If a prefix crosses the threshold, the sum of the kept entries is larger than the threshold. -/
theorem lt_sum_truncate (fill : (ι → ℝ) → ι → ℝ) {H : ℝ} {h : ι → ℝ} (hc : ∃ l, H < sortedPrefixSum h l) :
    H < ∑ i, truncate fill H h i := by
  classical
  obtain ⟨l₀, h1, h2⟩ := exists_first hc
  refine h1.trans_le (le_of_eq ?_)
  rw [sortedPrefixSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [truncate, ite_eq_left hc]
  congr 1
  refine propext ⟨?_, fun hall => ?_⟩
  · rintro (hb | rfl) l hl
    · exact h2 l (before_trans hl hb)
    · exact h2 l hl
  · rcases before_total h i l₀ with hb | hb | hb
    · exact Or.inl hb
    · exact Or.inr hb
    · exact absurd h1 (not_lt.2 (hall l₀ hb))

/-- If no prefix crosses the threshold, the output is `fill h`. -/
theorem truncate_of_not {fill : (ι → ℝ) → ι → ℝ} {H : ℝ} {h : ι → ℝ} (hc : ¬ ∃ l, H < sortedPrefixSum h l) :
    truncate fill H h = fill h := by
  funext i; rw [truncate, ite_eq_right hc]

omit [Fintype ι] in
private lemma not_before_top {h : ι → ℝ} {i₀ : ι} (hb : ∀ j, j ≠ i₀ → before h i₀ j) (j : ι) : ¬ before h j i₀ := by
  intro h1
  rcases eq_or_ne j i₀ with rfl | hj
  · exact before_irrefl h _ h1
  · exact before_irrefl h _ (before_trans h1 (hb j hj))

private lemma sortedPrefixSum_top {h : ι → ℝ} {i₀ : ι} (hb : ∀ j, j ≠ i₀ → before h i₀ j) : sortedPrefixSum h i₀ = h i₀ := by
  simp [sortedPrefixSum, not_before_top hb]

/-- If the count of the top candidate is larger than the threshold, only this count stays. -/
theorem truncate_of_top (fill : (ι → ℝ) → ι → ℝ) {H : ℝ} {h : ι → ℝ} {i₀ : ι} (h0 : H < h i₀)
    (hb : ∀ j, j ≠ i₀ → before h i₀ j) : truncate fill H h = fun i => if i = i₀ then h i₀ else 0 := by
  have hc : ∃ l, H < sortedPrefixSum h l := ⟨i₀, by rwa [sortedPrefixSum_top hb]⟩
  funext i
  rw [truncate, ite_eq_left hc]
  by_cases hi : i = i₀
  · subst hi
    rw [ite_eq_left (fun l hl => absurd hl (not_before_top hb l)), ite_eq_left rfl]
  · rw [ite_eq_right hi, ite_eq_right]
    intro hall
    have := hall i₀ (hb i hi)
    rw [sortedPrefixSum_top hb] at this
    exact absurd h0 (not_lt.2 this)

/-- If the top count does not cross the threshold and the two top counts together cross it, these two counts stay. -/
theorem truncate_of_two (fill : (ι → ℝ) → ι → ℝ) {H : ℝ} {h : ι → ℝ} {i₀ j : ι} (hij : before h i₀ j)
    (hk : ∀ k, k ≠ i₀ → k ≠ j → before h j k) (h0 : h i₀ ≤ H) (h1 : H < h i₀ + h j) :
    truncate fill H h = fun i => if i = i₀ ∨ i = j then h i else 0 := by
  classical
  have hne : i₀ ≠ j := by rintro rfl; exact before_irrefl h _ hij
  have hb : ∀ k, k ≠ i₀ → before h i₀ k := fun k hk0 => by
    rcases eq_or_ne k j with rfl | hkj
    · exact hij
    · exact before_trans hij (hk k hk0 hkj)
  have hbj : ∀ l, before h l j ↔ l = i₀ := fun l => by
    refine ⟨fun hl => ?_, fun hl => hl ▸ hij⟩
    by_contra hl0
    rcases eq_or_ne l j with rfl | hlj
    · exact before_irrefl h _ hl
    · exact before_irrefl h _ (before_trans hl (hk l hl0 hlj))
  have hpj : sortedPrefixSum h j = h i₀ + h j := by
    simp only [sortedPrefixSum, hbj]
    rw [← Finset.sum_filter, Finset.filter_or, Finset.filter_eq', Finset.filter_eq', ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _), Finset.sum_union (by simpa using hne)]
    simp
  have hc : ∃ l, H < sortedPrefixSum h l := ⟨j, by rwa [hpj]⟩
  funext i
  rw [truncate, ite_eq_left hc]
  congr 1
  refine propext ⟨fun hall => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have := hall j (hk i hcon.1 hcon.2)
    rw [hpj] at this
    exact absurd h1 (not_lt.2 this)
  · rintro (rfl | rfl) l hl
    · exact absurd hl (not_before_top hb l)
    · rw [(hbj l).1 hl, sortedPrefixSum_top hb]; exact h0

/-- **The definition is the sorted form of the pseudocode.** Let `π` sort the counts in decreasing order (`Tuple.sort` breaks ties by
the index). With the completion `fill = id`, the entry at the sorted position `a` stays if and only if each shorter prefix
`h (π 0) + ... + h (π b)`, `b < a`, has a sum of at most `H`. -/
theorem truncate_sort {m : ℕ} (H : ℝ) (h : Fin m → ℝ) (a : Fin m) :
    truncate id H h (Tuple.sort (fun i => -h i) a) =
      if ∀ b < a, ∑ c ∈ Finset.Iic b, h (Tuple.sort (fun i => -h i) c) ≤ H then h (Tuple.sort (fun i => -h i) a) else 0 := by
  classical
  set π := Tuple.sort (fun i => -h i) with hπ
  obtain ⟨hmono, htie⟩ := Tuple.eq_sort_iff.1 hπ
  have hlt : ∀ b a, b < a → before h (π b) (π a) := by
    intro b a hba
    have h1 : -h (π b) ≤ -h (π a) := hmono hba.le
    rcases h1.lt_or_eq with h2 | h2
    · exact Or.inl (neg_lt_neg_iff.1 h2)
    · exact Or.inr ⟨neg_inj.1 h2, htie b a hba h2⟩
  have hiff : ∀ b a, before h (π b) (π a) ↔ b < a := by
    intro b a
    refine ⟨fun hb => ?_, hlt b a⟩
    by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h2 | h2
    · exact before_irrefl h _ (before_trans hb (hlt a b h2))
    · subst h2; exact before_irrefl h _ hb
  have hsum : ∀ b, sortedPrefixSum h (π b) = ∑ c ∈ Finset.Iic b, h (π c) := by
    intro b
    rw [sortedPrefixSum, ← Equiv.sum_comp π, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, hiff, EmbeddingLike.apply_eq_iff_eq]
    exact le_iff_lt_or_eq.symm
  have hall : (∀ l, before h l (π a) → sortedPrefixSum h l ≤ H) ↔ ∀ b < a, ∑ c ∈ Finset.Iic b, h (π c) ≤ H := by
    refine ⟨fun h1 b hb => ?_, fun h1 l hl => ?_⟩
    · rw [← hsum]; exact h1 _ (hlt b a hb)
    · obtain ⟨b, rfl⟩ := π.surjective l
      rw [hsum]; exact h1 b ((hiff b a).1 hl)
  by_cases hc : ∃ l, H < sortedPrefixSum h l
  · rw [truncate, ite_eq_left hc]
    simp only [hall]
  · rw [truncate_of_not hc, ite_eq_left, id]
    push Not at hc
    exact hall.1 fun l _ => hc l

/-! ### Measurability -/

omit [Fintype ι] in
private lemma measurableSet_before (j i : ι) : MeasurableSet {h : ι → ℝ | before h j i} := by
  unfold before
  refine (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).union ?_
  exact (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter (MeasurableSet.const _)

private lemma measurable_sortedPrefixSum (l : ι) : Measurable fun h : ι → ℝ => sortedPrefixSum h l := by
  classical
  unfold sortedPrefixSum
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite ((measurableSet_before j l).union (MeasurableSet.const _)) (measurable_pi_apply j) measurable_const

/-- The truncation is measurable in the threshold and the counts together. -/
theorem measurable_truncate {fill : (ι → ℝ) → ι → ℝ} (hf : Measurable fill) :
    Measurable fun p : ℝ × (ι → ℝ) => truncate fill p.1 p.2 := by
  classical
  have hS : ∀ l, Measurable fun p : ℝ × (ι → ℝ) => sortedPrefixSum p.2 l := fun l => (measurable_sortedPrefixSum l).comp measurable_snd
  refine measurable_pi_iff.2 fun i => ?_
  unfold truncate
  refine Measurable.ite ?_ (Measurable.ite ?_ ((measurable_pi_apply i).comp measurable_snd) measurable_const)
    ((measurable_pi_apply i).comp (hf.comp measurable_snd))
  · simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun l => measurableSet_lt measurable_fst (hS l)
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun l => ?_
    have h1 : {p : ℝ × (ι → ℝ) | before p.2 l i → sortedPrefixSum p.2 l ≤ p.1} =
        {p : ℝ × (ι → ℝ) | before p.2 l i}ᶜ ∪ {p | sortedPrefixSum p.2 l ≤ p.1} := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    have h2 : MeasurableSet {p : ℝ × (ι → ℝ) | before p.2 l i → sortedPrefixSum p.2 l ≤ p.1} := by
      rw [h1]
      exact (measurable_snd (measurableSet_before l i)).compl.union (measurableSet_le (hS l) measurable_fst)
    simpa only [ofPred_forall] using h2

end Truncation

section Mechanism

variable {X ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The vote histogram of the private data set `D`: `vote x` is the candidate that the private record `x` votes for (its nearest
neighbour in the current population), and the entry `i` is the number of records that vote for `i`. -/
noncomputable def voteCounts (vote : X → ι) (D : Multiset X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => ((D.map vote).count i : ℝ)

/-- Add/remove adjacency: one data set has exactly one record more than the other. -/
def AddRemoveAdj (D D' : Multiset X) : Prop := (∃ x, D' = x ::ₘ D) ∨ ∃ x, D = x ::ₘ D'

/-- The noisy histogram: independent noise `N(0, σ²)` on each count. -/
noncomputable def noisyHist (vote : X → ι) (σ : ℝ) (D : Multiset X) : Measure (EuclideanSpace ℝ ι) :=
  (isoGaussian (EuclideanSpace ℝ ι) σ).map fun z => voteCounts vote D + z

/-- The noisy histogram after the truncation with the threshold `H`. -/
noncomputable def truncRelease (fill : (ι → ℝ) → ι → ℝ) (vote : X → ι) (σ H : ℝ) (D : Multiset X) : Measure (ι → ℝ) :=
  (noisyHist vote σ D).map fun y => truncate fill H (WithLp.ofLp y)

/-- **The output of Algorithm 2 with the printed threshold:** the threshold is the exact number of private records. The entries keep the
candidate indices; the pseudocode returns them in the sorted order. -/
noncomputable def exactSizeRelease (fill : (ι → ℝ) → ι → ℝ) (vote : X → ι) (σ : ℝ) (D : Multiset X) : Measure (ι → ℝ) :=
  truncRelease fill vote σ (Multiset.card D) D

omit [Fintype ι] in
theorem voteCounts_apply (vote : X → ι) (D : Multiset X) (i : ι) : voteCounts vote D i = ((D.map vote).count i : ℝ) := rfl

omit [Fintype ι] in
theorem voteCounts_cons (vote : X → ι) (x : X) (D : Multiset X) :
    voteCounts vote (x ::ₘ D) = voteCounts vote D + EuclideanSpace.single (vote x) 1 := by
  ext i
  simp only [voteCounts_apply, Multiset.map_cons, Multiset.count_cons, PiLp.add_apply, PiLp.single_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem voteCounts_replicate (vote : X → ι) (n : ℕ) (x : X) (i : ι) :
    voteCounts vote (Multiset.replicate n x) i = if i = vote x then (n : ℝ) else 0 := by
  rw [voteCounts_apply, Multiset.map_replicate, Multiset.count_replicate]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

omit [Fintype ι] [LinearOrder ι] in
theorem AddRemoveAdj.symm {D D' : Multiset X} (h : AddRemoveAdj D D') : AddRemoveAdj D' D := Or.symm h

instance (vote : X → ι) (σ : ℝ) (D : Multiset X) : IsProbabilityMeasure (noisyHist vote σ D) := by
  unfold noisyHist; infer_instance

/-- The standard normal law on `ι → ℝ`. -/
noncomputable abbrev stdPiLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

theorem measurable_truncate_ofLp {fill : (ι → ℝ) → ι → ℝ} (hf : Measurable fill) (H : ℝ) :
    Measurable fun y : EuclideanSpace ℝ ι => truncate fill H (WithLp.ofLp y) :=
  (measurable_truncate hf).comp (measurable_const.prodMk (by fun_prop))

instance (fill : (ι → ℝ) → ι → ℝ) (vote : X → ι) (σ H : ℝ) (D : Multiset X) :
    IsProbabilityMeasure (truncRelease fill vote σ H D) := by
  unfold truncRelease; infer_instance

/-- The release in standard normal coordinates. -/
theorem truncRelease_eq {fill : (ι → ℝ) → ι → ℝ} (hf : Measurable fill) (vote : X → ι) (σ H : ℝ) (D : Multiset X) :
    truncRelease fill vote σ H D =
      (stdPiLaw ι).map fun z => truncate fill H fun i => voteCounts vote D i + σ * z i := by
  have h1 := measurable_truncate_ofLp hf H
  rw [truncRelease, noisyHist, isoGaussian, ← map_pi_eq_stdGaussian, Measure.map_map h1 (by fun_prop),
    Measure.map_map (h1.comp (measurable_const_add _)) (by fun_prop),
    Measure.map_map ((h1.comp (measurable_const_add _)).comp (by fun_prop)) (by fun_prop)]
  rfl

omit [Fintype ι] [LinearOrder ι] in
private lemma measurable_affine_pi (a : ι → ℝ) (σ : ℝ) : Measurable fun (z : ι → ℝ) i => a i + σ * z i := by fun_prop

theorem truncRelease_apply {fill : (ι → ℝ) → ι → ℝ} (hf : Measurable fill) (vote : X → ι) (σ H : ℝ) (D : Multiset X)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    truncRelease fill vote σ H D S =
      stdPiLaw ι {z | truncate fill H (fun i => voteCounts vote D i + σ * z i) ∈ S} := by
  rw [truncRelease_eq hf, Measure.map_apply _ hS]
  · rfl
  · exact (measurable_truncate hf).comp (measurable_const.prodMk (measurable_affine_pi _ σ))

/-! ### The event -/

/-- **The event.** At least one entry of the released histogram is exactly `0`, and the sum of the released entries is in `(N, N + 1]`. The
observer sees this event. It does not depend on the order of the entries. -/
def leakEvent (ι : Type*) [Fintype ι] (N : ℝ) : Set (ι → ℝ) := {y | (∃ i, y i = 0) ∧ N < ∑ i, y i ∧ ∑ i, y i ≤ N + 1}

omit [LinearOrder ι] in
theorem measurableSet_leakEvent (N : ℝ) : MeasurableSet (leakEvent ι N) := by
  have h1 : Measurable fun y : ι → ℝ => ∑ i, y i := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have h2 : MeasurableSet {y : ι → ℝ | ∃ i, y i = 0} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  exact h2.inter ((measurableSet_lt measurable_const h1).inter (measurableSet_le h1 measurable_const))

omit [LinearOrder ι] in
/-- One coordinate of the standard normal law. -/
private lemma stdPi_coord (i : ι) {A : Set ℝ} (hA : MeasurableSet A) :
    stdPiLaw ι {z | z i ∈ A} = gaussianReal 0 1 A := by
  have h := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq
  conv_rhs => rw [← h]
  rw [Measure.map_apply (measurable_pi_apply i) hA]
  rfl

private lemma Phi_zero : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith

/-- The standard normal probability of an interval. -/
private lemma std_Ioc {a b : ℝ} (hab : a ≤ b) : gaussianReal 0 1 (Ioc a b) = ENNReal.ofReal (Phi b - Phi a) := by
  have h := measure_union (μ := gaussianReal 0 1) (Iic_disjoint_Ioc (le_refl a) (c := b)) measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic hab] at h
  change Curve.stdNormalCDF b = Curve.stdNormalCDF a + _ at h
  rw [ENNReal.ofReal_sub _ (Phi_pos a).le, ofReal_Phi, ofReal_Phi, h,
    ENNReal.add_sub_cancel_left (ne_top_of_lt (Curve.stdNormalCDF_lt_one a))]

/-- Almost surely no noisy count is exactly `0`. -/
private lemma ae_ne_zero (a : ι → ℝ) {σ : ℝ} (hσ : σ ≠ 0) : ∀ᵐ z ∂(stdPiLaw ι), ∀ i, a i + σ * z i ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine ae_all_iff.2 fun i => ?_
  rw [ae_iff]
  have : {z : ι → ℝ | ¬ a i + σ * z i ≠ 0} = {z | z i ∈ ({-a i / σ} : Set ℝ)} := by
    ext z
    simp only [mem_ofPred_eq, not_not, mem_singleton_iff, eq_div_iff hσ]
    constructor <;> intro h <;> linarith
  rw [this, stdPi_coord i (measurableSet_singleton _), measure_singleton]

/-- **The event is impossible for the larger threshold.** For each data set, if the threshold is at least `N + 1`, the event has the
probability zero: a prefix that crosses the threshold has a sum larger than `N + 1`, and without a crossing prefix no noisy count
is exactly `0` (`fill = id`) or the sum is `0` (`fill = 0`). -/
theorem truncRelease_leakEvent_eq_zero {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) (vote : X → ι)
    {σ : ℝ} (hσ : σ ≠ 0) {N H : ℝ} (hN : 0 ≤ N) (hH : N + 1 ≤ H) (D : Multiset X) :
    truncRelease fill vote σ H D (leakEvent ι N) = 0 := by
  have hf : Measurable fill := by rcases hfill with rfl | rfl <;> fun_prop
  rw [truncRelease_apply hf vote σ H D (measurableSet_leakEvent N)]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_ne_zero (fun i => voteCounts vote D i) hσ] with z hz hmem
  obtain ⟨⟨i, hi⟩, h1, h2⟩ := hmem
  by_cases hc : ∃ l, H < sortedPrefixSum (fun i => voteCounts vote D i + σ * z i) l
  · linarith [lt_sum_truncate fill hc]
  · rw [truncate_of_not hc] at hi h1
    rcases hfill with rfl | rfl
    · exact hz i hi
    · simp only [Pi.zero_apply, Finset.sum_const_zero] at h1
      linarith

/-- **A sufficient event for the smaller data set.** All `N` records vote for the same candidate. If the noise of this candidate is in
`(0, 1]` and each other noise is at most `N`, the event happens. -/
theorem le_exactSizeRelease_leakEvent {fill : (ι → ℝ) → ι → ℝ} (hf : Measurable fill) [Nontrivial ι] (vote : X → ι) (x₀ : X)
    {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    ENNReal.ofReal (Phi (1 / σ) - 1 / 2) * ENNReal.ofReal (Phi (N / σ)) ^ (Fintype.card ι - 1) ≤
      exactSizeRelease fill vote σ (Multiset.replicate N x₀) (leakEvent ι N) := by
  classical
  set B : ι → Set ℝ := fun i => if i = vote x₀ then Ioc 0 (1 / σ) else Iic (N / σ) with hB
  have hbox : stdPiLaw ι (univ.pi B) =
      ENNReal.ofReal (Phi (1 / σ) - 1 / 2) * ENNReal.ofReal (Phi (N / σ)) ^ (Fintype.card ι - 1) := by
    rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (vote x₀))]
    congr 1
    · rw [hB]
      simp only [ite_true]
      rw [std_Ioc (by positivity), Phi_zero]
    · rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (Phi (N / σ)))]
      · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      · intro i hi
        rw [hB]
        simp only [ite_eq_right (Finset.ne_of_mem_erase hi)]
        rw [ofReal_Phi]; rfl
  rw [← hbox, exactSizeRelease, truncRelease_apply hf vote σ _ _ (measurableSet_leakEvent _)]
  refine measure_mono fun z hz => ?_
  have h0 : 0 < z (vote x₀) ∧ z (vote x₀) ≤ 1 / σ := by simpa [hB] using hz (vote x₀) (mem_univ _)
  have hj : ∀ j, j ≠ vote x₀ → z j ≤ N / σ := fun j hj => by simpa [hB, hj] using hz j (mem_univ _)
  have e0 : 0 < σ * z (vote x₀) := mul_pos hσ h0.1
  have e1 : σ * z (vote x₀) ≤ 1 := by rw [le_div_iff₀ hσ] at h0; linarith [h0.2]
  have ej : ∀ j, j ≠ vote x₀ → σ * z j ≤ N := fun j h => by have := hj j h; rw [le_div_iff₀ hσ] at this; linarith
  have hv : ∀ i, voteCounts vote (Multiset.replicate N x₀) i = if i = vote x₀ then (N : ℝ) else 0 := voteCounts_replicate vote N x₀
  have htop := truncate_of_top fill (H := (Multiset.card (Multiset.replicate N x₀) : ℝ))
    (h := fun i => voteCounts vote (Multiset.replicate N x₀) i + σ * z i) (i₀ := vote x₀)
    (by simp only [hv, ite_true, Multiset.card_replicate]; linarith)
    (fun j h => Or.inl (by simp only [hv, ite_true, ite_eq_right h]; linarith [ej j h]))
  obtain ⟨j, hj⟩ := exists_ne (vote x₀)
  rw [mem_ofPred_eq, htop]
  simp only [hv, ite_true]
  refine ⟨⟨j, ite_eq_right hj⟩, ?_, ?_⟩
  · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]; linarith
  · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]; linarith

/-- Removing one of `N + 1` equal records. -/
private lemma adj_replicate (N : ℕ) (x₀ : X) :
    AddRemoveAdj (Multiset.replicate (N + 1) x₀) (Multiset.replicate N x₀) :=
  Or.inr ⟨x₀, Multiset.replicate_succ x₀ N⟩

/-- An `(ε, δ)` guarantee for add/remove adjacency bounds the probability of the event by `δ`, for each `ε`. -/
theorem leakEvent_le_of_dp {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) {vote : X → ι} {σ : ℝ}
    (hσ : 0 < σ) {ε : ℝ} {δ : ℝ≥0∞} (h : DP AddRemoveAdj (Curve.approx ε δ) (exactSizeRelease fill vote σ)) (N : ℕ) (x₀ : X) :
    exactSizeRelease fill vote σ (Multiset.replicate N x₀) (leakEvent ι N) ≤ δ := by
  have h1 := h (adj_replicate N x₀) (measurableSet_leakEvent (ι := ι) N)
  have h0 : exactSizeRelease fill vote σ (Multiset.replicate (N + 1) x₀) (leakEvent ι N) = 0 :=
    truncRelease_leakEvent_eq_zero hfill vote hσ.ne' (Nat.cast_nonneg N) (by rw [Multiset.card_replicate]; push_cast; rfl) _
  rwa [Curve.approx_apply, h0, mul_zero, zero_add] at h1

/-- **The price of the exact size, for each `ε`.** Let there be at least two candidates and at least one possible record. If the
truncated histogram with the noise `σ` is `(ε, δ)`-DP for add/remove adjacency, with any real `ε`, then
`δ ≥ Φ(1/σ) - 1/2`. A larger `ε` does not help. -/
theorem delta_ge_of_dp {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) [Nontrivial ι] [Nonempty X] {vote : X → ι}
    {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} {δ : ℝ≥0∞} (h : DP AddRemoveAdj (Curve.approx ε δ) (exactSizeRelease fill vote σ)) :
    ENNReal.ofReal (Phi (1 / σ) - 1 / 2) ≤ δ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hf : Measurable fill := by rcases hfill with rfl | rfl <;> fun_prop
  have hb : ∀ N : ℕ, ENNReal.ofReal (Phi (1 / σ) - 1 / 2) * ENNReal.ofReal (Phi (N / σ)) ^ (Fintype.card ι - 1) ≤ δ := fun N =>
    (le_exactSizeRelease_leakEvent hf vote x₀ hσ N).trans (leakEvent_le_of_dp hfill hσ h N x₀)
  have h1 : Tendsto (fun N : ℕ => Phi (N / σ)) atTop (𝓝 1) :=
    tendsto_Phi_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hσ)
  have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (Phi (1 / σ) - 1 / 2) * ENNReal.ofReal (Phi (N / σ)) ^ (Fintype.card ι - 1))
      atTop (𝓝 (ENNReal.ofReal (Phi (1 / σ) - 1 / 2) * ENNReal.ofReal 1 ^ (Fintype.card ι - 1))) :=
    ENNReal.Tendsto.const_mul (((ENNReal.continuous_pow _).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto 1).comp h1))
      (Or.inr ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_one, one_pow, mul_one] at h2
  exact le_of_tendsto' h2 hb

end Mechanism

/-! ### Elementary normal estimates -/

private lemma Phi_sub_eq {a b : ℝ} (hab : a < b) : ∃ c ∈ Ioo a b, Phi b - Phi a = phi c * (b - a) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope Phi phi hab continuous_Phi.continuousOn fun x _ => hasDerivAt_Phi x
  exact ⟨c, hc, by rw [h, div_mul_cancel₀ _ (sub_pos.2 hab).ne']⟩

private lemma phi_le_of_abs {x y : ℝ} (h : |y| ≤ |x|) : phi x ≤ phi y := by
  rw [phi_eq, phi_eq]
  have := sq_le_sq.2 h
  gcongr

private lemma kappa_bounds : 0.3989 ≤ (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ ≤ 0.39895 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hpos : 0 < √(2 * Real.pi) := by positivity
  constructor
  · rw [le_inv_comm₀ (by norm_num) hpos, Real.sqrt_le_left (by norm_num)]
    norm_num at *; linarith
  · rw [inv_le_comm₀ hpos (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    norm_num at *; linarith

private lemma le_phi (x : ℝ) (hx : x ^ 2 ≤ 2) : 0.3989 * (1 - x ^ 2 / 2) ≤ phi x := by
  rw [phi_eq]
  have h1 := kappa_bounds.1
  have h2 : 1 - x ^ 2 / 2 ≤ Real.exp (-x ^ 2 / 2) := by linarith [Real.add_one_le_exp (-x ^ 2 / 2)]
  have h3 : 0 ≤ 1 - x ^ 2 / 2 := by linarith
  gcongr

/-- `Φ(t) - 1/2 > t φ(t)` for `t > 0`. -/
private lemma mul_phi_lt {t : ℝ} (ht : 0 < t) : t * phi t < Phi t - 1 / 2 := by
  obtain ⟨c, hc, h⟩ := Phi_sub_eq ht
  rw [Phi_zero, sub_zero] at h
  rw [h, mul_comm]
  refine mul_lt_mul_of_pos_right ?_ ht
  rw [phi_eq, phi_eq]
  have : c ^ 2 < t ^ 2 := by nlinarith [hc.1, hc.2]
  have h2 : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  gcongr

/-! ### Two candidates: the exact probability of the event -/

section TwoBins

variable {X : Type*}

/-- **The exact probability of the event for two candidates.** All `N` records vote for the same candidate. The probability is
`P(N < max (N + Z₁) Z₂ ≤ N + 1) = Φ(1/σ) Φ((N + 1)/σ) - Φ(N/σ)/2`. -/
theorem exactSizeRelease_two_leakEvent {fill : (Fin 2 → ℝ) → Fin 2 → ℝ} (hfill : fill = id ∨ fill = fun _ => 0)
    (vote : X → Fin 2) (x₀ : X) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    exactSizeRelease fill vote σ (Multiset.replicate N x₀) (leakEvent (Fin 2) N) =
      ENNReal.ofReal (Phi (1 / σ) * Phi ((N + 1) / σ) - Phi (N / σ) / 2) := by
  have hf : Measurable fill := by rcases hfill with rfl | rfl <;> fun_prop
  set i₀ := vote x₀ with hi₀
  have hbox : ∀ a b : ℝ, stdPiLaw (Fin 2) (univ.pi fun i => if i = i₀ then Iic a else Iic b) =
      ENNReal.ofReal (Phi a * Phi b) := by
    intro a b
    rw [Measure.pi_pi, ENNReal.ofReal_mul (Phi_pos a).le, ofReal_Phi, ofReal_Phi]
    rw [Fin.prod_univ_two]
    generalize i₀ = i
    fin_cases i
    · simp [Curve.stdNormalCDF]
    · simp [Curve.stdNormalCDF, mul_comm]
  have hmem : ∀ (a b : ℝ) (z : Fin 2 → ℝ), z ∈ univ.pi (fun i => if i = i₀ then Iic a else Iic b) ↔
      z i₀ ≤ a ∧ ∀ i, i ≠ i₀ → z i ≤ b := by
    intro a b z
    refine ⟨fun h => ⟨by simpa using h i₀ (mem_univ _), fun i hi => by simpa [hi] using h i (mem_univ _)⟩, fun h i _ => ?_⟩
    by_cases hi : i = i₀
    · subst hi; simpa using h.1
    · simpa [hi] using h.2 i hi
  have hsub : (univ.pi fun i => if i = i₀ then Iic (0 : ℝ) else Iic ((N : ℝ) / σ)) ⊆
      univ.pi fun i => if i = i₀ then Iic (1 / σ) else Iic (((N : ℝ) + 1) / σ) := by
    intro z hz
    rw [hmem] at hz ⊢
    refine ⟨hz.1.trans (by positivity), fun i hi => (hz.2 i hi).trans ?_⟩
    gcongr; linarith
  have hmeas : MeasurableSet (univ.pi fun i => if i = i₀ then Iic (0 : ℝ) else Iic ((N : ℝ) / σ)) :=
    MeasurableSet.univ_pi fun i => by split_ifs <;> exact measurableSet_Iic
  have hv : ∀ i, voteCounts vote (Multiset.replicate N x₀) i = if i = i₀ then (N : ℝ) else 0 := voteCounts_replicate vote N x₀
  rw [exactSizeRelease, truncRelease_apply hf vote σ _ _ (measurableSet_leakEvent _), Multiset.card_replicate]
  calc _ = stdPiLaw (Fin 2) ((univ.pi fun i => if i = i₀ then Iic (1 / σ) else Iic (((N : ℝ) + 1) / σ)) \
        univ.pi fun i => if i = i₀ then Iic (0 : ℝ) else Iic ((N : ℝ) / σ)) := by
        refine measure_congr ?_
        filter_upwards [ae_ne_zero (fun i => voteCounts vote (Multiset.replicate N x₀) i) hσ.ne'] with z hz
        refine propext ?_
        rw [Set.mem_sdiff, hmem, hmem]
        -- the two noisy counts
        set h : Fin 2 → ℝ := fun i => voteCounts vote (Multiset.replicate N x₀) i + σ * z i with hh
        have e0 : h i₀ = N + σ * z i₀ := by simp [hh, hv]
        have ej : ∀ i, i ≠ i₀ → h i = σ * z i := fun i hi => by simp [hh, hv, hi]
        have r1 : (z i₀ ≤ 1 / σ ∧ ∀ i, i ≠ i₀ → z i ≤ ((N : ℝ) + 1) / σ) ↔ ∀ i, h i ≤ N + 1 := by
          constructor
          · rintro ⟨h1, h2⟩ i
            by_cases hi : i = i₀
            · rw [hi, e0]; rw [le_div_iff₀ hσ] at h1; linarith
            · rw [ej i hi]; have := h2 i hi; rw [le_div_iff₀ hσ] at this; linarith
          · intro h1
            refine ⟨?_, fun i hi => ?_⟩
            · have := h1 i₀; rw [e0] at this; rw [le_div_iff₀ hσ]; linarith
            · have := h1 i; rw [ej i hi] at this; rw [le_div_iff₀ hσ]; linarith
        have r0 : (z i₀ ≤ 0 ∧ ∀ i, i ≠ i₀ → z i ≤ (N : ℝ) / σ) ↔ ∀ i, h i ≤ N := by
          constructor
          · rintro ⟨h1, h2⟩ i
            by_cases hi : i = i₀
            · rw [hi, e0]; nlinarith
            · rw [ej i hi]; have := h2 i hi; rw [le_div_iff₀ hσ] at this; linarith
          · intro h1
            refine ⟨?_, fun i hi => ?_⟩
            · have := h1 i₀; rw [e0] at this; by_contra hc; nlinarith [mul_pos hσ (not_le.1 hc)]
            · have := h1 i; rw [ej i hi] at this; rw [le_div_iff₀ hσ]; linarith
        rw [r1, r0]
        -- the top candidate `t` and the other candidate
        obtain ⟨t, s, hts, hall, hb⟩ : ∃ t s : Fin 2, s ≠ t ∧ (∀ i, i = t ∨ i = s) ∧ before h t s := by
          rcases before_total h 0 1 with h1 | h1 | h1
          · exact ⟨0, 1, by decide, by decide, h1⟩
          · exact absurd h1 (by decide)
          · exact ⟨1, 0, by decide, by decide, h1⟩
        have hb' : ∀ i, i ≠ t → before h t i := fun i hi => by
          rcases hall i with h1 | h1
          · exact absurd h1 hi
          · exact h1 ▸ hb
        have hle : ∀ i, h i ≤ h t := fun i => by
          by_cases hi : i = t
          · rw [hi]
          · rcases hb' i hi with h1 | h1
            · exact h1.le
            · exact h1.1.ge
        rcases lt_or_ge (N : ℝ) (h t) with hN | hN
        · rw [truncate_of_top fill hN hb']
          constructor
          · rintro ⟨-, -, h2⟩
            rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)] at h2
            exact ⟨fun i => (hle i).trans h2, fun hcon => absurd hN (not_lt.2 (hcon t))⟩
          · rintro ⟨h2, -⟩
            refine ⟨⟨s, ite_eq_right hts⟩, ?_, ?_⟩
            · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]; exact hN
            · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]; exact h2 t
        · refine ⟨fun hmem => ?_, fun hcon => absurd (fun i => (hle i).trans hN) hcon.2⟩
          exfalso
          obtain ⟨⟨i, hi⟩, h1, -⟩ := hmem
          by_cases hc : ∃ l, (N : ℝ) < sortedPrefixSum h l
          · rw [truncate, ite_eq_left hc, ite_eq_left] at hi
            · exact hz i hi
            · intro l hl
              rcases hall l with rfl | rfl
              · rw [sortedPrefixSum_top hb']; exact hN
              · rcases hall i with rfl | rfl
                · exact absurd hl (not_before_top hb' _)
                · exact absurd hl (before_irrefl h _)
          · rw [truncate_of_not hc] at hi h1
            rcases hfill with rfl | rfl
            · exact hz i hi
            · simp only [Pi.zero_apply, Finset.sum_const_zero] at h1
              exact absurd h1 (not_lt.2 (Nat.cast_nonneg N))
    _ = _ := by
        rw [measure_sdiff hsub hmeas.nullMeasurableSet (measure_ne_top _ _), hbox, hbox,
          ← ENNReal.ofReal_sub _ (mul_pos (Phi_pos _) (Phi_pos _)).le, Phi_zero]
        congr 1; ring

end TwoBins

/-! ### Three candidates -/

section ThreeBins

variable {X : Type*}

private lemma box_three {i₀ j : Fin 3} (hij : j ≠ i₀) {P Q R : Set ℝ} :
    stdPiLaw (Fin 3) (univ.pi fun i => if i = i₀ then P else if i = j then Q else R) =
      gaussianReal 0 1 P * gaussianReal 0 1 Q * gaussianReal 0 1 R := by
  rw [Measure.pi_pi, Fin.prod_univ_three]
  revert hij
  fin_cases i₀ <;> fin_cases j <;> intro hij <;> first | exact absurd rfl hij | (simp; try ring)

/-- `Φ(1/σ) - 1/2` for the largest noise that we use. -/
private lemma half_bound_151 : 0.02635 ≤ Phi (10 / 151) - 1 / 2 := by
  have h1 := mul_phi_lt (t := 10 / 151) (by norm_num)
  have h2 := le_phi (10 / 151) (by norm_num)
  nlinarith

private lemma half_bound_14 : 0.0284 ≤ Phi (1 / 14) - 1 / 2 := by
  have h1 := mul_phi_lt (t := 1 / 14) (by norm_num)
  have h2 := le_phi (1 / 14) (by norm_num)
  nlinarith

private lemma Phi_large {x : ℝ} (hx : 100 ≤ x) : 0.9999 ≤ Phi x := by
  refine le_trans ?_ (Phi_strictMono.monotone hx)
  have h1 := stdNormalCDF_neg_le (x := 100) (by norm_num)
  rw [← ofReal_Phi, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by norm_num)), Phi_neg] at h1
  have h2 : gaussianPDFReal 0 1 100 ≤ 0.39895 * (1 / 5001) := by
    change phi 100 ≤ _
    rw [phi_eq]
    have h3 : Real.exp (-100 ^ 2 / 2) ≤ 1 / 5001 := by
      rw [show (-100 ^ 2 / 2 : ℝ) = -(5000) by norm_num, Real.exp_neg, inv_eq_one_div]
      gcongr
      linarith [Real.add_one_le_exp (5000 : ℝ)]
    have h4 := kappa_bounds.2
    gcongr
  have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (100 ^ 1)⁻¹ - (100 ^ 3)⁻¹ + 3 * (100 ^ 5)⁻¹ by norm_num)
  norm_num at h1 h5 ⊢
  linarith

private lemma phi_one_ge : 0.239 ≤ phi 1 := by
  rw [phi_eq]
  have h1 := kappa_bounds.1
  have h2 : 0.6 ≤ Real.exp (-1 ^ 2 / 2) := by
    have h3 : Real.exp (-1 ^ 2 / 2) ^ 2 = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : 0.36 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      have := Real.exp_one_lt_d9; norm_num at *; linarith
    nlinarith [Real.exp_pos (-1 ^ 2 / 2 : ℝ)]
  nlinarith

/-- An interval of the length `1/2` for the noise `N(0, σ²)`, inside `[-14, 14]`, with `14 ≤ σ ≤ 15.1`. -/
private lemma cell_ge {σ : ℝ} (h14 : 14 ≤ σ) (h15 : σ ≤ 15.1) {a : ℝ} (ha : -14 ≤ a) (ha' : a + 1 / 2 ≤ 14) :
    ENNReal.ofReal 0.0079 ≤ gaussianReal 0 1 (Ioc (a / σ) ((a + 1 / 2) / σ)) := by
  have hσ : 0 < σ := by linarith
  have hlt : a / σ < (a + 1 / 2) / σ := by gcongr; linarith
  rw [std_Ioc hlt.le]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨c, hc, h⟩ := Phi_sub_eq hlt
  rw [h]
  have h1 : phi 1 ≤ phi c := by
    refine phi_le_of_abs ?_
    rw [abs_one, abs_le]
    have e1 : -1 ≤ a / σ := by rw [le_div_iff₀ hσ]; linarith
    have e2 : (a + 1 / 2) / σ ≤ 1 := by rw [div_le_iff₀ hσ]; linarith
    exact ⟨e1.trans hc.1.le, hc.2.le.trans e2⟩
  have h2 : (a + 1 / 2) / σ - a / σ = 1 / (2 * σ) := by field_simp; ring
  have h3 : 1 / (2 * 15.1) ≤ 1 / (2 * σ) := by gcongr
  rw [h2]
  have h4 := phi_one_ge.trans h1
  calc (0.0079 : ℝ) ≤ 0.239 * (1 / (2 * 15.1)) := by norm_num
    _ ≤ _ := by gcongr

/-- **Three candidates, `N ≥ 5000` records, any noise `0 < σ ≤ 15.1`: the event has a probability larger than `0.027`.** All records vote
for the same candidate. The proof adds two disjoint sufficient events. In one of them only the top count stays. In the other one the top
count does not cross the threshold, the second count makes the prefix cross it, and the third count becomes `0`. -/
theorem exactSizeRelease_three_leakEvent_gt {fill : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : Measurable fill) (vote : X → Fin 3) (x₀ : X)
    {σ : ℝ} (hσ : 0 < σ) (h15 : σ ≤ 15.1) {N : ℕ} (hN : 5000 ≤ N) :
    ENNReal.ofReal 0.027 < exactSizeRelease fill vote σ (Multiset.replicate N x₀) (leakEvent (Fin 3) N) := by
  have hN' : (5000 : ℝ) ≤ N := by exact_mod_cast hN
  have hΦ : 0.9999 ≤ Phi (N / σ) := Phi_large (by rw [le_div_iff₀ hσ]; nlinarith)
  have hcard : Fintype.card (Fin 3) - 1 = 2 := rfl
  -- a lower bound for a product of three values
  have hprod : ∀ {p : ℝ}, 0 ≤ p → p ≤ Phi (1 / σ) - 1 / 2 →
      ENNReal.ofReal (p * 0.9999 ^ 2) ≤ ENNReal.ofReal (Phi (1 / σ) - 1 / 2) * ENNReal.ofReal (Phi (N / σ)) ^ 2 := by
    intro p h0 hp
    rw [← ENNReal.ofReal_pow (Phi_pos _).le, ← ENNReal.ofReal_mul (h0.trans hp)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := h0.trans hp
    gcongr
  rcases le_or_gt σ 14 with h14 | h14
  · -- a small noise: the first event is sufficient
    have h1 := le_exactSizeRelease_leakEvent hf vote x₀ hσ N
    rw [hcard] at h1
    have h2 : (0.0284 : ℝ) ≤ Phi (1 / σ) - 1 / 2 := by
      refine half_bound_14.trans ?_
      have : (1 : ℝ) / 14 ≤ 1 / σ := by gcongr
      linarith [Phi_strictMono.monotone this]
    refine lt_of_lt_of_le ?_ ((hprod (by norm_num) h2).trans h1)
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  · obtain ⟨j, k, hj, hkj, hk, hall⟩ : ∃ j k : Fin 3, j ≠ vote x₀ ∧ k ≠ j ∧ k ≠ vote x₀ ∧
        ∀ i, i = vote x₀ ∨ i = j ∨ i = k := by
      generalize vote x₀ = i
      revert i; decide
    set i₀ := vote x₀ with hi₀
    set A : Set (Fin 3 → ℝ) := univ.pi fun i => if i = i₀ then Ioc 0 (1 / σ) else if i = j then Iic (N / σ) else Iic (N / σ)
    set R : ℕ → Set (Fin 3 → ℝ) := fun n => univ.pi fun i => if i = i₀ then Ioc ((-1 - n / 2) / σ) ((-1 - n / 2 + 1 / 2) / σ) else
      if i = j then Ioc ((1 + n / 2) / σ) ((1 + n / 2 + 1 / 2) / σ) else Iic 0 with hR
    have hmemR : ∀ n z, z ∈ R n → (-1 - n / 2 < σ * z i₀ ∧ σ * z i₀ ≤ -1 - n / 2 + 1 / 2) ∧
        (1 + n / 2 < σ * z j ∧ σ * z j ≤ 1 + n / 2 + 1 / 2) ∧ z k ≤ 0 := by
      intro n z hz
      have h1 := hz i₀ (mem_univ _)
      have h2 := hz j (mem_univ _)
      have h3 := hz k (mem_univ _)
      simp only [ite_true, ite_eq_right hj, ite_eq_right hk, ite_eq_right hkj, mem_Ioc, mem_Iic, div_lt_iff₀ hσ, le_div_iff₀ hσ] at h1 h2 h3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h3⟩
    have hmemA : ∀ z, z ∈ A → (0 < σ * z i₀ ∧ σ * z i₀ ≤ 1) ∧ ∀ i, i ≠ i₀ → σ * z i ≤ N := by
      intro z hz
      have h1 := hz i₀ (mem_univ _)
      simp only [ite_true, mem_Ioc, le_div_iff₀ hσ] at h1
      refine ⟨⟨mul_pos hσ h1.1, by linarith⟩, fun i hi => ?_⟩
      have h2 := hz i (mem_univ _)
      simp only [ite_eq_right hi, ite_self, mem_Iic, le_div_iff₀ hσ] at h2
      linarith
    have hRmeas : ∀ n, MeasurableSet (R n) := fun n => MeasurableSet.univ_pi fun i => by
      split_ifs
      exacts [measurableSet_Ioc, measurableSet_Ioc, measurableSet_Iic]
    -- the cells are disjoint
    have hdisj : (Finset.range 26 : Set ℕ).PairwiseDisjoint R := by
      intro m _ n _ hmn
      refine Set.disjoint_left.2 fun z hm hn => hmn ?_
      have h1 := (hmemR m z hm).1
      have h2 := (hmemR n z hn).1
      have h3 : (m : ℝ) < n + 1 := by linarith
      have h4 : (n : ℝ) < m + 1 := by linarith
      have h5 : m < n + 1 := by exact_mod_cast h3
      have h6 : n < m + 1 := by exact_mod_cast h4
      omega
    have hdisjA : Disjoint A (⋃ n ∈ Finset.range 26, R n) := by
      refine Set.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨n, -, hn⟩ := mem_iUnion₂.1 hz'
      have h1 := (hmemA z hz).1.1
      have h2 := (hmemR n z hn).1.2
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hv : ∀ i, voteCounts vote (Multiset.replicate N x₀) i = if i = i₀ then (N : ℝ) else 0 := voteCounts_replicate vote N x₀
    -- both sets are inside the event
    have hsub : A ∪ (⋃ n ∈ Finset.range 26, R n) ⊆
        {z | truncate fill (Multiset.card (Multiset.replicate N x₀))
          (fun i => voteCounts vote (Multiset.replicate N x₀) i + σ * z i) ∈ leakEvent (Fin 3) N} := by
      intro z hz
      rw [mem_ofPred_eq, Multiset.card_replicate]
      set h : Fin 3 → ℝ := fun i => voteCounts vote (Multiset.replicate N x₀) i + σ * z i with hh
      have e0 : h i₀ = N + σ * z i₀ := by simp [hh, hv]
      have ei : ∀ i, i ≠ i₀ → h i = σ * z i := fun i hi => by simp [hh, hv, hi]
      rcases hz with hz | hz
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hmemA z hz
        rw [truncate_of_top fill (i₀ := i₀) (by rw [e0]; linarith) fun i hi => Or.inl (by rw [e0, ei i hi]; linarith [h3 i hi])]
        refine ⟨⟨j, ite_eq_right hj⟩, ?_, ?_⟩ <;>
          rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _), e0] <;> linarith
      · obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 hz
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hmemR n z hzn
        have h6 : σ * z k ≤ 0 := by nlinarith
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hn1 : (n : ℝ) ≤ 25 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
        rw [truncate_of_two fill (i₀ := i₀) (j := j) (Or.inl (by rw [e0, ei j hj]; linarith))
          (fun i hi hij => by
            rcases hall i with h7 | h7 | h7
            · exact absurd h7 hi
            · exact absurd h7 hij
            · exact Or.inl (by rw [h7, ei j hj, ei k hk]; linarith))
          (by rw [e0]; linarith) (by rw [e0, ei j hj]; linarith)]
        have hs : ∑ i, (if i = i₀ ∨ i = j then h i else 0) = h i₀ + h j := by
          rw [← Finset.sum_filter, Finset.filter_or, Finset.filter_eq', Finset.filter_eq', ite_eq_left (Finset.mem_univ _),
            ite_eq_left (Finset.mem_univ _), Finset.sum_union (by simpa using hj.symm)]
          simp
        refine ⟨⟨k, ite_eq_right (by simp [hk, hkj])⟩, ?_, ?_⟩ <;> rw [hs, e0, ei j hj] <;> linarith
    have hAval : stdPiLaw (Fin 3) A = ENNReal.ofReal (Phi (1 / σ) - 1 / 2) * ENNReal.ofReal (Phi (N / σ)) ^ 2 := by
      rw [box_three hj, std_Ioc (by positivity), Phi_zero, ofReal_Phi, pow_two, mul_assoc]
      rfl
    have hRval : ∀ n ∈ Finset.range 26, ENNReal.ofReal (0.0079 * 0.0079 * (1 / 2)) ≤ stdPiLaw (Fin 3) (R n) := by
      intro n hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hn1 : (n : ℝ) ≤ 25 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [box_three hj, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      gcongr
      · exact cell_ge h14.le h15 (by linarith) (by linarith)
      · exact cell_ge h14.le h15 (by linarith) (by linarith)
      · rw [← Phi_zero, ofReal_Phi]; rfl
    have h2 : (0.02635 : ℝ) ≤ Phi (1 / σ) - 1 / 2 := by
      refine half_bound_151.trans ?_
      have : (10 : ℝ) / 151 ≤ 1 / σ := by rw [div_le_div_iff₀ (by norm_num) hσ]; linarith
      linarith [Phi_strictMono.monotone this]
    rw [exactSizeRelease, truncRelease_apply hf vote σ _ _ (measurableSet_leakEvent _)]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_union hdisjA (Finset.measurableSet_biUnion _ fun n _ => hRmeas n), measure_biUnion_finset hdisj fun n _ => hRmeas n,
      hAval]
    refine lt_of_lt_of_le ?_ (add_le_add (hprod (by norm_num) h2) (Finset.card_nsmul_le_sum _ _ _ hRval))
    rw [Finset.card_range, nsmul_eq_mul, show ((26 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 26 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num

end ThreeBins

/-! ### Sensitivity, and the repair for one release -/

section Repair

variable {X ι : Type*} [Fintype ι] [LinearOrder ι]

/-- One more record moves the vote histogram by a unit vector. -/
theorem voteCounts_sens_addRemove (vote : X → ι) : Sens AddRemoveAdj 1 (voteCounts vote) := by
  rintro D D' (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · rw [voteCounts_cons, dist_self_add_right, PiLp.norm_single, norm_one]
  · rw [voteCounts_cons, dist_self_add_left, PiLp.norm_single, norm_one]

/-- The noisy histogram is the Gaussian mechanism of the library. -/
theorem noisyHist_eq_mech (vote : X → ι) {σ : ℝ} (hσ : 0 < σ) :
    noisyHist vote σ = (ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ ι) σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech (voteCounts vote) :=
  rfl

/-- The raw noisy histogram is `(Δ/σ)`-GDP for each adjacency relation with the sensitivity `Δ`. -/
theorem noisyHist_gdp {Adj : Multiset X → Multiset X → Prop} {Δ : ℝ} {vote : X → ι} (hs : Sens Adj Δ (voteCounts vote)) {σ : ℝ}
    (hσ : 0 < σ) : DP Adj (Curve.gdp (Δ / σ)) (noisyHist vote σ) := by
  rw [noisyHist_eq_mech vote hσ]
  exact gaussian_mechanism_gdp_iso hσ hs

/-- **Repair with a public threshold, one release, each adjacency.** Let `g` be a measurable function of the noisy histogram. It can be
the truncation with a fixed public threshold, or with a threshold that is a function of the noisy histogram. The release of `g` keeps the
parameter `Δ/σ` of the raw noisy histogram: it is post-processing. -/
theorem noisyHist_postprocess_gdp {Adj : Multiset X → Multiset X → Prop} {Δ : ℝ} {vote : X → ι} (hs : Sens Adj Δ (voteCounts vote))
    {σ : ℝ} (hσ : 0 < σ) {Ω : Type*} [MeasurableSpace Ω] {g : EuclideanSpace ℝ ι → Ω} (hg : Measurable g) :
    DP Adj (Curve.gdp (Δ / σ)) (fun D => (noisyHist vote σ D).map g) :=
  (noisyHist_gdp hs hσ).postprocess hg

/-- **The truncation with a fixed public threshold `H` is `1/σ`-GDP for add/remove adjacency**, for each measurable completion. -/
theorem truncRelease_public_gdp {fill : (ι → ℝ) → ι → ℝ} (hf : Measurable fill) (vote : X → ι) {σ : ℝ} (hσ : 0 < σ) (H : ℝ) :
    DP AddRemoveAdj (Curve.gdp (1 / σ)) (truncRelease fill vote σ H) :=
  noisyHist_postprocess_gdp (voteCounts_sens_addRemove vote) hσ (measurable_truncate_ofLp hf H)

/-- **The truncation with the noisy total is `1/σ`-GDP for add/remove adjacency.** The threshold is the sum of the noisy counts. This is
an estimate of the number of records, and it costs no additional budget. -/
theorem truncRelease_noisyTotal_gdp {fill : (ι → ℝ) → ι → ℝ} (hf : Measurable fill) (vote : X → ι) {σ : ℝ} (hσ : 0 < σ) :
    DP AddRemoveAdj (Curve.gdp (1 / σ))
      (fun D => (noisyHist vote σ D).map fun y => truncate fill (∑ i, y i) (WithLp.ofLp y)) :=
  noisyHist_postprocess_gdp (voteCounts_sens_addRemove vote) hσ
    ((measurable_truncate hf).comp ((Finset.measurable_sum _ fun i _ => by fun_prop).prodMk (by fun_prop)))

end Repair

/-! ### The printed calibration -/

/-- **The printed noise.** For the target `(ε, δ)` and `T` releases: `σ = √T / μ`, where `μ` solves `δ_Gauss(ε; μ) = δ`. This is the
calibration for `T` Gaussian releases with the sensitivity `1`. -/
def PrintedNoise (ε δ : ℝ) (T : ℕ) (σ : ℝ) : Prop := ∃ μ, 0 < μ ∧ deltaGauss ε μ = ENNReal.ofReal δ ∧ σ = √T / μ

theorem PrintedNoise.pos {ε δ : ℝ} {T : ℕ} (hT : 1 ≤ T) {σ : ℝ} (h : PrintedNoise ε δ T σ) : 0 < σ := by
  obtain ⟨μ, hμ, -, rfl⟩ := h
  have : (0 : ℝ) < T := by exact_mod_cast hT
  positivity

/-- The printed noise exists and is unique, for `ε ≥ 0` and `0 < δ < 1`. -/
theorem existsUnique_printedNoise {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ < 1) (T : ℕ) : ∃! σ, PrintedNoise ε δ T σ := by
  have h1 : ENNReal.ofReal δ < 1 := by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hδ1
  obtain ⟨b, hb, hb0⟩ := (((tendsto_gdpProfile_atTop ε).eventually (lt_mem_nhds h1)).and (eventually_ge_atTop 0)).exists
  have h0 : gdpProfile ε 0 = 0 := by
    rw [gdpProfile, ite_eq_left rfl, ENNReal.ofReal_of_nonpos]
    linarith [Real.one_le_exp hε]
  obtain ⟨μ, hμ, hμe⟩ := intermediate_value_Icc hb0 ((continuousOn_gdpProfile ε).mono Icc_subset_Ici_self)
    ⟨by rw [h0]; exact zero_le, hb.le⟩
  have hμ0 : 0 < μ := by
    refine lt_of_le_of_ne hμ.1 fun h => ?_
    rw [← h, h0] at hμe
    exact absurd hμe.symm (ENNReal.ofReal_pos.2 hδ).ne'
  rw [gdpProfile_of_pos hμ0] at hμe
  refine ⟨√T / μ, ⟨μ, hμ0, hμe, rfl⟩, ?_⟩
  rintro σ ⟨ν, hν, hνe, rfl⟩
  have : ν = μ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hνe.trans hμe.symm) (deltaGauss_strictMono ε hν h).ne
    · exact absurd (hμe.trans hνe.symm) (deltaGauss_strictMono ε hμ0 h).ne
  rw [this]

/-! ### Numbers for `ε = 1`, `δ = 10⁻⁵` -/

private lemma exp_mul_phi {ε μ : ℝ} (hμ : 0 < μ) : Real.exp ε * phi (ε / μ + μ / 2) = phi (ε / μ - μ / 2) := by
  rw [phi_eq, phi_eq, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma deltaGauss_eq_ofReal {ε μ : ℝ} : deltaGauss ε μ =
    ENNReal.ofReal (Phi (-(ε / μ - μ / 2)) - Real.exp ε * Phi (-(ε / μ + μ / 2))) := by
  rw [deltaGauss, ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos _).le (Phi_pos _).le), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ofReal_Phi, ofReal_Phi]
  congr 3 <;> ring_nf

private lemma Phi_neg_le_mills {x : ℝ} (hx : 1 ≤ x) : Phi (-x) ≤ phi x * ((x ^ 1)⁻¹ - (x ^ 3)⁻¹ + 3 * (x ^ 5)⁻¹) := by
  have h := stdNormalCDF_neg_le (x := x) (by linarith)
  rw [← ofReal_Phi, ENNReal.ofReal_le_ofReal_iff] at h
  · exact h
  · refine mul_nonneg (gaussianPDFReal_nonneg _ _ _) ?_
    have h1 : (x ^ 3)⁻¹ ≤ (x ^ 1)⁻¹ := by gcongr; linarith
    have h2 : 0 ≤ (x ^ 5)⁻¹ := by positivity
    linarith

private lemma mills_le_Phi_neg {x : ℝ} (hx : 2 ≤ x) :
    phi x * ((x ^ 1)⁻¹ - (x ^ 3)⁻¹ + 3 * (x ^ 5)⁻¹ - 15 * (x ^ 7)⁻¹) ≤ Phi (-x) := by
  have h := le_stdNormalCDF_neg hx
  rw [← ofReal_Phi, ENNReal.ofReal_le_ofReal_iff (Phi_pos _).le] at h
  exact h

private lemma exp_neg_six : Real.exp (-6) ≤ 0.0024788 ∧ 0.0024787 ≤ Real.exp (-6) := by
  have h : Real.exp (-6) = (Real.exp 1 ^ 6)⁻¹ := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [h]
  constructor
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (0.0024788 : ℝ)⁻¹ ≤ 2.7182818283 ^ 6 := by norm_num
      _ ≤ _ := by gcongr
  · rw [le_inv_comm₀ (by norm_num) (by positivity)]
    calc Real.exp 1 ^ 6 ≤ 2.7182818286 ^ 6 := by gcongr
      _ ≤ _ := by norm_num

/-- `δ_Gauss(1; 0.265) < 10⁻⁵`. -/
private lemma deltaGauss_265 : deltaGauss 1 0.265 < ENNReal.ofReal (1 / 100000) := by
  have ha : (1 / 0.265 - 0.265 / 2 : ℝ) = 77191 / 21200 := by norm_num
  have hb : (1 / 0.265 + 0.265 / 2 : ℝ) = 82809 / 21200 := by norm_num
  have h0 := exp_mul_phi (ε := 1) (μ := 0.265) (by norm_num)
  rw [deltaGauss_eq_ofReal, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  rw [ha, hb] at *
  have h1 := Phi_neg_le_mills (x := 77191 / 21200) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left (mills_le_Phi_neg (x := 82809 / 21200) (by norm_num)) (Real.exp_pos 1).le
  rw [← mul_assoc, h0] at h2
  have h3 : phi (77191 / 21200) ≤ 0.39895 * (0.0024788 * 0.5478) := by
    rw [phi_eq, show (-(77191 / 21200) ^ 2 / 2 : ℝ) = -6 + -(((77191 / 21200) ^ 2 / 2) - 6) by ring, Real.exp_add]
    have h4 : Real.exp (-(((77191 / 21200) ^ 2 / 2) - 6)) ≤ 0.5478 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by norm_num))
      norm_num
    have := kappa_bounds.2
    have := exp_neg_six.1
    gcongr
  have h5 : phi (77191 / 21200) * 0.01744 ≤ 0.39895 * (0.0024788 * 0.5478) * 0.01744 := by gcongr
  have h6 := phi_pos (77191 / 21200)
  norm_num at h1 h2 h5 ⊢
  nlinarith

/-- `10⁻⁵ < δ_Gauss(1; 0.27)`. -/
private lemma deltaGauss_270 : ENNReal.ofReal (1 / 100000) < deltaGauss 1 0.27 := by
  have ha : (1 / 0.27 - 0.27 / 2 : ℝ) = 19271 / 5400 := by norm_num
  have hb : (1 / 0.27 + 0.27 / 2 : ℝ) = 20729 / 5400 := by norm_num
  have h0 := exp_mul_phi (ε := 1) (μ := 0.27) (by norm_num)
  rw [deltaGauss_eq_ofReal]
  rw [ha, hb] at *
  have h1 := mills_le_Phi_neg (x := 19271 / 5400) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left (Phi_neg_le_mills (x := 20729 / 5400) (by norm_num)) (Real.exp_pos 1).le
  rw [← mul_assoc, h0] at h2
  have h3 : 0.3989 * (0.0024787 * 0.692) ≤ phi (19271 / 5400) := by
    rw [phi_eq, show (-(19271 / 5400) ^ 2 / 2 : ℝ) = -6 + -(((19271 / 5400) ^ 2 / 2) - 6) by ring, Real.exp_add]
    have h4 : 0.692 ≤ Real.exp (-(((19271 / 5400) ^ 2 / 2) - 6)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      refine (Real.exp_bound' (n := 5) (by norm_num) (by norm_num) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have := kappa_bounds.1
    have := exp_neg_six.2
    gcongr
  have h5 : 0.3989 * (0.0024787 * 0.692) * 0.01493 ≤ phi (19271 / 5400) * 0.01493 := by gcongr
  have h6 := phi_pos (19271 / 5400)
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2 ?_
  norm_num at h1 h2 h5 ⊢
  nlinarith

/-- **The solution of the calibration equation at `(1, 10⁻⁵)`:** `0.265 < μ < 0.27`. -/
theorem calibration_bounds {μ : ℝ} (hμ : 0 < μ) (h : deltaGauss 1 μ = ENNReal.ofReal (1 / 100000)) : 0.265 < μ ∧ μ < 0.27 := by
  constructor
  · by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h1 | h1
    · exact absurd ((deltaGauss_strictMono 1 hμ h1).trans deltaGauss_265) (by rw [h]; exact lt_irrefl _)
    · exact absurd deltaGauss_265 (by rw [← h1, h]; exact lt_irrefl _)
  · by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h1 | h1
    · exact absurd (deltaGauss_270.trans (deltaGauss_strictMono 1 (by norm_num) h1)) (by rw [h]; exact lt_irrefl _)
    · exact absurd deltaGauss_270 (by rw [h1, h]; exact lt_irrefl _)

/-- The printed noise for `(1, 10⁻⁵)` and sixteen releases is between `14.8` and `15.1`. -/
theorem printedNoise_sixteen_bounds {σ : ℝ} (h : PrintedNoise 1 (1 / 100000) 16 σ) : 14.8 < σ ∧ σ < 15.1 := by
  obtain ⟨μ, hμ, he, rfl⟩ := h
  obtain ⟨h1, h2⟩ := calibration_bounds hμ he
  have h4 : √((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h4]
  constructor
  · rw [lt_div_iff₀ hμ]; linarith
  · rw [div_lt_iff₀ hμ]; linarith

/-! ### The printed calibration is not sufficient for the exact threshold -/

section Fails

variable {X ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The profile of a `μ`-GDP mechanism is at most `μ φ(ε/μ - μ/2)`, if `ε ≥ 0` and `μ² ≤ 2 ε`. -/
private lemma deltaGauss_le_mul_phi {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 < μ) (ha : 0 ≤ ε / μ - μ / 2) :
    deltaGauss ε μ ≤ ENNReal.ofReal (μ * phi (ε / μ - μ / 2)) := by
  rw [deltaGauss_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := ε / μ - μ / 2 with ha'
  have hb : ε / μ + μ / 2 = a + μ := by rw [ha']; ring
  rw [hb]
  obtain ⟨c, hc, h⟩ := Phi_sub_eq (show a < a + μ by linarith)
  have h1 : Phi (-(a + μ)) ≤ Real.exp ε * Phi (-(a + μ)) := le_mul_of_one_le_left (Phi_pos _).le (Real.one_le_exp hε)
  have h2 : phi c ≤ phi a := phi_le_of_abs (by rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hc.1.le)]; exact hc.1.le)
  rw [Phi_neg, Phi_neg] at *
  have h3 : phi c * (a + μ - a) ≤ μ * phi a := by nlinarith
  linarith

/-- **A comparison of the two values of `δ`.** `μ` is the parameter of the printed calibration at `ε` for `T` releases. If `3 μ² ≤ 2 ε` and
`√T ≤ exp (((ε/μ - μ/2)² - μ²)/2)`, the target `δ_Gauss(ε; μ)` is smaller than the value `Φ(μ/√T) - 1/2` that the truncation with the
exact size needs. For `T = 1` the second condition follows from the other one (`deltaGauss_lt_one_release`). -/
theorem deltaGauss_lt_exactSize {ε μ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hμ : 0 < μ) (h1 : 3 * μ ^ 2 ≤ 2 * ε)
    (h2 : √T ≤ Real.exp (((ε / μ - μ / 2) ^ 2 - μ ^ 2) / 2)) :
    deltaGauss ε μ < ENNReal.ofReal (Phi (μ / √T) - 1 / 2) := by
  have hT1 : (1 : ℝ) ≤ √T := by rw [Real.one_le_sqrt]; exact_mod_cast hT
  have hε : 0 < ε := by nlinarith [pow_pos hμ 2]
  have ha : μ ≤ ε / μ - μ / 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hμ]; nlinarith
  have ht : 0 < μ / √T := by positivity
  have h3 := mul_phi_lt ht
  refine (deltaGauss_le_mul_phi hε.le hμ (hμ.le.trans ha)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by
    linarith [mul_pos ht (phi_pos (μ / √T))])).2 (lt_of_le_of_lt ?_ h3))
  -- `√T φ(a) ≤ φ(μ) ≤ φ(μ/√T)`
  set a := ε / μ - μ / 2
  have h4 : phi μ ≤ phi (μ / √T) := by
    refine phi_le_of_abs ?_
    rw [abs_of_pos ht, abs_of_pos hμ]
    exact div_le_self hμ.le hT1
  have h5 : √T * phi a ≤ phi μ := by
    calc √T * phi a ≤ Real.exp ((a ^ 2 - μ ^ 2) / 2) * phi a := mul_le_mul_of_nonneg_right h2 (phi_pos a).le
      _ = phi μ := by
        rw [phi_eq, phi_eq, mul_left_comm, ← Real.exp_add]
        congr 2; ring
  have hs : 0 < √(T : ℝ) := by linarith
  calc μ * phi a = μ / √T * (√T * phi a) := by field_simp
    _ ≤ μ / √T * phi (μ / √T) := by gcongr; exact h5.trans h4

/-- The case of one release: the condition is `3 μ² ≤ 2 ε`. -/
theorem deltaGauss_lt_one_release {ε μ : ℝ} (hμ : 0 < μ) (h1 : 3 * μ ^ 2 ≤ 2 * ε) :
    deltaGauss ε μ < ENNReal.ofReal (Phi μ - 1 / 2) := by
  have ha : μ ≤ ε / μ - μ / 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hμ]; nlinarith
  have h := deltaGauss_lt_exactSize (T := 1) le_rfl hμ h1 (by
    rw [Nat.cast_one, Real.sqrt_one]
    exact Real.one_le_exp (by nlinarith))
  rwa [Nat.cast_one, Real.sqrt_one, div_one] at h

/-- **The printed calibration fails for the released histogram: a condition for each `ε` and each number `T` of releases.** `μ` is the
parameter of the printed calibration, so `δ = δ_Gauss(ε; μ)` and the noise is `√T/μ`. Under the two conditions of
`deltaGauss_lt_exactSize`, the truncated histogram is not `(ε', δ)`-DP for any real `ε'`, for each map of the records to at least two
candidates. -/
theorem exactSize_printed_fails {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) [Nontrivial ι] [Nonempty X]
    (vote : X → ι) {ε μ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hμ : 0 < μ) (h1 : 3 * μ ^ 2 ≤ 2 * ε)
    (h2 : √T ≤ Real.exp (((ε / μ - μ / 2) ^ 2 - μ ^ 2) / 2)) (ε' : ℝ) :
    ¬ DP AddRemoveAdj (Curve.approx ε' (deltaGauss ε μ)) (exactSizeRelease fill vote (√T / μ)) := by
  intro h
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h3 := delta_ge_of_dp hfill (by positivity) h
  rw [one_div_div] at h3
  exact absurd (deltaGauss_lt_exactSize hT hμ h1 h2) (not_lt.2 h3)

/-- **One release, each `ε > 0`.** If `3 μ² ≤ 2 ε`, the printed noise `1/μ` for the target `(ε, δ_Gauss(ε; μ))` is not sufficient for the
truncated histogram. (At `ε = 1` this contains each target `δ` up to `δ_Gauss(1; √(2/3))`, about `0.0678`; this number is numerical.) -/
theorem exactSize_printed_fails_one {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) [Nontrivial ι] [Nonempty X]
    (vote : X → ι) {ε μ : ℝ} (hμ : 0 < μ) (h1 : 3 * μ ^ 2 ≤ 2 * ε) (ε' : ℝ) :
    ¬ DP AddRemoveAdj (Curve.approx ε' (deltaGauss ε μ)) (exactSizeRelease fill vote (1 / μ)) := by
  intro h
  have h3 := delta_ge_of_dp hfill (by positivity) h
  rw [one_div_one_div] at h3
  exact absurd (deltaGauss_lt_one_release hμ h1) (not_lt.2 h3)

/-- **Each `ε > 0`, each `T ≥ 1`, each small `δ`.** There is a `δ₀ > 0` such that for each target `δ ≤ δ₀` the printed noise for
`(ε, δ)` and `T` releases does not give one truncated histogram the guarantee `(ε', δ)`, for any real `ε'`. The value is
`δ₀ = δ_Gauss(ε; min 1 (ε/(√T + 1)))`. -/
theorem exactSize_printed_fails_small_delta {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) [Nontrivial ι]
    [Nonempty X] (vote : X → ι) {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T) {δ σ : ℝ}
    (hδ : ENNReal.ofReal δ ≤ deltaGauss ε (min 1 (ε / (√T + 1)))) (hσ : PrintedNoise ε δ T σ) (ε' : ℝ) :
    ¬ DP AddRemoveAdj (Curve.approx ε' (ENNReal.ofReal δ)) (exactSizeRelease fill vote σ) := by
  obtain ⟨μ, hμ, he, rfl⟩ := hσ
  have hT1 : (1 : ℝ) ≤ √T := by rw [Real.one_le_sqrt]; exact_mod_cast hT
  have hle : μ ≤ min 1 (ε / (√T + 1)) := by
    by_contra hcon
    exact absurd (deltaGauss_strictMono ε (by positivity) (not_le.1 hcon)) (by rw [he]; exact not_lt.2 hδ)
  have hm1 : μ ≤ 1 := hle.trans (min_le_left _ _)
  have hm2 : μ * (√T + 1) ≤ ε := by
    have := hle.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have ha : √T + 1 / 2 ≤ ε / μ - μ / 2 := by
    have : √T + 1 ≤ ε / μ := by rw [le_div_iff₀ hμ]; linarith
    linarith
  rw [← he]
  refine exactSize_printed_fails hfill vote hT hμ (by nlinarith) (le_trans ?_ (Real.add_one_le_exp _)) ε'
  nlinarith [mul_self_le_mul_self (show (0 : ℝ) ≤ √T + 1 / 2 by linarith) ha]

/-- The Gaussian profile is positive for `μ > 0`. So the value `δ₀` of `exactSize_printed_fails_small_delta` is positive. -/
theorem deltaGauss_pos {ε μ : ℝ} (hμ : 0 < μ) : 0 < deltaGauss ε μ :=
  (zero_le).trans_lt (deltaGauss_strictMono ε (half_pos hμ) (half_lt_self hμ))

/-! ### The numbers at `ε = 1` and `δ = 10⁻⁵` -/

/-- **One release at `(1, 10⁻⁵)`: the truncated histogram needs `δ' > 1/10`**, for each real `ε'` and for at least two candidates. -/
theorem printed_one_delta_gt {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) [Nontrivial ι] [Nonempty X]
    {vote : X → ι} {σ : ℝ} (hσ : PrintedNoise 1 (1 / 100000) 1 σ) {ε' : ℝ} {δ' : ℝ≥0∞}
    (h : DP AddRemoveAdj (Curve.approx ε' δ') (exactSizeRelease fill vote σ)) : ENNReal.ofReal (1 / 10) < δ' := by
  have hpos := hσ.pos le_rfl
  obtain ⟨μ, hμ, he, rfl⟩ := hσ
  have h1 := (calibration_bounds hμ he).1
  refine lt_of_lt_of_le ?_ (delta_ge_of_dp hfill hpos h)
  rw [one_div_div, Nat.cast_one, Real.sqrt_one, div_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  have h2 := mul_phi_lt (t := 0.265) (by norm_num)
  have h3 := le_phi 0.265 (by norm_num)
  have h4 := Phi_strictMono h1
  nlinarith

/-- **Sixteen releases at `(1, 10⁻⁵)`: one truncated histogram needs `δ' > 0.026`**, for each real `ε'` and for at least two
candidates. -/
theorem printed_sixteen_delta_gt {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) [Nontrivial ι] [Nonempty X]
    {vote : X → ι} {σ : ℝ} (hσ : PrintedNoise 1 (1 / 100000) 16 σ) {ε' : ℝ} {δ' : ℝ≥0∞}
    (h : DP AddRemoveAdj (Curve.approx ε' δ') (exactSizeRelease fill vote σ)) : ENNReal.ofReal 0.026 < δ' := by
  have hpos := hσ.pos (by norm_num)
  refine lt_of_lt_of_le ?_ (delta_ge_of_dp hfill hpos h)
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  have h1 : (10 : ℝ) / 151 ≤ 1 / σ := by
    rw [div_le_div_iff₀ (by norm_num) hpos]; linarith [(printedNoise_sixteen_bounds hσ).2]
  linarith [half_bound_151, Phi_strictMono.monotone h1]

/-- **Sixteen releases at `(1, 10⁻⁵)`, three candidates: one truncated histogram needs `δ' > 0.027`**, for each real `ε'`. The data
sets have `N` and `N + 1` equal records, for example `N = 5000`. -/
theorem printed_sixteen_three_delta_gt {fill : (Fin 3 → ℝ) → Fin 3 → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) [Nonempty X]
    {vote : X → Fin 3} {σ : ℝ} (hσ : PrintedNoise 1 (1 / 100000) 16 σ) {ε' : ℝ} {δ' : ℝ≥0∞}
    (h : DP AddRemoveAdj (Curve.approx ε' δ') (exactSizeRelease fill vote σ)) : ENNReal.ofReal 0.027 < δ' := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hf : Measurable fill := by rcases hfill with rfl | rfl <;> fun_prop
  have hpos := hσ.pos (by norm_num)
  exact (exactSizeRelease_three_leakEvent_gt hf vote x₀ hpos (printedNoise_sixteen_bounds hσ).2.le (le_refl 5000)).trans_le
    (leakEvent_le_of_dp hfill hpos h 5000 x₀)

/-- **The guarantee `(1, 10⁻⁵)` fails for one truncated histogram at the printed noise for sixteen releases** (add/remove adjacency, exact
size as threshold). The theorem of the paper is about the final centres; this statement is about the released histogram. -/
theorem printed_sixteen_fails {fill : (ι → ℝ) → ι → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) [Nontrivial ι] [Nonempty X]
    (vote : X → ι) {σ : ℝ} (hσ : PrintedNoise 1 (1 / 100000) 16 σ) :
    ¬ DP AddRemoveAdj (Curve.approx 1 (ENNReal.ofReal (1 / 100000))) (exactSizeRelease fill vote σ) := fun h =>
  absurd (printed_sixteen_delta_gt hfill hσ h) (not_lt.2 (ENNReal.ofReal_le_ofReal (by norm_num)))

/-! ### A small example with elementary numbers -/

private lemma deltaGauss_fifth_le : deltaGauss 1 (1 / 5) ≤ ENNReal.ofReal (1 / 100000) := by
  rw [deltaGauss_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Phi_neg_le_mills (x := 49 / 10) (by norm_num)
  have h2 : phi (49 / 10) ≤ 0.39895 * (0.0024788 * 0.0024788) := by
    rw [phi_eq]
    have h3 : Real.exp (-(49 / 10) ^ 2 / 2) ≤ Real.exp (-6) * Real.exp (-6) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)
    have h4 := kappa_bounds.2
    have h5 := exp_neg_six.1
    calc _ ≤ 0.39895 * (Real.exp (-6) * Real.exp (-6)) := by gcongr
      _ ≤ _ := by gcongr
  have h6 := mul_pos (Real.exp_pos 1) (Phi_pos (-(1 / (1 / 5) + 1 / 5 / 2)))
  have h7 : (1 / (1 / 5) - 1 / 5 / 2 : ℝ) = 49 / 10 := by norm_num
  rw [h7]
  have h8 := phi_pos (49 / 10)
  norm_num at h1 h2 ⊢
  norm_num at h6
  nlinarith

/-- **The small example: noise `5`, two candidates, one record against two records.**
(1) The noisy histogram without truncation is `(1, 10⁻⁵)`-DP. (2) With each fixed public threshold it is `(1, 10⁻⁵)`-DP. (3) With the
exact size as threshold, the event has a probability larger than `2/25` for one record and the probability `0` for two records. So
each `(ε', δ')` guarantee needs `δ' > 2/25`. -/
theorem small_example {fill : (Fin 2 → ℝ) → Fin 2 → ℝ} (hfill : fill = id ∨ fill = fun _ => 0) (vote : X → Fin 2) (x₀ : X) :
    DP AddRemoveAdj (Curve.approx 1 (ENNReal.ofReal (1 / 100000))) (noisyHist vote 5) ∧
    (∀ H, DP AddRemoveAdj (Curve.approx 1 (ENNReal.ofReal (1 / 100000))) (truncRelease fill vote 5 H)) ∧
    ENNReal.ofReal (2 / 25) < exactSizeRelease fill vote 5 {x₀} (leakEvent (Fin 2) 1) ∧
    exactSizeRelease fill vote 5 {x₀, x₀} (leakEvent (Fin 2) 1) = 0 ∧
    ∀ ε' δ', DP AddRemoveAdj (Curve.approx ε' δ') (exactSizeRelease fill vote 5) → ENNReal.ofReal (2 / 25) < δ' := by
  have hf : Measurable fill := by rcases hfill with rfl | rfl <;> fun_prop
  have hcurve : Curve.gdp (1 / 5) ≤ Curve.approx 1 (ENNReal.ofReal (1 / 100000)) :=
    (Curve.gdp_le_approx (by norm_num) zero_le_one).trans (Curve.approx_mono le_rfl deltaGauss_fifth_le)
  have h3 : ENNReal.ofReal (2 / 25) < exactSizeRelease fill vote 5 (Multiset.replicate 1 x₀) (leakEvent (Fin 2) (1 : ℕ)) := by
    rw [exactSizeRelease_two_leakEvent hfill vote x₀ (by norm_num) 1, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
    have e1 := mul_phi_lt (t := 1 / 5) (by norm_num)
    have e2 := mul_phi_lt (t := 2 / 5) (by norm_num)
    have e3 := le_phi (1 / 5) (by norm_num)
    have e4 := le_phi (2 / 5) (by norm_num)
    have e5 : (((1 : ℕ) : ℝ) + 1) / 5 = 2 / 5 := by norm_num
    have e6 : ((1 : ℕ) : ℝ) / 5 = 1 / 5 := by norm_num
    rw [e5, e6]
    have e7 : (0.578 : ℝ) ≤ Phi (1 / 5) := by norm_num at *; linarith
    have e8 : (0.1467 : ℝ) ≤ Phi (2 / 5) - 1 / 2 := by norm_num at *; linarith
    nlinarith
  refine ⟨((noisyHist_gdp (voteCounts_sens_addRemove vote) (by norm_num)).mono hcurve),
    fun H => (truncRelease_public_gdp hf vote (by norm_num) H).mono hcurve, by simpa using h3, ?_, fun ε' δ' h => ?_⟩
  · have := truncRelease_leakEvent_eq_zero hfill vote (σ := 5) (by norm_num) (N := 1) (H := 2) (by norm_num) (by norm_num) {x₀, x₀}
    simpa [exactSizeRelease] using this
  · exact h3.trans_le (leakEvent_le_of_dp hfill (by norm_num) h 1 x₀)

end Fails

/-! ### A class of adaptive loops with a truncated noisy histogram in each iteration -/

section Loop

variable {X : Type*} {Ω : Type u} [MeasurableSpace Ω]

/-- **A model of one iteration of a loop as in Algorithm 1**, as a function of a public state `ω : Ω` (for example the current
population, the centres, the earlier outputs). The number `m` of candidates is prescribed: it does not depend on the state. The voting
rule comes from the state. The iteration releases the truncated noisy histogram. Then `next` makes the new state from the old state and
this histogram. `next` is an arbitrary Markov kernel without access to the private data. The weighted clustering step and the generation of
the variations are not defined in this file; `next` can stand for such steps. The rule of Algorithm 1 for a population size that depends
on the state is not modelled. The threshold `thr` can depend on the data set: the printed rule is `thr D ω = card D`. -/
structure Iteration (X : Type*) (Ω : Type u) [MeasurableSpace Ω] where
  /-- The number of candidates. -/
  m : ℕ
  /-- The candidate that a record votes for, from the public state. -/
  vote : Ω → X → Fin m
  /-- The threshold of the truncation. -/
  thr : Multiset X → Ω → ℝ
  /-- The completion for the event that no prefix crosses the threshold. -/
  fill : (Fin m → ℝ) → Fin m → ℝ
  /-- The new state from the old state and the released histogram. -/
  next : Kernel (Ω × (Fin m → ℝ)) Ω
  [markov_next : IsMarkovKernel next]
  measurable_vote : ∀ x, Measurable fun ω => vote ω x
  measurable_thr : ∀ D, Measurable (thr D)
  measurable_fill : Measurable fill

attribute [instance] Iteration.markov_next

/-- The state together with the truncated noisy histogram, as a function of the state and the noise. -/
noncomputable def Iteration.step (r : Iteration X Ω) (D : Multiset X) (p : Ω × EuclideanSpace ℝ (Fin r.m)) :
    Ω × (Fin r.m → ℝ) :=
  (p.1, truncate r.fill (r.thr D p.1) (WithLp.ofLp (voteCounts (r.vote p.1) D + p.2)))

theorem Iteration.measurable_step (r : Iteration X Ω) (D : Multiset X) : Measurable (r.step D) := by
  have h1 : Measurable fun ω => fun i => voteCounts (r.vote ω) D i := by
    refine measurable_pi_iff.2 fun i => ?_
    induction D using Multiset.induction_on with
    | empty => simp [voteCounts_apply]
    | cons x D ih =>
      simp only [voteCounts_cons, PiLp.add_apply, PiLp.single_apply]
      have h2 : {ω | i = r.vote ω x} = (fun ω => r.vote ω x) ⁻¹' {i} := by ext ω; simp [eq_comm]
      exact ih.add (Measurable.ite (h2 ▸ r.measurable_vote x (measurableSet_singleton i)) measurable_const measurable_const)
  refine measurable_fst.prodMk ((measurable_truncate r.measurable_fill).comp (((r.measurable_thr D).comp measurable_fst).prodMk ?_))
  refine measurable_pi_iff.2 fun i => ?_
  exact ((measurable_pi_apply i).comp (h1.comp measurable_fst)).add (by fun_prop)

/-- The Markov kernel of one iteration with the noise `σ` on the data set `D`. `Iteration.kernel_apply` gives its value. -/
noncomputable def Iteration.kernel (r : Iteration X Ω) (σ : ℝ) (D : Multiset X) : Kernel Ω Ω :=
  r.next ∘ₖ ((Kernel.id ×ₖ Kernel.const Ω (isoGaussian (EuclideanSpace ℝ (Fin r.m)) σ)).map (r.step D))

instance (r : Iteration X Ω) (σ : ℝ) (D : Multiset X) : IsMarkovKernel (r.kernel σ D) := by
  have := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const Ω (isoGaussian (EuclideanSpace ℝ (Fin r.m)) σ)) (r.measurable_step D)
  unfold Iteration.kernel
  infer_instance

/-- **The law of one iteration from the state `ω`**: draw the truncated noisy histogram `y`, then draw the new state from
`next (ω, y)`. -/
theorem Iteration.kernel_apply (r : Iteration X Ω) (σ : ℝ) (D : Multiset X) (ω : Ω) :
    r.kernel σ D ω = (truncRelease r.fill (r.vote ω) σ (r.thr D ω) D).bind fun y => r.next (ω, y) := by
  have h1 : Measurable fun y : EuclideanSpace ℝ (Fin r.m) => truncate r.fill (r.thr D ω) (WithLp.ofLp y) :=
    measurable_truncate_ofLp r.measurable_fill _
  have h2 : Measurable fun y : Fin r.m → ℝ => (ω, y) := measurable_prodMk_left
  rw [Iteration.kernel, Kernel.comp_apply, Kernel.map_apply _ (r.measurable_step D), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (r.measurable_step D) measurable_prodMk_left, truncRelease, noisyHist,
    Measure.map_map h1 (measurable_const_add _)]
  have h3 : Measurable fun y => r.next (ω, y) := r.next.measurable.comp h2
  rw [Measure.bind, Measure.bind, Measure.map_map r.next.measurable ((r.measurable_step D).comp measurable_prodMk_left),
    Measure.map_map h3 (h1.comp (measurable_const_add _))]
  rfl

/-- **The loop**: start from the law `init D` of the state and run a list of iterations, all with the noise `σ`. The result is the law
of the last state. A state can keep the earlier outputs, so the result can be a full transcript. -/
noncomputable def runLoop (init : Multiset X → Measure Ω) (σ : ℝ) (l : List (Iteration X Ω)) (D : Multiset X) : Measure Ω :=
  runStages (init D) (l.map fun r => r.kernel σ D)

/-- One iteration with a public threshold: the parameter `Δ/σ` of the raw histogram from each state. -/
theorem Iteration.kernel_gdp {Adj : Multiset X → Multiset X → Prop} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hs : ∀ (m : ℕ) (v : X → Fin m), Sens Adj Δ (voteCounts v)) {σ : ℝ} (hσ : 0 < σ) (r : Iteration X Ω) {D D' : Multiset X}
    (hD : Adj D D') (hthr : r.thr D = r.thr D') (ω : Ω) :
    Indist (Curve.gdp (Δ / σ)) (r.kernel σ D ω) (r.kernel σ D' ω) := by
  rw [Iteration.kernel_apply, Iteration.kernel_apply, hthr]
  have h1 : Indist (Curve.gdp (Δ / σ)) (truncRelease r.fill (r.vote ω) σ (r.thr D' ω) D) (truncRelease r.fill (r.vote ω) σ (r.thr D' ω) D') :=
    (noisyHist_gdp (hs r.m (r.vote ω)) hσ hD).map (measurable_truncate_ofLp r.measurable_fill _)
  have h2 := (gdp_composes (Δ / σ) 0).bind (κ := r.next.comap (fun y => (ω, y)) measurable_prodMk_left)
    (η := r.next.comap (fun y => (ω, y)) measurable_prodMk_left) h1 fun y => by
      rw [Curve.gdp_zero]; exact Indist.refl _
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)] at h2
  exact h2

/-- **The repaired loop.** Let `Δ` be a bound for the sensitivity of each vote histogram for the adjacency relation `Adj`. Let the threshold
of each iteration have the same value on adjacent data sets, and let the initial state be `μ₀`-GDP. Then the loop with `T` adaptive
iterations is `√(μ₀² + T (Δ/σ)²)`-GDP. -/
theorem runLoop_gdp {Adj : Multiset X → Multiset X → Prop} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hs : ∀ (m : ℕ) (v : X → Fin m), Sens Adj Δ (voteCounts v)) {σ : ℝ} (hσ : 0 < σ) {init : Multiset X → Measure Ω}
    [∀ D, IsProbabilityMeasure (init D)] {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (h0 : DP Adj (Curve.gdp μ₀) init) (l : List (Iteration X Ω))
    (hthr : ∀ r ∈ l, ∀ D D', Adj D D' → r.thr D = r.thr D') :
    DP Adj (Curve.gdp √(μ₀ ^ 2 + l.length * (Δ / σ) ^ 2)) (runLoop init σ l) := by
  intro D D' hD
  suffices h : ∀ (l : List (Iteration X Ω)), (∀ r ∈ l, r.thr D = r.thr D') → ∀ (μ₀ : ℝ), 0 ≤ μ₀ → ∀ (P Q : Measure Ω)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q], Indist (Curve.gdp μ₀) P Q →
      Indist (Curve.gdp √(μ₀ ^ 2 + l.length * (Δ / σ) ^ 2)) (runStages P (l.map fun r => r.kernel σ D))
        (runStages Q (l.map fun r => r.kernel σ D')) from
    h l (fun r hr => hthr r hr D D' hD) μ₀ hμ₀ (init D) (init D') (h0 hD)
  intro l
  induction l with
  | nil =>
    intro _ μ₀ hμ₀ P Q _ _ hPQ
    simpa [Real.sqrt_sq hμ₀] using hPQ
  | cons r rs ih =>
    intro hthr μ₀ hμ₀ P Q _ _ hPQ
    have h1 := (gdp_composes μ₀ (Δ / σ)).bind hPQ fun ω => r.kernel_gdp hΔ hs hσ hD (hthr r List.mem_cons_self) ω
    have h2 := ih (fun r' hr' => hthr r' (List.mem_cons_of_mem r hr')) _ (Real.sqrt_nonneg _) _ _ h1
    rw [Real.sq_sqrt (by positivity)] at h2
    have h3 : μ₀ ^ 2 + (Δ / σ) ^ 2 + rs.length * (Δ / σ) ^ 2 = μ₀ ^ 2 + (r :: rs).length * (Δ / σ) ^ 2 := by
      rw [List.length_cons]; push_cast; ring
    rw [h3] at h2
    exact h2

/-- The parameter of the loop at a calibrated noise `σ = Δ √T / μ` is `μ`. -/
private lemma calibrated_param {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) {T : ℕ} (hT : 1 ≤ T) :
    √((0 : ℝ) ^ 2 + T * (Δ / (Δ * √T / μ)) ^ 2) = μ := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h : (0 : ℝ) ^ 2 + T * (Δ / (Δ * √T / μ)) ^ 2 = μ ^ 2 := by
    rw [div_div_eq_mul_div, mul_div_mul_left _ _ hΔ.ne', div_pow, Real.sq_sqrt hT0.le]
    field_simp; ring
  rw [h, Real.sqrt_sq hμ.le]

private lemma dp_const {Adj : Multiset X → Multiset X → Prop} (P : Measure Ω) : DP Adj (Curve.gdp 0) fun _ => P := by
  intro D D' _
  rw [Curve.gdp_zero]; exact Indist.refl P

/-- **Repair A: the printed calibration with a public threshold, for the formalized class of loops.** Let the law of the initial state be
independent of the private data, and let the threshold of each iteration be a function of the public state only. Then the loop with
`T ≥ 1` iterations and the printed noise is `(ε, δ)`-DP for add/remove adjacency. The output is the last state. If the state keeps the
centres and the released histograms, the guarantee covers them. -/
theorem runLoop_public_dp {ε δ : ℝ} (hε : 0 ≤ ε) {σ : ℝ} (P : Measure Ω) [IsProbabilityMeasure P] (l : List (Iteration X Ω))
    (hl : 1 ≤ l.length) (hthr : ∀ r ∈ l, ∃ H : Ω → ℝ, ∀ D, r.thr D = H) (hσ : PrintedNoise ε δ l.length σ) :
    DP AddRemoveAdj (Curve.approx ε (ENNReal.ofReal δ)) (runLoop (fun _ => P) σ l) := by
  have hpos := hσ.pos hl
  obtain ⟨μ, hμ, he, rfl⟩ := hσ
  have h1 := runLoop_gdp zero_le_one (fun m v => voteCounts_sens_addRemove v) hpos le_rfl (dp_const P) l
    (fun r hr D D' _ => by obtain ⟨H, hH⟩ := hthr r hr; rw [hH, hH])
  have h2 := calibrated_param one_pos hμ hl
  rw [one_mul] at h2
  rw [h2] at h1
  rw [← he]
  exact h1.approx_of_gdp hμ hε

/-- **Repair with a noisy number.** Before the loop, release the number of records with independent noise `N(0, σ₀²)` and keep the noisy
number `ω.1` in the state. Each iteration can use a threshold that is a function of the state, for example this noisy number. The
loop is `√(1/σ₀² + T/σ²)`-GDP for add/remove adjacency. The release of the noisy number has a privacy cost: the parameter is larger than
`√T/σ`, so a target guarantee needs a joint calibration of `σ₀` and `σ`. -/
theorem runLoop_noisySize_gdp {σ₀ : ℝ≥0} (hσ₀ : σ₀ ≠ 0) {σ : ℝ} (hσ : 0 < σ) (P : Measure Ω) [IsProbabilityMeasure P]
    (l : List (Iteration X (ℝ × Ω))) (hthr : ∀ r ∈ l, ∃ H : ℝ × Ω → ℝ, ∀ D, r.thr D = H) :
    DP AddRemoveAdj (Curve.gdp √((1 / σ₀) ^ 2 + l.length * (1 / σ) ^ 2))
      (runLoop (fun D => (gaussianReal (Multiset.card D) (σ₀ ^ 2)).prod P) σ l) := by
  refine runLoop_gdp zero_le_one (fun m v => voteCounts_sens_addRemove v) hσ (by positivity) ?_ l
    (fun r hr D D' _ => by obtain ⟨H, hH⟩ := hthr r hr; rw [hH, hH])
  intro D D' hD
  have hsens : |(Multiset.card D' : ℝ) - Multiset.card D| ≤ 1 := by
    rcases hD with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp
  have h1 : Indist (Curve.gdp (1 / σ₀)) (gaussianReal (Multiset.card D) (σ₀ ^ 2)) (gaussianReal (Multiset.card D') (σ₀ ^ 2)) := by
    have h2 := (((gaussianReal_isGDPNoise σ₀ hσ₀).shift ((Multiset.card D' : ℝ) - Multiset.card D)).mono
      (Curve.gdp_mono (show ‖(Multiset.card D' : ℝ) - Multiset.card D‖ / σ₀ ≤ 1 / σ₀ by
        rw [Real.norm_eq_abs]; gcongr))).map (measurable_add_const (Multiset.card D : ℝ))
    rw [gaussianReal_map_add_const, gaussianReal_map_add_const, gaussianReal_map_add_const] at h2
    simpa using h2
  have h3 := (gdp_composes (1 / (σ₀ : ℝ)) 0).comp _ _ (Kernel.const ℝ P) (Kernel.const ℝ P) h1 fun y => by
    rw [Curve.gdp_zero]; exact Indist.refl _
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity), Measure.compProd_const, Measure.compProd_const] at h3
  exact h3

/-! ### The same loop with the exact size -/

/-- The iteration that releases the truncated histogram with the exact size as threshold, and puts it into the state. -/
noncomputable def recordIteration {m : ℕ} (vote : X → Fin m) {fill : (Fin m → ℝ) → Fin m → ℝ} (hf : Measurable fill) :
    Iteration X (Fin m → ℝ) where
  m := m
  vote _ := vote
  thr D _ := Multiset.card D
  fill := fill
  next := Kernel.deterministic Prod.snd measurable_snd
  measurable_vote _ := measurable_const
  measurable_thr _ := measurable_const
  measurable_fill := hf

/-- The iteration with the same histogram query and the exact size as threshold that keeps the old state. -/
noncomputable def idleIteration {m : ℕ} (vote : X → Fin m) {fill : (Fin m → ℝ) → Fin m → ℝ} (hf : Measurable fill) :
    Iteration X (Fin m → ℝ) where
  m := m
  vote _ := vote
  thr D _ := Multiset.card D
  fill := fill
  next := Kernel.deterministic Prod.fst measurable_fst
  measurable_vote _ := measurable_const
  measurable_thr _ := measurable_const
  measurable_fill := hf

theorem recordIteration_kernel {m : ℕ} (vote : X → Fin m) {fill : (Fin m → ℝ) → Fin m → ℝ} (hf : Measurable fill) (σ : ℝ)
    (D : Multiset X) (ω : Fin m → ℝ) : (recordIteration vote hf).kernel σ D ω = exactSizeRelease fill vote σ D := by
  rw [Iteration.kernel_apply]
  change (exactSizeRelease fill vote σ D).bind (fun y => Kernel.deterministic Prod.snd measurable_snd (ω, y)) = _
  simp only [Kernel.deterministic_apply]
  exact Measure.bind_dirac

theorem idleIteration_kernel {m : ℕ} (vote : X → Fin m) {fill : (Fin m → ℝ) → Fin m → ℝ} (hf : Measurable fill) (σ : ℝ)
    (D : Multiset X) (ω : Fin m → ℝ) : (idleIteration vote hf).kernel σ D ω = Measure.dirac ω := by
  rw [Iteration.kernel_apply]
  change (exactSizeRelease fill vote σ D).bind (fun y => Kernel.deterministic Prod.fst measurable_fst (ω, y)) = _
  simp only [Kernel.deterministic_apply]
  have : IsProbabilityMeasure (exactSizeRelease fill vote σ D) := by unfold exactSizeRelease; infer_instance
  rw [Measure.bind_const, measure_univ, one_smul]

/-- A loop with `T = n + 1` iterations, all with the exact size as threshold. Its last state is one truncated histogram. -/
theorem runLoop_record {m : ℕ} (vote : X → Fin m) {fill : (Fin m → ℝ) → Fin m → ℝ} (hf : Measurable fill) (σ : ℝ) (n : ℕ)
    (P : Measure (Fin m → ℝ)) [IsProbabilityMeasure P] :
    runLoop (fun _ => P) σ (recordIteration vote hf :: List.replicate n (idleIteration vote hf)) = exactSizeRelease fill vote σ := by
  funext D
  have h1 : ∀ (n : ℕ) (Q : Measure (Fin m → ℝ)),
      runStages Q ((List.replicate n (idleIteration vote hf)).map fun r => r.kernel σ D) = Q := by
    intro n
    induction n with
    | zero => intro Q; rfl
    | succ n ih =>
      intro Q
      rw [List.replicate_succ, List.map_cons, runStages_cons, ih]
      have : ⇑((idleIteration vote hf).kernel σ D) = Measure.dirac := funext fun ω => idleIteration_kernel vote hf σ D ω
      rw [this, Measure.bind_dirac]
  rw [runLoop, List.map_cons, runStages_cons, h1]
  have h2 : ⇑((recordIteration vote hf).kernel σ D) = fun _ => exactSizeRelease fill vote σ D :=
    funext fun ω => recordIteration_kernel vote hf σ D ω
  rw [h2, Measure.bind_const, measure_univ, one_smul]

/-- **A loop with the exact size as threshold that does not have the guarantee `(1, 10⁻⁵)`.** For each map `vote` of the records to at least
two candidates, sixteen iterations and the printed noise for `(1, 10⁻⁵)`: the loop that stores the first truncated histogram and keeps it
for the other fifteen iterations is not `(1, 10⁻⁵)`-DP for add/remove adjacency. The last state of this loop is a truncated histogram, not
a centre. -/
theorem runLoop_record_fails [Nonempty X] {m : ℕ} (hm : 2 ≤ m) (vote : X → Fin m) {fill : (Fin m → ℝ) → Fin m → ℝ}
    (hf : Measurable fill) (hfill : fill = id ∨ fill = fun _ => 0) {σ : ℝ} (hσ : PrintedNoise 1 (1 / 100000) 16 σ)
    (P : Measure (Fin m → ℝ)) [IsProbabilityMeasure P] :
    ¬ DP AddRemoveAdj (Curve.approx 1 (ENNReal.ofReal (1 / 100000)))
      (runLoop (fun _ => P) σ (recordIteration vote hf :: List.replicate 15 (idleIteration vote hf))) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  rw [runLoop_record vote hf]
  exact printed_sixteen_fails hfill vote hσ

/-- **The same statement as an existence statement.** There is a loop with sixteen iterations such that each iteration truncates with the
exact number of records, each other step has no access to the private data, and the last state is not `(1, 10⁻⁵)`-DP at the printed
noise. For the same number of iterations and the same noise, each loop of the formalized class with public thresholds and an initial law
that does not depend on the private data is `(1, 10⁻⁵)`-DP (`runLoop_public_dp`). The last state of the example is a truncated histogram,
not a centre. -/
theorem runLoop_exactSize_fails [Nonempty X] {σ : ℝ} (hσ : PrintedNoise 1 (1 / 100000) 16 σ) :
    ∃ (l : List (Iteration X (Fin 2 → ℝ))) (P : Measure (Fin 2 → ℝ)), l.length = 16 ∧ IsProbabilityMeasure P ∧
      (∀ r ∈ l, ∀ D ω, r.thr D ω = Multiset.card D) ∧
      ¬ DP AddRemoveAdj (Curve.approx 1 (ENNReal.ofReal (1 / 100000))) (runLoop (fun _ => P) σ l) := by
  let vote : X → Fin 2 := fun _ => 0
  have hf : Measurable (id : (Fin 2 → ℝ) → Fin 2 → ℝ) := measurable_id
  refine ⟨recordIteration vote hf :: List.replicate 15 (idleIteration vote hf), Measure.dirac 0, by simp, inferInstance, ?_,
    runLoop_record_fails le_rfl vote hf (Or.inl rfl) hσ _⟩
  intro r hr D ω
  rcases List.mem_cons.1 hr with rfl | hr
  · rfl
  · rw [List.eq_of_mem_replicate hr]; rfl

end Loop

/-! ### Replacement adjacency with a public size -/

section Replacement

variable {X ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Replacement adjacency: the data sets differ in the value of one record. They have the same size. -/
def ReplaceAdj (D D' : Multiset X) : Prop := ∃ x x' R, D = x ::ₘ R ∧ D' = x' ::ₘ R

omit [Fintype ι] [LinearOrder ι] in
theorem ReplaceAdj.card_eq {D D' : Multiset X} (h : ReplaceAdj D D') : Multiset.card D = Multiset.card D' := by
  obtain ⟨x, x', R, rfl, rfl⟩ := h
  rw [Multiset.card_cons, Multiset.card_cons]

/-- The distance of the histograms after one record moves to a different candidate is `√2`. -/
theorem dist_voteCounts_replace (vote : X → ι) {x x' : X} (h : vote x ≠ vote x') (R : Multiset X) :
    dist (voteCounts vote (x ::ₘ R)) (voteCounts vote (x' ::ₘ R)) = √2 := by
  rw [voteCounts_cons, voteCounts_cons, dist_add_left, dist_eq_norm]
  have h1 := norm_sub_sq_real (EuclideanSpace.single (vote x) (1 : ℝ)) (EuclideanSpace.single (vote x') (1 : ℝ))
  rw [EuclideanSpace.inner_single_left, PiLp.norm_single, PiLp.norm_single, PiLp.single_apply, ite_eq_right h] at h1
  refine (Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).2 ?_ |>.symm
  rw [h1]; norm_num

/-- The `ℓ²` sensitivity of the vote histogram for replacement adjacency is at most `√2`. -/
theorem voteCounts_sens_replace (vote : X → ι) : Sens ReplaceAdj √2 (voteCounts vote) := by
  rintro _ _ ⟨x, x', R, rfl, rfl⟩
  by_cases h : vote x = vote x'
  · rw [voteCounts_cons, voteCounts_cons, h, dist_self]; positivity
  · exact (dist_voteCounts_replace vote h R).le

/-- **The exact GDP parameter of the raw histogram for replacement adjacency.** If two records can vote for different candidates, the noisy
histogram is `μ`-GDP if and only if `μ ≥ √2/σ`. So the parameter `1/σ` of the printed sensitivity `1` is not valid here. -/
theorem noisyHist_replace_gdp_iff (vote : X → ι) (hv : ∃ x x', vote x ≠ vote x') {σ : ℝ} (hσ : 0 < σ) {μ : ℝ} :
    DP ReplaceAdj (Curve.gdp μ) (noisyHist vote σ) ↔ √2 / σ ≤ μ := by
  rw [noisyHist_eq_mech vote hσ]
  obtain ⟨x, x', h⟩ := hv
  exact gaussian_mechanism_gdp_iff hσ (by positivity) (voteCounts_sens_replace vote)
    ⟨_, _, ⟨x, x', 0, rfl, rfl⟩, dist_voteCounts_replace vote h 0⟩

/-- **Repair B: public size and replacement adjacency, for the formalized class of loops.** Keep the exact number of records as the
threshold (it is equal on adjacent data sets) and use the noise `√2 σ`, where `σ` is the printed noise. Let the law of the initial state
be independent of the private data. Then the loop with `T ≥ 1` iterations is `(ε, δ)`-DP for replacement adjacency. -/
theorem runLoop_replace_dp {Ω : Type u} [MeasurableSpace Ω] {ε δ : ℝ} (hε : 0 ≤ ε) {σ : ℝ} (P : Measure Ω) [IsProbabilityMeasure P]
    (l : List (Iteration X Ω)) (hl : 1 ≤ l.length) (hthr : ∀ r ∈ l, ∀ D ω, r.thr D ω = Multiset.card D)
    (hσ : PrintedNoise ε δ l.length σ) :
    DP ReplaceAdj (Curve.approx ε (ENNReal.ofReal δ)) (runLoop (fun _ => P) (√2 * σ) l) := by
  have hpos := hσ.pos hl
  obtain ⟨μ, hμ, he, rfl⟩ := hσ
  have h1 := runLoop_gdp (Real.sqrt_nonneg 2) (fun m v => voteCounts_sens_replace v)
    (show 0 < √2 * (√l.length / μ) by positivity) le_rfl (dp_const P) l
    (fun r hr D D' h => by funext ω; rw [hthr r hr, hthr r hr, h.card_eq])
  have h2 := calibrated_param (show 0 < √(2 : ℝ) by positivity) hμ hl
  rw [mul_div_assoc] at h2
  rw [h2] at h1
  rw [← he]
  exact h1.approx_of_gdp hμ hε

end Replacement

end ExactSize

end DPLean
