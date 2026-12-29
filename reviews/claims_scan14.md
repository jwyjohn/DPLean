# Claims that the reviewers checked in the eight checks of 29 December 2026 (round 14)

> Note for this repository: this is a short list of the claims that the independent reviewers (Claude Opus 5.6) checked before the Lean proofs of round 14. The claims came from three searches by a different model (gpt-6.3-astra) and from two small points that the same model raised in its audit of round 11. The full arguments were in scouting notes that are not in this repository. The list is kept so that a reader can follow the eight reports `reviews/opus_scan13_*_check.md` of this round (the file names keep the prefix of round 13). It was written by the coordinator from the verdict tables of the reports. Claims that are not in the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md` were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid.

## 1. Gaussian winner when one unit changes every score (`reviews/opus_scan13_panel_check.md`)

- (a) A panel of `N` rows with scores in `[0, 1]`, `K` candidates, independent Gaussian noise on each mean, release of the winner only, one patient replaces `k` rows: an exact formula for the privacy profile as a maximum over two-group configurations. Verdict: correct; the reviewer derived it again; not found in this form.
- (b) The variant without a score range: each score changes by at most `Δ`. Verdict: correct; it is the limit of (a). A two-level example is in arXiv 2605.29388, Appendix B.
- (c) The numerical values of the examples. Verdict: reproduced.
- (d) No printed statement of arXiv 2608.26324v1 is contradicted.
  Final document: theorem D1 (`DPLean/Selection/GaussianWinnerAllScores.lean`).

## 2. Scores from pairwise comparisons with Laplace perturbation (`reviews/opus_scan13_leaderboard_check.md`)

- (a) With a public schedule, the release has the privacy curves of a Laplace vector shifted by the change of the labels. Verdict: correct; a known technique.
- (b) The exact profile is a maximum over total orders. Verdict: correct; partly known.
- (c) The pure parameter is twice the maximum cut of the unit's comparison graph, divided by the noise scale. Verdict: correct; elementary; not found in this form.
- (d) The best order can change with `ε`. Verdict: correct; the smallest example has four models. Not in Lean.
- (e) The source paper (arXiv 2611.13485v1) is not contradicted: its Proposition 1 uses another adjacency.
  Final document: theorem D2 (`DPLean/PostTraining/ComparisonGraphLaplace.lean`).

## 3. A per-record privacy filter for retrieval with noisy votes (`reviews/opus_scan13_filter_check.md`)

- (a) A two-query example for Algorithm 1 of arXiv 2511.04332v1 under one stated reading: the second moment of the two answers is `49/9`, the allowed value is `7/3`. Verdict: correct. What fails is the sentence after Theorem 1, not Theorem 1. The mechanism of the failure is known (arXiv 2008.11193v4).
- (b) The largest divergence over `T` queries is `T·log(7/3)` in this example family. Verdict: correct; follows easily from composition.
- (c) The reviewer's addition: the reading "each record is used once" fails in the same way.
  Final document: theorem D3 (`DPLean/Prediction/IndividualFilterRetrieval.lean`).

## 4. Two small additions (`reviews/opus_scan13_small_check.md`)

- (A) Two formulas for a token-weighted load-balancing term. Verdict: correct; a remark. Not made into a theorem: only a safe bound was added to the docstring of `DPLean/Noise/LoadBalanceRelease.lean` (by hand, not in Lean).
- (B) The least pure parameter of the repaired speculative decoder when the observer sees the rejected draft token and the vocabulary has at least four tokens. Verdict: correct; a small exact answer.
  Final document: theorem D4 (an addition to `DPLean/Prediction/SpeculativeDecoding.lean`).

## 5. Successive token-budget batches (`reviews/opus_scan13_batches_check.md`)

- (a) Batch `i` gains at most `d(i−1)` records and loses at most `d(i)` when one record is inserted. Verdict: correct; not found.
- (b) One pair of lists attains all counts, so the sensitivity of the released sums is exactly `C·√(∑ (d(i−1) + d(i))²)`. Verdict: correct.
- (c) An insertion adds 0, 1 or 2 batches; 2 is possible exactly when `2(W − L + 1) ≤ W`. Verdict: correct; follows easily.
- (d) The example `W = 6`, `L = 3`, `T = 6`. Verdict: correct.
- (e) The scout's rating "importance high" was not accepted (medium to low).
  Final document: theorem D5 (`DPLean/DataPipeline/SuccessiveTokenBatches.lean`).

## 6. Frequency-based clipping at the level of the released update (`reviews/opus_scan13_graphmech_check.md`)

- (a) Corollary 4.1 and equation (3) of arXiv 2506.08347v3, under several readings of the sampling rates and of the divergence: the printed bound fails at explicit parameters (one update, order two, `K = 5`). Verdict: correct for the stated readings.
- (b) With the literal edge sampler of the cited algorithm the example needs `K = 10`; at `K = 5` no statement is made.
- (c) Theorem 4.2 of the source is conditional on a sensitivity bound and is not affected.
- (d) A number in an earlier report (`reviews/codex_r11r12_lean_audit_g2.md`, Section 2.8) is not a valid lower bound; that report now starts with a correction.
  Final document: theorem D6 (`DPLean/MultiAttribution/FrequencyClippingMechanism.lean`).

## 7. Patient sampling against note sampling before a capped projection (`reviews/opus_scan13_splitsum_check.md`)

- (a) The change of each coordinate is at most `C·min(m, D)`. Verdict: correct; known for `D` (source: arXiv 2611.38585v1, Theorem 6).
- (b) The exact curve is a `T`-fold scalar pair and the removal direction is the maximum. Verdict: correct; partly known.
- (c) Patient sampling is no larger at every `ε ≥ 0` exactly when its rate is at most the probability that the cap binds. Verdict: correct; not found.
- (d) Otherwise patient sampling is strictly larger for all large `ε`; one positive crossing for one step. Verdict: correct; not found.
- (e) The scout's rating "importance high" was not accepted (low to medium).
  Final document: theorem D7 (`DPLean/Sampling/CappedSamplerComparison.lean`).

## 8. Reward whitening with a positive stabiliser (`reviews/opus_scan13_stabwhite_check.md`)

- (a) The sensitivity of the update is `C/b` times the largest L1 change of the coefficients, for a public divisor and for the actual rollout count. Verdict: correct; follows easily.
- (b) Two reward levels in each block are enough. Verdict: correct by a hand proof; not in Lean.
- (c) The numerical examples. Verdict: reproduced, with a correction: two of the values were not maxima.
- (d) The reviewer's addition: a closed-form upper bound for every stabiliser `c ≥ 0` and both divisors.
  Final document: theorem D8 (an addition to `DPLean/PostTraining/WhiteningPatientUnit.lean`).
