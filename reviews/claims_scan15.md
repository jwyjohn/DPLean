# Claims that the reviewers checked before the Lean proofs of round 15 (30 December 2026)

> Note for this repository: this is a short list of the claims that the independent reviewers (Claude Opus 5.6) checked before the Lean proofs of round 15. The claims came from searches by a different model (gpt-6.3-astra). The full arguments were in scouting notes that are not in this repository. The list is kept so that a reader can follow the reports `reviews/opus_scan13_*_check.md` of this round (the file names keep the prefix of round 13). It grows as results are added. The final text of each result is in section 3.17 of `README.md`.

## 1. Two adaptive Gaussian comparisons on one validation set (`reviews/opus_scan13_duels_check.md`)

- (A) One round: the pairs of winner probabilities are `(Φ(x + a), Φ(x + a'))` with a lead `|x| ≤ (N − k)/(√2·z)` and patient parts `|a|, |a'| ≤ k/(√2·z)`; the extreme pairs are enough. Verdict: correct; follows easily.
- (B) The adaptive profile is a maximum over the first lead of a sum of two one-round values. Verdict: correct; the recursion is known, the Gaussian formula was not found and follows easily.
- (C) At ε = 0 the adaptive value is strictly above the fixed value, for all `0 < k < N` and `z > 0`. Verdict: correct; the phenomenon is known for two rounds of bounded-range mechanisms (arXiv 1909.13830); this case was not found.
- (D) The two values are equal for `ε ≥ log(p(−C)/q(−C))`. Verdict: correct; this threshold is not the smallest one.
- (E) No single strategy with one pair of data sets attains the profile at every ε. Verdict: correct with this meaning of "pair"; an abstract dominating pair exists.
  Final text: theorem 15.1 (`DPLean/Selection/TwoAdaptiveDuels.lean`; the review proposes the shorter file name `TwoDuels.lean`, which was not used). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p19_duels.md`.
