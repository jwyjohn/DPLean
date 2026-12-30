# Claims that the reviewers checked before the Lean proofs of round 15 (30 December 2026)

> Note for this repository: this is a short list of the claims that the independent reviewers (Claude Opus 5.6) checked before the Lean proofs of round 15. The claims came from searches by a different model (gpt-6.3-astra). The full arguments were in scouting notes that are not in this repository. The list is kept so that a reader can follow the reports `reviews/opus_scan13_*_check.md` of this round (the file names keep the prefix of round 13). It grows as results are added. The final text of each result is in section 3.17 of `README.md`.

## 1. Two adaptive Gaussian comparisons on one validation set (`reviews/opus_scan13_duels_check.md`)

- (A) One round: the pairs of winner probabilities are `(Φ(x + a), Φ(x + a'))` with a lead `|x| ≤ (N − k)/(√2·z)` and patient parts `|a|, |a'| ≤ k/(√2·z)`; the extreme pairs are enough. Verdict: correct; follows easily.
- (B) The adaptive profile is a maximum over the first lead of a sum of two one-round values. Verdict: correct; the recursion is known, the Gaussian formula was not found and follows easily.
- (C) At ε = 0 the adaptive value is strictly above the fixed value, for all `0 < k < N` and `z > 0`. Verdict: correct; the phenomenon is known for two rounds of bounded-range mechanisms (arXiv 1909.13830); this case was not found.
- (D) The two values are equal for `ε ≥ log(p(−C)/q(−C))`. Verdict: correct; this threshold is not the smallest one.
- (E) No single strategy with one pair of data sets attains the profile at every ε. Verdict: correct with this meaning of "pair"; an abstract dominating pair exists.
  Final text: theorem 15.1 (`DPLean/Selection/TwoAdaptiveDuels.lean`; the review proposes the shorter file name `TwoDuels.lean`, which was not used). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p19_duels.md`.

## 2. A noisy top-m selection on a hidden batch of fixed size (`reviews/opus_scan13_topm_check.md`)

- (a) One round: the least pure parameter is `log E[R(J)]`, where `J` is the hypergeometric number of patient rows in the batch and `R(j)` is the largest ratio of set probabilities for `j` patient rows. Verdict: correct and exact for independent noise with a log-concave distribution function and survival function; with Cauchy noise the formula fails.
- (b) `T` rounds with fresh batches: `T·log E[R(J)]`. Verdict: correct; basic composition.
- (c) `T` rounds with one hidden batch: `log E[R(J)^T]`. Verdict: correct; follows easily.
- (d) Reuse costs strictly more for `T ≥ 2` when `J` is not constant. Verdict: correct; a known effect.
- (e) A sentence of the scouting note called the result a sharpening of a published method. Verdict: not correct; no paper that the reviewer found uses this variant, so the result does not test or sharpen anything in print. The final text does not make this claim.
  Final text: theorem 15.2 (`DPLean/Sampling/FixedBatchGroupPure.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p20_topm.md`.

## 3. The choice of the trained low-rank factor by a score with private curvature (`reviews/opus_scan13_aslora_check.md`)

- (a) Under the reading "noisy gradients, curvature of the private mini-batch, arg-max", the selection step of the method of arXiv 2605.05769v1 is not post-processing; a scalar two-round example gives a selection event with a large gap. Verdict: correct for this reading; the general fact is known.
- (b) An example with softmax selection and raw scores. Verdict: correct, but outside the analysed part of the source; not used.
- (c) The reviewer's corrected exact statement: with the score at the start of the round, the probability that the first factor is unchanged is `1/2` without the record and `0` with it when `η·k ≥ 2`. The reviewer notes that the printed formula of the source also fails without any selection at one parameter set of the scouting note, so a test "gap above δ" alone does not blame the selection; the final example does not use the printed formula.
- (d) Positive results of the reviewer: selection is free when the score uses only released noisy gradients and public curvature; an accounting rule for a clipped and noised curvature vector; the profile of releasing only the noisy choice.
  Final text: theorem 15.3 (`DPLean/Selection/PrivateCurvatureChoice.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p21_aslora.md`; it adds that the time at which the score is computed is a choice of the reading, and that the exact value of the example depends on it.

## 4. A joint patient and hospital audit in one run (`reviews/opus_scan13_jointaudit_check.md`)

- (1) The ceiling for the event that all `r` guesses are correct, as the root of one equation. Verdict: correct; for `δ = 0` known in essence, for `δ > 0` not found.
- (2) A formula for a general threshold (some errors allowed). Verdict: the formula and the upper bound are correct; the attainment proof of the scouting note had one gap, which the reviewer repaired. This claim is not in the Lean file; the final text says that the general threshold is not in Lean.
- (3) The comparison with the two single tests. Verdict: correct; follows easily from (1).
- (4) The numbers. Verdict: all rebuilt.
- (5) Statements on copies of a record and on guesses that disagree. Verdict: correct as stated; not used in the final text.
  Final text: theorem 15.4 (`DPLean/Auditing/JointPatientHospitalAudit.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p23_jointaudit.md`.
