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
- (2) A formula for a general threshold (some errors allowed). Verdict: the formula and the upper bound are correct; the attainment proof of the scouting note had one gap, which the reviewer repaired. This claim was proved later in a file of its own: theorem 15.11 (`DPLean/Auditing/JointAuditThreshold.lean`), with a pure hospital guarantee. Audit of that file: `reviews/opus_scan13_lean_audit_p29_jointthreshold.md`.
- (3) The comparison with the two single tests. Verdict: correct; follows easily from (1).
- (4) The numbers. Verdict: all rebuilt.
- (5) Statements on copies of a record and on guesses that disagree. Verdict: correct as stated; not used in the final text.
  Final text: theorem 15.4 (`DPLean/Auditing/JointPatientHospitalAudit.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p23_jointaudit.md`.

## 5. Binary teacher votes with Gaussian noise (`reviews/opus_scan13_binvote_check.md`)

- (A) The expression printed as equation (2) in Section 3.2 of arXiv 2605.26802v1 is below the true Rényi divergence of the released label at `k = 8`, `σ = 1`. Verdict: correct for these parameters and the stated reading; not found elsewhere; follows easily, because the expression has the form of a bound for pure-DP mechanisms.
- (B) For one query the converted charge is below 3 while `ε = 3` needs a larger `δ`. Verdict: correct.
- (C) A statement on the release of the exact data-dependent charge. Verdict: correct under two conditions; the danger is known. It is not in the Lean file; the final text says that the publication of the charge is outside the proofs.
- (D) A statement on a theorem of another preprint. Verdict: the arithmetic is correct but the reading is not fair. Not used; this repository makes no statement about it.
- (E) The reviewer's own addition: the failure also occurs at a tied vote for all large `σ` and each order from 7. Verdict: derived and checked numerically. The Lean file proves it for every real order above `2π`.
  Final text: theorem 15.5 (`DPLean/Selection/BinaryTeacherVote.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p22_binvote.md`.

## 6. A federated merge of low-rank updates by projection (`reviews/opus_scan13_fedgsa_check.md`)

- (1a) For the projected merge after one full-batch step, the supremum of the profile is the Gaussian profile at `√(Σ k_i²)/σ`. Verdict: correct as a supremum over data and public sizes, for all positive public weights; not found as stated; the upper bound follows easily. The reviewer also argues that the value is not attained for `K ≥ 2`; this argument is not in Lean and was not audited, and the final text makes no statement about attainment.
- (1b) The arithmetic mean has the parameter `Σ k_i/(σ√K)`. Verdict: correct; known, and the library has a more general form.
- (1c) The projected merge costs strictly more exactly when the counts differ. Verdict: correct for the worst case at equal noise and equal weights. The audit of the Lean file adds that the comparison does not hold for weights proportional to the counts; the final text says so.
- (2) The inequality printed in Theorem 1, equation (18), of arXiv 2608.03267v1 fails under the stated reading. Verdict: correct for that reading (one universal constant, noise on the sum, final factors observed), with `K` large; not shown for the other readings; partly known.
  Final text: theorem 15.6 (`DPLean/Sampling/ProjectedAdapterMerge.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p24_fedgsa.md`.

## 7. A one-run audit with a fixed number of included patients (`reviews/opus_scan13_fixedaudit_check.md`)

- (1) The exact maximum of the success probability for a uniform subset of fixed size, exchange adjacency, fixed `r` and `v`. Verdict: correct and exact; for `δ = 0` the tilt is the ordinary noncentral hypergeometric law; the general formula was not found.
- (2) The attaining mechanism. Verdict: correct.
- (3) A design rule "include about half of the candidates". Verdict: correct only for perfect guesses with `r = h` as the criterion. The final text gives it only as a numerical remark in the Lean file.
- (4) A design rule on the number of records for each candidate. Verdict: the arithmetic is correct but it is misleading as advice. Not used as advice in the final text.
- (5) "A printed theorem needs independent secrets." Verdict: correct, and it is the printed hypothesis; it is not an error of that paper. The final text says so.
- The reviewer's own numerical finding: the bound for independent secrets, used with the add/remove parameter, can be exceeded in a design of fixed size when few patients are named. The Lean file proves this for two patients; the larger examples are numerical.
  Final text: theorem 15.7 (`DPLean/Auditing/FixedCountAudit.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p26_fixedaudit.md`.

## 8. Centred scores from pairwise comparisons (`reviews/opus_scan13_centred_check.md`)

- (A) For a fixed public schedule, the release of the centred scores is pure `ε`-DP iff `B/l ≤ ε`, with `B` the balanced cut. Verdict: correct and exact, for every schedule, every positive penalty, both parities and repeated pairs; partly known; the graph formula was not found.
- (B) For the ranking alone, `B/l` is the least bound that holds for all public backgrounds. Verdict: correct as a supremum over schedules with repeated pairs. The reviewer adds four facts that the scouting note lacked: for a fixed finite schedule the ranking costs strictly less; the supremum needs repeated pairs; most units gain nothing; the saving factor is below 2. The final text and the Lean file contain all four.
  Final text: theorem 15.8 (`DPLean/PostTraining/CentredComparisonScores.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p27_centred.md`.

## 9. A hidden direction in one step of zeroth-order private training (`reviews/opus_scan13_hiddendir_check.md`)

- (1) The hidden and the public profile are equal iff `|k/2 − εσ²/k| ≤ m`. Verdict: correct and exact for one step, one Gaussian direction, any dimension, zero replacement, when the clipped coefficients may depend on the direction (they are finite differences). For coefficients that are constants the claim is false: then hiding is always strictly better. The Lean file states the first form and says so.
- (2) Strictness outside the interval. Verdict: correct; the reviewer gives a second proof.
- (3) A direction that is uniform on a sphere, or a Rademacher direction, gives no gain at all. Verdict: correct. Not in the Lean file and not in the final text.
- Prior art: the threshold was not found; the general question is a printed open question with a positive answer for several steps; the sufficient half follows easily.
  Final text: theorem 15.9 (`DPLean/Noise/HiddenGaussianDirection.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p25_hiddendir.md`.

## 10. Successive token-budget batches with a minimum row length (`reviews/opus_scan13_minlen_check.md`)

- (1) A two-branch recursion is the exact, attained L2 sensitivity for all integers `1 ≤ ℓ ≤ L ≤ W`, `T ≥ 1`. Verdict: correct (checked by hand and by search). Not in Lean; the final text names it only as a checked formula.
- (2) The example with 38.6% less noise. Verdict: the number is correct, the case is not typical, and the comparison is with the library's own bound.
- (3) It changes the practical advice. Verdict: no.
- The reviewer's short case (every batch has the same number of rows) is the only part that was proved.
  Final text: theorem 15.10 (`DPLean/DataPipeline/EqualFloorBatches.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p28_minlen.md`.

## 11. A record-level and a patient-level guarantee in one audit (`reviews/opus_scan13_recpatient_check.md`)

- (1) The exact ceiling is the optimum of a linear program in histogram variables. Verdict: correct. Not in the Lean file as a general statement.
- (2) Two patients with two records: the joint ceiling is below both single ceilings exactly when `2E − 1 < H < E²`, for `1 ≤ E ≤ 3`. Verdict: correct; the reviewer extended it to all `E ≥ 1` (upper end `min(E², 4E − 3)`).
- (3) Six patients: the three exact fractions. Verdict: correct; a simpler bound suffices for the 5% statement.
- (4) Proposition B.8 of arXiv 2605.21938v1 is not contradicted. Verdict: correct.
- The reviewer's own cut bound `h^{n−1}·c_k(E)` for all `n` and `k`, and the criterion `H ≤ L_k`. The one-patient constant is known; the note had missed that.
  Final text: theorem 15.12 (`DPLean/Auditing/RecordPatientAudit.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p30_recpatient.md`.

## 12. Fixed quotas in several hospitals, and a random half (`reviews/opus_scan13_strata_check.md`)

- (a) The product ceiling for several hospitals with fixed quotas, `δ = 0`, all guesses correct. Verdict: correct; partly known (a graph-distance argument); for one hospital it is the fixed-count theorem. Set aside as a file of its own.
- (b) The numbers of the scouting note. Verdict: reproduced.
- (c) The placement of the guesses can change a 5% decision. Verdict: true; the reviewer gives an example.
- (d) A printed remark about a random half and a pair design. Verdict: the arithmetic is correct; the reading and its limits are in the report, and the final text uses the reviewer's wording.
- The reviewer's own additions: the value `δ + (1 − δ)/∏ Z_j` for full recovery with `δ > 0`, a conditioning correction, and a matching drawn after training.
  Final text: theorem 15.13 (`DPLean/Auditing/RandomHalfAudit.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p31_halfsplit.md`.

## 13. The joint audit under two Gaussian guarantees, and monotone error laws (`reviews/opus_scan13_jointgdp_check.md`)

- (1) A finite rule and a root rule for the joint ceiling under two trade-off guarantees. Verdict: correct as computed; the root rule has numerical support only. Not in Lean.
- (2) The numbers of the scouting note. Verdict: reproduced.
- (3) A calculation restricted to error laws that are monotone in the number of errors can be invalid. Verdict: true; the cause is a group-level guarantee with slack, and one such guarantee is enough. The reviewer gives exact rational examples.
- (4) The library's bound for an approximate hospital guarantee needs its hypothesis `r = n`. Verdict: true; the same formula fails for `r < n`.
- (5) A ceiling for an auditor who reports on some runs only. Verdict: correct; it follows easily by conditioning.
- The audit of the Lean file corrected one point of the reviewer's report: guessing every patient does not remove the problem (an exact example with `n = r = 4`). This example was put into Lean afterwards (`full_witness`, `full_monotone_bound`, `full_monotone_attained`); audit of the extension: `reviews/opus_scan13_lean_audit_p34_fullguess.md`.
  Final text: theorem 15.14 (`DPLean/Auditing/MonotoneLawObstruction.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p32_monotone.md`.

## 14. A general symmetrisation theorem and two planning rules (`reviews/opus_scan13_orbitplan_check.md`)

- (A) One finite audit theorem: averaging over a group of symmetries reduces the ceiling over all channels to a finite program in orbit variables. Verdict: correct; the method is known and the formulation is partly known; it gives the finite program only, not the closed forms. Set aside.
- (C1) A calibration rule for the joint patient and hospital ceiling with perfect guesses (40 against 62 candidates). Verdict: the numbers are correct; the planning message is misleading. Set aside.
- (C2) The fixed-count design needs fewer candidates than pairs (23 against 124). Verdict: correct for exchange claims only; for add/remove claims the order reverses (62 fair bits against 96 candidates after conversion). The reviewer proposes two comparison inequalities and a statement for all priors.
  Final text: theorem 15.15 (`DPLean/Auditing/AuditDesignComparison.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p33_designs.md`; the audit added the theorem `split_ge_bits`.

## 15. One release for several possible retrained models (`reviews/opus_scan13_unlearn_checkpoint_check.md`)

- (S2) When data sets give the same observations to a removal procedure but different retrained models, one release must be close to each retraining law. For an interval of unit-variance Gaussian retraining laws the least slack has a closed form, with an explicit least density. Verdict: correct under `e ≥ a²`; this condition cannot be dropped (an example at `e = 5`, `a = 2.5`).
- (S3) Choosing which withdrawal to process after a noisy release. Verdict: correct; low priority. Not used.
- The reviewer added a simpler and stronger fact for deterministic retraining: for `N` point-mass targets the slack is at least `1 − 1/N`, and at least 1 for infinitely many, which covers the source's own example; the printed bound of the source stays valid and is weaker.
  Final text: theorem 15.16 (`DPLean/Unlearning/AmbiguousTarget.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p35_ambiguous.md`; the audit added three theorems for the concrete pair `e = 3`, `a = 1`.

## 16. A second moment bound for importance sampling with correlated noise (`reviews/opus_scan13_secondmoment_check.md`)

- (1) `E Y² ≤ B·δ` for the importance-sampling estimate of the privacy profile of a Gaussian mixture. Verdict: known; the source uses it.
- (2) `E Y² ≤ B·(c·δ + d)` with a term from the pair sum of the modes. Verdict: correct; not found; the gain exists for few noise bands; no gain on the source's realistic experiment with 256 bands.
- (3) A certificate without sampling for one setting, in both directions. Verdict: correct; follows easily. The reviewer recommends the abstract bound without sampling as the more useful result; the numerical certificate is not in Lean.
- The headline sample counts of the note are reproduced, but the test at its threshold would reject; they are not used.
  Final text: theorem 15.17 (`DPLean/Correlated/MixtureSecondMoment.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p36_secondmoment.md`.

## 17. Adaptive release noise and reused checkpoints for withdrawals (`reviews/opus_scan13_unlearn_adaptive_check.md`)

- (S1) With residual bounds only, adaptive Gaussian release noise with a cap `V` on the conditional variance needs `V ≥ R/μ²` (`R` the sum of the squared radii), and independent noise attains it. Verdict: correct in both directions; the exact statement was not found and follows easily from the fixed-covariance result of the source; it is an easy case of the printed question; importance medium at most. The reviewer gives a shorter proof and a formulation without transcript kernels.
- (S4) The slack for a request that is selected from a reused checkpoint. Verdict: correct; small; not recommended. Not used.
  Final text: theorem 15.18 (`DPLean/Unlearning/AdaptiveReleaseNoise.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p37_adaptnoise.md`.

## 18. The cost of selecting positions in a private masked decoder (`reviews/opus_scan13_maskselect_check.md`)

- (S2) An exact worst-case formula for the Rényi divergence of one joint draw of `k` of `m` positions, at every order above one. Verdict: correct, and the proof is complete; the case that the source uses (`k = 2`, order two) is already in the library; the general case was not found; importance small to medium. The exact formula is not in Lean.
- The reviewer added a shorter bound with the factor `min(k, m−k)` and a pointwise constant with its sharpness. Verdict of the reviewer on these: they follow easily; the shorter bound is the most useful form. These two are the Lean file.
- (S3) Strict concavity of one function for a Gaussian mixture. Verdict: correct in the tests; low importance. Not used.
- (S4) Which of two testing curves gives the smaller power bound. Verdict: correct in the tests; follows easily; low importance. Not used.
  Final text: theorem 15.19 (`DPLean/Prediction/SubsetSelectionOrderTwo.lean`). Audit of the Lean file: `reviews/opus_scan13_lean_audit_p38_kselect.md`. The session that wrote the proofs stopped before it wrote the module text; the coordinator wrote that text, and the audit corrected seven places in it.
