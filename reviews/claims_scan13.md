# Claims that the reviewers checked in the five checks of 29 December 2026 (round 13)

> Note for this repository: this is a short list of the claims that the independent reviewers (Claude Opus 5.6) checked before the Lean proofs. The claims came from a search by a different model (gpt-6.3-astra). The full arguments were in scouting notes that are not in this repository. The list is kept so that the five reviews `reviews/opus_scan13_*_check.md` can be read. It was written after the reviews, from the verdict tables of the reviews. The final document is `docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md`; its theorem names (T1 to T10) differ from the claim names here. Claims that are not in the final document were not used, and this repository makes no statement about them.

## 1. User-level private mean with a concentration test (`reviews/opus_scan13_majority_check.md`)

- (a) For Theorem 3.2 of arXiv 2311.03797v1 (Algorithm 2), with the Laplace scales `4/ε` and `8/ε`, one query, one real number for each user and `γ = δ`: the privacy inequality as printed fails at explicit parameters that satisfy the printed user count. A necessary user count for this reading. The stronger condition of Proposition 3.6 of the same paper excludes the example.
  Final document: theorem T7 (`DPLean/Sampling/ConcentrationGateMean.lean`).
- (b) A claim about a second paper (a two-step training method that uses the same test). The reviewer found that it needs conventions that the paper does not fix. It was not used.

## 2. Lifetime privacy with a sampling rate from the private size (`reviews/opus_scan13_lifetime_check.md`)

- A criterion with a series: if a series of squared mean gaps divided by variances is finite, one finite budget covers all numbers of versions; if it is infinite, no budget does. An example with numbers.
  Final document: theorem T6 (`DPLean/Sampling/LifetimePrivateRates.lean`). The Lean file proves a weaker and more concrete statement than the criterion: a lower bound for one family of examples, the limit for the loader rule on one schedule, and a finite bound for the ratio rule. The full criterion is not in Lean. The reviewer replaced the example of the claim by a better one.

## 3. Whitening over a batch, and a fixed noisy reference (`reviews/opus_scan13_whitening_reference_check.md`)

- A1. Rewards with the values 0 and 1, whitening with the mean and the deviation of the whole batch, removal of all rollouts of one patient: an exact formula for the largest change of the coefficients.
- A2. Real rewards, no stabiliser: a formula for the least upper bound. The reviewer corrected one point (the bound is attained when one rollout is retained) and added an upper bound that is valid for every stabiliser.
  Final document: theorem T8 (`DPLean/PostTraining/WhiteningPatientUnit.lean`).
- B. A reference score with one Gaussian draw, challengers with fixed scores that are the same for both data sets: the exact privacy profile of the stopping time and of the winner.
  Final document: theorem T3 (`DPLean/Selection/FixedNoisyReference.lean`).

## 4. Noisy thresholded prefix counts with one patient in several accounts (`reviews/opus_scan13_prefix_check.md`)

- The account-level statement of the source paper was derived again and stands. The claim was an exact formula for a patient whose records are in several accounts. The reviewer confirmed the formula and judged that it follows easily. It was set aside: there is no Lean file for it, and it is not a theorem of the final document.

## 5. Two selected positions in a private diffusion decoder (`reviews/opus_scan13_diffuse_check.md`)

- For one draw of an unordered pair with product weights and a factor ratio of at most `exp t`: the Rényi divergence of order two is at most `2 log(1 + ((m−2)/(2(m−1)))(cosh t − 1))`, attained for even `m`; and the totals that follow for the parameters of arXiv 2612.33609v1. The reviewer confirmed the formula, removed the evenness condition from the upper bound, and judged the importance as low to medium. The bounds of that paper stay valid.
  Final document: theorem T10 (`DPLean/Prediction/PairSelectionOrderTwo.lean`).

## Theorems without a check report of this round

T1, T2 and T9 continue open questions of the round-12 document and a finding of the audit of round 12 by a different model. T4 and T5 come from candidates of round 12 (`reviews/opus_scan12_moe_check.md`; claims E2 and E3 of Section 3 of `reviews/claims_scan12.md`). Their Lean files have audit reports `reviews/opus_scan13_lean_audit_*.md`.
