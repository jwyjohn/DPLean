# Claims given to the reviewer for the four checks of 24 December 2026 (second set)

> Note for this repository: these are the lists of claims that were given to the reviewer on 24 December 2026, before the Lean proofs. The full arguments were in scouting notes that are not in this repository. The lists are kept so that the four reviews `reviews/codex_scan6_*_check.md` can be read. The final document is `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`; the theorem names are given after each list. Several claims of the notes were corrected or rejected by the reviewer; the final document follows the reviews, not these lists.

## 1. One-run audit (`reviews/codex_scan6_audit_check.md`)

One-run privacy audit; U users with k fair secret bits each; E = e^eps; W is the number of correct guesses.

- Part A: the approximate-DP analysis of arXiv 2305.08846 (Theorem 5.2, Corollary 5.4, Proposition 5.7 in the note's numbering), as printed with "for all v", fails for small v. The note's example: two canaries, two guesses, e^eps = 3, delta = 1/20, v = 1; an explicit (eps, delta)-DP mechanism with probability 61/64 of at least one correct guess, against a printed bound of 19/20. The reviewer was asked to read the exact statement, to check the mechanism for every event, to evaluate the printed bound, to find the range where it can fail, and to search for earlier notes of this.
- Part B: a closed bound for the number of users with at least t correct bits under (eps, delta); one user, the exact slope at delta = 0; U = k = 2, piecewise-linear formulas in delta.
- Part C: k = 2, every U, v >= U + 2: the exact maximal tail is the tail of U independent users; one bit for each user, the two-sided tail in closed form with an optimum that is not a product; the number of users with at least t correct bits; the exponential rate of the recursion.
- Part D: the mean on a K x L grid (the hospital guarantee lowers the maximum iff b < a^K; the tie case); closed forms for "all correct" and "at least one correct" on grids and on the 2 x 2 x 2 box with three budgets; 2 x L tails (the hospital guarantee is useless iff the two-user problem has an optimal threshold different from ceil(v/2)); closed forms for the 2 x 3 grid and the 2 x 2 x 2 box.

Names in the final document: Part A is theorem L7; Part B, result 2, is theorem L8; Part C, results 1 and 2, are theorems L9 and L10; Part D gives theorems L11 to L14. The other claims are not in Lean.

## 2. Truncated decoding and the vector discrete Gaussian (`reviews/codex_scan6_decode_check.md`)

Softmax sampling from scores in [0, a] with each score changed by at most b; E = e^b; delta is the worst-case hockey-stick value for one token.

- T1: nucleus sampling with target mass pi above the failure threshold E/(1 + E): a closed form for delta(eps), with a constant value for large eps; an upper bound for every vocabulary size, sharp for large vocabularies if a >= 2b; as b tends to 0, delta tends to (1 - pi)/pi.
- T2: min-p sampling: complete failure iff min(a, b) > ln(1/p_min); in the middle range and for large eps, delta = X/(1 + X) with X = (V - 1) p_min e^(2b).
- T3 to T6: a support that depends on the scores has a finite pure-DP parameter only if it is constant; top-k with V/2 < k < V; truncation to a public support with a public prior; delta for large eps equals the largest lost mass.
- Vector discrete Gaussian, 1: for an integer l2 sensitivity Delta and large sigma the worst integer vector is one coordinate that changes by Delta, so the tight GDP parameter is the scalar mu(Delta); for small sigma another vector is worse; the constant Delta mu* is never attained for Delta > 1.
- Vector discrete Gaussian, 2: a lower bound mu(D)^2 >= ||D||^2/sigma^2 + 8 #odd(D) log(theta_0/theta_(1/2)).
- Vector discrete Gaussian, 3 to 6: a transfer to a scalar central window with an exponentially small error; the all-ones vector; the reduction to a scalar product; n clients.

Names in the final document: T1 is theorem H11; T2 is theorem H12 (the reviewer corrected parts of the note); the vector claims 1 and 2 give theorems G8 and G9. The other claims are not in Lean.

## 3. Private prediction (`reviews/codex_scan6_pred_check.md`)

- Claim 1: PMixED (arXiv 2403.15638), Theorem 5.1, in the case without subsampling. The mechanism puts each model's distribution into a Renyi ball of one order around the public distribution and averages the results. The note says that a ball at one order gives no finite bound between two averages that differ in one model, and gives a rational example. The reviewer was asked to read the exact statement and its assumptions, to rebuild the example in exact arithmetic, to say whether the default configuration with subsampling is affected, and to search for earlier notes of this.
- Claim 1b: DP-Fusion (arXiv 2507.04531), Theorem 4: the same step.
- Claim 2 (a repair): a bound on the density ratio to the public distribution; one three-point pair is the worst case.
- Claims 3 to 5: the Renyi divergence of softmax in the box for a finite vocabulary; products of one pair; uniform mixing.

Names in the final document: claim 1 is theorem P1 (with the reviewer's shorter rational certificate and its two-order repair); claim 1b is theorem P2 (in the reviewer's reading: the deletion model). Claims 2 to 5 are not in Lean.

## 4. Two-level sampling (`reviews/codex_scan6_sampling_check.md`)

Two-level sampling for DP-SGD: each hospital with probability h, then each patient of a sampled hospital with probability u; Gaussian noise; flat sampling is Poisson sampling of patients at the rate hu.

- Result 1 (the hospital is the privacy unit, K >= 2 patients, one step): at eps = 0 two-level sampling has the strictly smaller delta; the calibrated noise is smaller iff 0 < delta < 1 - (1 - hu)^K; exactly one crossing eps* > 0; two-level sampling is worse at each Renyi order above 1.
- Result 2 (the patient is the privacy unit): equal to flat sampling at eps = 0; for eps > 0 the exact supremum over the hospital sizes is h delta_u(eps).
- Result 3: "all gradients in one direction" is not the worst case when the other patients of the hospital are sampled together (a numeric example with an angle).
- Results 4 and 5: a limit for small rates; 0/1 selection.
- A remark about Theorem 2 of arXiv 2509.25906 (the neighbours differ in one sample, and the proof removes a client): the reviewer was asked to read the theorem and its proof, and not to call it false without a counterexample.
- A second note with three more candidates about other recent papers.

Names in the final document: result 1 is theorem S1; result 2 is theorem S2; result 3 became theorem S3 (the reviewer found a one-dimensional example against Theorem 4.1 of arXiv 2205.01556); the remark became theorem S4 (the two examples are the reviewer's). The other claims are not in Lean and are not used.
