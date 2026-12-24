# Claims given to the reviewer for the five checks of 24 December 2026 (third set)

> Note for this repository: these are the lists of claims that were given to the reviewer on 24 December 2026, before the Lean proofs. The full arguments were in scouting notes that are not in this repository. The lists are kept so that the five reviews `reviews/codex_scan8_infer_check.md`, `reviews/codex_scan8_train_check.md`, `reviews/codex_scan8_audit_check.md`, `reviews/codex_scan8_multi_check.md` and `reviews/codex_scan8_fresh_check.md` can be read. The final document is `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`; the theorem names are given after each list. Several claims of the notes were corrected or rejected by the reviewer; the final document follows the reviews, not these lists. A claim in a list is not a result of this repository.

For every claim, the reviewer was asked for a verdict on correctness, a verdict on prior art, and whether a value is attained or only a least upper bound. Where a note says that a published statement fails as printed, the reviewer was also asked to read the exact statement, its hypotheses and its proof; to test each possible reading; to rebuild the example in exact or 50-digit arithmetic; to find the step of the proof that does not go through; to give the smallest repair; to say which other statements stay valid; and to search for earlier reports. Below, this is called "the full check of a printed statement".

## 1. Private inference and decoding (`reviews/codex_scan8_infer_check.md`)

Part A is about ensembles, voting and retrieval at inference time.

- A1: DPS-MOZO (arXiv 2501.19287v1), Theorem B.3: a token sampled from the normalised product of n mixed laws is (alpha, 4 beta alpha)-RDP. The note says that the bound fails as printed: a rational example with 100 tokens, n = 4 and alpha = 2 has D_2 about 0.142 against a printed value of 0.034. The note also says that no other constant in place of 4 works for all vocabularies, and it proposes a repair with a supremum over weights of D_infinity. The reviewer was asked for the full check of a printed statement.
- A2: DPVoteRAG (arXiv 2412.04697, newest version), Theorem 2: the LimitedDomain step is (eps, delta)-DP when one vote moves. The note says that the guarantee fails with Gumbel noise of scale 1/eps, which is the scale in the public code; the paper does not print the scale. Its example has eps = 2, a claimed delta of 1e-5 and a true value of 0.367. The note found no failure with scale 2/eps, and it gives 2 eps as the supremum of the pure part without the null output. The reviewer was asked for the full check, and to separate what the code does from what the paper states.
- A3: the release of the top-k keywords with a propose-test-release step, when one patient has r retrieved documents. The note says that the test threshold must be exactly 2r, and that the printed value 2 covers r = 1 only. The reviewer was asked to check the threshold.
- A4: DP-KSA (arXiv 2602.14374v1), Theorems A.11 and A.12, with the printed Gumbel scale 2/eps. The note says that both fail as printed, that scale 4/eps repairs A.11, and that the cause is probably a misprint. The reviewer was asked for the full check.
- A5: softmax sampling from the sum of n clipped logit vectors, as a corollary of an earlier theorem of this library on softmax in a box.
- A6: arXiv 2509.13625v4, Theorem 1, at very large eps. The note has only a suspicion and no example.

Part B is about softmax sampling from scores in [0, a] with each score changed by at most b. Notation: E = e^b; lambda = (V - k)/k; D = 1 + (E^2 - 1) lambda; Lambda is the largest lost mass (the constant value of delta for one token at large eps). The reviewer was asked to test each formula on small vocabularies with independent scripts.

- K1: top-k with V/2 < k < V and a >= 2b, for every eps >= 0. The note gives delta(eps) = (E - e^(eps/2))^2/(E^2 - 1) + lambda e^eps up to eps_0 = max(0, 2 ln(E/D)), and then the constant lambda E^2/D. It says that this is an upper bound for all V and k, that it is attained for eps >= eps_0, and that below eps_0 it is only a limit for large k. It also gives a condition, k <= V(E + 1)/(E + 2), for a constant delta.
- K2: T adaptive tokens with truncation. The note says that the worst-case delta is exactly 1 - (1 - Lambda)^T for eps >= T eps_0 (for min-p: eps >= T boxEps), and that this value is a lower bound for all eps >= 0. Its example: 100 tokens at pi = 0.95 give at least 0.9955. The reviewer was asked to check the model (adaptive tokens, truncation of the private scores in each step) and whether the value is attained.
- K3: plain softmax, two adaptive draws. The note gives a formula in two ranges of eps, for |eps| <= b and for b <= eps <= 4b, and says that it is exact if the optimal odds can be reached in the box and an upper bound otherwise. The reviewer was asked to compare it with arXiv 1909.13830, arXiv 1905.04273 and a Zenodo record of 12 December 2026 (number 25136479).
- K4: the note says that a dominating pair inside the box exists iff V = 2 and a = b.
- K5: Gumbel top-k selection with one released item. The note has numeric results only.
- K6: min-p below boxEps. The note says that a finite maximum gives the curve, with numeric support only.

Names in the final document: A1 is theorem P3; A2 is theorem H17; A3 is theorem H18; K1 is theorem H13; K2 is theorem H14; K5 is theorem H16; K6 is theorem H15. Claims A4, A5, A6, K3 and K4 are not in Lean.

## 2. User-level training and integer noise (`reviews/codex_scan8_train_check.md`)

Part A is about user-level private training.

- U1: Uldp-FL (arXiv 2308.12210, newest version; PVLDB 2024), Theorem 3, the baseline ULDP-NAIVE. The note says that one user moves a clipped silo update by 2C and not by C, so that the exact worst Gaussian-DP parameter over T rounds is 2 sqrt(T)/sigma, where the printed proof uses sqrt(T)/sigma. Its example: T = 100, sigma = 10, delta = 1e-5, a printed eps of 4.728 and an exact delta of 0.0428 at that eps. The note says that the formula is valid with sigma/2, that Theorem 5 (ULDP-AVG) stays valid for zero-out neighbours with a public number of users, and that the 2C effect itself is known (arXiv 2303.00654). The reviewer was asked for the full check of a printed statement.
- U2: a fixed compute budget: a user has K records and each record is sampled at rate m/K. The note says that, as K goes to infinity, the (eps, delta) curve converges to the curve of a Poisson-count mixture of Gaussians (error at most T m^2/K in the remove direction), and that every Renyi divergence of order alpha > 1 diverges.
- U3: the same budget, one step, K + 1 records against K records. The note says that K + 1 records are better at eps = 0, that the curves then cross exactly once, and that K + 1 records are worse after that. The step at eps = 0 was unproved in the note for K >= 2.
- U4: a conjecture: at eps = 0, moving two sampling rates of one user towards each other lowers the total variation distance.
- U5: one record inside a user-level run. The note says that the exact pair is (+1, -1) at rate q, and that it is strictly worse than the pair for the whole user.

Part B is about sums with integer-valued noise.

- I1: cpSGD (arXiv 1805.10559v1 and the NeurIPS 2018 version), Theorem 1 (the binomial mechanism), read with no upper limit on eps, as printed. The note says that the bound fails as printed for three parameter sets with d = 1, s = 1, p = 1/2: N = 8000, shift 1000, delta = 0.1 (printed eps 62.08, true delta above 0.95); N = 480, shift 60, delta = 0.5 (true delta 0.522); N = 4e8, shift 20000, delta = 1e-5 (printed eps 9.72, true delta 1.82e-5). The note found no failure for eps <= 1. The reviewer was asked for the full check.
- I2: the discrete Gaussian modulo M with a unit shift. The note gives the total variation as p0 - ph, where p0 and ph are the wrapped masses at 0 and at floor(M/2), and the Gaussian-DP parameter 2 Phi^(-1)((1 + p0 - ph)/2) for even M, with a similar form for odd M. The upper bound was unproved in the note.
- I3: integer l2 sensitivity 2. The note says that a coordinate axis is the worst direction for every sigma in dimensions 2 and 3, and that in dimension 4 and above only (2) or (1,1,1,1) can be the worst.
- I4: the sum of n >= 2 independent discrete Gaussians. The note says that its Gaussian-DP parameter for a unit shift is strictly above that of one discrete Gaussian with parameter sqrt(n) sigma, for every sigma.
- I5: the note says that the central cell is exact for this sum when sigma >= c sqrt(1 + log n). It had only a plan for a proof.
- I6: Theorem 1 of arXiv 2102.06387, read without a lower limit on sigma/gamma. The note has one example, in one reading. The reviewer was asked for the full check.

Names in the final document: U1 is theorem S9; U2 is theorem S10; U3 is theorem S11; I1 is theorem G14; I3 is theorem G10; I4 is theorem G11; I5 is theorem G12; I6 is theorem G13. Claims U4, U5 and I2 are not in Lean.

## 3. One-run audits, preference data and label privacy (`reviews/codex_scan8_audit_check.md`)

Part A is about one-run privacy audits under approximate DP. For the claims without a printed statement at issue, the reviewer was asked to use exact linear programs on small cases where possible.

- Q1: a one-run test that is valid at level alpha for all (eps0, delta0)-DP mechanisms. The note says that it rejects a mechanism M with probability at most alpha max(1, delta_M(eps0)/delta0), where delta_M is the privacy profile of M, and that for R runs the factor has the power R. Its example: for 1-GDP at delta = 1e-5 the true eps is 4.38, and no valid one-run test at alpha = 0.05 with power 0.95 can reject an eps0 above 3.63. The reviewer was asked to check the statement, the proof, the example and the sharpness, and to compare with arXiv 2305.08846 (Algorithm 4), 2410.22235, 2509.08704 and 2606.12733 and with a paper on few-run auditing.
- Q2: the infimum over eps of the one-pair audit bound at (eps, delta(eps)). The note says that it is a valid bound for all thresholds and all privacy curves, and that its limit for many canaries is exact.
- Q3: Theorem 9 of arXiv 2410.22235, with all sets T. The note says that it is already exact for the tail, and gives a proof.
- Q4: Theorem 1 of arXiv 2509.08704, version 1. The note says that it fails as printed, with 13/32 > 25/64 for a pure (ln 3)-DP mechanism, and that version 2 adds the missing assumption in its appendix with its own counterexample. The reviewer was asked for the full check, and to confirm what version 2 says.
- Q5: a conjecture for the user-level mean: the exact maximum of the expected number of correct guesses is U (delta k + (1 - delta) mu_k(eps)). The support is 504 of 504 numeric linear programs.
- Q6: pure DP with k = 3 canaries for each user. The note found no simple threshold rule.

Part B is about preference data and labels, with the annotator or the patient as the privacy unit.

- L1: arXiv 2505.18407v2, Theorem 3 (pure label DP) and Theorem 1 (the approximate part). The note says that both fail as printed; for Theorem 3 with n = 4 and eta = 1 it gives a ratio of 2 against a bound of e^(1/2), and it proposes a repaired constant. It adds two cautions: the Theorem 3 example shows no failure if all feature differences are at most 1, and the Theorem 1 example uses beta0 = 1/2 and so does not touch Corollary 1 (beta0 > 1). The reviewer was asked for the full check.
- L2: randomized response on the labels, drawn once, and then Gaussian-DP training. The note gives exact privacy curves for three units: an annotator with k labels, a patient, and both together (k = 1). Its example with eps0 = muX = muL = 1 and delta = 1e-5 gives eps = 0.937, 4.377 and 5.297.
- L3: objective perturbation for the Bradley-Terry model under label DP. The note says that it is exactly Gaussian-DP with mu = max over signs of |sum s_i x_i| / sigma, and that Theorem 5.2 of arXiv 2310.19733 is valid but loose. The note tested d = 1 only. The reviewer was asked to read arXiv 2610.02716 and 2605.05905 before any statement on novelty.
- L4: few annotators under pure DP. The note says that more labels for each annotator do not help below a threshold, and that for n = 1 the minimax risk is 1/(4 cosh^2(eps/2)) for eps <= 1.7627 and every m. The case n >= 2 is numeric only.
- L5: the optimal release of a ranking. The note says that the optimal law has two levels on a ball and is not exponential in the distance, and gives 24 exact values. It describes the claim as partly known.
- A remark without a label, about Table VII of arXiv 2603.03054v2 (how the budgets of three stages relate to the stated total). The reviewer was asked to say only what can be verified from the paper.

Names in the final document: Q1 is theorem L15; Q2 is theorem L17; Q3 is theorem L16; L1 is theorem Y1; L2 is theorem Y2; L3 is theorem Y3. Claims Q4, Q5, Q6, L4 and L5 are not in Lean. The labels L1 to L5 of this list are not the theorems L1 to L5 of the documents.

## 4. Two-level sampling over many steps (`reviews/codex_scan8_multi_check.md`)

DP-SGD with two-level sampling: each hospital takes part with probability h, and each patient of a participating hospital is sampled with probability u; Gaussian noise sigma; T steps. Flat sampling samples each patient at the rate hu. delta_u is the curve of the subsampled Gaussian at rate u.

- M1: the patient is the privacy unit; T adaptive steps; the hospital schedule S does not depend on the data. The note says that the exact supremum of the T-step hockey-stick divergence is the mean of delta_u^(|S|)(eps), that is the DP-SGD curve at rate u averaged over the number of participations. It describes the case of fresh coins as a T-fold product of one pair with a null symbol, and a fixed period as ordinary DP-SGD with hT steps. The reviewer was asked to check the composition theorem, the released participation indicator, the adaptivity, the attainment and both directions.
- M2: arXiv 2401.16251 (newest version; CCS 2024), Theorem 3, the server case, with rho = lambda T rho^tau. The note says that the bound fails as printed at lambda = 0.01, T = tau = q = sigma = 1, delta = 1e-5: a printed eps of 0.4849 and an exact delta of 2.42e-3 at that eps. The note adds that it assumes Poisson selection of clients, that the bound is valid if lambda T means a fixed number of rounds, that many settings show no violation, and that the public code uses the correct formula, so that there is no evidence of an effect on the experiments. The reviewer was asked for the full check under both readings.
- M3: a fixed product q = hu. The note says that the worst case for the patient unit improves as h grows, for all T and all eps. For the hospital unit it claims the same order for Renyi divergences, and the reverse order at eps = 0, T = 1.
- M4: a fixed number hT of participations against fresh coins. The note says that the fixed number is better at every Renyi order, and that for u = 1 the (eps, delta) curves cross exactly once. For general u this is a conjecture.
- M5: the hospital is the privacy unit, eps = 0. The note says that the one-step advantage of two-level sampling can reverse after composition. Its example: K = 10, h = 0.01, u = 1, sigma = 2, T = 100, with total variation at least 0.594 for two-level sampling and at most 0.291 for flat sampling.
- M6: a conjecture: for the hospital unit and T steps, the two curves cross at most once on eps >= 0. The support is 250 random cases.

Names in the final document: M1 is theorem S5; M2 is theorem S6 (the final document cites the tested statement as Equation (8) of Section 5.1 of version 3, after the reviewer read the paper); M5 is theorem S7; M6 is theorem S8, which gives a counterexample to the conjecture. Claims M3 and M4 are not in Lean.

## 5. Claims about recent papers and the classical calibration (`reviews/codex_scan8_fresh_check.md`)

- F1: amplification for synthetic data (arXiv 2602.04895, newest version). The paper asks whether its local rate 2R^2/(2R^2 + d - 1) can hold at every distance (k = 1, infinite release). The note answers no for Renyi order alpha > 2, and yes for alpha <= 2 as a conjecture. Its example: d = 3, alpha = 4, norms 3 and 2, a divergence of 1.82558 against a local-rate value of 1.8. It also has a claim about the limit of large alpha. The note says that the theorems of the paper stay valid. The reviewer was asked whether the note answers the question that the paper asks, to rebuild the example, and to check the threshold alpha = 2.
- F2: the classical calibration sigma = Delta sqrt(2 ln(1.25/delta))/eps of the Gaussian mechanism. The note says that it is valid for all delta in (0, 1) iff eps <= 3.78686..., and that for each delta the valid eps form an interval. Its examples at delta = 1e-5: eps = 8 is valid, and eps = 10 gives 2.27 times the claimed delta. The reviewer was asked for the exact equation of the threshold, for the place of the worst delta, and for what is already known (arXiv 1911.12060 and 1805.06530).
- F3: PeCL (arXiv 2509.12958, newest version), Proposition 1: (eps_i, delta)-DP with token-dependent noise. The note says that the guarantee fails as printed: with delta = 1e-6, eps from 1 to 10 and embedding width 4096, two tokens with eps = 10 and 9 give a true delta of at least 0.9998 under both readings of eps_i. It says that one noise scale set from the smallest budget stays valid. The reviewer was asked for the full check, for the exact curve of Gaussian noise whose scale depends on the secret input, and for a simple lower bound on delta.

Names in the final document: F1 is theorem R1; F2 is theorem N1; F3 is theorem N2. Theorem N3 of the final document did not come from these lists: the reviewer raised it during a later audit (`reviews/codex_scan8_lean_audit_b8.md`), and a separate audit covers it (`reviews/codex_scan8_lean_audit_n3.md`).
