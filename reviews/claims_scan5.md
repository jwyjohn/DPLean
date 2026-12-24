# Claims given to the reviewer for the three checks of 24 December 2026

> Note for this repository: these are the lists of claims that were given to the reviewer on 24 December 2026, before the Lean proofs. The full arguments were in scouting notes that are not in this repository. The lists are kept so that the three reviews `reviews/codex_scan5_*_check.md` can be read. The final documents are `docs/离散高斯、解码、抽样率与审计.md` and `docs/提取风险与凸序定理.md`; the theorem names are given after each list.

## 1. Decoding and the stages after pre-training (`reviews/codex_scan5_post_check.md`)

- (1) One annotator ranks K responses for each of N prompts; the release is pure eps-DP for the replacement of the annotator's whole set of rankings. An optimal release of all pair labels, a formula for the expected number of wrong pair labels, and a comparison with randomized response on each pair.
- (2) n shards vote on V >= 2 tokens; the release samples a token with probability proportional to exp(count / tau). One person controls m shards. With a = n/tau and b = m/tau, the smallest eps over all neighbours is b + log((e^a + V - 1)/(e^(a-b) + e^b + V - 2)).
- (3) The best sharding when persons own several records.
- (4) The exact rank-level cost of one mechanism of a recent paper.
- (5) Permute-and-flip on vote counts: a one-integral formula (the scouting note had no proof of the upper bound).
- (6) A recomputation of one printed theorem of another paper.

Names in the final document: (2) is theorem H9; (5) is theorem H10 (the proof of the upper bound comes from the review). Claims (1), (3), (4) and (6) are not in Lean and are not used in the final documents.

## 2. User-level audit (`reviews/codex_scan5_audit_check.md`)

One-run privacy audit; U users with k fair secret bits each; pure eps-DP for the replacement of one user's whole secret; E = e^eps; W is the number of correct guesses.

- (1) Two users, all k, all v, all eps: the exact maximal tail probability max P[W >= v] is a maximum over one threshold t of k+2 explicit fractions; for k = 2, v = 2 it is (E^2 + 10E)/(E^2 + 10E + 5).
- (2) Overlapping units: a 2 x 2 grid of canaries (each canary belongs to one of two users and to one of two hospitals); eps1-DP for one user's two bits and eps2-DP for one hospital's two bits; a = e^eps1 <= b = e^eps2 <= a^2. Closed forms for the exact maximal mean and the exact maximal tails v = 1..4; the hospital guarantee improves the mean, v = 1 and v = 4 exactly when b < a^2, and never v = 2, 3.
- (3) Every pure-DP likelihood vector is an explicit mixture of vectors whose entries are integer powers of E.
- (4) For U = 2 the recursion bound is exact iff k = 1, or v = 1, or v = 2k, or (k, v, E) is one of four listed triples.
- (5) For U users the exact tail is the value of an integer minimum cut.

Names in the final document: (1) is theorem L4; (2) is theorem L6; the case k = 2 of (4) is theorem L5. Claims (3), (5) and the general form of (4) are results on paper only.

## 3. Integer noise (`reviews/codex_scan5_lattice_check.md`)

p is a symmetric positive law on the integers, F its distribution function, g(j) = Phi^-1(F(j)), d_j = g(j) - g(j-1), s_j = log p_(j+1) - 2 log p_j + log p_(j-1).

- (S2) If s_j <= s_(j+1) for each j >= 0, then d_(j+1) < d_j for each j >= 0, and for an integer shift n >= 1 and mu >= 0 the pair (X, X+n) is mu-GDP iff mu >= g(floor(n/2)) - g(floor(n/2) - n). The condition holds for the discrete Gaussian, the discrete Laplace and the Skellam law.
- (S1) Skellam noise with variance s: the exact unit-shift GDP parameter, a vector bound, and a lemma on a ratio of Bessel functions.
- (S3) Sum of n independent discrete Gaussians: the central cell is the longest (no proof, only tests).
- (S4) Expansions of the excess of the exact parameter.
- (S5) Symmetric binomial noise has no finite GDP parameter.

Names in the final document: (S2) with the discrete Laplace and discrete Gaussian instances is theorem G7. Claims (S1), (S3), (S4), (S5) are not in Lean.
