# Claims given to the reviewer for the five checks of 23 December 2026

> Note for this repository: these are the lists of claims that were given to the reviewer on 23 December 2026, before the Lean proofs. The full arguments were in scouting notes that are not in this repository. The lists are kept so that the five reviews `reviews/codex_scan4_*_check.md` can be read. The final document is `docs/离散高斯、解码、抽样率与审计.md`; its theorem names are given after each list.

## 1. Discrete Gaussian (`reviews/codex_scan4_dgauss_check.md`)

X is the discrete Gaussian of parameter sigma on the integers, p_0 = P(X = 0), g(j) = Phi^-1(F(j)), d_j = g(j) - g(j-1) and mu* = d_0 = 2 Phi^-1((1+p_0)/2).

- (b-centre) mu* > 1/sigma.
- (b) d_j > 1/sigma for all j.
- (a') d_j strictly decreases for j >= 0.
- (a) (X, X+1) is mu-GDP iff mu >= mu*.
- The exact parameter mu(D) for an integer shift D.
- (c) Integer vector queries with L2 sensitivity Delta are (Delta mu*)-GDP.
- (d) For every nonzero integer vector D the pair (X, X+D) is not (norm(D)/sigma)-GDP.
- (e) 1/sigma < mu* < 2/sigma, and mu* <= 1/sigma + 1/(20 sigma^3) for sigma >= 1.

Names in the final document: (a) is theorem G1; (a') is theorem G2; (b) and (b-centre) are theorem G3; the reduction for an integer shift is theorem G4; the exact parameter mu(D) is theorem G5. Claims (c), (d) and (e) are results on paper only (Section 6).

## 2. Decoding on clipped scores (`reviews/codex_scan4_decode_check.md`)

One token is sampled from V candidates with clipped scores in [0, R]. Neighbouring inputs change each score by at most D <= R. a = R/tau, b = D/tau.

- (A) The exact pure-DP parameter of softmax sampling in this box is eps* = log((1+(V-1)e^a)/(1+(V-1)e^(a-2b))), attained; T adaptive tokens cost exactly T eps*.
- (C1) The exact pure-DP parameter of permute-and-flip in the box: 2b if 2D <= R, else 2b + log(1-(1-e^(a-2b))^V).
- (C2) eps* < eps_PF for 0 < D <= R.
- (D) The reversal: for D = R and V >= 3, at equal exact budgets, softmax has a strictly smaller expected loss than permute-and-flip on the score vector (R, ..., R, 0).
- (B) The (eps, delta) profile; (E), (F), (G): further statements of the scouting note (best of n candidates, top-k and nucleus truncation).

Names in the final document: (A) is theorem H1; (C1) is theorem H2; (C2) is theorem H3; (D) is the case D = R of theorem H4. The case 1/2 < D/R < 1 of theorem H4 and theorem H5 come from the review itself. Claims (B), (E), (F), (G) are not in Lean (Section 3 of the final document says so).

## 3. Record-level against user-level sampling (`reviews/codex_scan4_cross_check.md`)

Background: example-level sampling (ELS) against user-level sampling (ULS), Conjecture 1 of arXiv 2407.07737.

- (X2) For one step and eps = 0, the conjectured comparison fails exactly for 0 < delta < 1-(1-p)^K, for all K >= 2 and 0 < p < 1. Key step: TV(Binom(K,p)/K) / p does not increase in p.
- (X2') For fixed noise and one step, "ELS <= ULS" holds iff eps >= eps*, with eps* > 0.
- (X1) A single-crossing lemma for the one-step (eps, delta) curves when the differences of the mixing weights have the sign pattern +, -, +.
- (X3) Circular (Min-Sep) sampling against nested sampling for the identity matrix at Renyi order 3 (proved for 2K <= M), and statements that are only tested.

Names in the final document: the key step of (X2) is theorem J1; (X2) is theorems J2 and J3. Claims (X2'), (X1) and (X3) are results on paper only (Sections 4.6 and 6).

## 4. Fixed epochs, projections and schedules (`reviews/codex_scan4_optim_check.md`)

- (R) For real r >= 1 with r q <= 1 and real alpha > 1: stepMoment(a/sqrt r) alpha (r q) <= (stepMoment a alpha q)^r, with the reverse for r < 1.
- (P1) A visible random projector with E P = (r/d) I: moment <= 1 + (r/d)(M(mu^2) - 1), sharp for random coordinates.
- (P2) The Haar projector: worst case E_B M(mu^2 B), B ~ Beta(r/2, (d-r)/2).
- (S1) For a fixed batch size, constant noise is optimal at each Renyi order alpha > 1.
- (S2) Batch and noise jointly constant is optimal at alpha = 2.
- (S3) The same for all alpha (stated as open in the scouting note).

None of these is in Lean. (R), (S1), (S2), (S3) are results on paper in Section 6 of the final document.

## 5. User-level audit and tuning (`reviews/codex_scan4_new_check.md`)

- (N3) One-run privacy audit with k canaries for each of U users and a user-level eps-DP mechanism (replace all bits of one user): (a) for nondecreasing h_u >= 0, sup E[prod_u h_u(C_u)] = prod_u M(h_u), where C_u is the number of correct guesses for user u and M(h) is the best threshold-tilted binomial mean (`thresholdMax` in `DPLean/Auditing/UserLevel.lean`); independent users attain it; (b) the Chernoff bound; (c) the recursion bound for the tail P[W >= v] (`auditRec`); (d) for the tail, independent users are not the worst case (U = k = 2, v = 2, e^eps = 3: 39/44 against 87/100).
- (N2) Best-of-K private selection (hyperparameter tuning) with an eps-DP base run: the exact pure-DP cost eps* = eps + sup{ln w(a)/w(b)} over the stated region; closed forms: truncated negative binomial: eps + (1+eta) ln((e^eps + gamma)/(1 + gamma e^eps)); Poisson with mean m: eps + m tanh(eps/2).
- (N1) Best-of-K with a mu-GDP base run: three statements of the scouting note.
- (N4) One further section of the scouting note.

Names in the final document: (N3)(a) is theorem L1; (N3)(b) and (c) are theorem L2; (N3)(d) is theorem L3. (N2) is a result on paper only (Section 6). (N1) and (N4) are not used.
