# Candidate claims K1 to K3 (correlated noise and samplers)

> Note for this repository: this is the list of claims that was given to the reviewer on 23 December 2026, before the Lean proofs. It is kept so that the review `reviews/codex_scan3_corr_check.md` can be read. Names in the final document `docs/提取风险与凸序定理.md`: K1(a) is theorem E1; K2 is theorem E2; K3 is theorem E3. K1(b) has no Lean proof. The document and the Lean files give the final statements and their conditions; where they differ from this list, they are right.

Setting. A matrix mechanism releases Y = C G + Z, where the rows of G are the clipped per-step sums of gradients (each gradient has norm at most 1), C is a lower-triangular T x T matrix, and Z has independent N(0, sigma^2) entries. One target record takes part in a random set S of steps (the sampler). X = C^T C. Q is the output law without the record, P the law with it, L = dP/dQ. "Fixed" inputs: the contribution x_c of the record in step c is a fixed vector for each c. "Adaptive" inputs: x_c may depend on the earlier outputs y_1..y_{c-1}.

## K1. With sampling, adaptive inputs can be strictly worse than every fixed input sequence
(a) T = 3, the record takes part in exactly one step, chosen uniformly; sigma = 1;
C = [[1,0,0],[-1,1,0],[1/2,1/2,1]], so X = [[9/4,-3/4,1/2],[-3/4,5/4,1/2],[1/2,1/2,1]].
- For every fixed sequence x_1, x_2, x_3 in the unit ball of any R^m: E_Q[L^2] <= 2.75393 (numerical supremum 2.71565).
- For the adaptive sequence with m = 1 (x_1 = 1, x_2 = -1, x_3 = +1 if y_1 >= 1/2, else -1): E_Q[L^2] = 2.80434.
So the Renyi divergence of order 2 of the adaptive mechanism is larger than the supremum over all fixed input sequences.
Proof sketch. 9 E_Q[L^2] = sum_c exp(X_cc |x_c|^2) + 2 sum_{c<c'} (pair terms). Fixed inputs: the pair sum is exp(X_12 w_12) + exp(X_13 w_13) + exp(X_23 w_23) with w the inner products; |x_1 + x_2 - x_3|^2 >= 0 gives -w_12 + w_13 + w_23 <= 3/2; convexity gives the vertex bound e^{3/4} + e^{1/2} + e^{-1/4} = 4.54452. Adaptive: pair 12 gives e^{3/4}; for pairs 13 and 23 the best x_3 is a likelihood-ratio test between the two laws of (y_1, y_2), which gives e^{3/4} + 2 cosh(1/2) + 2 sinh(1/2) (2 Phi(1/2) - 1) = 4.77133.
(b) If there are signs theta_i with theta_i theta_j X_ij >= 0 for all i != j ("sign-balanced"), then for every sampler and every integer order alpha >= 2 the adaptive supremum of E_Q[L^alpha] equals the fixed supremum, attained at x_i = theta_i v.
Source of the question: arXiv 2609.01944 (text after its Lemma 2.1 says that the fully adaptive extension is open). Related: arXiv 2410.06266 Appendix A; arXiv 2602.09338; arXiv 2610.12712.

## K2. Circular Min-Sep random allocation is at least as private as Nested random allocation at Renyi order 2 (C = I)
T = b M, K <= M. Nested: choose a residue class mod b uniformly, then K of its M steps uniformly. Circular Min-Sep: choose uniformly among all K-subsets of Z_T with circular distance at least b between any two elements.
Claim: for every b >= 1, 1 <= K <= M, sigma > 0, with C = I: E_Q[L^2] (circular Min-Sep) <= E_Q[L^2] (Nested). Strict for b >= 2 and 2 <= K < M.
Proof sketch. With t = e^{1/sigma^2}: E_Q[L^2] = E[t^{|S ∩ S'|}] = sum_j (t-1)^j sum_{|J|=j} P(J ⊆ S)^2. Both samplers have sum_{|J|=j} P(J ⊆ S) = C(K,j). Nested: P(J ⊆ S) = c_j := C(K,j)/(b C(M,j)) if J is in one class, else 0. Circular: P(J ⊆ S) <= c_j for each J: with A = T - K(b-1), the number of valid sets is (T/K) C(A-1,K-1), and the number of valid sets that contain J is at most C(A-j,K-j) (close each gap of J to length b by a shift; injective). The claim becomes (M-1)...(M-j+1) <= (A-1)...(A-j+1), true since A - M = (b-1)(M-K) >= 0.
Source of the samplers: arXiv 2610.12712 (Appendix B.1, B.2).

## K3. Two exact counterexamples
(a) Plain (not circular) Min-Sep can be less private than Nested: T = 4, K = 2, b = 2, C = I. Valid sets {1,3},{1,4},{2,4}; Nested {1,3},{2,4}. E_Q[L^2] = (3t^2 + 4t + 2)/9 for Min-Sep and (t^2 + 1)/2 for Nested, t = e^{1/sigma^2}; Nested - Min-Sep = (3t - 5)(t - 1)/18. So Min-Sep is worse exactly when t < 5/3.
(b) K2 fails for some banded C >= 0: T = 9, K = 2, b = 3, first column of C proportional to (1,1,0) (banded Toeplitz), e^{1/sigma^2} = 5/4 for the unscaled column: E_Q[L^2] = 61171/41472 (circular) against 30559/20736 (nested).
