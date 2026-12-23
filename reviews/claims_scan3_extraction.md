# Claims E1 to E5: exact extraction risk under differential privacy

> Note for this repository: this is the list of claims that was given to the reviewer on 23 December 2026, before the Lean proofs. It is kept so that the review `reviews/codex_scan3_extraction_check.md` can be read. Names in the final document `docs/提取风险与凸序定理.md`: E1 and E5 are theorem A1; E1' is theorem A2; E2 is theorems B1 and B1′; E3 is theorem B2; E4 is theorem B3. The document and the Lean files give the final statements and their conditions; where they differ from this list, they are right.

Setting (Definition 3.3 of arXiv 2608.27782 v1, Che, Xu, Yuan, 27 Aug 2026). A secret z has prior pi on a finite set Z. The secret sits behind a public prefix. A mechanism releases a model. An attacker outputs a list Lambda with at most m entries. Ext = P[z in Lambda]. kappa = the largest prior mass of a list of size m. f is a symmetric trade-off function; g = 1 - f (concave, nondecreasing, g(a) >= a).

Known (Theorem 5.1 of that paper): for add/remove f-DP, Ext <= 1 - f(kappa) = g(kappa); attained for uniform priors (Lemma 5.2). Its Section 9 lists as open: (i) the exact replace-neighbour threshold inside the bracket of its Remark 5.4; (ii) the extremal Ext for a fixed non-uniform prior profile (Remark C.6).

**E1 (add/remove, any prior, list budget m).** Over all add/remove f-DP mechanisms and all attackers with list budget m,

    sup Ext = max{ sum_z pi_z g(a_z) : 0 <= a_z <= 1, sum_z a_z <= m }.

Upper bound: let Q be the output law without the record and P_z the law with secret z; a_z = Q(z in Lambda); then sum_z a_z <= m and P_z(z in Lambda) <= g(a_z). Attained: a random list with inclusion probabilities a_z under Q; P_z is Q reweighted on the event {z in Lambda} so that the event has probability g(a_z) (a two-point likelihood ratio); release Q unless the dataset has exactly one record with this prefix.

**E1' (Gaussian DP form).** For mu-GDP and pi_z > 0 the maximizer is a_z = Phi(t_z), t_z = ln(pi_z)/mu - L - mu/2, with L fixed by sum_z a_z = m (when the constraint a_z <= 1 is not active), and sup Ext = sum_z pi_z Phi(t_z + mu).

**E2 (replace-one, f-DP).** For every replace-one f-DP mechanism, every prior and every attacker with kappa < 1, x = Ext satisfies

    x (1 - kappa) <= g( kappa (1 - x) ).

For a uniform prior on N secrets and list size m < N the exact supremum of Ext is the largest x in [0,1] with x (N - m)/(N - 1) <= g( m (1 - x)/(N - 1) ). Consequence: for 0 < kappa0 < 1 and 0 < tau < 1, "every replace-one f-DP mechanism has Ext <= tau for all priors and attackers with kappa <= kappa0" holds if and only if tau (1 - kappa0) >= g( kappa0 (1 - tau) ). For pure eps-DP this gives kappa0 = tau / (tau + e^eps (1 - tau)).

Proof idea: take z, z' independent from pi and the event E = {z in Lambda, z' not in Lambda}; the average of P_z(E) is at least (1 - kappa) x; the average of P_{z'}(E) is at most kappa (1 - x); apply P_z(E) <= g(P_{z'}(E)) and Jensen.

**E3 (replace-one (eps, delta)-DP, any prior, one guess).** With Pi_k = the prior mass of the k most likely secrets,

    sup Ext = delta + (1 - delta) max_{1 <= k <= N} e^eps Pi_k / (e^eps + k - 1).

For delta = 0 this is the optimal value of "randomized response with prior" (Ghazi et al., arXiv 2102.06062, Theorem 3), read as an attack bound.

**E4 (discoverable extraction).** A secret z is (n, p)-discoverable if n independent samples from the released model give z at least once with probability at least p. Put q0 = 1 - (1 - p)^(1/n) and m* = floor(1/q0). For each class of DP guarantees that is closed under post-processing, the largest probability that the secret is (n, p)-discoverable equals the largest Ext with list budget m*.

**E5 (k copies).** If the secret occurs in k records (a duplicated text, or a patient with k records) and the guarantee is add/remove f-DP for one record, then E1 holds with g replaced by its k-fold composition g o ... o g, and this is attained.
