# Claims C1 to C8: convex order of the sensitivity and Renyi divergence

> Note for this repository: this is the list of claims that was given to the reviewer on 23 December 2026, before the Lean proofs. It is kept so that the review `reviews/codex_scan3_convex_check.md` can be read. Names in the final document `docs/提取风险与凸序定理.md`: C1 is theorem C1; C2 is theorem C2; C3 is theorem C5; C4 is theorem D1; C5 is theorem C3; C6 is the floor (corollary 4); C8 is theorem C4. C7 is not in the document and has no Lean proof. The document and the Lean files give the final statements and their conditions; where they differ from this list, they are right.

Notation. Z ~ N(0, Sigma) in R^d, Sigma positive definite. For a random vector V independent of Z, P_V is the law of V + Z and Q the law of Z. D_alpha is the Renyi divergence of real order alpha > 1; alpha = 1 means KL. "V <=cx W" means E f(V) <= E f(W) for every convex f (so E V = E W).

**C1 (lemma).** If V, W are bounded and V <=cx W, then D_alpha(P_V || Q) <= D_alpha(P_W || Q) for every real alpha >= 1. Strict if the laws differ.
Proof sketch (Sigma = I): L_V(z) = E_V exp(<V,z> - |V|^2/2), F(V) = E_Q[L_V^alpha]. By convexity of x^alpha, F(W) - F(V) >= alpha E_Q[L_V^(alpha-1) (L_W - L_V)]. By the Gaussian shift, E_Q[L_V^(alpha-1)(Z) exp(<w,Z> - |w|^2/2)] = g(w) := E[L_V(Z + w)^(alpha-1)]. L_V is log-convex (a mixture of exponentials of linear functions), so L_V^(alpha-1) is convex and g is convex. Hence the right side is alpha (E g(W) - E g(V)) >= 0.
The claim is false for alpha < 1, for the hockey-stick divergence, and for the reversed divergence D_alpha(Q || P_V) alone.

**C2 (larger batch at a fixed noise-to-batch ratio, every number of steps).** Let D(q, sigma) = D_alpha((1-q) N(0, sigma^2) + q N(1, sigma^2) || N(0, sigma^2)). For 0 < q1 < q2 <= 1, c > 0 and every real alpha >= 1: D(q2, c q2) <= D(q1, c q1). Because Renyi divergences add over independent steps, at a fixed Renyi budget and a fixed number of steps T the least sigma(q)/q does not increase with q, for every T. (Raisa, Jalko, Honkela, arXiv 2402.03990, prove an (eps, delta) form for T = 1 under a condition, and the limit T -> infinity; Kalinin, arXiv 2409.04636, proves their Conjecture 6.3 for T = 1.)

**C3 (fixed number of epochs).** For an integer r with r q <= 1: D(r q, sigma sqrt(r)) <= r D(q, sigma).

**C4 (example-level against user-level sampling).** Binomial(K, p)/K <=cx Bernoulli(p). So the pair of example-level sampling with noise K sigma has Renyi divergence at most that of user-level sampling with noise sigma, for every real alpha >= 1 and every number of steps. (Charles et al., arXiv 2407.07737, Lemma 1: integer alpha, one step.)

**C5 (best and worst sampler for a user with k records).** Let J be the number of the user's records in a batch, with any joint law such that each record is used with probability p. Among all such laws, for every real alpha >= 1: the Renyi divergence of J + N(0, sigma^2) from N(0, sigma^2) is smallest when J takes only the values floor(kp) and ceil(kp), and largest when J = k Bernoulli(p).

**C6 (floor).** D_alpha(P_V || Q) >= alpha |E V|^2 / (2 sigma^2) for Sigma = sigma^2 I. So no sampler has a Renyi curve below that of full participation with weight E V.

**C7 (exactly one crossing in (eps, delta), one step).** Let J be a law on {0, 1, 2, ...} with finite support, mean m <= 1 and P(J >= 2) > 0; B ~ Bernoulli(m); same sigma. Let H_t be the hockey-stick divergence and d(t) = H_t(J + Z || Z) - H_t(B + Z || Z). Then there is t* > 1 with d < 0 on (1 - m, t*), d(t*) = 0, d > 0 for t > t*, and d = 0 for t <= 1 - m.

**C8 (the (eps, delta) form of C2 fails at eps = 0).** For one step, delta(eps = 0) = q (2 Phi(1/(2 c q)) - 1) at sigma = c q, and this increases with q. So "a larger batch is never worse at fixed sigma/q" is false for the hockey-stick divergence at eps = 0.
