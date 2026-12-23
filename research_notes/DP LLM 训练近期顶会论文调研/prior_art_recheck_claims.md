# Claims that the recheck of 2026-12-23 tested

This list gives the labels A1 to A8 and B1 to B16 that the notes `prior_art_recheck_*.md` and `reviews/codex_recheck_prior_art.md` use.


Each claim has a Lean proof in this project unless marked. The documents with the full
statements are named after each group. "FALSE" means: we refute the cited statement.

## Group A (documents: docs/单向定理与猜想12.md, docs/洗牌与缓冲区猜想.md, docs/文献对照.md section 4)

- A1. Lebeda, Regehr, Kamath, Steinke, arXiv 2405.20769, end of Section 8 (unnumbered
  conjecture): for the composed Gaussian mechanism with sampling WITHOUT replacement and
  eps >= 0, the privacy curve of the substitution relation equals the curve of the remove
  direction. We prove: FALSE.
- A2. Feldman, McMillan, Talwar, arXiv 2208.04591, Theorem 3.1 ("stronger clone"; the proof
  was withdrawn in a 2023 erratum and the statement became a conjecture). We prove: TRUE for
  the hockey-stick divergence, for all adaptive and position-dependent eps0-DP local
  randomizers. Its parametrised form (Lemma 3.5) is FALSE.
- A3. Dvijotham et al., arXiv 2404.16706, Conjecture 9.1 (BLT buffers): a rational function
  of degree O(log n) meets both mean-square-error bounds 1/n. We prove: FALSE.
- A4. Ganesh, arXiv 2508.15089, end of Section 3.2 (unnumbered): fixed batch size (or the
  truncated branch of truncated Poisson sampling) with zero-out adjacency. (2) "the worst
  step is one of two scalar pairs": TRUE (read as the larger of the two). (1) "no tight
  dominating pair exists": FALSE under the usual definition.
- A5. Charles et al., arXiv 2407.07737 v1, Conjecture 1: sigma_ELS <= K sigma_ULS for all
  eps, delta, T, p, K (example-level against user-level sampling). We prove: FALSE (three
  families of counterexamples).
- A6. Shuffle model, n users, eps0-LDP randomizers: sup over randomizers and inputs of the
  mutual information between one user's input and the multiset of shuffled reports. We prove
  2n times this supremum tends to C*(eps0) = sinh(eps0)^2/4 for e^eps0 <= 3 and
  ((E-1)/(1+sqrt(1+E)))^2 for E = e^eps0 >= 3, with two-sided bounds for each n >= 2. For a
  binary input alphabet the constant is sinh(eps0/2)^2.
- A7. Extensions of Conjecture 12 of arXiv 2405.20769 (the conjecture itself is KNOWN:
  SOTA project, 5 Dec 2026): (a) for ANY random shift V plus Gaussian noise, composed, the
  remove direction dominates the add direction for eps >= 0; (b) the implied GDP parameter
  is monotone in eps; (c) adaptive, patient-level and multi-group DP-SGD forms.
- A8. Fixed batch without replacement, zero-out adjacency: the Poisson pair is NOT a
  dominating pair (a 2026 preprint states the contrary).

## Group B (documents: docs/随机分配与泊松抽样.md, docs/更多结论与反例.md)

Setting of B1 to B5: T steps; "allocation" puts a record in a uniform random set of exactly
k steps; "Poisson" uses each step independently with rate k/T; Gaussian noise sigma.
P = output law with the record, Q = pure noise. Remove = D(P||Q), add = D(Q||P).

- B1. One epoch, every sigma > 0, every 1 <= k < T, every eps >= 0: the hockey-stick
  divergence of allocation in the ADD direction is strictly larger than that of Poisson.
  (Question of Chua et al., arXiv 2412.16802, Appendix D; Che and Xu, arXiv 2609.01944.)
- B2. Every real order alpha >= 3/2, every k <= T, every sigma, any number of epochs: both
  Renyi directions of allocation are at most the REMOVE direction of Poisson. Also for
  strongly Rayleigh samplers (remove direction). (Open problem O5 of arXiv 2609.01944.)
- B3. Exact order. k = 1, T >= 2: the comparison of B2 holds for all sigma if and only if
  alpha >= 3/2. For 1 <= k <= T/2 the least order is 1 + (T-k)/(2k(T-1)). (Lean for k = 1
  and T = 2k and for the lower bound; paper proof with integer certificates otherwise.)
- B4. Arbitrary i.i.d. noise (likelihood ratios xi_i >= 0 i.i.d. with mean 1):
  E[(e_k(xi)/binom(T,k))^p] <= E[prod(1-q+q xi_i)^p] for real p >= 2, and for 1 < p < 2
  when p(p-1) k(T-k)/T >= 2. (Open problem O4 of arXiv 2609.01944.)
- B5. Every negatively associated sampler, real alpha >= 2, both directions.
- B6. Dong and Ganesh, arXiv 2602.09338 v2, Conjecture 6.2 (min-separation sampling when a
  record belongs to several users; "the single-user analysis is still valid"): FALSE.
- B7. Monograph arXiv 2506.08201, Conjecture 4.7 (multi-participation matrix mechanism: the
  optimum under equality constraints is optimal under inequality constraints): FALSE in
  general; we give a necessary and sufficient condition on the participation schema. Also:
  the orthogonality constraint loses nothing for every workload if and only if the maximal
  participation patterns are pairwise disjoint.
- B8. Kalinin et al., arXiv 2505.12128, Section 4: "for min-separation b the optimal
  strategy is b-banded": FALSE (exact rational counterexamples, small gaps).
- B9. One-run privacy auditing (Steinke, Nasr, Jagielski 2023 setting; m canaries, K secret
  values, at most r guesses, W correct): for (eps, delta)-DP,
  max P[W >= v] = min{1, B + (m delta / v) B(1-B)/b}, with p = e^eps/(e^eps+K-1),
  B = P[Bin(r,p) >= v], b = P[Bin(r,p) = v]; attained.
- B10. Renyi DP group privacy: from (alpha, eps)-RDP for one record to k records: the
  largest order is beta with 1 - 1/beta = (1 - 1/alpha)^k; the multiplier
  1 + c + ... + c^(k-1), c = alpha/(alpha-1), is valid for orders <= beta and optimal at beta.
- B11. Pujol and Desfontaines (June 2023, open problem "better privacy for larger groups"),
  Algorithm 1 (X ~ N(n, sigma^2), Y ~ N(X, (rX)^2), release Y): the zCDP budget between n
  and n+1 is at least rho/2 and equals rho/2 for all large n, rho = 1/(2 sigma^2).
- B12. Local DP release of m dependent samples from a distribution on k symbols (Asoodeh,
  arXiv 2612.00407): exact reduction to one common upper envelope; lower bound
  (C-1)/(e^eps+N-1), C = Shtarkov sum, N = number of types; attained when
  e^eps >= (2m+1) N^2; for m = k = 2 the exact error is 3/(2(e^eps+2)).
- B13. Among symmetric log-concave noise laws that give mu-GDP for sensitivity Delta, the
  Gaussian minimises E exp(L xi) if and only if 2 L Delta / mu^2 is an integer.
- B14. Gaussian noisy argmax (report only the winner; one person adds or removes one vote):
  the Renyi divergence of k adaptive rounds is at most k r_alpha(mu), where r_alpha(mu) is
  the sup over t of the Renyi divergence of Bernoulli(Phi(t+mu)) and Bernoulli(Phi(t));
  free of the number of classes; sharp when the number of classes is not bounded.
- B15. McKenna and Sheldon (NeurIPS 2020, arXiv 2010.12603, Section 4.1 question): the ratio
  of the expected errors of the exponential mechanism and permute-and-flip is < 2.
- B16. Random shift V plus Gaussian noise, with inner radius r (distance from 0 to the
  convex hull of the support) and outer radius a (ess sup of |V|): the mu-GDP curve is
  strictly below the privacy curve for mu <= r, crosses it exactly once for r < mu < a, and
  is strictly above for mu >= a.
