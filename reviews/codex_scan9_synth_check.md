# codex review (check of claims: synthetic text), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan9.md`; its claim names differ from the theorem names of the final document `docs/归属上限与调参、合成文本、联邦训练与文本私有化.md`. Claims that are not in the final document were not used. Where a later audit report `reviews/codex_scan10_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| S1. Failure of additive secret-protection composition | **FULLY PROVED** under the reconstruction game used in the proof | NOT FOUND | [SecPE v1](https://arxiv.org/html/2510.10990v1), 13 Oct 2025 | Low to medium |
| S1. Product upper bound for integer \(1/p\) | **FULLY PROVED** | FOLLOWS EASILY | [Adaptive maximal leakage, Lemmas 3 and 5](https://arxiv.org/html/1903.01777v1), 5 Mar 2019 | High |
| S1. Product bound is sharp for arbitrary real budgets | **FALSE**. The note proves sharpness for integer ratios. I derive the general optimum below. | NOT FOUND for the corrected optimum | [Adaptive maximal leakage](https://arxiv.org/html/1903.01777v1), 5 Mar 2019 | Medium |
| S2. Truncated histogram under add/remove | **FULLY PROVED** for the specified completion of Algorithm 2 | NOT FOUND | [PE-means v2](https://arxiv.org/html/2606.00342v2), 2 Jul 2026 | Medium |
| S2. Final centroids alone | **FULLY PROVED** for an explicit implementation consistent with the algorithm description. **PROVED UP TO A NAMED GAP** for the authors' implementation | NOT FOUND | [PE-means v2](https://arxiv.org/html/2606.00342v2), 2 Jul 2026 | Low to medium |
| S2. Public size and replacement sensitivity \(\sqrt2\) | **FULLY PROVED** for the Gaussian histogram | KNOWN | [Zero-Budget Denoising](https://arxiv.org/html/2612.29134v1), 17 Dec 2026 | Very high |
| S3. Joint count and center calibration | **FULLY PROVED** with a finite-size correction to the proposed formula | FOLLOWS EASILY for the Gaussian calculation. NOT FOUND for the application | [Analytic Gaussian mechanism](https://arxiv.org/html/1805.06530v2), 7 Jun 2018. [SecPE v1](https://arxiv.org/html/2510.10990v1), 13 Oct 2025 | Low to medium |
| S3. Violation of secret protection itself | **FULLY PROVED** under the indexed reconstruction game, including the printed sampling formula | NOT FOUND | [SecPE v1](https://arxiv.org/html/2510.10990v1), 13 Oct 2025 | Low |
| S3. A reconstruction attack needs approximately \(1/p\) clusters | **FALSE**. I obtain a certified violation with 800 clusters at \(p=10^{-4}\). | NOT FOUND | [SecPE v1](https://arxiv.org/html/2510.10990v1), 13 Oct 2025 | Low |
| S3. Final synthetic texts alone | **FULLY PROVED** for an explicit one-round instantiation of Algorithm 3 | NOT FOUND | [SecPE v1](https://arxiv.org/html/2510.10990v1), 13 Oct 2025 | Low |
| S4. Exact supremum for the Gaussian winner | **FULLY PROVED**. The supremum is unattained. | PARTLY KNOWN | [Generalized Gaussian private argmax](https://arxiv.org/html/2506.12553v2), 2 Apr 2026 | Medium |
| S5. Exact weighted vote sensitivity | **FULLY PROVED**. The printed value 4 is a valid upper bound. | FOLLOWS EASILY | [WASP v1](https://arxiv.org/html/2502.00245v1), 1 Feb 2025. [Soft Voting](https://arxiv.org/html/2610.11285v1), 8 Oct 2026 | High |
| S5. WASP's experimental privacy budgets survive the sensitivity correction | **FULLY PROVED** under the stated aggregation and noise assumptions | FOLLOWS EASILY | [Analytic Gaussian mechanism](https://arxiv.org/html/1805.06530v2), 7 Jun 2018 | High |
| S5. WASP's unrestricted privacy theorem for all positive \(\epsilon\) | **FALSE** under the general mechanism reading | PARTLY KNOWN | [Analytic Gaussian mechanism](https://arxiv.org/html/1805.06530v2), 7 Jun 2018 | Medium to high |

## 1. S1. Composition of secret protection

### 1.1. Version-specific verdicts

| Version and example | Verdict | Reason |
|---|---|---|
| [SecPE v1](https://arxiv.org/html/2510.10990v1), Theorem 3, nine inputs | **CONFIRMED AS PRINTED FAILS** | Both individual success probabilities are \(1/3\). Joint success is 1. |
| v1, \(p=10^{-4}\), both ratios 10 | **CONFIRMED AS PRINTED FAILS** | Joint success is \(0.01\). The stated upper bound is \(0.002\). |
| v1, unequal prior caps | **CONFIRMED AS PRINTED FAILS** | Taking the maximum of the two prior caps permits priors outside one mechanism's guarantee. |
| v1, Gaussian shift examples | **CONFIRMED AS PRINTED FAILS** numerically | Independent integration reproduces the violations. The finite examples already prove the failure exactly. |
| v1, literal fixed-secret interpretation of Definition 3.1 | **DEPENDS ON A READING** | The target in the displayed definition differs from the index targeted in the composition proof. |
| [ICLR 2026 proceedings](https://proceedings.iclr.cc/paper_files/paper/2026/hash/9a940e858b17f01c402e164835140c4a-Abstract-Conference.html) | **NOT CONFIRMED** | I read the proceedings abstract. The theorem text was unavailable as publisher HTML. |

The arXiv history lists one version, submitted on 13 October 2025. [Version history](https://arxiv.org/abs/2510.10990)

### 1.2. What the definitions say

I read SecPE Definition 3.1, Lemma 3.2, Algorithms 1 to 3, Theorems 1 and 2, and Appendix C, including the complete proof of Theorem 3.

I also read Definition 3.1 of [Hush! v1](https://arxiv.org/html/2506.00201v1), submitted on 30 May 2025.

There is a material notation problem.

Hush! gives a precise indexed guessing game. The attacker knows a family of candidate inputs that differ only in the protected secret. A random index selects the input. The attacker must recover that index.

SecPE's displayed definition uses a secret \(s_j\) as the target. It describes a prior over datasets differing in the presence of that secret. Its composition proof explicitly switches to guessing the index \(i\).

Taken literally, a fixed known target \(s_j\), with a universal quantifier over attacks, permits the constant attack returning \(s_j\). That reading makes every nontrivial guarantee impossible.

The indexed interpretation is supported by Hush! and by SecPE's own proof. It is the appropriate interpretation for testing the mathematical content.

Under this interpretation, write \(A(y\mid i)\) for a finite channel. Its optimal reconstruction probability is

\[
S_\pi(A)=\sum_y\max_i\pi_i A(y\mid i).
\]

The mechanism satisfies \((p,r)\)-secret protection when this quantity is at most \(r\) for every admissible prior with \(\max_i\pi_i\le p\).

The proof of this expression is immediate. Conditional on observing \(y\), each possible guess contributes \(\pi_i A(y\mid i)\). A maximizing index attains the largest contribution. Randomization cannot improve a maximum.

### 1.3. Modelling choices

| Choice | Verdict | Check |
|---|---|---|
| Guess the index among candidate inputs | MATCHES THE PAPER | Appendix C.1 explicitly uses this game. Hush! does too. |
| Interpret the displayed fixed target literally | DIFFERS | This interpretation gives a degenerate definition. |
| Uniform prior on exactly \(1/p\) candidates | MATCHES THE PAPER | It satisfies the prior constraint with equality. |
| One protected secret with many possible values | MATCHES THE PAPER | It is the indexed interpretation of the composition proof. |
| Fixed remaining records and public information | MATCHES THE PAPER | Only the protected value varies. |
| Two deterministic channels | MATCHES THE PAPER | Deterministic mechanisms are allowed randomized mechanisms. |
| Independent or nonadaptive second release | MATCHES THE PAPER | Theorem 3 permits a more general adaptive release. |
| Observer receives both outputs | MATCHES THE PAPER | This is the stated composed mechanism. |
| Second mechanism protected for each fixed first output | MATCHES THE PAPER | The proof expressly uses this interpretation. |
| Second mechanism protected against the actual posterior after the first release | DIFFERS | This stronger assumption is absent. |
| Ratios 10 and 50 at \(p=10^{-4}\) | MATCHES THE PAPER | These are experimental budget choices. |

### 1.4. Exact counterexamples

Let the input space have \(m\) elements. Give it the uniform prior.

For positive integers \(c_1,c_2\), define

\[
A_1(i)=i\bmod c_1,\qquad
A_2(i)=\lfloor i/c_1\rfloor\bmod c_2.
\]

Suppose \(c_1c_2\le m\).

Each individual channel has exactly \(c_j\) nonempty output classes. Its optimal reconstruction probability is \(c_j/m\).

The pair has exactly \(c_1c_2\) nonempty classes. Its optimal reconstruction probability is \(c_1c_2/m\).

The cap \(p=1/m\) forces the uniform prior on these \(m\) inputs. Consequently these are guarantees against every admissible prior.

My independent exact rational calculations gave the following results.

| \(m\) | \(c_1=c_2\) | Individual success | Printed sum | Joint success |
|---:|---:|---:|---:|---:|
| 9 | 3 | \(1/3\) | \(2/3\) | \(1\) |
| 10,000 | 2 | \(1/5000\) | \(1/2500\) | \(1/2500\) |
| 10,000 | 10 | \(1/1000\) | \(1/500\) | \(1/100\) |
| 10,000 | 50 | \(1/200\) | \(1/100\) | \(1/4\) |

All values are attained.

For unequal caps, take 100 inputs. Let the first channel reveal \(i\bmod10\). Let the second return a constant.

At \(p_1=1/100\), the first mechanism has success \(1/10\). At \(p_2=1/10\), the second has success at most \(1/10\).

The composed prior cap in the theorem is \(1/10\). Use the uniform prior on indices 0 through 9. The first response recovers the input exactly.

Thus the theorem gives \(1/5\) while the true success is 1.

### 1.5. Gaussian counterexamples

Let \(m=10^4\). Conditional on index \(i\), release

\[
Y=\mu e_i+Z,\qquad Z\sim N(0,I_m).
\]

The uniform prior makes the maximum-coordinate rule optimal. Its success is

\[
W_m(\mu)=\int_{\mathbb R}\phi(x-\mu)\Phi(x)^{m-1}\,dx.
\]

Two independent releases have sufficient statistic \((Y_1+Y_2)/\sqrt2\). Their success is \(W_m(\sqrt2\mu)\).

My independent 76-digit calculations gave these values.

| \(\mu\) | One release | Twice the individual success | Two releases |
|---:|---:|---:|---:|
| 0.5 | 0.000612824533400 | 0.001225649066801 | 0.001216045418723 |
| 0.7 | 0.001188534608204 | 0.002377069216408 | 0.002915625472305 |
| 1 | 0.003003753450108 | 0.006007506900216 | 0.009493691910786 |

The integral evaluations are **ONLY NUMERIC**. The deterministic counterexamples establish the theorem failure independently of quadrature.

### 1.6. The failing proof steps

There are two independent failures.

First, the conjunction of the prior constraints gives

\[
\pi_i\le\min(p_1,p_2).
\]

The proof replaces this minimum by a maximum.

Second, protection for every fixed \(y_1\) refers to an admissible prior supplied to the second channel. The proof applies it after observing \(y_1\) and conditioning on the intermediate attack being unsuccessful.

These operations change the prior.

In the nine-input example, the first response leaves three equiprobable possibilities. The posterior maximum is \(1/3\), exceeding the permitted \(1/9\).

Conditioning on a wrong intermediate guess can leave only two possibilities. The posterior maximum then becomes \(1/2\).

The second digit identifies the input among the remaining possibilities.

The inequality bounding that conditional success by \(r_2\) has no supporting hypothesis.

### 1.7. Corrected composition theorem

**Statement.** Let \(m\ge1\) be an integer and \(p=1/m\). Let \(X,Y,Z\) be finite nonempty sets, with \(|X|\ge m\).

Let \(A:X\to\mathcal P(Y)\) and \(B_y:X\to\mathcal P(Z)\) be channels.

Suppose \(A\) satisfies \((p,r_1)\)-protection and every \(B_y\) satisfies \((p,r_2)\)-protection.

Then the adaptive pair satisfies

\[
\boxed{S_\pi(A,B)\le\min(1,mr_1r_2)}
\]

for every prior with \(\pi_i\le1/m\).

**Proof.**

Fix an attack. Let \(s_i\in[0,1]\) be its conditional success on input \(i\).

Order the inputs so that

\[
s_1\ge s_2\ge\cdots\ge s_{|X|}.
\]

For any admissible prior,

\[
\begin{aligned}
\sum_i\pi_i s_i
&\le\sum_{i\le m}\pi_i s_i
+s_m\left(1-\sum_{i\le m}\pi_i\right)\\
&=s_m+\sum_{i\le m}\pi_i(s_i-s_m)\\
&\le s_m+\frac1m\sum_{i\le m}(s_i-s_m)\\
&=\frac1m\sum_{i\le m}s_i.
\end{aligned}
\]

It therefore suffices to consider uniform priors on \(m\)-element subsets.

Fix such a subset \(S\).

The hypotheses imply

\[
\sum_y\max_{i\in S}A(y\mid i)\le mr_1,
\]

and, for every \(y\),

\[
\sum_z\max_{i\in S}B_y(z\mid i)\le mr_2.
\]

For the joint release,

\[
\begin{aligned}
mS_{\mathrm{unif}(S)}(A,B)
&=\sum_{y,z}\max_{i\in S}
  A(y\mid i)B_y(z\mid i)\\
&\le \sum_y\max_{i\in S}A(y\mid i)
  \sum_z\max_{i\in S}B_y(z\mid i)\\
&\le m^2r_1r_2.
\end{aligned}
\]

Divide by \(m\). Success is also at most 1. This proves the result. \(\square\)

The same proof provides the \(T\)-round bound

\[
S_\pi\le\min\left(1,p\prod_{t=1}^T\frac{r_t}{p}\right).
\]

For unequal caps, the proof applies at any common reciprocal-integer cap \(1/m\le\min_t p_t\).

### 1.8. Sharpness and an additional correction

The note is correct about integer ratios.

When \(c_t=r_t/p\) are positive integers, mixed-radix digit channels attain the product bound whenever the product is at most \(m\).

When the product exceeds \(m\), the same mixed-radix encoding separates all \(m\) inputs. Some individual capacities may be unused. This is sufficient for the upper-bound formulation of the hypotheses.

For two integer ratios whose product is at most \(m\), the additive inequality holds universally exactly when

\[
c_1c_2\le c_1+c_2.
\]

Equivalently,

\[
(c_1-1)(c_2-1)\le1.
\]

This gives the cases listed in the note.

**The arbitrary-real-budget formulation needs a correction.**

Take \(m=2\) and \(r_1=r_2=7/10\). The product expression gives \(49/50\). The exact maximum is \(41/50\).

Here is the general result.

Let

\[
a=mr_1,\qquad b=mr_2,\qquad
k=\lfloor b\rfloor,\qquad \alpha=b-k,
\]

with \(1\le a,b\le m\).

The exact two-round adaptive maximum over finite channels is

\[
\boxed{
\frac1m\min\{m,\ ab,\ ka+\alpha(m-ka)\}.
}
\]

This result is **FULLY PROVED**. I did not find it in the searched sources.

**Proof of the upper bound.**

Reduce to a uniform distribution on \(m\) inputs as above.

For a first output \(y\), put \(v_i=A(y\mid i)\). Sort these numbers in decreasing order. Let \(u=v_1\) and \(s=\sum_i v_i\).

Fix a deterministic decoder for the second output. Let \(d_i\) be the probability of decoding \(i\) on input \(i\).

Then \(0\le d_i\le1\), and

\[
\sum_i d_i\le \sum_z\max_iB_y(z\mid i)\le b.
\]

Consequently,

\[
\sum_i v_i d_i\le v_1+\cdots+v_k+\alpha v_{k+1},
\]

with the last term omitted when \(k=m\).

This follows by moving available weight from a smaller \(v_i\) to a larger one until the larger coordinate is full.

The right-hand side is at most each of

\[
s,\qquad bu,\qquad
(1-\alpha)ku+\alpha s.
\]

Sum over \(y\). Use \(\sum_y s=m\) and \(\sum_y u\le a\). Divide by \(m\).

**Proof of attainment.**

Put \(t=m/a\). Choose a vector \(v\in[0,1]^m\) with its first \(\lfloor t\rfloor\) entries 1, its next entry \(t-\lfloor t\rfloor\) when needed, and all remaining entries zero.

Use all permutations of this vector as first-channel columns, each multiplied by \(a/m!\).

Every row sums to 1 because each coordinate has average value \(t/m\) across permutations. The sum of column maxima is exactly \(a\).

For every first output, order the column entries decreasingly.

The second channel distinguishes the first \(k\) indices perfectly. It reveals the next index with probability \(\alpha\). Otherwise it sends that index and all later indices to the first index's output.

Its sum of column maxima is \(k+\alpha=b\). The decoder achieves the weighted sum proved above.

For the constructed vector that sum is

\[
\min\{t,b,k+\alpha(t-k)\}.
\]

Multiplication by \(a/m\) gives exactly the displayed optimum. \(\square\)

For \(m=2\) and \(a=b=7/5\), this gives

\[
\frac12\left(\frac75+\frac25\frac35\right)=\frac{41}{50}.
\]

Thus the product law is a valid universal upper bound. It is also exact for the integer-ratio family. The corrected formula is the exact two-round law for real ratios.

### 1.9. Why the reciprocal-integer hypothesis matters

There is a short exact example.

Take two inputs and \(p=2/3\). Each mechanism outputs the correct input with probability \(2/3\) and the other input with probability \(1/3\).

The admissible priors have first-coordinate mass between \(1/3\) and \(2/3\).

For every such prior, one observation has optimal success \(2/3\). This follows directly from the two likelihood comparisons.

Take the prior \((2/3,1/3)\). With two independent observations, choose the second input exactly when both observations report it.

Success is

\[
\frac23\left(1-\frac19\right)+\frac13\frac49
=\frac{20}{27}.
\]

The suggested product bound is \(2/3=18/27\).

The violation factor is \(10/9\). This is larger than the factor found in the note's random search.

### 1.10. Prior art and impact

[Maximal leakage, equation (8), Lemma 3 and Lemma 5](https://arxiv.org/html/1903.01777v1) give the channel maximum formula and adaptive composition. I read the corresponding proof in Appendix C.

The reduction is short.

1. Restrict the channel to an \(m\)-element support.
2. For the uniform prior, multiply reconstruction probability by \(m\).
3. Identify the resulting sum of column maxima with exponentiated maximal leakage.
4. Apply adaptive composition.
5. Use the prior reduction in Section 1.7.

The [2018 operational leakage paper](https://arxiv.org/html/1807.07878v1) also gives the conditional leakage formula and the one-sided chain rule. Its Lemma 6 uses a conditional-independence hypothesis. The 2019 adaptive result is the closer citation.

I also checked [quantitative information flow under composition](https://arxiv.org/html/1611.00455v4) and [reconstruction robustness through hypothesis testing](https://arxiv.org/html/2307.03928v1). The latter composes Gaussian trade-off curves.

The additive failure and the exact real-budget optimum were **NOT FOUND**.

Theorem 2 of SecPE invokes domination of Gaussian experiments. It does not invoke Theorem 3. The additive counterexample alone therefore has no direct implication for the pipeline or the reported experiments.

The calibration issue in S3 is independent.

**Public wording**

> Under the indexed reconstruction interpretation used in Appendix C.1 of arXiv:2510.10990v1, the composition inequality in Theorem 3 fails. Two deterministic releases with \(p=10^{-4}\) and individual reconstruction bounds \(10^{-3}\) have joint reconstruction probability \(10^{-2}\). The stated upper bound is \(2\cdot10^{-3}\). The pipeline proof uses a separate dominating-pair argument.

## 2. S2. PE-means and the use of the private dataset size

### 2.1. Version-specific verdicts

I read both [v1](https://arxiv.org/html/2606.00342v1) and [v2](https://arxiv.org/html/2606.00342v2). Their dates are 29 May and 2 July 2026. [Version history](https://arxiv.org/abs/2606.00342)

| Version and example | Verdict | Reason |
|---|---|---|
| v1, Algorithm 2, add/remove, released histogram | **DEPENDS ON A READING** | The histogram fails with the natural keep-all completion. Size is also declared public. |
| v2, Algorithm 2, add/remove, released histogram | **DEPENDS ON A READING** | Same issue. |
| v1, Theorem III.1, final centroid, explicit implementation below | **DEPENDS ON A READING** | A permitted packing implementation and weighted mean give a violation. |
| v2, Theorem 3.1, final centroid, explicit implementation below | **DEPENDS ON A READING** | The same construction works with the changed initial population formula. |
| Both versions, original same-bin example, final centroid | **NOT CONFIRMED** | I obtain a small privacy-loss bound for this particular pair. |
| Both versions, public size and replacement, sensitivity 1 | **CONFIRMED AS PRINTED FAILS** as a sensitivity calculation under replacement | Moving one vote changes two coordinates. |
| Both versions, public size and replacement, final centroid | **DEPENDS ON A READING** | The explicit final-centroid example also works for replacement. |
| Both versions, fixed public size and literal add/remove restricted to that size | **NOT CONFIRMED** | There are no adjacent pairs in that restricted domain. |
| Separate published version | **NOT CONFIRMED** | I found no independently accessible published theorem text. |

### 2.2. What the theorems actually state

Both versions declare dataset size and dimension public.

Both then define adjacency through the addition or removal of one point.

Algorithm 2 computes nearest-neighbor counts. It adds independent Gaussian noise, sorts the counts, keeps the shortest prefix exceeding \(N\), and zeros later entries.

Algorithm 1 uses the resulting weights in weighted \(k\)-means. It returns the final cluster centers.

The initial population sizes are different.

* v1 uses \(kL\).
* v2 uses \(k(L+1)\).

The respective privacy proofs establish sensitivity 1 for the original count vector. They then treat the remainder of the procedure as post-processing of \(T\) Gaussian releases.

The theorem concerns Algorithm 1's returned centers. The histogram is an internal output in that algorithm.

Both versions have two further specification issues.

1. The minimum defining the retained prefix can be over an empty set. This happens with positive probability.
2. The printed noise notation uses \(\sigma I\). The proof describes \(\sigma\) as the standard deviation.

I use the standard-deviation convention for the main calculations. I test the literal covariance convention separately.

For the missing-prefix case, the primary completion retains all entries when the threshold is never crossed. This is the completion used by the note's simulation.

### 2.3. Modelling choices

| Choice | Verdict | Check |
|---|---|---|
| Add or remove one point | MATCHES THE PAPER | Both background sections expressly specify it. |
| Dataset size can vary across neighbors | MATCHES THE PAPER | This follows from the specified adjacency. |
| Treating the exact size as invariant public information | DIFFERS | Adjacent datasets have different sizes. |
| Fixed-size replacement adjacency | DIFFERS | This is an alternative meaningful interpretation of public size. |
| Independent Gaussian noise of standard deviation \(\sigma\) | MATCHES THE PAPER | Both privacy proofs use it. |
| Independent Gaussian noise of variance \(\sigma\) | MATCHES THE PAPER | This is the conventional reading of the displayed covariance in Algorithm 2. |
| Keeping all entries if the prefix does not exist | CANNOT TELL | The pseudocode gives no instruction for this event. |
| Observer sees the truncated histogram | MATCHES THE PAPER | This is the return value of Algorithm 2. |
| Observer sees this histogram as the final output of Algorithm 1 | DIFFERS | Algorithm 1 returns centers. |
| One cluster and one iteration | MATCHES THE PAPER | The theorem imposes no larger lower bounds. |
| Two initial candidates | MATCHES THE PAPER | Use \(L=2\) in v1 and \(L=1\) in v2. |
| Weighted one-means returns the weighted average | MATCHES THE PAPER | This is the unique minimizer for positive total weight. |
| Particular random proposals and retry count below | CANNOT TELL | The paper describes sphere packing but leaves these details open. |
| Exact real arithmetic for the returned center | MATCHES THE PAPER | The mathematical mechanism has real-valued outputs. |

### 2.4. The released histogram

Use the datasets

\[
h(D)=(N,0),\qquad h(D')=(N+1,0).
\]

Let \(Z_1,Z_2\) be independent \(N(0,\sigma^2)\) noises.

Consider the observable event \(E\) that an output entry is zero and the retained sum belongs to \((N,N+1]\).

Under \(D'\), a proper retained prefix must have sum greater than \(N+1\). When no prefix exists and all entries are retained, an exact zero has probability zero.

Therefore

\[
P_{D'}(E)=0.
\]

Under \(D\), up to null events,

\[
E=\{N<\max(N+Z_1,Z_2)\le N+1\}.
\]

Hence the exact probability is

\[
P_D(E)=
\Phi(1/\sigma)\Phi((N+1)/\sigma)
-\frac12\Phi(N/\sigma).
\]

For fixed \(\sigma\), this converges to

\[
\Phi(1/\sigma)-\frac12.
\]

Since the neighboring probability is zero, every finite \(\epsilon\) requires at least this event's probability as \(\delta\).

The limiting expression is a limit of this particular construction. It is not an exact global optimum over all datasets.

### 2.5. Independent Gaussian calibration

Write

\[
G(\epsilon,\mu)=
\Phi(\mu/2-\epsilon/\mu)
-e^\epsilon\Phi(-\mu/2-\epsilon/\mu).
\]

At \((\epsilon,\delta)=(1,10^{-5})\), solving \(G(1,\mu)=10^{-5}\) gives

\[
\mu=0.26805112321129421790303557237001373618860965790970.
\]

The corresponding results are as follows.

| Allocated rounds \(T\) | Standard deviation \(\sqrt T/\mu\) | Limiting one-round event probability |
|---:|---:|---:|
| 1 | 3.730631634815942 | 0.105670016271734 |
| 6 | 9.138143923584089 | 0.043569840232013 |
| 16 | 14.922526539263767 | 0.026714235768089 |

The two-bin, sixteen-round number rounds to \(0.027\). It does not by itself establish a strict lower bound of \(0.027\).

A three-bin example establishes that strict lower bound.

### 2.6. A certified \(0.027\) lower bound at the sixteen-round calibration

Let \(N=5000\), \(h=(N,0,0)\), and \(h'=(N+1,0,0)\). Let \(14<\sigma<15\).

Use the same event \(E\).

One sufficient event is

\[
0<Z_1\le1,\qquad Z_2,Z_3\le N.
\]

Its probability exceeds

\[
0.0265\cdot0.999^2.
\]

A disjoint sufficient event is

\[
1<Z_2<14,\quad Z_3\le0,\quad
-Z_2<Z_1\le1-Z_2.
\]

Here the first count does not cross the threshold. The second count makes the retained sum fall in \((N,N+1]\). The third count is zeroed.

Throughout the required intervals, the Gaussian density is at least \(0.23/15\).

Thus the second event has probability at least

\[
\frac{13}{2}\left(\frac{0.23}{15}\right)^2.
\]

Adding gives

\[
P_D(E)>
0.0265\cdot0.999^2+
\frac{13}{2}\left(\frac{0.23}{15}\right)^2
>0.027.
\]

Again \(P_{D'}(E)=0\).

I checked these inequalities using rational bounds on the normal CDF and density.

This establishes the requested strict inequality at the sixteen-round calibration.

### 2.7. Testing the original example with final centroids only

The original pair adds another vote to the already-populated bin.

Consider one cluster, two candidates, one iteration and the keep-all completion. Condition on the initial candidate locations. All votes go to the same candidate on both datasets.

Write the noisy counts as

\[
(N+Z_1,Z_2),\qquad (N+1+Z_1,Z_2).
\]

Except on a Gaussian tail event, the first candidate remains the largest.

The condition that the first count alone crosses the threshold is \(Z_1>0\) on both datasets.

If the first count crosses, the returned centroid is that candidate.

Otherwise the centroid is determined by the candidate pair and the ratio

\[
\frac{Z_2}{N+Z_1}
\quad\text{or}\quad
\frac{Z_2}{N+1+Z_1}.
\]

Reveal the common variable \(Z_1\) as additional information for the analysis.

For \(N=5000\) and \(Z_1\ge-2500\), the conditional Gaussian standard deviations of the ratios differ by a factor at most

\[
r=\frac{2501}{2500}.
\]

On the interval within seven standard deviations of the narrower Gaussian, the absolute log density ratio is at most

\[
\log r+\frac{49}{2}(r^2-1)<0.021.
\]

The probability outside the common interval is below \(10^{-10}\) in both directions. The exceptional events involving the first count have still smaller probability at the note's noise scales.

Thus this particular one-round pair satisfies a much stronger bound than \((1,10^{-5})\) for the final centroid, under this completion.

The note's zero-probability histogram event does not survive this weighted normalization.

A different neighboring pair does produce a centroid violation.

### 2.8. A final-centroid counterexample

This construction uses an actual weighted mean and random initial candidates. The observer receives only one vector.

It gives a theorem-level counterexample for a specified implementation. The remaining gap for an implementation-specific claim is the exact random initialization and missing-prefix behavior used by the authors.

#### Mechanism

Set

\[
R=1,\quad d=10^{30},\quad N=10^6,\quad
k=1,\quad T=1,\quad \epsilon=1,\quad\delta=10^{-5}.
\]

Use two initial candidates. Take \(\sigma=3.73063163481594\ldots\).

Use the following sphere-packing implementation.

* Begin with packing radius \(1/2\).
* Draw independent uniform proposals from the unit ball.
* Accept a proposal if it is sufficiently far from the boundary and previously accepted points, using the paper's \(a\) and \(2a\) conditions.
* Halve \(a\) after one unsuccessful proposal.
* Continue until two proposals have been accepted.

This follows the specified packing procedure with a fixed retry count of one.

Use all weights if no prefix crosses. The argument also permits clipping negative weights to zero in that case.

Let the two accepted points be \(U,V\).

#### Datasets

Take \(N\) points along the positive first coordinate axis. Their radii can all be distinct and lie in \([0.9,1]\).

For add/remove, add the point \(-e_1\).

For replacement, replace one positive point by \(-e_1\).

With probability greater than \(1-10^{-7}\) over initialization and the harmless Gaussian tails considered below, all positive points vote for the same candidate. The negative point votes for the other candidate.

Call the majority candidate \(U\). The count vectors are then

\[
D:(N,0),
\]

\[
D'_a:(N,1),\qquad
D'_r:(N-1,1).
\]

The positions of the candidates remain hidden.

#### Why the geometric event has high probability

Consider the first 140 independent proposals.

A uniform unit-ball proposal has radius below \(1-\gamma\) with probability at most \(e^{-d\gamma}\).

Take \(\gamma=10^{-27}\). A union bound controls all radial deviations.

For independent uniform directions, the expected squared inner product is \(1/d\). Therefore the probability that its absolute value exceeds \(10^{-5}\) is at most \(10^{10}/d\).

The first coordinate of a uniform direction has density bounded by \(\sqrt d\) in this dimension. This follows from its density proportional to \((1-x^2)^{(d-3)/2}\), or the usual gamma-ratio bound.

Conditional on both radii being at least \(1-\gamma\), the probability that the two first coordinates are so close that the radial difference changes the ordering of distances to points on the two opposite rays is at most

\[
5\gamma\sqrt d=5\cdot10^{-12}.
\]

Indeed, comparing squared distances to \(te_1\) gives

\[
\|U\|^2-\|V\|^2-2t(U_1-V_1).
\]

The radial squared difference is at most \(2\gamma\). The signs for every \(0.9\le t\le1\) and for \(t=-1\) are opposite whenever \(|U_1-V_1|>2\gamma/1.8\).

The preceding density bound gives the claimed exceptional probability.

If two proposals have not yet been accepted after 138 trials, at least 137 trials have failed. The packing radius is then at most \(2^{-138}\).

The last two proposals meet the boundary condition except with probability at most \(2d\,2^{-138}\). The inner-product and radial conditions ensure adequate separation from every previous accepted proposal.

A union bound gives

\[
\binom{140}{2}
\left(\frac{10^{10}}{d}+5\cdot10^{-12}\right)
+2d\,2^{-138}
+140e^{-1000}
<5\cdot10^{-8}.
\]

The probability that either Gaussian noise has magnitude above 39 is below \(10^{-20}\).

I use \(10^{-7}\) as the combined error allowance.

#### What the observer can recover

Let the noisy weights be \(A,B\), where \(A\) is the majority weight.

When both are retained, the centroid is

\[
C=(1-w)U+wV,\qquad w=\frac{B}{A+B}.
\]

The observer computes

\[
H(C)=N(1-\|C\|).
\]

On the good geometric and noise event, with positive minority weight,

\[
|H(C)-B|<0.01.
\]

Here is a direct bound.

The majority weight differs from \(N\) by at most 40, and \(|B|\le40\). Thus

\[
|Nw-B|\le\frac{40\cdot80}{N-80}<0.00321,
\qquad |w|\le\frac{40}{N-80}.
\]

For \(0\le w\le40/(N-80)\), expand \(\|C\|^2\). Comparing it with \((1-w)^2\) gives

\[
\left|\|C\|-(1-w)\right|
\le
\frac{2\gamma+w^2+2w\,10^{-5}}{1-w}.
\]

After multiplication by \(N\), the right-hand side is below \(0.0025\).

Together these give the claimed \(0.01\) allowance.

A lone retained majority candidate has \(H(C)\le N\gamma\). A retained negative minority weight cannot produce \(H(C)>12\) on the good event.

#### The distinguishing event

Use only

\[
F=\{H(C)>12\}.
\]

Under \(D\), obtaining this event requires both

\[
Z_1\le0,\qquad Z_2>11.99.
\]

Thus

\[
P_D(F)\le\frac12\Phi(-11.99/\sigma)+10^{-7}.
\]

Under either alternative dataset, a sufficient event is

\[
-11<Z_1\le1,\qquad 11.01<Z_2\le39.
\]

For add/remove, the majority count is \(N+Z_1\) and the threshold is \(N+1\).

For replacement, the majority count is \(N-1+Z_1\) and the threshold is \(N\).

In both cases the first count stays below the threshold and the sum crosses it. The minority weight exceeds \(12.01\). The final centroid belongs to \(F\).

Therefore

\[
\begin{aligned}
P_{D'}(F)\ge{}&
[\Phi(1/\sigma)-\Phi(-11/\sigma)]\\
&\cdot[\Phi(-11.01/\sigma)-\Phi(-39/\sigma)]
-10^{-7}.
\end{aligned}
\]

My high-precision computation gives the following bounds before the geometric error allowance.

| Quantity | Value |
|---|---:|
| Alternative probability lower bound | 0.000955940489340785 |
| Original probability upper bound | 0.000327325589134874 |
| Difference after multiplication by \(e\) and the error allowance | 0.000065805460222959 |

For a direct rational certificate, it suffices to establish

\[
P_{D'}(F)>0.000953-10^{-7},
\qquad
P_D(F)<0.000328+10^{-7}.
\]

Using \(e<2.72\),

\[
P_{D'}(F)-eP_D(F)>0.00006>10^{-5}.
\]

I verified those rational inequalities independently.

Consequently, the final centroid alone violates \((1,10^{-5})\)-DP in both adjacency experiments for the specified implementation.

The event uses the norm of the released vector. It requires no observation of initial candidates, noisy counts, cluster assignments or internal randomness.

#### Literal covariance reading

If the covariance in Algorithm 2 is literally \(\sigma I\), the actual standard deviation is approximately \(1.931484308716\).

Use \(H(C)>5\) and the corresponding thresholds \(4.99\) and \(5.01\).

The resulting lower bound on the privacy deficit is approximately \(0.00620489\). Rational CDF estimates certify a deficit above \(0.005\).

This interpretation also admits a final-centroid violation.

#### Practical relevance

The histogram example uses ordinary noise scales and an ordinary dataset size.

The centroid example uses an extremely high dimension and one iteration. It establishes an existential failure of a general guarantee under the specified choices.

I found no evidence that this geometry occurs in the reported experiments.

### 2.9. Public size and the replacement interpretation

When the exact size is fixed, the natural neighboring relation replaces one point.

For fixed candidates, moving a vote from bin \(i\) to bin \(j\) changes the histogram by

\[
e_j-e_i.
\]

For \(i\ne j\),

\[
\|e_j-e_i\|_2=\sqrt2.
\]

This is attained whenever two different voting regions are reachable.

The exact Gaussian parameter for a raw histogram with standard deviation \(\sigma\) is then

\[
\mu_{\mathrm{hist}}=\frac{\sqrt2}{\sigma}.
\]

For \(T\) adaptive rounds, the universal bound is

\[
\mu_{\mathrm{transcript}}=\frac{\sqrt{2T}}{\sigma}.
\]

It is attained for repeated fixed candidates and a pair of records that always vote for different candidates.

The exact sensitivity and the Gaussian composition argument are already available in related forms in the local library.

At the printed calibration for \(\epsilon=1,\delta=10^{-5}\), I get

\[
\epsilon_{\mathrm{replacement}}
=1.46516996035542061045509717570867227282200595317266.
\]

Keeping \(\epsilon=1\) instead gives

\[
\delta_{\mathrm{replacement}}
=0.00079810516284005723162962838896235848048747795394330.
\]

These are exact Gaussian transcript calculations, up to the displayed numerical precision.

They are upper bounds for the final centroids. An equality claim for the final output would require an additional sharpness argument.

The replacement sensitivity is explicitly identified in [Zero-Budget Denoising, Section 3](https://arxiv.org/html/2612.29134v1). That paper fixes the vote total and uses bounded adjacency. Its discussion of the projection cites PE-means.

I also read the linear-query sensitivity identity in [Soft Voting, Lemma 5.1](https://arxiv.org/html/2610.11285v1).

### 2.10. Failing proof steps and complete repairs

Under add/remove, the first incorrect inference occurs in Step 2. Both versions claim that Gaussian noise addition is the only operation accessing private information.

The exact size used by Algorithm 2 is an additional private statistic under that adjacency.

Step 3 consequently lacks the required post-processing premise.

Under replacement, Step 1 gives the wrong sensitivity.

There are two separate valid theorem statements.

**Repair A. Add/remove.**

Fix all public parameters independently of the private size. In particular, replace the threshold \(N\) by a fixed public threshold \(H\). Use a total, measurable rule when no prefix crosses.

Fix the functions determining iteration count, initial population size, initialization, and variation independently of the private dataset or as post-processing of previous protected releases.

For a fixed history, adding one point changes the unperturbed count vector by one standard basis vector. Its norm is 1.

The conditional Gaussian release is \(1/\sigma\)-GDP.

All later operations in that round use only the protected release, public information, previous outputs, and fresh independent randomness.

Adaptive GDP composition gives \(\sqrt T/\sigma\)-GDP. Applying the Gaussian privacy profile gives the asserted \((\epsilon,\delta)\) guarantee. Post-processing preserves it for the final centers. \(\square\)

The experimental choice of \(L\) as a function of exact \(N\) must also be addressed for this interpretation.

**Repair B. Public size and replacement.**

Keep the threshold \(N\). Define adjacency by replacing one point. Use

\[
\sigma=\frac{\sqrt{2T}}{\mu},
\]

where \(G(\epsilon,\mu)=\delta\).

For every fixed history, the raw change is \(e_j-e_i\), possibly zero. Its norm is at most \(\sqrt2\).

The conditional Gaussian mechanism is \(\sqrt2/\sigma\)-GDP. Thresholding and every subsequent operation use public data or previously released information.

Adaptive composition gives exactly the required upper bound \(\mu\). \(\square\)

For the high-dimensional extension, normalize the sum by \(R\).

Under add/remove, the concatenated sum and count contribution has squared norm at most \(1+1=2\).

Under replacement within one cluster, the normalized sum changes by at most 2 and the count stays fixed. Across clusters, the two sum contributions have total squared norm at most 2, and the count difference has squared norm 2.

Thus the replacement joint sensitivity is at most 2.

The \(T-2\) histogram rounds and this terminal operation have total squared GDP parameter at most

\[
\frac{2(T-2)+4}{\sigma^2}=\frac{2T}{\sigma^2}.
\]

The public-size repair therefore covers the high-dimensional variant as well, assuming the projection, radius handling and assignments satisfy the stated conditional sensitivity requirements.

### 2.11. Experiments and prior art

The experimental section fixes \(\delta=N^{-1.1}\), uses budgets including \(0.25,0.5,1,2,4\), and describes data-dependent normalization and radius calculations for benchmarking. [PE-means v2, Section 4](https://arxiv.org/html/2606.00342v2)

The note's fixed \(\delta=10^{-5}\) is a useful reference calculation. It is not the exact experimental rule on every dataset.

The paper also acknowledges that the benchmark uses nonprivate radius information.

The sensitivity correction affects the interpretation of privacy labels and the noise required for an equivalent formal guarantee. The observed clustering losses remain measurements of the executed algorithms.

I found no accessible erratum or prior report of the specific truncation event or the final-centroid construction.

**Public wording**

> Algorithm 2 of arXiv:2606.00342v1 and v2 uses the exact input size after Gaussian perturbation. Under the stated add/remove adjacency, this operation requires additional justification. With the keep-all completion when no prefix crosses, a three-bin example at the sixteen-round calibration for \((1,10^{-5})\) requires \(\delta>0.027\) for the released histogram. A separate one-round weighted-centroid construction also violates the target guarantee under the specified initialization. Under fixed-size replacement, the raw histogram sensitivity is \(\sqrt2\).

## 3. S3. SecPE joint release of counts and centers

### 3.1. Version-specific verdicts

| Version and example | Verdict | Reason |
|---|---|---|
| [v1](https://arxiv.org/html/2510.10990v1), Theorem 1 and Appendix Theorem 5, Gaussian domination | **CONFIRMED AS PRINTED FAILS** under independent output noises | The standardized count and center displacements contribute jointly. |
| v1, note's rate-one numerical example using the experimental prior and ratio | **DEPENDS ON A READING** | The note supplies the rate externally. Algorithm 1 computes it. |
| v1, four-secret example below | **CONFIRMED AS PRINTED FAILS** under the indexed game | The example uses the printed sampling formula and bounded embeddings. |
| v1, \(p=10^{-4},r/p=10\), 800 clusters | **CONFIRMED AS PRINTED FAILS** under the indexed game | The sampling probabilities are derived from Algorithm 1. |
| v1, Theorem 2, specific one-round synthetic-text construction | **DEPENDS ON A READING** | It uses an admissible public candidate generator, Euclidean distance and the indexed game. |
| v1, actual experimental generators and datasets | **NOT CONFIRMED** | I have no reconstruction result for those models or datasets. |
| ICLR 2026 published theorem text | **NOT CONFIRMED** | The publisher page contains the abstract and a paper download. |

### 3.2. Mechanism and modelling choices

Algorithm 1 computes individual weights under secret-specific constraints. It then computes inclusion probabilities

\[
\rho_i=\frac{w_i}{(\max_jw_j)\sum_jw_j}.
\]

It calibrates a scalar Gaussian mixture using the number of sampled records carrying the protected secret.

Algorithm 2 combines clipped private vectors with public clusters. For cluster \(k\), it releases a noisy count and noisy center. The count standard deviation is \(\sigma\). The center standard deviation in each coordinate is \(2R\sigma/n_k\).

Theorem 1 states that the complete output of Algorithm 2 satisfies secret protection when calibrated with \(T=1\).

Appendix Theorem 5 repeats this statement and supplies its proof.

| Choice | Verdict | Check |
|---|---|---|
| Count and center observed jointly | MATCHES THE PAPER | Both form the stated output of Algorithm 2. |
| Public center and size known | MATCHES THE PAPER | They are obtained from public data. |
| Independent count and center noises | MATCHES THE PAPER | This is the ordinary implementation of the separate Gaussian draws. Correlation is unspecified. |
| Private vectors clipped to radius \(R\) | MATCHES THE PAPER | Explicit hypothesis. |
| Public centers bounded by \(R\) | CANNOT TELL | The theorem expressly clips private vectors. Its proof uses the same bound for public centers. |
| Public centers of norm exactly \(R\) in my examples | MATCHES THE PAPER | These satisfy even the additional bound used in the proof. |
| Arbitrarily supplied sampling rate | DIFFERS | Algorithm 1 provides a formula. |
| Sampling rates derived below | MATCHES THE PAPER | They follow from its displayed formula. |
| Indexed secret-value substitutions | MATCHES THE PAPER | This is the reconstruction game used in Theorem 3 and Hush!. |
| Compare a private contribution with its deletion | MATCHES THE PAPER | The appendix uses a dataset with secret-containing records removed. |
| \(h\) equal to the unadjusted distance divided by \(2R\) at finite \(n_k\) | DIFFERS | The changing denominator introduces an extra factor. |
| Final released texts observed in Algorithm 3 | MATCHES THE PAPER | They are the stated pipeline output. |

### 3.3. Exact finite-size Gaussian parameter

Consider an anchor of public size \(n>0\). Suppose the current total before adding one record is \(n+m\). Denote its current center by \(c\).

Adding the clipped vector \(x\) changes the center by

\[
\frac{x-c}{n+m+1}.
\]

Whiten the joint output using its coordinate standard deviations.

The count displacement is \(1/\sigma\). The center displacement has norm

\[
\frac{n\|x-c\|}{2R(n+m+1)\sigma}.
\]

The exact joint Gaussian parameter is therefore

\[
\boxed{
\mu_{\mathrm{joint}}
=\frac1\sigma
\sqrt{1+
\left(\frac{n}{n+m+1}
\frac{\|x-c\|}{2R}\right)^2}.
}
\]

Here exactness concerns the pair of Gaussian distributions conditional on inclusion and the other fixed contributions.

For \(m=0\), writing \(h=\|x-c\|/(2R)\), the finite expression is

\[
\frac1\sigma\sqrt{1+\left(\frac{n}{n+1}h\right)^2}.
\]

The note's formula follows as \(n\to\infty\).

For any finite \(n\), the correction is strict when \(h>0\).

For bounded public and private vectors, the universal add/remove sensitivity is at most \(\sqrt2\) after whitening by the relative noise scales. The value \(\sqrt2\) is a least upper bound over unbounded public cluster sizes. It is approached by opposite vectors.

### 3.4. The failing proof step

Appendix Theorem 5 separately bounds the contribution to the count and the contribution to the center.

It then applies the scalar domination statement to the joint output.

For independent Gaussian coordinates, a displacement \(v\) is governed by its Euclidean norm after whitening. The coordinate bounds do not permit replacing that norm by the largest individual norm.

The failure already occurs with one public record, one private record and one-dimensional embeddings.

Take

\[
R=1,\quad n=1,\quad c=-1,\quad x=1,\quad \sigma=1.
\]

The count displacement is 1. The center changes from \(-1\) to 0. Its standard deviation is 2.

The joint standardized displacement is

\[
(1,1/2).
\]

Its norm is \(\sqrt5/2>1\).

Consequently the joint release fails the proposed scalar Gaussian domination.

The count bound and the individual center bound remain correct here.

This example alone establishes the error in the domination argument. A reconstruction-game violation needs additional analysis.

### 3.5. Independent reproduction of the note's idealized calculations

For inclusion probability \(q\), let

\[
B_{q,\mu}(p)
=(1-q)p+q\Phi(\Phi^{-1}(p)+\mu).
\]

This follows because the likelihood ratio of the mixture against the centered Gaussian is increasing in the shifted coordinate.

Calibrate \(\mu\) using \(B_{q,\mu}(p)=r\). Replace \(\mu\) by the joint parameter.

For \(q=1\), \(p=10^{-4}\) and the large-\(n\) approximation, my independently computed ratios are as follows.

| \(r/p\) | \(h=0.25\) | \(h=0.5\) | \(h=1\) |
|---:|---:|---:|---:|
| 2 | 1.02107145 | 1.08309011 | 1.32081807 |
| 10 | 1.06714244 | 1.28060548 | 2.32899110 |
| 50 | 1.10647851 | 1.46509398 | 3.55265084 |

For \(q=1/2\) and \(r/p=10\), the ratios are \(1.07968219\), \(1.33964816\) and \(2.72231120\).

I also independently reproduced the \(10^4\)-cluster orthogonal-shift success probabilities for \(r/p=10\).

| \(h\) | Success | Success divided by \(r\) |
|---:|---:|---:|
| 0.25 | 0.001004376630290 | 1.00437663 |
| 0.5 | 0.001200085679240 | 1.20008568 |

These calculations correctly describe the idealized experiment. The sampling formula and finite denominator need separate treatment.

### 3.6. A four-secret counterexample using the printed sampling formula

This is the shortest direct reconstruction example I found for SecPE.

**Statement.** There are four candidate inputs, one protected secret slot, four public clusters, and a one-round configuration satisfying the displayed weight constraints and sampling formula for which the output of Algorithm 2 exceeds its reconstruction budget.

**Construction.**

Take

\[
p=\frac14,\qquad
r=\Phi(\Phi^{-1}(1/4)+1).
\]

The secret weight constraint is

\[
\eta=\Phi^{-1}(1-p)-\Phi^{-1}(1-r)=1.
\]

There is only one private record. The maximizing weight is 1. Algorithm 1 gives \(\rho=1\).

The scalar Gaussian calibration gives \(\sigma=1\).

Use five orthonormal vectors \(e_0,e_1,\ldots,e_4\). Put

\[
a=\frac{49}{50},\qquad b=\sqrt{1-a^2}.
\]

Take \(R=1\). The four public anchors, each with \(n=100\) records, are

\[
c_i=-ae_0+be_i.
\]

The four possible private records are

\[
x_i=ae_0+be_i.
\]

All vectors have norm 1.

The true private record \(x_i\) is strictly closest to anchor \(c_i\). In fact,

\[
\|x_i-c_i\|^2=4a^2,
\]

whereas the squared distance to each different anchor is \(4a^2+2b^2\).

The same assignment holds if the implementation compares with initial public sums, since all public sizes are equal.

Under candidate input \(i\), only cluster \(i\) receives the private contribution.

Whiten all noisy outputs relative to the common public baseline.

The nonzero shift in cluster \(i\) has length

\[
v=\sqrt{1+(98/101)^2}>1.39.
\]

These shifts lie in mutually orthogonal information coordinates because they belong to different cluster output blocks.

The attacker projects each cluster's noisy block onto its known shift direction and chooses the largest score.

Conditional on input \(i\), the score of the true cluster is \(N(v,1)\). The other three scores are independent \(N(0,1)\).

Success is

\[
W_4(v)=\int \phi(z)\Phi(z+v)^3\,dz.
\]

**Certified lower bound.**

For \(j=-12,\ldots,11\), restrict \(z\) to the interval \([j/4,(j+1)/4]\).

Monotonicity gives

\[
W_4(v)\ge
\sum_{j=-12}^{11}
\left[\Phi((j+1)/4)-\Phi(j/4)\right]
\Phi(j/4+1.39)^3.
\]

I evaluated a rational lower enclosure for that finite sum. It exceeds

\[
0.63246667.
\]

For the budget, \(\Phi(-0.67)>1/4\) implies

\[
\Phi^{-1}(1/4)<-0.67.
\]

Therefore

\[
r<\Phi(0.33)<0.63.
\]

Thus the reconstruction probability exceeds the budget.

Every Gaussian probability inequality used here has a rational certificate. The construction does not require rate approximation, an infinite cluster size or an unbounded public anchor. \(\square\)

### 3.7. An experimental-budget counterexample with 800 clusters

Set

\[
p=10^{-4},\qquad r=10^{-3}.
\]

There are two private records. Each carries a separate secret slot. Use the same budget for both.

The LP constraints are individual and attain their maxima at

\[
w_1=w_2=\eta
=\Phi^{-1}(r)-\Phi^{-1}(p).
\]

Numerically,

\[
\eta=0.62878417928786702285326079440109909912631121640635.
\]

The printed sampling formula gives

\[
q=\frac1{2\eta}
=0.79518540139842218562414090675184238894916004052676.
\]

This is a valid probability.

For each secret, Algorithm 1 calibrates a Bernoulli Gaussian mixture. Write \(\mu=1/\sigma\). The equation is

\[
(1-q)p+q\Phi(\Phi^{-1}(p)+\mu)=r.
\]

Hence

\[
\mu=0.69124254230571324977306776616104664468\ldots
\]

Use \(K=799\) informative clusters and one additional fixed cluster.

Take the geometry from Section 3.6 for the informative anchors, all with \(n=100\). The additional anchor is \(-e_0\). Its private record is fixed at \(-e_0\).

Process the additional private record first. It affects only its own cluster. The variable private record then goes to its intended anchor. This ordering also permits the literal updated-sum interpretation of the pseudocode.

Choose 10,000 equiprobable distinct inputs for the variable secret. Map them onto the 799 informative vectors, using every vector at least once. Different texts may have identical embeddings.

The attacker chooses one representative input per informative cluster.

When the variable record is sampled, the informative score shift is

\[
v=\mu\sqrt{1+(98/101)^2}
=0.96315572050107279320423250207994781119\ldots
\]

When it is not sampled, the informative scores have their common baseline law.

The attack success is exactly

\[
\boxed{p\left(1-q+qK W_K(v)\right).}
\]

The factor \(pK\) accounts for the inputs that are the attacker's chosen representatives.

My integration results are as follows.

| Total public clusters | Informative clusters | Reconstruction success | Budget |
|---:|---:|---:|---:|
| 400 | 399 | 0.000957776135191 | 0.001 |
| 800 | 799 | 0.001158118956045 | 0.001 |
| 2,000 | 1,999 | 0.001468533044644 | 0.001 |
| 4,000 | 3,999 | 0.001741968939409 | 0.001 |

The 800-cluster violation has a separate rigorous certificate.

Let \(M_K\) be the maximum of \(K\) independent standard normals. Changing measure gives

\[
KW_K(v)=
\mathbb E\exp(vM_K-v^2/2).
\]

The quantile enclosures give

\[
0.79<q<0.8,\qquad 0.959<v<1.
\]

For \(x\ge1\),

\[
\exp(vx-v^2/2)\ge
\exp(0.959x-0.959^2/2).
\]

For \(j=10,\ldots,50\), put \(x_j=j/10\). Let \(L_j\) be the degree-22 exponential Taylor lower bound at \(0.959x_j-0.959^2/2\). Put \(L_9=0\).

Using the nested events \(M_K\ge x_j\),

\[
KW_K(v)\ge
\sum_{j=10}^{50}(L_j-L_{j-1})
[1-\Phi(x_j)^K].
\]

I rounded each lower bound on the Gaussian upper tail downward to a rational with denominator \(10^{12}\). I evaluated the powers and the remaining sum using exact rational arithmetic.

For \(K=799\) the resulting lower bound is

\[
1-q+qKW_K(v)>10.86984457.
\]

Therefore the reconstruction probability is strictly greater than \(0.001086984457\).

This disproves the proposed necessity of approximately 10,000 clusters for the attack.

The 800-cluster configuration uses one of SecPE's reported cluster counts and the reported prior and budget ratio. Its embedding geometry and private secret incidence are constructed. The paper's measured embeddings were not tested.

### 3.8. A counterexample for the final synthetic texts

I also checked whether the joint-release failure can survive the pipeline's candidate selection.

The following construction does so for \(T=1\).

It uses the Euclidean-distance interpretation and a public candidate generator with specified output support.

#### Parameters

Use \(p=10^{-4}\), \(r=10^{-3}\), and the two-record calibration from Section 3.7.

Use 10,000 informative anchors and one additional fixed anchor. Set \(n=10^6\) for every public cluster.

Use the previous geometry

\[
c_i=-ae_0+be_i,\qquad x_i=ae_0+be_i,
\]

with \(a=0.98\).

The 10,000 informative private inputs are now in one-to-one correspondence with the informative anchors.

Let \(N_{\mathrm{syn}}=140\).

#### Public candidate construction

For each informative anchor, generate two distinct public candidate texts. Set their embeddings to

\[
u_i^\pm=
c_i+\left(\frac{2\sigma\cdot2.3}{n}\pm\frac1n\right)e_0.
\]

Both embeddings lie inside the unit ball. They remain distinct after clipping.

Add a candidate at the fixed auxiliary anchor. Additional candidates can be placed away from all the anchor neighborhoods.

The required population size can be obtained by choosing a sufficiently large integer \(L\). The generation procedure is independent of private data.

Outside a negligible Gaussian tail event, each informative noisy center chooses one of its own pair of candidates.

Its choice is \(u_i^+\) exactly when its standardized center displacement in direction \(e_0\) exceeds 2.3.

The remaining clusters choose their corresponding candidates.

All noisy sizes are positive except with negligible probability.

Consequently, the final 140 texts identify the largest 140 noisy counts. For each selected informative cluster, the identity of its selected text also reveals one threshold comparison of its noisy center.

The attacker receives only these texts.

#### Reconstruction attack

Among the returned informative positive candidates \(u_i^+\), pick one uniformly. Guess its index. If none occur, make any fixed guess.

Let \(b_0=\Phi(-2.3)\).

Conditional on the variable private record being sampled, sufficient events for identifying its cluster are as follows.

1. Its standardized noisy count exceeds 2.3.
2. At most 138 of the other informative counts exceed 2.3.
3. Its standardized center displacement exceeds 2.3.
4. The randomized guess selects its positive candidate.

The first probability exceeds \(0.053\), since \(\mu>0.689\).

For the second, the number of competing informative counts above the threshold is binomial with mean below 108. The auxiliary cluster can consume one additional place.

A standard binomial upper-tail bound gives

\[
\Pr(X\ge139)
\le\exp\left(-\frac{31^2}{247}\right)<0.03.
\]

The success probability for the second event exceeds \(0.97\).

For the third event, the standardized center shift is

\[
\mu\frac{0.98n}{n+1}>0.668.
\]

The event probability exceeds \(\Phi(-1.632)>0.051\).

Given the count selection and the true positive candidate, at most 139 other positive candidates compete with it.

Their positive indicators are independent of their counts. The expected chance of choosing the true one is bounded below by

\[
\mathbb E\frac1{1+\operatorname{Bin}(139,b_0)}
=\frac{1-(1-b_0)^{140}}{140b_0}.
\]

Since \(b_0<0.0108\), this quantity exceeds \(1/2\).

The geometry error can be bounded below \(10^{-7}\). The candidate pairs are separated from other anchor neighborhoods by a fixed positive distance, while the coordinate noise standard deviation is below \(3\cdot10^{-6}\).

For example, requiring the relevant coordinate noises to have magnitude below \(0.001\) ensures the nearest-candidate comparisons. A union bound over all coordinates gives an error much smaller than the allowance.

Therefore the reconstruction probability is greater than

\[
0.79\cdot0.053\cdot0.97\cdot0.051\cdot\frac12-10^{-7}
=0.00103555445.
\]

This exceeds \(r=0.001\).

I verified the displayed lower bound using rational arithmetic and rational Gaussian CDF enclosures.

A separate high-precision evaluation using the binomial probabilities gives a sufficient-event lower bound of approximately \(0.00116047\) before the geometric allowance.

#### Scope

This establishes a final-text counterexample for the specified public candidate generator, distance function, independent noise model and indexed secret game.

The proof does not require access to the internal count or center values.

The number of informative clusters and the construction of candidate embeddings differ substantially from the reported experimental pipeline.

I found no basis for claiming that this attack works with the paper's actual language models.

### 3.9. A complete repair

A sufficient repair under the intended common-reference reconstruction analysis is to multiply Algorithm 1's calibrated standard deviation by \(\sqrt2\).

The hypotheses need to include the following.

* Public cluster centers and all contributing vectors have norm at most \(R\).
* Assignments are made using fixed public anchors.
* Public cluster sizes are positive.
* The weights, sampling laws and calibration are invariant under changes to the protected secret values.
* Sampling and Gaussian noise are independent as used in the analysis.
* Removing the protected contributions leaves a common reference experiment for every candidate secret.
* The sampling probabilities are valid.

The weight formula does not automatically give valid probabilities for every conceivable LP optimum. That condition must be made explicit or enforced by a separately proved sampling procedure.

**Proof for one record.**

The normalized count sensitivity is 1. The normalized center sensitivity is at most 1, since

\[
\frac{n}{n+m+1}\frac{\|x-c\|}{2R}\le1.
\]

The joint sensitivity is at most \(\sqrt2\).

Increasing the standard deviation by \(\sqrt2\) gives a joint Gaussian parameter at most the original scalar \(1/\sigma\).

**Proof for multiple sampled records.**

Condition on the background contributions. Let \(\ell\) protected records be sampled.

Add them one at a time. Fixed public anchors ensure that adding a protected record does not change the assignment of previous records.

Each normalized joint displacement has norm at most \(\sqrt2\). The triangle inequality bounds their total norm by \(\sqrt2\ell\).

After the repaired noise scaling, the conditional Gaussian experiment is dominated by the scalar Gaussian shift \(\ell/\sigma\).

For an event with reference probability \(x\), the conditional probability is at most

\[
\Phi(\Phi^{-1}(x)+\ell/\sigma).
\]

Average over the sampling law. The reference probability remains the same for every protected sample subset. The resulting upper bound is the blow-up curve of the scalar mixture used by Algorithm 1, because all of its shifted components have increasing likelihood ratio and the same optimal upper-tail events.

Averaging over the common background randomness preserves domination by concavity of the blow-up curve.

**Composition.**

Conditional on a previous history, the same one-round domination holds. A binary experiment dominated in the testing order by another binary experiment can be simulated from it using a common randomized post-processing kernel.

Apply those kernels sequentially to independent scalar reference experiments, with the kernel at each step chosen from the simulated history.

This proves domination by the \(T\)-fold scalar experiment. The same conclusion follows from standard adaptive composition of dominating pairs.

**Conversion to secret reconstruction.**

Let \(Q\) be the common reference law. For an attack, write \(E_i\) for the event that it guesses \(i\). Let \(P_i\) be the release law under secret \(i\).

If \(B\) is the dominating blow-up curve,

\[
\begin{aligned}
\sum_i\pi_iP_i(E_i)
&\le\sum_i\pi_i B(Q(E_i))\\
&\le B\left(\sum_i\pi_i Q(E_i)\right)\\
&\le B(p).
\end{aligned}
\]

The second step uses concavity. The third uses disjointness of the guessing events and \(\pi_i\le p\).

The calibrated scalar experiment has \(B(p)\le r\). This proves the corrected secret-protection guarantee. \(\square\)

The repaired proof also explains why Lemma 3.2's intended Gaussian-to-reconstruction implication survives. It requires a valid common comparison experiment or the corresponding pairwise privacy premise.

### 3.10. Experiments and prior art

SecPE reports \(p=10^{-4}\), ratios \(2,10,50\), cluster counts reaching 4000, and five or ten iterations. It also states that it approximates the Gaussian mixture by a single Gaussian for numerical stability. [SecPE, Section 4](https://arxiv.org/html/2510.10990v1)

The 800-cluster example matches the prior, ratio and one reported cluster count. It uses a single round and a specially constructed geometry.

The experiment's mixture approximation is an additional issue. I did not verify its numerical implementation.

The utility, timing and classification measurements remain empirical results. The argument establishing equal reconstruction guarantees across compared methods requires repair.

The joint Gaussian norm calculation follows from established Gaussian hypothesis testing. I found no earlier report applying it to the count and center in SecPE.

I read the relevant discussions in [Distributed and Private Textual Data Synthesis from Embeddings](https://arxiv.org/html/2609.10104v2), 17 September 2026, and [Soft Voting for Policy-Aware Private Data Synthesis](https://arxiv.org/html/2610.11285v1), 8 October 2026. Neither inspected discussion reports this issue.

**Public wording**

> In arXiv:2510.10990v1, Algorithm 2 releases both a noisy cluster size and a noisy center. Under independent Gaussian noises, the joint standardized displacement can exceed the scalar displacement used in the proof of Theorem 1. An indexed reconstruction example with bounded embeddings, 800 public clusters, \(p=10^{-4}\), and \(r=10^{-3}\) exceeds the stated reconstruction budget using Algorithm 1's displayed sampling formula. The example concerns a constructed input family.

## 4. S4. Releasing only the Gaussian winner

### 4.1. Exact statement

Let \(n\ge1\), \(\sigma>0\), and let \(h\in\mathbb N^n\).

Define

\[
M_\sigma(h)=\arg\max_{1\le i\le n}(h_i+\sigma Z_i),
\]

where the \(Z_i\) are independent standard normals.

Adjacent histograms have the form \(h,h+e_i\).

For fixed \(\epsilon\ge0\), let \(\delta_n^\star(\epsilon,\sigma)\) be the supremum of the two directed hockey-stick divergences over all such histograms, changed coordinates and output events.

Then

\[
\boxed{
\sup_{n\ge1}\delta_n^\star(\epsilon,\sigma)
=G(\epsilon,1/\sigma).
}
\]

Moreover, for every fixed finite \(n\),

\[
\boxed{
\delta_n^\star(\epsilon,\sigma)
<G(\epsilon,1/\sigma).
}
\]

The second statement is stronger than pointwise nonattainment. It allows all integer histograms with a fixed number of candidates.

### 4.2. Upper bound

The full noisy histogram is a Gaussian release with displacement \(e_i\) and independent noise of standard deviation \(\sigma\).

Its exact Gaussian parameter is \(1/\sigma\). Its exact privacy deficit is \(G(\epsilon,1/\sigma)\).

The winner is a measurable function of the full release. Data processing yields the upper bound. \(\square\)

### 4.3. Reduction to a random binary threshold

Fix the changed coordinate \(i\).

Condition on every other noisy coordinate. Write

\[
M=\max_{j\ne i}(h_j+\sigma Z_j).
\]

Let \(J\) be the winning index among the other candidates.

Conditional on those other noises, the output is either \(i\) or \(J\). It equals \(i\) exactly when its noisy count exceeds \(M\).

Set

\[
t=\frac{h_i-M}{\sigma},\qquad \mu=\frac1\sigma.
\]

The two probabilities of winning are

\[
\Phi(t),\qquad \Phi(t+\mu).
\]

For the direction favoring the larger histogram, the conditional hockey-stick divergence is bounded by

\[
f(t)=\left[\Phi(t+\mu)-e^\epsilon\Phi(t)\right]_+.
\]

For the reverse direction, the corresponding expression is \(f(-t-\mu)\).

The conditioning variable has a common law on the two neighboring datasets.

Thus every output event is bounded by the appropriate expectation of one of these functions.

This reduction is closely related to the existing `vote_divergence_le` result in `DPLean/Selection/GaussianVote.lean`.

### 4.4. The scalar maximum

Differentiate the untruncated expression:

\[
f_0'(t)=\phi(t+\mu)-e^\epsilon\phi(t).
\]

The density ratio is

\[
\frac{\phi(t+\mu)}{\phi(t)}
=\exp(-\mu t-\mu^2/2).
\]

It is strictly decreasing.

The unique maximizing threshold is

\[
t_*=-\frac{\epsilon}{\mu}-\frac{\mu}{2}.
\]

At that point,

\[
f(t_*)=
\Phi(\mu/2-\epsilon/\mu)
-e^\epsilon\Phi(-\mu/2-\epsilon/\mu)
=G(\epsilon,\mu).
\]

This value is positive for every finite \(\epsilon\) and positive \(\mu\).

The maximizing point of the reverse expression is also unique.

### 4.5. Strictness for every fixed number of candidates

Assume \(n\ge2\).

The random variable \(M\) has a density. It is the maximum of \(n-1\) independent Gaussians.

For every interval \(I\),

\[
\Pr(M\in I)
\le\sum_{j\ne i}\Pr(h_j+\sigma Z_j\in I)
\le\frac{n-1}{\sigma\sqrt{2\pi}}|I|.
\]

Consequently \(t=(h_i-M)/\sigma\) satisfies

\[
\Pr(t\in I)\le\frac{n-1}{\sqrt{2\pi}}|I|.
\]

Choose

\[
\eta=\frac{\sqrt{2\pi}}{8(n-1)}.
\]

The probability that \(t\) lies within \(\eta\) of \(t_*\) is at most \(1/4\).

Continuity, uniqueness of the maximum and decay of the positive part at both ends give

\[
c=G(\epsilon,\mu)-
\sup_{|t-t_*|\ge\eta}f(t)>0.
\]

Therefore

\[
\mathbb E f(t)\le G(\epsilon,\mu)-\frac34c.
\]

The same argument applies to the reverse direction.

The bound is uniform over the integer counts \(h\).

For \(n=1\), the output is constant. Its privacy deficit is zero.

This proves strictness for every fixed finite \(n\). \(\square\)

### 4.6. Lower bound with integer votes

The note's proof sketch can be completed without a Gaussian extreme-value limit theorem.

Let \(a\) run through positive integers tending to infinity.

Define

\[
x_a=\frac a\sigma-t_*,
\qquad
m_a=\left\lceil\frac1{\overline\Phi(x_a)}\right\rceil,
\qquad n_a=m_a+1,
\]

where \(\overline\Phi=1-\Phi\).

Use the histogram

\[
h^{(a)}=(a,0,\ldots,0).
\]

Its neighbor is

\[
h^{(a)}+e_1=(a+1,0,\ldots,0).
\]

Let \(M_a\) be the maximum of \(m_a\) independent standard normals.

I claim

\[
M_a-x_a\longrightarrow0
\]

in probability.

Fix \(u>0\). For \(x>0\),

\[
\overline\Phi(x+u)
=\int_x^\infty\phi(v)e^{-uv-u^2/2}\,dv
\le e^{-ux-u^2/2}\overline\Phi(x).
\]

Similarly,

\[
\overline\Phi(x-u)
\ge e^{ux-u^2/2}\overline\Phi(x).
\]

Since

\[
1\le m_a\overline\Phi(x_a)
\le1+\overline\Phi(x_a),
\]

we obtain

\[
\Pr(M_a>x_a+u)
\le m_a\overline\Phi(x_a+u)
\longrightarrow0.
\]

Also,

\[
\begin{aligned}
\Pr(M_a\le x_a-u)
&=(1-\overline\Phi(x_a-u))^{m_a}\\
&\le\exp(-m_a\overline\Phi(x_a-u))
\longrightarrow0.
\end{aligned}
\]

This proves the claim.

Let \(E_a\) be the event that candidate 1 wins.

Its probabilities under the two inputs are

\[
P_a(E_a)=\mathbb E\Phi(a/\sigma-M_a),
\]

\[
P'_a(E_a)=\mathbb E\Phi(a/\sigma-M_a+\mu).
\]

Because \(a/\sigma-x_a=t_*\), bounded continuity gives

\[
P_a(E_a)\longrightarrow\Phi(t_*),
\]

\[
P'_a(E_a)\longrightarrow\Phi(t_*+\mu).
\]

Subtracting gives

\[
P'_a(E_a)-e^\epsilon P_a(E_a)
\longrightarrow G(\epsilon,\mu).
\]

The upper bound and strictness already proved establish the exact unattained supremum. \(\square\)

### 4.7. Independent numerical results

For \(\sigma=2,\epsilon=0.5\), the full Gaussian value is

\[
0.05244032328766966171189671626677973154\ldots
\]

My independent integrations for the one-populated-bin family gave these values.

| Number of candidates | Achieved deficit |
|---:|---:|
| 2 | 0.015091504269228 |
| 100 | 0.042143408471979 |
| 2,000 | 0.045665116208192 |

The 2,000-candidate value is approximately 87.08% of the Gaussian deficit.

These are achieved lower bounds within the searched family. They do not establish the exact finite-\(n\) optimum. In particular, the approximately 13% difference at 2,000 candidates is a family-specific numerical observation.

### 4.8. Prior art and relation to the library

I read the following sources.

* [On the Privacy of Selection Mechanisms with Gaussian Noise, v2](https://arxiv.org/html/2402.06137v2), 21 March 2024, especially Theorem 8. It gives bounded-range pure-DP analysis.
* [Privacy Profiles for Private Selection](https://arxiv.org/html/2402.06701), 9 February 2024, especially Theorems 3.2 and 3.3. These give hockey-stick upper bounds for more general selection problems.
* [Beyond Laplace and Gaussian, v2](https://arxiv.org/html/2506.12553v2), 2 April 2026, Theorem 2 and the relevant appendix argument. It studies generalized Gaussian private argmax and gives a dimension-independent privacy claim.

The local `GaussianVote.lean` is particularly relevant. Its existing binary comparison already supplies much of the upper-bound argument.

I found no statement establishing the precise unattained supremum over integer histograms and candidate counts, or the uniform strictness for each fixed \(n\).

The earlier README observation about savings for Gaussian winners concerns a different accounting question. A fixed-order Rényi improvement can coexist with equality of the pointwise worst-case hockey-stick envelope. The maximizing configurations can depend on the divergence and on \(\epsilon\).

My prior-art verdict is **PARTLY KNOWN**. The sharp lower bound and fixed-\(n\) strictness were **NOT FOUND**.

## 5. S5. Weighted voting and WASP

### 5.1. Version-specific verdicts

| Version and example | Verdict | Reason |
|---|---|---|
| [WASP v1](https://arxiv.org/html/2502.00245v1), Theorem D.2 interpreted as exact per-round sensitivity | **CONFIRMED AS PRINTED FAILS** | The squared norm is a geometric sum strictly below \(8/3\). |
| v1, Theorem D.2 interpreted as a sufficient bound | **NOT CONFIRMED** | The bound 4 is conservative and valid. |
| v1, Theorem D.1 for every positive \(\epsilon\) | **CONFIRMED AS PRINTED FAILS** | The unrestricted classical Gaussian calibration admits counterexamples. |
| v1, Lemma D.3 as a general Gaussian composition rule at fixed \(\delta\) | **CONFIRMED AS PRINTED FAILS** | Repetition does not universally multiply the exact \(\epsilon\) by \(\sqrt T\) while preserving \(\delta\). |
| v1, Theorem D.4, experimental budget \(4,10^{-5}\) | **NOT CONFIRMED** | Direct Gaussian accounting certifies the budget under the aggregation hypotheses. |
| v1, Theorem D.4, unrestricted budgets and server observation | **CONFIRMED AS PRINTED FAILS** | A one-feedback Gaussian aggregate fails at sufficiently large \(\epsilon\). |
| v1, Theorem 4.1, final trained model for arbitrary permitted mechanisms | **DEPENDS ON A READING** | An explicit generation and training construction below preserves a sufficiently informative selection event. |
| [ICML 2025 proceedings](https://proceedings.mlr.press/v267/zou25d.html) | **NOT CONFIRMED** | I read the publication abstract and metadata. The theorem text was unavailable in publisher HTML. |
| [ICLR 2025 DATA-FM workshop](https://datafm.github.io/accepted/) | **NOT CONFIRMED** | I read the accepted-paper entry and abstract. The full paper is linked through OpenReview. |

The [arXiv history](https://arxiv.org/abs/2502.00245) lists v1, submitted 1 February 2025.

### 5.2. Exact mechanism and modelling choices

Section 4.4 assigns each private sample a distinct ordered list of the \(Q\) nearest and \(Q\) furthest synthetic candidates of the same category.

For rank \(j\), both lists use weight

\[
w_j=2^{1-j}.
\]

The near and far histograms occupy separate coordinate blocks. Equation (6) applies Gaussian noise to both.

The federated procedure securely aggregates local noisy histograms. Section 4.7 assumes full participation and an honest-but-curious server observing the aggregate.

Appendix D analyzes adding or removing one private sample. Appendix E.4 separately discusses user-level protection with up to eight records per party.

| Choice | Verdict | Check |
|---|---|---|
| Add/remove one private sample | MATCHES THE PAPER | Appendix D explicitly uses it. |
| Replace one sample | CANNOT TELL | The preliminary wording is compatible with replacement. Appendix D specializes to add/remove. |
| Distinct positions within each ranked list | MATCHES THE PAPER | The top-\(Q\) functions select candidate indices. |
| Separate near and far coordinate blocks | MATCHES THE PAPER | Equations (5) and (6) and Algorithm 3 use two histograms. |
| Overlap between near and far candidate indices | MATCHES THE PAPER | No cross-list disjointness is imposed. Separate blocks preserve the norm calculation. |
| \(r\) identical notes belonging to one protected patient | MATCHES THE PAPER | It is permitted by the group-removal interpretation of Appendix E.4. |
| Average a patient's votes | DIFFERS | The paper aggregates contributions by summation. |
| Condition on previously generated candidates | MATCHES THE PAPER | This is the appropriate adaptive sensitivity calculation. |
| Observe only the aggregate in federated training | MATCHES THE PAPER | Section 4.7 states this server model. |
| Observe an individual party's less noisy histogram | DIFFERS | Secure aggregation excludes this observation. |
| Exactly \(T-1\) feedback releases affecting the final model | MATCHES THE PAPER | The last feedback cannot affect earlier generated data. |
| Exactly \(T-1\) histogram observations at the server | CANNOT TELL | The pseudocode computes and aggregates histograms in all \(T\) iterations. |
| Public fixed participation count \(L\) | MATCHES THE PAPER | Full participation is assumed. |

### 5.3. Exact add/remove sensitivity

Let \(w_1,\ldots,w_Q\) be nonnegative weights and \(n\ge Q\).

For one ordered list of distinct candidate indices \(i_1,\ldots,i_Q\), the contribution is

\[
v=\sum_{j=1}^Q w_j e_{i_j}.
\]

Orthogonality gives

\[
\|v\|_2^2=\sum_{j=1}^Qw_j^2.
\]

For the concatenated near and far histograms,

\[
\|(v_{\rm near},v_{\rm far})\|_2^2
=2\sum_{j=1}^Qw_j^2.
\]

This holds even when the near and far lists overlap.

For the WASP weights,

\[
\begin{aligned}
\Delta_Q^2
&=2\sum_{j=0}^{Q-1}4^{-j}\\
&=\frac83(1-4^{-Q}).
\end{aligned}
\]

Hence

\[
\boxed{
\Delta_Q=\sqrt{\frac83(1-4^{-Q})}.
}
\]

All admissible single-record contributions have that norm.

For \(Q=8\), the exact squared sensitivity is

\[
\Delta_8^2=\frac{21845}{8192}.
\]

Its numerical value is

\[
\Delta_8=
1.63298070305882671811233871550413888758\ldots
\]

The rounded number 1.633 is accurate. It is not an exact finite-\(Q\) constant.

### 5.4. One patient with \(r\) notes

Suppose a patient contributes \(s\le r\) notes.

The change under removal is the sum of the corresponding contributions.

The triangle inequality gives

\[
\left\|\sum_{\ell=1}^{s}v_\ell\right\|
\le s\Delta_Q\le r\Delta_Q.
\]

Take exactly \(r\) identical notes. They induce identical vote vectors. Equality holds in both inequalities.

The attained global sensitivity is therefore

\[
\boxed{
r\sqrt{\frac83(1-4^{-Q})}.
}
\]

For patient averaging, assume a nonempty patient contributes the average of that patient's note votes. Removing the patient subtracts that entire average.

Its norm is at most \(\Delta_Q\), with equality for identical notes. The patient sensitivity is then exactly \(\Delta_Q\).

These statements also apply to clinicians or hospitals when the protected unit is an entire group and the stated note bound applies to that group.

### 5.5. Replacement sensitivity

For two contributions \(u,v\), nonnegative coordinates imply

\[
\|u-v\|^2
=\|u\|^2+\|v\|^2-2\langle u,v\rangle
\le2\Delta_Q^2.
\]

Equality requires disjoint support within each corresponding histogram block.

For unrestricted ranked lists this is achievable when \(n\ge2Q\). One Euclidean construction places candidates in increasing order on a line and uses private records at opposite ends.

The near lists are then reversed, and the far lists are reversed. Each pair of corresponding top-\(Q\) lists is disjoint.

Consequently the attained replacement sensitivity in that domain is

\[
\boxed{
r\sqrt{\frac{16}{3}(1-4^{-Q})}.
}
\]

At \(Q=8\), the one-note value is approximately \(2.309383457359345\).

If the candidate population or category constraints preclude disjoint supports, the \(\sqrt2\) multiplier is an upper bound. Equality requires a realizability condition.

For unit weights and one histogram, two \(k\)-subsets \(A,B\) give

\[
\|\mathbf1_A-\mathbf1_B\|^2
=2(k-|A\cap B|).
\]

The minimum intersection size is \(\max(0,2k-n)\). It is attainable.

Therefore the exact replacement sensitivity is

\[
\boxed{\sqrt{2\min(k,n-k)}}.
\]

### 5.6. The printed proof of Theorem D.2

The proof first sums the weights within a histogram. This gives an \(\ell_1\) bound below 2.

It then bounds the Euclidean norm by this quantity and adds the bounds for the two histograms.

Those inequalities are valid.

The final equality with global sensitivity is unsupported. The inequalities leave considerable slack.

The smallest textual repair is to state an upper bound of 4 for a single conditional voting operation.

The exact repair is the formula in Section 5.3.

There is also a distinction between the sensitivity of the voting query and the sensitivity of the complete trained-model output. The former is the relevant quantity for Gaussian calibration. Algorithm 2 as a whole contains multiple adaptive operations.

### 5.7. Privacy at the reported experimental parameters

The paper's aggregate standard deviation for \(T-1\) feedback rounds is

\[
\sigma_{\rm total}
=\frac{4\sqrt{2\log(1.25/\delta)}\sqrt{T-1}}{\epsilon}.
\]

For the exact sensitivity \(\Delta_Q\), GDP composition gives

\[
\mu_{\rm total}
=\frac{\Delta_Q\sqrt{T-1}}{\sigma_{\rm total}}
=\frac{\epsilon\Delta_Q}
{4\sqrt{2\log(1.25/\delta)}}.
\]

For \(\epsilon=4,\delta=10^{-5},Q=8\), my calculations give the following.

| Adjacency | Exact sensitivity | Total GDP upper bound | Equivalent Gaussian \(\epsilon\) at \(10^{-5}\) |
|---|---:|---:|---:|
| Add/remove | 1.632980703059 | 0.337058068291 | 1.286766865785 |
| Replacement with disjoint supports | 2.309383457359 | 0.476672091484 | 1.889627659830 |

The sensitivity ratios \(4/\Delta_Q\) are approximately \(2.44950843\) and \(1.73206402\).

These are ratios of the sensitivity constants in the same calibration formula.

The exact privacy cost of the final trained model may be smaller.

The paper uses five generation iterations in the main experiments. Counting all five aggregate histogram observations, including the unused last feedback, multiplies the GDP bound by \(\sqrt{5/4}\).

The add/remove parameter becomes approximately \(0.376842376531\). The replacement parameter remains below \(0.534\).

Both satisfy \((4,10^{-5})\)-DP by a wide margin.

For example, whenever \(\mu\le0.534\),

\[
G(4,\mu)\le\Phi(\mu/2-4/\mu)
<\Phi(-7)<10^{-5}.
\]

This is a direct proof covering the reported budget under the aggregation assumptions.

For the eight-record group experiment, using eight times the noise and eight times the sensitivity leaves these GDP ratios unchanged, provided participation and aggregate noise distributions remain fixed under the group adjacency.

### 5.8. Two separate problems in Appendix D

The note's assertion that the privacy claim stays valid needs a parameter qualification.

#### Theorem D.1

The theorem applies the classical Gaussian formula

\[
\sigma=\frac{\Delta\sqrt{2\log(1.25/\delta)}}{\epsilon}
\]

for every \(\epsilon>0\).

This unrestricted statement fails.

Take \(\Delta=1,\epsilon=10,\delta=0.1\). The exact Gaussian privacy deficit at that noise level is approximately

\[
0.4056015758644467>0.1.
\]

The classical calibration's large-\(\epsilon\) limitation is already established in the literature. The exact Gaussian test is [Theorem 8 of the analytic Gaussian mechanism paper](https://arxiv.org/html/1805.06530v2). The local library also contains a detailed calibration analysis in `Noise/ClassicalGaussianRange.lean`.

#### Lemma D.3

The lemma states a general fixed-\(\delta\) square-root repetition law for Gaussian mechanisms specified by \((\epsilon,\delta)\).

Take a single Gaussian shift with GDP parameter 1.

At \(\epsilon=0.01\), its privacy deficit is below its total variation distance

\[
2\Phi(1/2)-1<0.4.
\]

It therefore satisfies \((0.01,0.4)\)-DP.

Two independent repetitions have GDP parameter \(\sqrt2\). At zero epsilon their deficit is

\[
2\Phi(1/\sqrt2)-1>0.52.
\]

Increasing epsilon from 0 to \(\sqrt2/100\) can decrease the hockey-stick divergence by at most

\[
e^{\sqrt2/100}-1<0.015.
\]

The repeated deficit is therefore above \(0.505>0.4\).

This disproves the lemma as a general statement.

At the much smaller \(\delta=10^{-5}\), I also computed an example by taking the exact one-round parameter for \(\epsilon=1\). Two repetitions yield a deficit of approximately

\[
0.000017256352615
\]

at \(\epsilon=\sqrt2\).

The correct square-root law applies to GDP parameters.

### 5.9. Unrestricted privacy of the federated server observation

The sensitivity slack does not repair the formula for arbitrarily large \(\epsilon\).

Take \(T=2\), \(Q=2\), \(\epsilon=4096\), and \(\delta=0.01\).

The aggregate noise standard deviation prescribed by the paper is

\[
s=\frac{4\sqrt{2\log125}}{4096}
=0.00303467916024632764\ldots
\]

Adding a private record gives a shift of 1 in its nearest candidate's first-ranked coordinate.

Consider just this coordinate of the first aggregate histogram. Its distributions have the form \(N(0,s^2)\) and \(N(1,s^2)\), after subtracting a fixed known count.

The event \(Y>1/2\) has probabilities

\[
\overline\Phi(1/(2s)),\qquad
1-\overline\Phi(1/(2s)).
\]

Since \(s<0.004\), the Gaussian upper tail satisfies

\[
\overline\Phi(1/(2s))
<e^{-7812}.
\]

The privacy deficit exceeds

\[
1-(1+e^{4096})e^{-7812}>0.99.
\]

This contradicts \(\delta=0.01\).

The server explicitly observes the aggregate under the threat model in Section 4.7.

These parameters are far outside the reported experiments.

### 5.10. A final-trained-model construction for the unrestricted reading

A failure of the aggregate guarantee does not automatically establish a failure of the trained-model output.

The following construction carries a selection event through the model training operation.

Use the parameters above. Take one generator, one category, two generation iterations, two synthetic samples per iteration, \(S=1\) and \(Q=2\).

The first generation produces texts of types \(A\) and \(B\), independently and uniformly. Treat generated samples as indexed records.

The two types have distinct embeddings. Private samples can be chosen to prefer either type strictly.

Consider a private dataset with two \(B\)-preferring samples and one \(A\)-preferring sample. Add one \(A\)-preferring sample to obtain the neighboring dataset.

When the initial synthetic pool contains one \(A\) and one \(B\), the clean nearest histogram has a \(B\)-over-\(A\) gap of \(1/2\) on the original dataset. On the larger dataset the gap is zero.

The probability that \(A\) wins is therefore

\[
q_0=\overline\Phi\left(\frac{1/2}{\sqrt2s}\right)
\]

on the original dataset and \(1/2\) on the larger one.

With \(S=1\), Algorithm 3 uses the selected near sample in the next prompt.

Let the generator produce two texts of type \(C\) when the demonstration is \(A\), and two texts of type \(D\) otherwise.

Use the printed random removal rule to retain two indexed records from the combined four records.

Define features

\[
g(A)=g(D)=0,\qquad g(B)=1,\qquad g(C)=3.
\]

Let the task model be \(m_\theta(x)=1+\theta-g(x)\). Use target label 1 and squared loss. The unique minimizing parameter is the mean of the two retained \(g\)-values.

The event \(\theta=2\) occurs exactly when a \(B\) and a \(C\) are retained.

The initial pool contains one of each initial type with probability \(1/2\). Given that pool and selection of \(A\), the chance of retaining one \(B\) and one \(C\) is \(2/6=1/3\).

Consequently,

\[
P_D(\theta=2)=q_0/6,\qquad
P_{D'}(\theta=2)=1/12.
\]

My numerical calculation gives

\[
e^{4096}P_D(\theta=2)
\approx1.69\cdot10^{-1172}.
\]

The elementary Gaussian tail bound also makes it smaller than \(10^{-3}\). Thus the deficit exceeds \(0.08\), violating the chosen \(\delta=0.01\).

This is a counterexample under the broad mathematical reading that permits the specified conditional text generator, indexed samples and squared-loss task model.

The paper does not specify a mathematical class of language-model output distributions narrow enough to settle every aspect of this interpretation. I therefore classify its application to the complete trained-model theorem as **DEPENDS ON A READING**.

No claim about a particular pretrained model is established.

### 5.11. Complete repair

Let \(J\) be the number of noisy aggregate histograms observable by the protected observer or influencing the released output.

Let \(\Delta\) be a valid per-round sensitivity for that observer's adjacency relation.

Choose \(\mu>0\) satisfying

\[
G(\epsilon,\mu)=\delta.
\]

Set aggregate noise standard deviation to

\[
\boxed{\sigma_{\rm total}=\frac{\Delta\sqrt J}{\mu}.}
\]

For \(L\) fixed participating parties with independent Gaussian noise, use local standard deviation

\[
\sigma_{\rm local}=\frac{\sigma_{\rm total}}{\sqrt L}.
\]

**Proof.**

Conditional on any previous transcript, the synthetic candidates and public generation parameters are fixed. Every private record contributes exactly the weighted query analyzed above.

A neighboring change modifies the aggregate query by norm at most \(\Delta\).

Independent local Gaussian noises sum to an isotropic Gaussian with standard deviation \(\sigma_{\rm total}\).

The aggregate release is therefore \(\Delta/\sigma_{\rm total}\)-GDP.

Adaptive composition over \(J\) releases gives

\[
\sqrt J\,\Delta/\sigma_{\rm total}=\mu.
\]

The Gaussian profile establishes \((\epsilon,\delta)\)-DP.

Selection, prompt construction, generation and training are randomized post-processing of these releases and public information. The final model satisfies the same bound. \(\square\)

For the server observer, the literal loop gives \(J=T\). For the final model alone, \(J=T-1\) under the stated feedback dependency.

### 5.12. Prior art and public wording

The weighted voting rule is already explicit in [WASP, Section 4.4 and Algorithm 3](https://arxiv.org/html/2502.00245v1).

Its Appendix E.4 already multiplies the record sensitivity by the maximum number of records belonging to one protected party.

[Soft Voting, Lemma 5.1 and Appendix A](https://arxiv.org/html/2610.11285v1) gives the linear-query sensitivity reduction and discusses WASP's rank-based weights.

The remaining steps are orthogonality, a geometric sum and attainment with aligned contributions.

I found no earlier explicit statement of the exact WASP constant. Its derivation is sufficiently direct that I classify it as **FOLLOWS EASILY**.

**Public wording**

> For the per-round near and far voting query in arXiv:2502.00245v1, the exact add/remove Euclidean sensitivity is \(\sqrt{(8/3)(1-4^{-Q})}\). The value 4 used in Appendix D is a conservative upper bound. Direct Gaussian accounting certifies the reported \((4,10^{-5})\) budget under the stated aggregation assumptions. The unrestricted Gaussian calibration and fixed-\(\delta\) repetition statements in Appendix D require separate qualifications.

## 6. Reading record and prior-art search

### 6.1. Local material read

I read the complete research note and its six mathematical scripts.

* `compos.py`
* `compos2.py`
* `pemeans.py`
* `public_n.py`
* `secpe_joint.py`
* `votes.py`

I inspected the HTML extraction helper without executing it.

I reviewed README Sections 3.1 through 3.10, including the existing results on extraction, voting, privacy accounting, aggregation, Gaussian calibration and post-processing.

I read the requested example verdict sections of `codex_scan8_fresh_check.md` and `codex_scan8_infer_check.md`.

I inspected the relevant documentation and statements in the following modules.

* `Selection/GaussianVote.lean`
* `Literature/Alignment.lean`, especially `nnHist_sens` and `nnHist_gdp`
* `Core/GaussianProfile.lean`
* `Core/GaussianMulti.lean`
* `Core/GaussianTight.lean`
* `Core/GaussianComposition.lean`
* `Extraction/Basic.lean`
* `Extraction/Gaussian.lean`
* `Extraction/OneGuess.lean`
* `Noise/ClassicalGaussianRange.lean`

I did not read every proof body in the library.

### 6.2. Primary papers read

| Source | Material read |
|---|---|
| [SecPE v1, 13 Oct 2025](https://arxiv.org/html/2510.10990v1) | Relevant definitions, noise calibration, clustering, pipeline, Theorems 1 to 3, their corresponding proof passages, Appendix Theorem 5, experimental settings and tables |
| [PE-means v1, 29 May 2026](https://arxiv.org/html/2606.00342v1) | Background definitions, Algorithms 1 to 3, initialization, selection, weighted clustering, privacy proofs III.1 and III.2, experimental setup |
| [PE-means v2, 2 Jul 2026](https://arxiv.org/html/2606.00342v2) | Corresponding definitions, mechanisms, Sections 3.1 through 3.6, Theorems 3.1 and 3.2 and their proofs, experimental calibration and heuristics |
| [WASP v1, 1 Feb 2025](https://arxiv.org/html/2502.00245v1) | Neighboring relation, Algorithms 1 to 3, Sections 4.1 through 4.7, Appendix D, Appendix E.4, relevant experimental settings |
| [Hush! v1, 30 May 2025](https://arxiv.org/html/2506.00201v1) | Secret equivalence, Definition 3.1, reconstruction discussion |
| [A New Approach to Adaptive Data Analysis and Learning via Maximal Leakage, 5 Mar 2019](https://arxiv.org/html/1903.01777v1) | Maximal leakage formulas, adaptive composition Lemmas 3 through 5, Appendix C proof passages |
| [An Operational Approach to Information Leakage, 20 Jul 2018](https://arxiv.org/html/1807.07878v1) | Conditional leakage definition, formula and composition lemma |
| [On the Compositionality of Quantitative Information Flow, v4, 14 Aug 2017](https://arxiv.org/html/1611.00455v4) | Channel composition and min-entropy leakage definitions and surrounding passages |
| [Bounding data reconstruction attacks with the hypothesis testing interpretation of DP, 8 Jul 2023](https://arxiv.org/html/2307.03928v1) | Gaussian reconstruction and homogeneous and heterogeneous composition |
| [Zero-Budget Denoising, 17 Dec 2026](https://arxiv.org/html/2612.29134v1) | Bounded adjacency, public totals, histogram sensitivity, projection and privacy accounting |
| [Soft Voting, 8 Oct 2026](https://arxiv.org/html/2610.11285v1) | Hard voting, conditional sensitivity identity, discussion of WASP and SecPE, Appendix A |
| [Distributed and Private Textual Data Synthesis from Embeddings, v2, 17 Sep 2026](https://arxiv.org/html/2609.10104v2) | Related-work discussion of secret protection |
| [On the Privacy of Selection Mechanisms with Gaussian Noise, v2, 21 Mar 2024](https://arxiv.org/html/2402.06137v2) | Gaussian selection framework and bounded-range Theorem 8 |
| [Privacy Profiles for Private Selection, 9 Feb 2024](https://arxiv.org/html/2402.06701) | Report Noisy Max, Theorems 3.1 through 3.3 |
| [Beyond Laplace and Gaussian, v2, 2 Apr 2026](https://arxiv.org/html/2506.12553v2) | Private argmax algorithm, Theorem 2 and corresponding appendix argument |
| [Improving the Gaussian Mechanism for Differential Privacy, v2, 7 Jun 2018](https://arxiv.org/html/1805.06530v2) | Limitations of classical calibration, Theorem 8 and surrounding derivation |
| [Memorization Is Not Extraction, 27 Aug 2026](https://arxiv.org/html/2608.27782v1) | Extraction-game definition and adjacent discussion |

I checked arXiv version histories separately for the three principal target papers.

For the publisher pages, I read the ICLR 2026 SecPE abstract, the ICML 2025 WASP abstract and metadata, and the DATA-FM 2025 workshop entry.

### 6.3. Search for earlier reports

I searched by paper identifier and title, specified theorem topic, type of failure, mechanism, and related mathematical concepts.

The searches covered the following.

* Errata, subsequent versions and theorem corrections.
* Citing papers addressing secret reconstruction, public totals and histogram sensitivity.
* Publicly indexed reviews and blog discussions.
* GitHub issue searches using the paper identifiers and mechanism terms.
* Zenodo searches restricted to 25 October through 24 December 2026.
* Adaptive leakage, channel composition, capped-prior guessing and quantitative information flow.
* Gaussian noisy maximum, PATE, private selection, privacy profiles and asymptotic sharpness.
* Weighted nearest and furthest voting.

The most directly relevant later sources are the October 2026 soft-voting paper and the December 2026 zero-budget denoising paper.

I found no accessible earlier report of the additive counterexample, the PE-means truncation event, the final-centroid example, or the SecPE count-center reconstruction examples.

The direct Zenodo API queries and GitHub issue-search pages were unavailable through the web tools. Indexed searches returned incomplete coverage. I could not establish an exhaustive negative result for either service.

The novelty verdicts reflect that limitation.

### 6.4. Not read

* OpenReview, including the public reviews and reviewer discussions.
* eprint.iacr.org.
* Project Euclid.
* Full ICLR 2026 SecPE publication text.
* Full ICML 2025 WASP publication text.
* Full DATA-FM workshop publication text.
* A separate formally published PE-means theorem text.
* The authors' implementation source files for the three target mechanisms.
* Complete citation graphs from OpenAlex or Semantic Scholar.
* A complete enumeration of recent Zenodo records.
* PDFs and downloaded paper files.

I did not use any restricted source through an alternative copy to bypass a bot check.

### 6.5. Independent computation and verification

I created and executed three scripts in the authorized scratch directory.

| Script | Independent checks |
|---|---|
| `check.py` | Rational guessing games, Gaussian calibration, joint leakage, weighted sensitivity, winner integration |
| `certify.py` | Exact rational Gaussian CDF enclosures, finite attack certificates, calibration brackets and elementary inequalities |
| `output.py` | Final-centroid bounds, final-text selection probabilities, server observation and trained-model example |

The scripts used 76 decimal digits for numerical calculations and `Fraction` for rational certificates.

The rational CDF certificates use

\[
\Phi(x)=\frac12+
\frac1{\sqrt{2\pi}}
\sum_{j=0}^{\infty}
\frac{(-1)^j x^{2j+1}}{2^j j!(2j+1)}
\]

for nonnegative \(x\), with symmetry for negative arguments.

The scripts enclose \(1/\sqrt{2\pi}\) using rational bounds from the Machin identity. The alternating-series remainder is bounded after the terms have begun decreasing. The largest CDF argument in the finite certificate calculations is 5.

All final assertions passed.

The sandbox prevented `uv` from accessing its normal dependency cache. The escalation request failed. I used an already installed copy of `mpmath` with bytecode writing disabled.

I did not run `lake build`. I made no project edits outside the permitted scratch directory. I did not save downloaded papers.

## 7. Ranking for Lean formalization

| Rank | Target | Importance for private language-model use | Collision risk | Expected proof length |
|---:|---|---|---|---|
| 1 | S1. Indexed composition counterexample and exact real-budget optimum | High for repeated releases involving the same patient or secret | Low to medium for the corrected optimum | Short to medium |
| 2 | S3. Four-secret reconstruction counterexample and joint Gaussian repair | High for private synthetic training data | Low | Medium |
| 3 | S2. Exact-size truncation event | High for patient-level add/remove privacy | Medium | Short |
| 4 | S4. Unattained winner privacy supremum | High for private voting and inference | Medium | Medium |
| 5 | S2. Final-centroid-only result | High theoretical relevance. Limited practical geometry | Low to medium | Long |
| 6 | S5. Weighted patient vote sensitivity | Direct patient-level interpretation | High | Very short |
| 7 | S3. End-to-end synthetic-text construction | Directly addresses the pipeline theorem | Low | Long |

I distinguish the complete mathematical statements from the shorter claims suitable for formalization.

### 7.1. Lean target 1. Secret-protection composition

**Recommended.**

The concrete nine-input instance is sufficient to refute the additive claim.

Let the secret type be

\[
X=\mathrm{Fin}\ 3\times\mathrm{Fin}\ 3.
\]

Let the prior be uniform. Define

\[
A_1(i,j)=i,\qquad A_2(i,j)=j.
\]

The statement is

\[
\begin{gathered}
\forall B_1:\mathrm{Fin}\ 3\to X,\quad
\Pr[B_1(A_1(X))=X]\le1/3,\\
\forall B_2:\mathrm{Fin}\ 3\to X,\quad
\Pr[B_2(A_2(X))=X]\le1/3,\\
\exists B:X\to X,\quad
\Pr[B(A_1(X),A_2(X))=X]=1.
\end{gathered}
\]

Every prior satisfying \(\pi_x\le1/9\) on nine points is uniform. This follows by summing the nine nonnegative deficits \(1/9-\pi_x\).

For the first channel, each of the three possible first coordinates permits at most one successful guess among its three inputs. At most three of nine inputs are recovered.

The same argument applies to the second channel.

The identity decoder recovers all nine inputs from the pair.

This proves the theorem with finite cardinalities and rational arithmetic.

The general product theorem has the complete proof in Section 1.7. The sharper real-budget theorem has the complete proof in Section 1.8.

The real-budget attainment construction is the most distinctive part. Its upper bound needs only finite sums, order statistics, and the two inequalities

\[
\sum_i d_i\le b,\qquad 0\le d_i\le1.
\]

A useful short strictness witness is

\[
m=2,\quad r_1=r_2=7/10,\quad
S_{\rm joint}\le41/50<49/50.
\]

An attaining pair independently reveals the binary secret with probability \(2/5\), returning an erasure otherwise.

A single channel has success

\[
\frac25+\frac35\frac12=\frac7{10}.
\]

Two channels have success

\[
1-\frac12\left(\frac35\right)^2=\frac{41}{50}.
\]

This also gives a short independent check of the sharp formula.

### 7.2. Lean target 2. SecPE reconstruction

**Recommended.**

The shortest theorem about the printed domination argument uses the following two Gaussian means and one isotropic noise law.

\[
P=N((0,0),I_2),\qquad
Q=N((1,1/2),I_2).
\]

The claim is

\[
\neg\operatorname{GDP}_1(P,Q).
\]

The squared displacement is \(5/4\). The existing exact isotropic Gaussian theorem implies that a valid GDP parameter must be at least \(\sqrt5/2\).

This proves the Gaussian obstruction with one norm calculation.

The stronger reconstruction theorem uses four secrets.

Its full hypotheses are those of Section 3.6. The essential probabilistic statement is

\[
\int_{\mathbb R}
\phi(z)\Phi(z+\sqrt{1+(98/101)^2})^3\,dz
>
\Phi(\Phi^{-1}(1/4)+1).
\]

A Lean proof can use the two explicit intermediate bounds

\[
\Phi(\Phi^{-1}(1/4)+1)<63/100
\]

and

\[
\sum_{j=-12}^{11}
[\Phi((j+1)/4)-\Phi(j/4)]
\Phi(j/4+139/100)^3
>6324/10000.
\]

Section 3.6 proves the reduction to this finite sum.

For the remaining finite certificate, use the rational Taylor inequalities described in Section 6.5. Every evaluation has an argument of absolute value below 5.

The corresponding one-step repair has a short vector statement.

For \(n\ge1,m\ge0,R>0\), vectors \(\|x\|,\|c\|\le R\), prove

\[
1+
\left(
\frac{n\|x-c\|}{2R(n+m+1)}
\right)^2
\le2.
\]

The triangle inequality gives \(\|x-c\|\le2R\). The fraction \(n/(n+m+1)\) is at most 1. Squaring gives the result.

Sharpness follows by taking \(m=0\), \(x=-c\), \(\|x\|=R\) and \(n\to\infty\).

The existing Gaussian exactness lemmas convert this deterministic bound to the claimed GDP calibration.

### 7.3. Lean target 3. Exact-size truncation

**Recommended.**

A smaller example avoids numerical root finding and sorting over arbitrary finite sets.

Let the two histograms be

\[
h=(1,0),\qquad h'=(2,0).
\]

Add independent Gaussian noises of standard deviation 5.

For total \(N\), define the two-bin mechanism that retains the larger noisy coordinate alone if it exceeds \(N\). Otherwise retain both coordinates. It may preserve or discard the original coordinate ordering.

Let \(E\) be the event that exactly one output coordinate is zero and the output sum is in \((1,2]\).

Then

\[
P_{h'}(E)=0,
\qquad
P_h(E)>\frac1{32}.
\]

**Proof.**

Under \(h'\), retaining only one coordinate requires that coordinate to exceed 2. Retaining both gives a zero coordinate with probability zero.

Under \(h\), the event

\[
0<Z_1\le1,\qquad Z_2\le0
\]

is sufficient. Independence gives probability

\[
\frac12\int_0^{1/5}\phi(t)\,dt.
\]

On \(0\le t\le1/5\),

\[
\phi(t)\ge\frac{e^{-1/50}}{\sqrt{2\pi}}>\frac13.
\]

For example, use \(\pi<22/7\) and \(e^{-1/50}\ge49/50\).

Hence the probability exceeds \(1/30>1/32\).

The original Gaussian release has sensitivity 1 and parameter \(1/5\). Its privacy deficit at \(\epsilon=1\) satisfies

\[
G(1,1/5)\le\Phi(-4.9)<10^{-5}.
\]

The last inequality follows from the Gaussian Chernoff bound

\[
\Phi(-4.9)\le e^{-4.9^2/2}<10^{-5}.
\]

Thus the untruncated release meets the target budget, while the truncated output requires \(\delta>1/32\) for every finite \(\epsilon\). \(\square\)

This example isolates the exact-size access with elementary constants.

It is a theorem about the histogram. The final-centroid result requires the additional geometric argument in Section 2.8.

### 7.4. Lean target 4. Gaussian winner supremum

**Recommended.**

The statement is the pair of displayed supremum and strictness results in Section 4.1.

The full proof appears in Sections 4.2 through 4.6.

The key additional lemmas beyond the existing Gaussian voting work are the following.

**Gaussian tail ratio.** For \(x,u>0\),

\[
\overline\Phi(x+u)
\le e^{-ux-u^2/2}\overline\Phi(x),
\]

\[
\overline\Phi(x-u)
\ge e^{ux-u^2/2}\overline\Phi(x).
\]

Both follow by translating the Gaussian integral and bounding its density ratio.

**Maximum concentration.** Given \(x_j\to\infty\) and integers \(m_j\) satisfying

\[
1\le m_j\overline\Phi(x_j)
\le1+\overline\Phi(x_j),
\]

the maximum of \(m_j\) independent standard normals minus \(x_j\) converges to zero in probability.

Section 4.6 gives its complete elementary proof.

**Finite maximum anti-concentration.** For independent \(N(a_i,1)\) variables and every interval \(I\),

\[
\Pr(\max_i X_i\in I)\le
\frac{n|I|}{\sqrt{2\pi}}.
\]

The event requires at least one variable in \(I\). Apply the union bound and the uniform density bound.

These ingredients prove both integer-vote sharpness and fixed-candidate strictness. No asymptotic expansion of a Gaussian quantile is required.

### 7.5. Lean target 5. Weighted votes

**Recommended as a small extension of the existing histogram results.**

Let \(Q,r\) be positive integers. Let \(I\) be a finite candidate type with at least \(Q\) elements.

Let \(a,b:\mathrm{Fin}\ Q\hookrightarrow I\) be two injections. Define the joint contribution in the Euclidean space indexed by \(\mathrm{Bool}\times I\),

\[
v(a,b)=
\sum_{j=0}^{Q-1}2^{-j} e_{(0,a(j))}
+
\sum_{j=0}^{Q-1}2^{-j} e_{(1,b(j))}.
\]

Then

\[
\|v(a,b)\|^2=\frac83(1-4^{-Q}).
\]

For every collection \(v_1,\ldots,v_s\) of these contributions with \(s\le r\),

\[
\left\|\sum_{\ell=1}^s v_\ell\right\|
\le r\sqrt{\frac83(1-4^{-Q})}.
\]

There exists an admissible collection attaining equality.

**Proof.**

Injectivity gives pairwise orthogonality within each sum. Different Boolean indices give orthogonality across sums.

Expand the squared norm using the inner product. Every cross term vanishes.

The remaining sum is

\[
2\sum_{j=0}^{Q-1}(2^{-j})^2
=2\sum_{j=0}^{Q-1}4^{-j}
=\frac83(1-4^{-Q}).
\]

The triangle inequality gives the group bound.

Choose identical \(a,b\) for all \(r\) contributions. The sum is \(r\,v(a,b)\). Homogeneity gives equality. \(\square\)

The Gaussian extension for \(T\) rounds follows from the existing adaptive composition theorem.

For the full noisy histogram transcript, the sharp universal parameter under patient removal is

\[
\boxed{
\frac{r}{\sigma}
\sqrt{\frac{8T}{3}(1-4^{-Q})}.
}
\]

The upper bound holds conditionally at every history. Repeating a fixed candidate population and a patient with \(r\) identical notes produces a product Gaussian pair whose displacement attains that parameter.

The equality concerns the full histogram transcript. Subsequent training and selection can reduce the final output's privacy cost.