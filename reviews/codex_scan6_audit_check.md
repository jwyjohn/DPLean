# codex review (one-run audit check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan6_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan6.md`; its claim names differ from the theorem names of the final document `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| A1. Counterexample to the printed approximate-DP audit bound | **FULLY PROVED** | NOT FOUND | [Steinke et al., 15 May 2023](https://arxiv.org/pdf/2305.08846), Proposition 5.7 | Medium |
| A1. Validity at ordinary significance levels, for ternary guesses | **FULLY PROVED** | NOT FOUND | [Steinke et al., 15 May 2023](https://arxiv.org/pdf/2305.08846), Corollary 5.4 | Low |
| B2. Approximate-DP bound for the number of successful users | **FULLY PROVED** | PARTLY KNOWN | [Mahloujifar et al., 29 October 2024](https://arxiv.org/pdf/2410.22235), Theorem 9 | Low |
| B3. Exact transport slope for every \(E\geq1\) | **FALSE** at \(E=1\). **FULLY PROVED** for \(E>1\) | NOT FOUND | [Extreme Points of the \((0,\delta)\)-LDP Polytope, 8 June 2026](https://arxiv.org/pdf/2606.09161) | Low |
| B3. Closed forms for \(k\leq3\), and monotone scores for \(k=2\) | **FULLY PROVED** | PARTLY KNOWN | [Mahloujifar et al., 29 October 2024](https://arxiv.org/pdf/2410.22235) | Low |
| B4. All four approximate-DP tails for \(U=k=2\) | **FULLY PROVED**, with the lines restricted to their stated parameter ranges | PARTLY KNOWN | [Mahloujifar et al., 29 October 2024](https://arxiv.org/pdf/2410.22235), and the existing record-level theorem | Very low for the middle tails |
| C1. Exact upper tail for \(k=2\) and arbitrary \(U\) | **FULLY PROVED**, with a corrected calculation | NOT FOUND | [Xu and Zhao, 13 November 2025](https://arxiv.org/pdf/2511.10226) | Low |
| C2. Exact two-sided tail for one bit per user | **FULLY PROVED** | NOT FOUND | [Alvim et al., 30 September 2011](https://arxiv.org/pdf/1109.6761) | Medium |
| C3. Exact binomial distribution for the number of successful users | **FULLY PROVED** | FOLLOWS EASILY | [Steinke et al., 15 May 2023](https://arxiv.org/pdf/2305.08846), Proposition 5.1 | High |
| C4. Equality of the exponential rates | **FULLY PROVED** | PARTLY KNOWN | [Shimkin, December 1993](https://doi.org/10.2307/1427796) | Medium to high |
| C4. Ratio tending to one at a fixed normal-scale threshold, under a unique maximizing law | **FULLY PROVED** | NOT FOUND | [Strategy-Driven Limit Theorems, April 2022](https://arxiv.org/pdf/2204.04442) | Medium |
| D1. Critical hospital budget for the mean, including the integer tie | **FULLY PROVED** | NOT FOUND | [Ganesh et al., 5 March 2025](https://arxiv.org/pdf/2503.03622) | Low |
| D2. All-correct and at-least-one-correct formulas | **FULLY PROVED** on the stated grids | PARTLY KNOWN | [Alvim et al., 30 September 2011](https://arxiv.org/pdf/1109.6761), Theorems 3 and 4 | High for the distance argument. Low for the box counts |
| D3. Hospital redundancy for a two-user tail | **FULLY PROVED**, including ties | NOT FOUND | [Xu and Zhao, 13 November 2025](https://arxiv.org/pdf/2511.10226), and the existing two-user theorem | Low |
| D4. Critical ratio as a maximum over cycles | **FULLY PROVED** | FOLLOWS EASILY | [Hartmann and Orlin, 1993](https://cseweb.ucsd.edu/classes/fa23/cse248-a/papers/retiming/CostToTimeRatio.pdf) | High for the optimization method. Low for the audit application |
| D5. Seven closed forms on the \(2\times3\) grid | **FULLY PROVED** | NOT FOUND | [Xu and Zhao, 13 November 2025](https://arxiv.org/pdf/2511.10226) | Low |
| D6. Nine closed forms on the \(2\times2\times2\) box | **FULLY PROVED** | NOT FOUND | [Ganesh et al., 5 March 2025](https://arxiv.org/pdf/2503.03622) | Very low |

## A. The printed approximate-DP theorem

### A.1. What the paper actually states

I checked the [arXiv submission history](https://arxiv.org/abs/2305.08846). It lists one version, dated 15 May 2023.

I also read the relevant text of the [NeurIPS 2023 conference paper](https://proceedings.neurips.cc/paper_files/paper/2023/file/9a6f6e0d6781d1cb8689192408946d73-Paper-Conference.pdf) and its [official supplement](https://proceedings.neurips.cc/paper_files/paper/2023/file/9a6f6e0d6781d1cb8689192408946d73-Supplemental-Conference.pdf).

The distinction between the conference paper and the supplement matters.

**Neighbouring relation.** Remark 4.4 of the full paper specifies a change of one input bit. This corresponds to adding or removing one auditing example. The conference paper says the same in footnote 2.

Write
\[
E=e^\varepsilon,\qquad p=\frac E{1+E},\qquad q=1-p.
\]

**Theorem 5.2, full paper, page 14.** The mechanism is
\[
M:\{-1,+1\}^m\longrightarrow[-1,+1]^m.
\]
It satisfies \((\varepsilon,\delta)\)-DP. The input \(S\) is uniform. The output is \(T=M(S)\).

The range is explicitly **“for all \(v\in\mathbb R\)”**.

The statistic is
\[
W=\sum_{i=1}^m\max(0,T_iS_i).
\]

For each possible output \(t\), define
\[
Z_t=\sum_{i=1}^m |t_i|B_i,
\qquad B_i\stackrel{\mathrm{iid}}{\sim}\operatorname{Bernoulli}(p).
\]

Let \(Z^*\) be any distribution stochastically dominating every \(Z_t\) for \(t\) in the support of \(T\). Define
\[
\beta=\Pr[Z^*\geq v],
\]
\[
\alpha=\max_{1\leq i\leq m}
\frac{\Pr[Z^*\geq v-i]-\beta}{i}.
\]

The printed conclusion is
\[
\Pr[W\geq v]\leq\beta+2m\delta\alpha.
\]

In particular, \(\beta\) is the specified reference tail probability. It is not a free confidence parameter.

**Corollary 5.4, pages 15 and 16.** The output is ternary. The additional hypothesis is
\[
\Pr[\|T\|_1\leq r]=1.
\]

The reference distribution is
\[
X\sim\operatorname{Bin}(r,p).
\]

Writing \(f(v)=\Pr[X\geq v]\), the printed bound is
\[
\Pr[W\geq v]\leq
f(v)+2m\delta
\max_{1\leq i\leq m}
\frac{f(v-i)-f(v)}{i}.
\tag{A1}
\]

The range remains every real \(v\).

Appendix D implements this formula. Its pseudocode accepts \(0\leq v\leq r\leq m\), \(\varepsilon\geq0\), and \(0\leq\delta\leq1\). It caps the result at one. The loop stops at \(i=v\) for integer \(v\). Larger indices cannot improve the maximum.

**Proposition 5.7, page 19.** The prior inclusion probability can be any \(\pi\). The reference success probabilities for a positive and negative guess are respectively
\[
p_+=\frac{\pi E}{\pi E+1-\pi},
\qquad
p_-=\frac{(1-\pi)E}{(1-\pi)E+\pi}.
\]

For every \(v\) and every output \(t\), the conditional tail is bounded by the tail of the corresponding weighted Bernoulli sum plus an integer-valued random variable \(F(t)\).

The proposition requires independence between \(F\) and the reference Bernoulli variables. It also requires
\[
0\leq F(t)\leq m,\qquad
\mathbb E_{T,F}F(T)\leq2m\delta.
\]

The expectation constraint is averaged over \(T\).

**Optimization in the proof.** On page 22, the authors optimize the distribution of the independent failure count. For a fixed reference tail \(f\), the displayed primal problem is
\[
\max_{\lambda_i\geq0}
\sum_{i=0}^m\lambda_i f(v-i)
\]
subject to
\[
\sum_i\lambda_i=1,\qquad
\sum_i i\lambda_i\leq2m\delta.
\]

The dual minimizes
\[
\beta+2m\delta\alpha
\]
subject to
\[
\beta+i\alpha\geq f(v-i),\qquad \alpha\geq0.
\]

The theorem selects the particular feasible dual solution given above. It does not take an additional infimum over \(\beta\).

These statements and formulas agree between the arXiv paper and the official NeurIPS supplement.

### A.2. Independent exact verification

I wrote and ran an independent rational-arithmetic script, `check.py`, inside the authorized scratch directory.

The two-bit randomized-response distribution, in correctness-pattern order \(00,01,10,11\), is
\[
\frac1{16}(1,3,3,9).
\]

Conditioning it on at least one correct bit gives
\[
\frac1{15}(0,3,3,9).
\]

Mixing with probabilities \(3/4\) and \(1/4\) gives
\[
x=\frac1{320}(15,61,61,183).
\tag{A2}
\]

For each secret \(s\), the mechanism samples a correctness pattern with law \(x\). It outputs the unique guess vector having that pattern against \(s\).

The script checked all four input secrets, both choices of the changed bit, and all sixteen subsets of the output space.

| Check | Exact result |
|---|---:|
| Ordered neighbouring pairs | \(8\) |
| Output events per pair | \(16\) |
| DP inequalities checked | \(128\) |
| Largest value of \(P(A)-3Q(A)\) | \(1/20\) |
| Probability of at least one correct bit, for each input | \(61/64\) |

There is also a short direct certificate. For a flip of the first bit, the four differences, with the common denominator \(320\), are
\[
15-3(61),\quad61-3(183),\quad61-3(15),\quad183-3(61).
\]

Only the third is positive. Its value is \(16\).

The sum of the positive differences is \(16/320=1/20\). The same calculation applies to the other bit. Reversing an ordered pair permutes the differences.

This proves the DP inequalities for all events.

Finally,
\[
\Pr[W\geq1]=1-\frac{15}{320}
=\frac{61}{64}.
\]

### A.3. Exact evaluation of the printed bound

Here \(m=r=2\), \(E=3\), \(\delta=1/20\), and \(v=1\).

The paper's reference success probability is \(p=3/4\). Hence
\[
\beta=f(1)=1-\left(\frac14\right)^2
=\frac{15}{16}.
\]

The two candidates for \(\alpha\) are
\[
\frac{1-f(1)}1=\frac1{16},
\qquad
\frac{1-f(1)}2=\frac1{32}.
\]

Therefore
\[
\alpha=\frac1{16}.
\]

The printed right-hand side is
\[
\frac{15}{16}
+2\cdot2\cdot\frac1{20}\cdot\frac1{16}
=\frac{19}{20}.
\]

The discrepancy is
\[
\frac{61}{64}-\frac{19}{20}
=\boxed{\frac1{320}}.
\]

The example satisfies all the stated conditions of Theorem 5.2 and Corollary 5.4.

It also disproves Proposition 5.7.

For each fixed guess vector \(t\), the conditional correctness-pattern law is exactly (A2). This follows from the uniform prior and the translation symmetry of the channel.

If the proposition held, the independent reference count would be \(\operatorname{Bin}(2,3/4)\). Thus
\[
\Pr[X+F(t)\geq1]
=\frac{15}{16}+\frac1{16}\Pr[F(t)\geq1].
\]

Averaging over \(t\) gives at most
\[
\frac{15}{16}+\frac1{16}\mathbb EF(T)
\leq\frac{19}{20}.
\]

This contradicts the conditional tail \(61/64\).

**Verdict on the note's central claim: FULLY PROVED.**

### A.4. The published conference theorem needs its own counterexample

The conference main paper uses Theorem 3.1 on page 3. Its formula is algebraically identical to (A1).

Its hypotheses refer specifically to Algorithm 1. That algorithm fixes both \(k_+\) and \(k_-\). It guesses the largest \(k_+\) scores positively and the smallest \(k_-\) scores negatively.

The note's two-bit mechanism has a random number of positive guesses. Consequently, that mechanism alone does not establish the falsity of the conference main theorem.

I found the following counterexample satisfying the extra restrictions.

Take
\[
m=r=6,\qquad k_+=k_-=3,\qquad E=1,\qquad
\delta=\frac1{20},\qquad v=1.
\]

Let \(\mathcal G\) consist of the twenty binary vectors of Hamming weight three.

For an input secret \(s\), sample uniformly from
\[
\mathcal G\setminus\{\overline s\}.
\]

If \(\overline s\notin\mathcal G\), this is uniform on all twenty vectors.

Every output has exactly three positive and three negative guesses.

Every output has at least one correct guess. Therefore
\[
\Pr[W\geq1]=1.
\]

Two neighbouring secrets have different Hamming weights. At most one of them has weight three.

Their output distributions are consequently either identical or uniform on twenty and nineteen elements respectively. The latter pair has total variation distance exactly \(1/20\).

The mechanism is \((0,1/20)\)-DP.

It can be implemented within Algorithm 1. Use six distinct canaries. The algorithm reads their presence indicators and produces the sampled guess vector. Its score function assigns a higher score to every positive guess than to every negative guess. The required sorting operation returns exactly that vector. On arbitrary datasets, a single insertion or removal changes at most one presence indicator.

My script checked all \(384\) ordered edges of this six-dimensional cube. For each edge it computed the exact supremum over events by summing positive differences.

The conference bound gives
\[
\frac{63}{64}
+12\cdot\frac1{20}\cdot\frac1{64}
=\boxed{\frac{159}{160}}.
\]

Thus
\[
1>\frac{159}{160}.
\]

This disproves the conference main theorem under its own fixed-guess-count hypotheses.

### A.5. The precise failure in the proof

The critical passage is on page 21 of the full paper, in the proof of Proposition 5.7.

The authors construct a truncated score \(\widetilde W\) and a failure count \(F(S,T)\). Their construction gives
\[
W\leq\widetilde W+F(S,T).
\]

They establish conditional stochastic domination
\[
\widetilde W\mid T=t\preceq Z_t.
\]

They then claim domination by a convolution with the failure count.

That inference requires additional information about the joint distribution.

In general,
\[
A\preceq B
\]
does not imply
\[
A+C\preceq B+C
\]
when \(A\) and \(C\) can be dependent and the right-hand side uses an independent copy of \(B\).

The failure events in the proof depend on the earlier secret bits. Those bits also determine the earlier correctness indicators.

The dependence is consequential. A failure that occurs preferentially after earlier incorrect guesses has a particularly large effect on a low threshold.

For example, under (A2),
\[
\Pr[C_2=1\mid C_1=0]
=\frac{61}{76}>\frac34,
\]
whereas
\[
\Pr[C_2=1\mid C_1=1]
=\frac{183}{244}=\frac34.
\]

The excess conditional success probability at the second coordinate occurs precisely in the branch where the first guess failed.

There is a further quantifier issue on page 22. Proposition 5.7 supplies an averaged constraint on \(\mathbb EF(T)\). The displayed optimization for a fixed \(t\) uses the same budget pointwise. A uniform affine majorant followed by averaging would resolve that issue. It would still require a valid independence argument.

The linear-program duality calculation itself is valid for the independent-count problem.

### A.6. Exact range of failure for ternary guessing

Write
\[
j=\lceil v\rceil,\qquad
X\sim\operatorname{Bin}(r,p),
\]
\[
B=\Pr[X\geq j],\qquad b=\Pr[X=j],
\]
\[
H=\frac{B(1-B)}{jb},
\qquad
A=\max_{1\leq i\leq m}
\frac{\Pr[X\geq j-i]-B}{i}.
\]

Assume \(1\leq j\leq r\leq m\).

The existing record-level Lean theorem gives the exact maximum
\[
V=\min\{1,B+m\delta H\}.
\tag{A3}
\]

The printed expression is
\[
P=B+2m\delta A.
\tag{A4}
\]

Consequently, the printed bound fails **if and only if**
\[
\boxed{
H>2A,\qquad
0<\delta<\frac{1-B}{2mA}.
}
\tag{A5}
\]

This characterizes the full failure region through finite binomial sums.

The comparison of slopes depends on \(r,j,E\). Once \(m\geq r\), increasing \(m\) cannot change which slope is larger. It changes the available interval of \(\delta\).

For \(m=r=2,\ j=1\), the exact value is
\[
V=\min\left\{
1,\frac{(E+2)(E+\delta)}{(E+1)^2}
\right\}.
\]

The printed expression is
\[
P=\frac{E(E+2)+4\delta}{(E+1)^2}.
\]

Thus the complete failure region for this family is
\[
\boxed{E>2,\quad 0<\delta<1/4.}
\]

The interval in the note is sufficient. The failure continues after the exact probability reaches one.

More generally, for \(j=1\),
\[
B=1-q^r,\qquad
A=q^r,\qquad
H=\frac{1-q^r}{rE}.
\]

Hence the slope comparison reduces to
\[
\boxed{(1+E)^r>1+2rE.}
\]

At \(E=1\), this already holds for every \(r\geq3\).

My independent rational scan covered \(r=1,\ldots,50\), all integer thresholds, and
\[
E\in\{1,21/20,3/2,2,201/100,3,7,30\}.
\]

It found 5,683 strict slope failures. The smallest \(B\) in that scan was \(7/8\).

I have no proof that \(7/8\) is the universal minimum.

### A.7. A proof that ordinary ternary p-values are safe

The note leaves this question open. The following argument proves a sufficient condition for the printed inequality.

**Theorem.** For the ternary audit with fixed upper bound \(r\) on the number of guesses, (A1) is valid whenever
\[
\boxed{B\leq p.}
\tag{A6}
\]

In particular, it is valid whenever \(B\leq1/2\).

**Proof.**

Let \(L=1-B\) and define
\[
D=\mathbb E[(j-X)_+].
\]

For every integer \(i\geq0\),
\[
\Pr[X<j-i]\geq L-iA.
\]

The inequality follows directly from the definition of \(A\) for \(i\leq m\). For \(i>m\), its right-hand side is nonpositive because \(A\geq L/j\).

Using the tail-sum formula,
\[
D=\sum_{i\geq0}\Pr[X<j-i]
\geq \sum_{i\geq0}(L-iA)_+.
\]

The summand is nonincreasing in \(i\). Comparing the sum with its integral gives
\[
D\geq\int_0^\infty(L-Ax)_+\,dx
=\frac{L^2}{2A}.
\tag{A7}
\]

For a finite proof, put \(d=\lfloor L/A\rfloor\). Then
\[
\sum_{i=0}^d(L-iA)
=(d+1)L-\frac{Ad(d+1)}2
\geq\frac{L^2}{2A}.
\]
The last inequality follows by substituting \(L/A=d+u\), \(0\leq u<1\).

Next use the binomial identity
\[
\mathbb E[(X-rp)\mathbf1_{\{X\geq j\}}]=qjb.
\tag{A8}
\]

To prove it, write \(b_i=\Pr[X=i]\). The recurrence
\[
p(r-i)b_i=q(i+1)b_{i+1}
\]
gives
\[
(i-rp)b_i
=q\bigl(ib_i-(i+1)b_{i+1}\bigr).
\]
Summing from \(j\) to \(r\) telescopes.

Let
\[
d_-=\mathbb E[j-X\mid X<j],\qquad
d_+=\mathbb E[X-j\mid X\geq j].
\]

Equation (A8) gives
\[
qjb=BL(d_-+d_+).
\]

As \(D=Ld_-\), this implies
\[
D\leq\frac{qjb}{B}.
\tag{A9}
\]

Combine (A7) and (A9):
\[
2A\geq\frac{L^2}{D}
\geq\frac{BL^2}{qjb}
=\frac{L}{q}H.
\]

If \(B\leq p\), then \(L\geq q\). Therefore
\[
2A\geq H.
\]

The exact bound (A3) now implies (A1). ∎

This establishes validity at ordinary significance levels for the ternary audit.

For example, a reported p-value of \(0.05\) requires \(B\leq0.05\), since the correction term is nonnegative. Condition (A6) holds.

The same argument covers the conference algorithm with fixed positive and negative guess counts. It belongs to the larger class of ternary mechanisms with at most \(r\) guesses.

**Scope.** This proof concerns the binomial reference distribution in Corollary 5.4. I have not established the corresponding small-tail guarantee for arbitrary real-valued weights and arbitrary reference distributions in Theorem 5.2.

### A.8. A corrected weighted statement

A weaker weighted statement survives without the independence assertion.

The construction in the proof of Proposition 5.7 can retain its dependent failure count. For any \(\tau>0\),
\[
\Pr[W\geq v]
\leq
\Pr[Z^*\geq v-\tau]+\frac{2m\delta}{\tau}.
\tag{A10}
\]

Indeed,
\[
\{W\geq v\}
\subseteq
\{\widetilde W\geq v-\tau\}\cup\{F\geq\tau\}.
\]

Use stochastic domination on the first event and Markov's inequality on the second. Neither step requires independence.

The same reasoning supports the union-bound construction underlying Corollary 5.8.

**Careful wording for the finding**

> The approximate-DP inequality in Theorem 5.2 and Corollary 5.4 of the full paper fails for some low thresholds. The proof of Proposition 5.7 uses an unjustified independence step. For ternary guesses, the printed inequality remains valid whenever the reference binomial tail is at most \(e^\varepsilon/(1+e^\varepsilon)\). The usual small significance levels are therefore covered. The exact record-level bound gives a valid replacement at every threshold.

### A.9. Prior-art investigation

**Mahloujifar, Melis and Chaudhuri.** I read the guessing-game statement, Theorems 9, 10 and 13, and relevant parts of the proof discussion in [arXiv 2410.22235](https://arxiv.org/pdf/2410.22235).

Theorem 9 constrains the full distribution of successful guesses. It permits every subset of success counts as a test set.

Their framework provides a different analysis. I found no identification of the specific convolution error or the small-threshold counterexample.

**Xiang et al.** I checked the September 2026 revision of [arXiv 2509.08704](https://arxiv.org/html/2509.08704v2), especially Theorems 1 and 2 and Appendix C.3.

Appendix C.3 is particularly important. It imposes a conditional lower bound on each bit's error probability given the other errors. It explicitly discusses a mechanism that releases every secret with probability \(\delta\).

That mechanism violates the extra assumption and their independent-channel conclusion.

This is close prior art concerning dependence. Their example targets their own independent-channel theorem. I found no evaluation of (A1) at a low threshold or identification of the proof error on page 21 of the 2023 paper.

I also checked the earlier [arXiv 2501.17750](https://arxiv.org/pdf/2501.17750). Its transmission framework discusses the limitations of one-run auditing. I found no matching correction.

**Keinan et al.** The current [arXiv 2503.07199v4](https://arxiv.org/html/2503.07199v4) is dated 20 February 2026. The theoretical analysis explicitly focuses on pure DP. The paper discusses additional difficulties introduced by approximate DP. I found no matching counterexample.

**Other sources.** I checked relevant passages of [arXiv 2606.12733](https://arxiv.org/pdf/2606.12733), [2606.10481](https://arxiv.org/pdf/2606.10481), and [2612.15603](https://arxiv.org/pdf/2612.15603). I found no matching correction.

I found no erratum in the arXiv version history, the accessible conference proceedings, or the searches for corrections.

**Prior-art verdict: NOT FOUND.** The separate fixed-count conference counterexample and the sufficient condition (A6) strengthen this finding.

## B. Approximate DP with several bits per user

### B.1. Exact finite reduction

Let \(N=2^k\). Identify a correctness pattern with a vector in \(\{0,1\}^{Uk}\).

Uniform XOR randomization of the input and output preserves the distribution of the pattern. It also preserves each approximate-DP inequality by convexity.

Consequently, the exact optimization can use a single probability vector \(x\).

For every nonzero difference \(d\) confined to one user, the necessary and sufficient constraint is
\[
\sum_z\bigl(x(z)-E x(z\oplus d)\bigr)_+\leq\delta.
\tag{B1}
\]

Necessity follows by maximizing the event inequality over all output subsets. Sufficiency follows by summing the positive differences.

Every feasible \(x\) supplies a mechanism through the XOR construction.

This reduction preserves the coupling between output events.

### B.2. Result 2. Number of successful users

**Verdict: FULLY PROVED.**

Let
\[
T=\{z:|z|\geq t\},\qquad m=|T|,\qquad N=2^k,
\]
\[
D=Em+N-m,\qquad p=\frac{Em}{D}.
\]

Assume \(1\leq t\leq k\).

Let \(\pi\) be a nonnegative array on \(T\times T^c\) with row sums \(N-m\) and column sums \(m\). Define
\[
w_d=\max_{\substack{z\in T\\z\oplus d\notin T}}
\pi(z,z\oplus d),
\qquad
s=\min_\pi\sum_{d\ne0}w_d.
\]

A maximum over an empty collection has value zero here.

Let
\[
W_t=\#\{u:C_u\geq t\}.
\]
For \(1\leq r\leq U\), put
\[
B=\Pr[\operatorname{Bin}(U,p)\geq r],
\quad
b=\Pr[\operatorname{Bin}(U,p)=r].
\]

The proposed bound is correct:
\[
\boxed{
\Pr[W_t\geq r]\leq
\min\left\{1,\,
B+\frac{Us\delta}{(N-m)r}\frac{B(1-B)}b
\right\}.
}
\tag{B2}
\]

**Proof.**

Fix a user \(u\). Let \(W_{-u}\) count the successful users other than \(u\).

Take any function \(h:\mathbb N\to[0,H]\).

Multiply the positive-part constraint for \(d\) by the test function
\[
h(1+W_{-u})\frac{\pi(z,z\oplus d)}{w_d}
\]
on the crossing pairs. Set it to zero elsewhere. Displacements with \(w_d=0\) contribute zero.

A change of user \(u\) preserves \(W_{-u}\).

Summing over \(d\), the row sums give the coefficient \(N-m\) on successful patterns. The column sums give the coefficient \(m\) on unsuccessful patterns.

Hence
\[
\begin{aligned}
&(N-m)\mathbb E[\mathbf1_{\{C_u\geq t\}}h(W_t)]\\
&\quad\leq
Em\,\mathbb E[\mathbf1_{\{C_u<t\}}h(W_t+1)]
+\delta H\sum_dw_d.
\end{aligned}
\]

Sum over the \(U\) users. Minimize over \(\pi\). Divide by \(N-m\). This gives
\[
\mathbb E\left[
W_th(W_t)-\frac{p}{1-p}(U-W_t)h(W_t+1)
\right]
\leq\frac{Us\delta H}{N-m}.
\tag{B3}
\]

The existing `stein_solution` lemma provides \(h\) satisfying
\[
jh(j)-\frac p{1-p}(U-j)h(j+1)
=\mathbf1_{\{j\geq r\}}-B,
\]
with
\[
0\leq h(j)\leq H=\frac{B(1-B)}{rb}.
\]

Substitution into (B3) proves (B2). ∎

**Attainment calculation.**

Put
\[
\tau=\max_{d\ne0}|T\setminus(T+d)|.
\]

Use the independent threshold channel for the \(U\) users. Condition its correctness-pattern law on \(W_t\geq r\).

For a displacement of user \(u\), positive excess arises only when:

1. Exactly \(r-1\) other users succeed.
2. User \(u\) succeeds.
3. The displacement takes that user's pattern out of \(T\).

Under the unconditioned law, the probability of the first two events is
\[
\frac{rb}{U}.
\]

Conditional on success, that user's pattern is uniform on \(T\).

The maximum divergence of the conditioned law therefore equals
\[
\delta_*=\frac{rb}{UB}\frac{\tau}{m}.
\]

Mixing the original and conditioned laws, with conditioned weight
\[
\lambda=\min\{1,\delta/\delta_*\},
\]
gives
\[
\Pr[W_t\geq r]
=B+(1-B)\lambda.
\]

This is exactly (B2) with \(s\) replaced by \(m(N-m)/\tau\).

The upper and lower bounds coincide in the following cases.

| Event for one user | \(s\) | \(s/(N-m)\) |
|---|---:|---:|
| At least one correct bit | \(N-1\) | \(N-1\) |
| All bits correct | \(N-1\) | \(1\) |
| Strict majority for odd \(k\) | \(N/2\) | \(1\) |

For odd majority, complementing every bit exchanges \(T\) and \(T^c\). The transport supported on that displacement has weight \(N/2\) on every matched pair.

For the two endpoint events, one side of the transport has one element. The row and column requirements determine the transport uniquely.

**Prior art.** The case \(t=k\) is already covered by `oneRun_audit_upper` and `oneRun_audit_attained`, with alphabet size \(2^k\).

Theorem 9 of [Mahloujifar et al.](https://arxiv.org/pdf/2410.22235) is also directly relevant. In the approximate-DP specialization, its arbitrary-subset inequalities can be combined by a layer decomposition of a nonnegative \(h\). That supplies the record-level Stein inequality.

I found no corresponding arbitrary-threshold transport formula for partial correctness within a user.

### B.3. Result 3. The one-user slope

The proposed upper bound
\[
\Pr[C\geq t]\leq
\min\left\{1,\frac{Em+s\delta}{D}\right\}
\tag{B4}
\]
is valid for every \(E\geq1\).

The proposed exact derivative requires \(E>1\).

#### Proof of the derivative for \(E>1\)

The pure optimum is the strictly positive probability vector
\[
x_0(z)=
\begin{cases}
E/D,&z\in T,\\
1/D,&z\notin T.
\end{cases}
\]

For \(E>1\), the only tight individual inequalities
\[
x_0(z)-E x_0(z\oplus d)\leq0
\]
are those directed from \(T\) into \(T^c\).

Consider the finite optimization
\[
\begin{aligned}
\max_y\quad&\sum_{z\in T}y_z\\
\text{subject to}\quad&
\sum_z y_z=0,\\
&\sum_{\substack{z\in T\\z+d\notin T}}
(y_z-Ey_{z+d})_+\leq1
\quad(d\ne0).
\end{aligned}
\tag{B5}
\]

Every feasible \(y\) gives a feasible distribution \(x_0+\delta y\) for all sufficiently small positive \(\delta\).

There are finitely many inactive inequalities. Each has strict slack at \(x_0\). The same is true of positivity. Thus one common positive interval of feasibility exists for each fixed \(y\).

Conversely, every feasible \(x\) at positive \(\delta\) gives a feasible
\[
y=(x-x_0)/\delta
\]
for (B5), by retaining the crossing terms.

It remains to compute the optimum of (B5).

Introduce one nonnegative slack for each crossing term. The LP dual uses nonnegative edge multipliers \(f_{z,z+d}\), with
\[
0\leq f_{z,z+d}\leq w_d,
\]
and a free multiplier \(\gamma\) for the zero-sum constraint.

The coefficient equations are
\[
\sum_{y\notin T}f_{z,y}=1-\gamma
\quad(z\in T),
\]
\[
E\sum_{z\in T}f_{z,y}=\gamma
\quad(y\notin T).
\]

Summing the two equations gives
\[
m(1-\gamma)=\frac{N-m}{E}\gamma.
\]

Thus
\[
\gamma=\frac{Em}{D}.
\]

The required row and column sums of \(f\) are
\[
\frac{N-m}{D},\qquad \frac mD.
\]

Consequently, \(\pi=Df\) is exactly the transport from the note. The dual objective has minimum \(s/D\).

Finite LP duality gives the optimum of (B5). The primal optimizer supplies a feasible perturbation on a positive interval. Therefore
\[
\boxed{V'(0+)=s/D\quad\text{for }E>1.}
\]

This proof establishes an initial linear interval as well.

#### Counterexample at \(E=1\)

Take
\[
k=5,\qquad t=4,\qquad N=32,\qquad m=6.
\]

The transport constant in the note is
\[
s=30.
\]

The proposed derivative is \(30/32\).

The actual derivative is
\[
\boxed{\frac{26}{32}=\frac{13}{16}.}
\]

I independently solved both finite optimization problems. I reconstructed the rational primal and dual solutions and checked all their inequalities exactly.

Here is a short certificate.

**First, \(s=30\).**

The twenty unsuccessful patterns of weights two and three require total incoming transport \(20\cdot6=120\).

For any fixed displacement, at most four of the six successful patterns can be transported into those twenty patterns.

Therefore
\[
120\leq4\sum_dw_d,
\]
so \(s\geq30\).

For attainment, assign crossing-pair weights according to the displacement weight \(w\) and endpoint weights \(i,j\).

| \(w\) | \(i\) | \(j\) | Weight on each such pair |
|---:|---:|---:|---:|
| 1 | 4 | 3 | \(4/5\) |
| 2 | 4 | 2 | \(4/5\) |
| 2 | 5 | 3 | \(4/5\) |
| 3 | 4 | 3 | \(6/5\) |
| 3 | 4 | 1 | \(6/5\) |
| 3 | 5 | 2 | \(6/5\) |
| 4 | 4 | 2 | \(6/5\) |
| 4 | 4 | 0 | \(6/5\) |
| 4 | 5 | 1 | \(6/5\) |

All other weights are zero.

The row sums are 26. The column sums are 6. The objective is
\[
5\frac45+10\frac45+10\frac65+5\frac65=30.
\]

**Second, the actual slope is at most \(26/32\).**

Average a feasible \(x\) over bit permutations. Write \(x_i\) for its mass per pattern of weight \(i\).

For \(E=1\), all directed inequalities are tight at the uniform distribution. The within-class inequalities now constrain the derivative.

For a displacement of weight \(w\), each selected difference \(x_i-x_j\) can be multiplied by at most the number of ordered pairs of that type for the displacement. Their sum is bounded above by \(\delta\).

Use the following three valid inequalities:
\[
\begin{aligned}
10\delta\ \geq{}&
15(x_3-x_2)+30(x_4-x_3)+10(x_0-x_3)\\
&+20(x_4-x_1)+10(x_5-x_2),\\
10\delta\ \geq{}&
30(x_1-x_3)+40(x_4-x_2)+10(x_4-x_0)
+10(x_5-x_1),\\
6\delta\ \geq{}&
30(x_4-x_1)+6(x_5-x_0).
\end{aligned}
\tag{B6}
\]

The first uses a displacement of weight three. The second uses weight four. The third uses weight five.

For example, at weight three there are six pairs of type \(3\to2\), three of type \(4\to3\), one of type \(0\to3\), two of type \(4\to1\), and one of type \(5\to2\). The displayed coefficients respect these capacities after division by ten.

Adding the three inequalities gives
\[
26\delta\geq
130x_4+26x_5-6x_0-30x_1-60x_2-60x_3.
\]

There is a coefficient issue in that displayed combination: the contribution of \(x_3-x_2\) must be **10** in the first inequality to obtain these coefficients. Explicitly, the valid first inequality with that coefficient is
\[
10(x_3-x_2)+30(x_4-x_3)+10(x_0-x_3)
+20(x_4-x_1)+10(x_5-x_2)\leq10\delta.
\]

Using this inequality and the last two inequalities of (B6), normalization gives
\[
32(5x_4+x_5)-6\leq26\delta.
\]

Hence
\[
\Pr[C\geq4]\leq\frac6{32}+\frac{26}{32}\delta.
\]

For attainment, mix the uniform distribution on all 32 patterns with the uniform distribution on the six successful patterns. Give the latter distribution mixture weight \(\delta\).

The second component has total variation divergence at most one under every displacement. The mixture is \((0,\delta)\)-DP and has success probability
\[
\frac6{32}(1-\delta)+\delta.
\]

Thus the actual optimum is
\[
\boxed{
V(\delta)=\frac{6+26\delta}{32},
\qquad 0\leq\delta\leq1.
}
\]

The derivative claim at \(E=1\) is false.

The proof above also identifies the exact missing hypothesis in the transport-duality argument. Strict slack on noncrossing edges requires \(E>1\).

#### Other transport constants

My independent exact checks gave the following values.

| \(k\) | \(t\) | Crossing transport \(s\) | \(2^k V'(0+)\) at \(E=1\) |
|---:|---:|---:|---:|
| 3 | 2 | \(4\) | \(4\) |
| 4 | 3 | \(25/2\) | \(25/2\) |
| 5 | 3 | \(16\) | \(16\) |
| 5 | 4 | \(30\) | \(26\) |
| 6 | 4 | \(154/3\) | \(532/11\) |
| 6 | 5 | \(63\) | \(57\) |

The discrepancy persists beyond the first counterexample.

#### The three exact families

The lower construction of Section B.2 also proves the claimed one-user formulas:
\[
\begin{aligned}
t=k:\quad&
V=\delta+(1-\delta)\frac E{E+N-1},\\
t=1:\quad&
V=\min\left\{1,\frac{(N-1)(E+\delta)}{(N-1)E+1}\right\},\\
k\text{ odd},\ t=(k+1)/2:\quad&
V=\delta+(1-\delta)\frac E{E+1}.
\end{aligned}
\]

These remain correct at \(E=1\).

They cover all nontrivial tails for \(k\leq3\).

#### General monotone scores for \(k=2\)

Normalize the payoff to \(h=(0,a,1)\), \(0\leq a\leq1\). A constant payoff is immediate.

Define
\[
c_1=\frac{E(2a+1)}{3E+1},
\qquad
c_2=\frac{E+2a}{E+3}.
\]

The proposed formulas are correct:
\[
V_h=
\begin{cases}
\delta+(1-\delta)c_2,&a\leq E/(1+E),\\[2mm]
\min\{c_1(1+\delta/E),a+(1-a)\delta\},
&a\geq E/(1+E).
\end{cases}
\]

For the first branch, use the three directed tests \(11\to00,01,10\). Their respective multipliers are
\[
c_2/E,\qquad(c_2-a)/E,\qquad(c_2-a)/E.
\]

They are nonnegative in that branch. They sum to \(1-c_2\). Adding the inequalities and using normalization gives the claimed upper bound.

For the second branch, the tests from each nonzero pattern into \(00\), with weights \(h(z)-c_1\), give the first line. Their total is \(c_1/E\).

The test \(11\to00\) with multiplier \(1-a\) gives the second line. The remaining coefficient has the required sign because \(a\geq E/(1+E)\).

The threshold distribution, the uniform distribution on the three nonzero patterns, and the point mass at \(11\) attain the vertices. Their privacy costs are \(0,1/3,1\) respectively.

Mixing adjacent vertices establishes equality for every \(\delta\).

### B.4. Result 4. All four tails for \(U=k=2\)

**Verdict: FULLY PROVED.**

I wrote an independent symbolic certificate checker, `pieces.py`.

It uses the six per-pattern masses in orbit order
\[
(00,01,02,11,12,22),
\]
where the two digits are the sorted correctness counts of the two users.

The multiplicities are
\[
(1,4,2,4,4,1).
\]

There are two displacement types. They flip one or two bits of one user.

For each type, the script constructs all directed differences from the actual sixteen patterns. It derives the active privacy inequalities at both ends of every proposed segment.

It derives each intercept and slope from the two endpoint distributions. It then solves for dual multipliers using the original event inequalities. The final identities and signs are checked using rational functions and exact real-root isolation.

The numerical optimizer only selects candidate columns. A successful numerical return never serves as a proof.

#### The endpoint tails

The formulas are
\[
\boxed{
V_1=\min\left\{1,
\frac{9E^2+6E+(9E+6)\delta}{(1+3E)^2}
\right\},
}
\]
\[
\boxed{
V_4=\delta+(1-\delta)\frac{E^2}{(E+3)^2}.
}
\]

Both follow from B2.

For arbitrary \(U,k\), the all-correct formula is
\[
\boxed{
\delta+(1-\delta)
\left(\frac E{E+2^k-1}\right)^U.
}
\]

It is already a direct specialization of the existing record-level exact theorem.

#### The middle tails

All seven proposed lines for \(v=2\) and all nine for \(v=3\) passed the symbolic verification on their stated ranges.

The following tables give a compact independent description of the exact piecewise functions. They also give primal certificates suitable for formalization.

A row \((z,d)\) represents
\[
Z=z_0+4z_1+2z_2+4z_3+4z_4+z_5,
\qquad
\delta=d/Z.
\]

The probability vector has per-pattern masses \(z_i/Z\).

For \(v=2\), evaluate
\[
P_2(z)=\frac{2z_2+4z_3+4z_4+z_5}{Z}.
\]

For \(v=3\), evaluate
\[
P_3(z)=\frac{4z_4+z_5}{Z}.
\]

Join consecutive vertices by straight segments. Continue with the constant value one after the last vertex.

**Vertices for \(v=2\)**

| Vertex | \(z\) | \(d\) |
|---|---|---|
| O | \((1,1,E,E,E,E^2)\) | \(0\) |
| P | \((1,E,E^2,E(3E-1)/2,E^2,E^3)\) | \(E(E-1)\) |
| Q | \((1,E,E^2,E(E+1)(2E-1)/2,E^3,E^3)\) | \(E(E-1)(2E+1)\) |
| R | \((0,0,1,E,E,E)\) | \(2E+1\) |
| S | \((0,0,1,1,1,E)\) | \(3\) |
| T | \((E,1,E^2,E(E+1)/2,E^2,E^3)\) | \(2E(E-1)\) |
| V | \((1,0,E,(E-1)/2,E,E^2)\) | \(2E\) |

| Range | Consecutive vertices | Corresponding lines in the note |
|---|---|---|
| \(1\leq E\leq2\) | O, P, Q, R | a, b, c |
| \(2\leq E\leq5\) | O, P, S | a, d |
| \(5\leq E\leq4+2\sqrt7\) | O, T, S | a, e |
| \(E\geq4+2\sqrt7\) | O, T, V, S | a, f, g |

**Vertices for \(v=3\)**

| Vertex | \(z\) | \(d\) |
|---|---|---|
| O | \((1,E,E,E,E^2,E^2)\) | \(0\) |
| P | \((1,E,E,E(3-E)/2,E^2,E^3)\) | \(E^2(E-1)\) |
| Q | \((1,1,E,(2-E)(E+1)/2,E^2,E^3)\) | \(E(E-1)(E+2)\) |
| R | \((E,E,E^2,1,2E,2E^2)\) | \(E(2-E)(E+2)\) |
| S | \((0,0,0,0,1,1)\) | \(3\) |
| T | \((1,E^2/2,E,E/2,E^2,E^3)\) | \(E^2\) |
| V | \((E,E,E^2,1,E^3,E(E^2+2E-2))\) | \(2E(E-1)(E+1)\) |
| W | \((1,E,E,1,E^2,E(3E-2))\) | \(2E(E-1)\) |
| X | \((E^2,E,E^3,1,E^4,E(E^3+E^2+E-2))\) | \(E(E-1)(2E^2+3E+2)\) |
| Y | \((E,1,E^2,0,E^3,E^3+E^2+E+2)\) | \(2E^3+E^2-E+2\) |

Let \(h=(1+\sqrt{13})/2\). Let \(j\) be the real root above four of \(E^3-4E^2-4\).

| Range | Consecutive vertices | Corresponding lines in the note |
|---|---|---|
| \(1\leq E\leq\sqrt2\) | O, P, Q, R, S | a, b, c, d |
| \(\sqrt2\leq E\leq2\) | O, P, T, V, S | a, b, e, d |
| \(2\leq E\leq h\) | O, W, V, S | a, e, d |
| \(h\leq E\leq j\) | O, W, V, X, S | a, e, f, g |
| \(j\leq E\) | O, W, V, X, Y, S | a, e, f, h, i |

**Why the certificates prove the entire intervals.**

Let \(M=(1,4,2,4,4,1)\). Append a seventh coordinate for \(\delta\). For a displacement type \(d\), let \(n_{ij}^{d}\) count its directed pattern pairs between orbits \(i,j\).

Every subset of directed pairs yields a valid inequality
\[
\sum_{i,j}u_{ij}(x_i-E x_j)-\delta\leq0,
\qquad 0\leq u_{ij}\leq n_{ij}^{d}.
\tag{B7}
\]

The nonnegativity inequalities are also included.

For two adjacent vertices, retain the inequalities tight at both. Write their coefficient vectors as the columns of \(A\). Let \(c\) be the objective vector. A certificate for the affine line \(I+S\delta\) is
\[
c-I(M,0)-S e_7=Ay,\qquad y\geq0.
\]

This identity gives the upper bound for every feasible distribution.

The symbolic checker verifies these identities over \(\mathbb Q(E)\). It checks nonnegativity on the complete intervals through polynomial root isolation. Some lines require several multiplier choices within the same interval.

Both endpoint distributions are feasible. Their mixtures attain the affine segment. The constant line one is immediate. Boundary values also follow by continuity from the right in \(E\), together with the feasible endpoint distributions.

This proves the formulas for all \(E\geq1\) and \(0\leq\delta\leq1\).

At \(E=3\), the verified formulas are
\[
V_2=
\begin{cases}
39/44+(23/44)\delta,&0\leq\delta\leq3/71,\\
103/116+(169/348)\delta,&3/71\leq\delta\leq3/13,\\
1,&\delta\geq3/13,
\end{cases}
\]
and
\[
V_3=
\begin{cases}
45/76+(61/76)\delta,&0\leq\delta\leq3/20,\\
81/136+(53/68)\delta,&3/20\leq\delta\leq6/23,\\
87/136+(83/136)\delta,&6/23\leq\delta\leq87/257,\\
145/224+(395/672)\delta,&87/257\leq\delta\leq3/5,\\
1,&\delta\geq3/5.
\end{cases}
\]

The minimum-of-lines description requires the active list for the chosen \(E\). Taking every line in the note simultaneously outside its specified range is incorrect. For example, line g of \(v=2\) has negative intercept at \(E=1\).

**Prior art.** I found no source giving the two middle-tail formulas. The endpoint cases and some of the underlying LP constraints have identifiable predecessors.

## C. Pure DP with many users

### C.1. Result 1. Exact product optimum for \(k=2\)

**Verdict: FULLY PROVED.**

The theorem holds for
\[
U\geq2,\quad E\geq1,\quad U+2\leq v\leq2U,
\]
and for
\[
U\geq3,\quad E\geq3,\quad v=U+1.
\]

The count law is
\[
\Pr[C=0,1,2]=\frac{(1,2,E)}{3+E}.
\]

The proof in the note has a missing factor in the adjacent-average calculation. The corrected expression has the required sign.

#### Step 1. Reduction to down-sets

Let \(\mu\) be the independent-product pattern law putting weight \(E\) on a user with two correct bits and weight one on each other pattern.

Write
\[
S=\{W\geq v\},\qquad \lambda=\mu(S).
\]

For any feasible pattern weight \(x\), put
\[
z(p)=x(p)E^{-b(p)},
\]
where \(b(p)\) counts users with two correct bits.

Whenever a user changes from two correct bits to fewer than two, DP implies that \(z\) cannot decrease.

Therefore every superlevel set of \(z\) is a down-set in this order.

The finite layer decomposition gives
\[
\sum_p\mu(p)(\mathbf1_S-\lambda)z(p)\leq0
\]
provided
\[
\mu(S\cap A)\leq\lambda\mu(A)
\tag{C1}
\]
for every down-set \(A\).

This is sufficient for product optimality.

For \(E>1\), it is necessary as well. If a down-set violates (C1), multiply the product weights by \(1+\eta\mathbf1_A\). The tight high-to-low constraints remain valid. Every other constraint has strict slack at \(\eta=0\). A sufficiently small positive \(\eta\) improves the objective.

At \(E=1\), only the sufficient direction is needed. The converse in the note's general lemma requires the strict inequality \(E>1\).

Average \(z\) over users and within-user bit permutations. This preserves feasibility and the objective. It is therefore enough to consider symmetric down-sets.

#### Step 2. Reduction to a one-parameter family of down-sets

Write \(a,y,b\) for the numbers of users with respectively zero, one and two correct bits. Thus \(a+y+b=U\).

Put \(d=v-U\). Success means
\[
b-a\geq d,
\]
equivalently
\[
y\leq U-d-2a.
\]

A symmetric down-set has the form
\[
a\geq\alpha(y),
\]
where \(\alpha\) is nonincreasing and can take values \(0,\ldots,U+1\).

One precise construction is to set \(\alpha(y)\) to the smallest \(a\) such that the histogram belongs to the down-set, with an empty column represented by a sufficiently large cutoff. Extend the cutoffs across infeasible histogram entries using the downward closure. This gives a nonincreasing representation.

Take a maximal consecutive block \(I\) on which \(\alpha=c\), with \(0<c<U+1\).

Allow its common cutoff to vary between the neighbouring cutoffs. Let \(G(c)\) be its contribution to
\[
\mu(S\cap A)-\lambda\mu(A).
\]

Then
\[
G(c+1)-G(c)
=-M_c(P_c-\lambda),
\]
where
\[
M_c=\Pr[a=c,\ y\in I],
\]
\[
P_c=\Pr[y\leq U-d-2c\mid a=c,\ y\in I].
\]

Conditional on \(a=c\), the weights of \(y\) are proportional to
\[
\binom{U-c}{y}(2/E)^y.
\]

Compare this variable with \(y'+1\), where \(y'\) has the corresponding law at \(a=c+1\), also restricted to \(I\).

On their common support, the likelihood ratio is proportional to
\[
\frac{\binom{U-c-1}{z-1}}{\binom{U-c}{z}}
=\frac{z}{U-c}.
\]

It is increasing. The shifted support also moves to the right.

Consequently, \(y'+1\) stochastically dominates \(y\). The success cutoff for \(y'+1\) decreases by one. It follows that \(P_{c+1}\leq P_c\).

Empty slices have zero contribution and can be omitted.

The increments of \(G\) therefore have the sign pattern nonpositive followed by nonnegative. A maximum occurs at an endpoint of the permissible interval.

Move the block cutoff to such an endpoint. This merges two blocks or places the block at zero or \(U+1\). Repeating gives a maximizing down-set with only cutoff values zero and \(U+1\).

Such a set has the form
\[
A_m=\{a+b\leq m\}.
\]

This proves the reduction.

#### Step 3. Ordered averages over the number of extreme counts

Let
\[
N=a+b.
\]

Under the product law,
\[
N\sim\operatorname{Bin}\left(U,\frac{1+E}{3+E}\right).
\]

Conditional on \(N=n\), the quantity \(b-a\) is the sum of \(n\) independent signs with
\[
p=\frac E{1+E},\qquad q=\frac1{1+E}.
\]

Write
\[
u_n=\Pr[S_n\geq d],
\qquad
w_n=\binom Un(1+E)^n2^{U-n}.
\]

For \(n\equiv d\pmod2\), \(n\geq d\), define
\[
A_n=\frac{w_{n-1}u_{n-1}+w_nu_n}{w_{n-1}+w_n}.
\]

Put
\[
s=1+E,\quad K=U-n,\quad h=(n+d)/2,
\]
\[
b_h=\binom nhp^hq^{n-h}.
\]

Elementary conditioning gives
\[
u_n-u_{n-1}=\frac hn b_h,
\]
\[
u_{n+1}-u_n=-q b_h,
\]
\[
u_{n+2}-u_{n+1}
=pq\frac{n+1}{n+1-h}b_h.
\]

Also,
\[
\frac{w_{n-1}}{w_{n-1}+w_n}
=\frac{2n}{(K+1)s+2n},
\]
\[
\frac{w_{n+2}}{w_{n+1}+w_{n+2}}
=\frac{(K-1)s}{(K-1)s+2n+4}.
\]

The exact difference is
\[
\begin{aligned}
A_{n+2}-A_n
=q b_h\Bigg[
&\frac{2hs}{(K+1)s+2n}-1\\
&+p\frac{(K-1)s}{(K-1)s+2n+4}
\frac{n+1}{n+1-h}
\Bigg].
\end{aligned}
\tag{C2}
\]

The factor \(p\) multiplying the second positive term is essential.

Suppose \(d\geq2\). Then \(h\geq(n+2)/2\).

Every positive term in the brackets is nondecreasing in \(s\) and \(h\). Its minimum occurs at \(s=2\), \(h=(n+2)/2\), \(p=1/2\).

At that point the bracket equals
\[
\frac{K-1}{n(K+n+1)}\geq0.
\]

Thus the consecutive paired averages are nondecreasing.

For \(d=1\), \(h=(n+1)/2\). Under the hypothesis \(s\geq4\), the minimum occurs at \(s=4\), \(p=3/4\).

The bracket becomes
\[
\frac{2(n+1)}{2K+n+2}
+\frac{3(K-1)}{2K+n}-1.
\]

Multiplying by \((2K+n)(2K+n+2)\) gives
\[
(n+K-3)(2K+n)+6(K-1).
\]

This is nonnegative because \(K\geq2\) and \(n\geq1\).

If \(U-d\) is odd, the last index is unpaired. Set \(n=U-1\). The condition \(u_U\geq A_n\) is equivalent to
\[
(h-1)s\geq n.
\]

For \(d\geq2\), this follows from \(h-1\geq n/2\) and \(s\geq2\).

For \(d=1\), the unpaired case has even \(U\geq4\), hence \(n\geq3\). Now
\[
(h-1)s=\frac{n-1}{2}s\geq2(n-1)\geq n.
\]

Finally, within each pair,
\[
u_{n-1}\leq A_n\leq u_n.
\]

The initial values below \(d\) are zero. Every prefix average is consequently at most the complete average. In particular,
\[
\Pr[S\mid N\leq m]\leq\Pr[S].
\]

This proves (C1) for all the reduced down-sets. The product optimum follows. ∎

#### Exact checks

My independent script checked the corrected identity (C2), the endpoint inequality, and every prefix inequality in 2,469 parameter cases.

It included \(U=2,\ldots,25\) and eight rational values of \(E\).

It reproduced
\[
T(8,13)=\frac{1363}{6912},
\qquad
T(12,20)=\frac{9173}{110592}.
\]

The claimed optimum is therefore
\[
\boxed{
\frac1{(3+E)^U}
\sum_{\substack{a,b\geq0\\a+b\leq U\\b-a\geq v-U}}
\frac{U!}{a!\,b!\,(U-a-b)!}\,
2^{U-a-b}E^b.
}
\]

**Prior art.** The likelihood-level structure is known from [Xu and Zhao, Lemma 3 and Theorem 1](https://arxiv.org/pdf/2511.10226). The one-bit product optimum is known from the 2023 audit paper. I found no prior result giving this two-bit product law or its range of exactness.

### C.2. Result 2. The two-sided audit

**Verdict: FULLY PROVED.**

Let \(W\) count correct guesses among \(n\) independent fair bits. Let \(g\) be nondecreasing.

Average the likelihood over permutations and simultaneous complementation of every correctness bit.

The resulting per-pattern mass depends only on
\[
r=|2W-n|.
\]

Successive attainable radii differ by two. There are adjacent cube vertices at every pair of successive radii. Therefore
\[
x(r+2)\leq E x(r).
\]

Define
\[
y(r)=E^{r/2}.
\]

The ratio \(x(r)/y(r)\) is nonincreasing.

Let \(m_r\) be the multiplicity of radius \(r\). Normalize the weights \(m_ry(r)\) to a probability distribution \(\nu\).

For increasing \(g\) and decreasing \(x/y\),
\[
\operatorname{Cov}_{\nu}(g,x/y)\leq0.
\]

This follows by expanding the covariance into the finite double sum
\[
\frac12\sum_{r,s}\nu_r\nu_s
(g(r)-g(s))
\left(\frac{x(r)}{y(r)}-\frac{x(s)}{y(s)}\right).
\]

Consequently, the \(y\)-weighted expectation is maximal.

The weights \(y\) are feasible because one bit flip changes the radius by at most two.

For \(v>n/2\), let
\[
B\sim\operatorname{Bin}\left(n,\frac E{1+E}\right).
\]

The maximum is
\[
\boxed{
\Pr[W\geq v\ \text{or}\ W\leq n-v]
=
\frac{\Pr[B\geq v]}
{\Pr[B>n/2]+\tfrac12\Pr[B=n/2]}.
}
\]

The derivation pairs each count \(j>n/2\) with its complement \(n-j\). A central layer is counted once.

For Lean, the fractional exponent can be avoided. Multiplying all weights by a common constant gives the integer-power representation
\[
E^{\lfloor|2W-n|/2\rfloor}.
\]

For \(n=2\), \(E=3\), the optimum probability of an extreme count is \(3/4\).

The largest product-mechanism probability is
\[
(3/4)^2+(1/4)^2=5/8.
\]

This proves a strict product gap for a nontrivial two-sided test.

The assertion about a nonproduct optimum requires the usual nondegeneracy qualifications. For example, \(E=1\) gives the uniform product law.

**Prior art.** I found no exact two-sided one-run formula. The radial weight argument is close to established distance-based optimality and likelihood-ratio-order arguments. The collision risk is medium.

### C.3. Result 3. Exact binomial count of successful users

**Verdict: FULLY PROVED.**

For any per-user set \(T\) of \(b\) successful patterns, let
\[
a=2^k-b,\qquad p_t=\frac{Eb}{a+Eb}.
\]

Average the feasible likelihood over arbitrary permutations of the patterns inside \(T\), arbitrary permutations inside its complement, and user permutations.

These permutations preserve whole-user replacement adjacency.

The resulting per-pattern mass \(x_j\) depends only on the number \(j\) of successful users. DP implies
\[
x_{j+1}\leq E x_j.
\]

The number of patterns at level \(j\) is
\[
\binom Uj b^ja^{U-j}.
\]

The ratio \(x_j/E^j\) is nonincreasing. The covariance argument from C2 shows stochastic domination by the law with weights proportional to
\[
\binom Uj(Eb)^ja^{U-j}.
\]

This is
\[
\boxed{\operatorname{Bin}(U,p_t).}
\]

The independent per-user threshold mechanism attains every tail simultaneously.

A second proof follows immediately from the posterior conditioning in Proposition 5.1 of [Steinke et al.](https://arxiv.org/pdf/2305.08846). Condition on the output and preceding users. Sum the whole-user likelihood inequalities over successful and unsuccessful states. The resulting conditional success probability is at most \(p_t\). Apply the same induction over users.

**Prior-art verdict: FOLLOWS EASILY.** The application to partial user success is useful. The mathematical ingredients are established.

### C.4. Result 4. Exponential rate

**Verdict: FULLY PROVED.**

Write \(\mathcal T\) for the finite collection of threshold laws. Define
\[
M_t(\theta)=\mathbb E_t e^{\theta C},
\qquad
\Lambda(\theta)=\max_{t\in\mathcal T}\log M_t(\theta),
\]
\[
\mu_*=\max_t\mathbb E_t C.
\]

Let \(V_U\) be the exact tail optimum and \(R_U\) the recursion bound at threshold \(\lceil Ux\rceil\).

For \(\mu_*<x<k\),
\[
\boxed{
\lim_{U\to\infty}\frac1U\log V_U
=
\lim_{U\to\infty}\frac1U\log R_U
=
\inf_{\theta\geq0}
\{\Lambda(\theta)-\theta x\}.
}
\tag{C3}
\]

Here \(x=ck\) in the note's notation.

#### Upper bound

The recursion can be represented by a sequential choice of a threshold law. The choice may depend on the previous counts.

At every step,
\[
\mathbb E[e^{\theta C_i}\mid\text{past}]
\leq e^{\Lambda(\theta)}.
\]

Induction gives
\[
R_U\leq \exp\{U\Lambda(\theta)-\theta\lceil Ux\rceil\}.
\]

The same upper bound holds for \(V_U\).

#### Lower bound and the two-threshold assertion

The convex function
\[
\Lambda(\theta)-\theta x
\]
has a finite minimizer \(\theta_*>0\). Its right derivative at zero is \(\mu_*-x<0\). Its asymptotic slope is \(k-x>0\).

At a minimizer,
\[
x\in\operatorname{conv}
\left\{
(\log M_t)'(\theta_*):
\log M_t(\theta_*)=\Lambda(\theta_*)
\right\}.
\]

This is a convex hull in one dimension. Choose at most two active thresholds \(t_1,t_2\) and a number \(\alpha\in[0,1]\) whose derivative average equals \(x\).

One can now use a single independent user channel that privately selects \(t_1\) with probability \(\alpha\) and \(t_2\) otherwise.

Its count law has moment generating function
\[
M(\theta)=\alpha M_{t_1}(\theta)+(1-\alpha)M_{t_2}(\theta).
\]

At \(\theta_*\), both active moment generating functions have the same value. Hence
\[
\log M(\theta_*)=\Lambda(\theta_*),
\qquad
(\log M)'(\theta_*)=x.
\]

Independent uses of this channel are feasible under whole-user DP.

For completeness, tilt this common law by \(\theta_*\):
\[
Q(j)=\frac{e^{\theta_*j}P(j)}{M(\theta_*)}.
\]

The tilted law has mean \(x\) and strictly positive variance.

For any fixed \(c>0\), the central limit theorem gives a positive limiting probability under \(Q^{\otimes U}\) for
\[
\lceil Ux\rceil\leq W\leq Ux+c\sqrt U.
\]

Changing measure on that interval yields the lower bound
\[
\Pr_P[W\geq\lceil Ux\rceil]
\geq
e^{U\log M(\theta_*)-\theta_*(Ux+c\sqrt U)}
\Pr_Q[\lceil Ux\rceil\leq W\leq Ux+c\sqrt U].
\]

Divide the logarithm by \(U\) and take the limit. This proves the reverse inequality in (C3).

A deterministic allocation using \(\lfloor\alpha U\rfloor\) users of the first type and the remaining users of the second type gives the same rate. The tilted independent counts remain bounded. Their total mean differs from \(Ux\) by \(O(1)\), and their variance grows linearly. The same interval argument applies.

For \(x<\mu_*\), the best-mean product law gives probability tending to one. For \(x=\mu_*\), it gives a positive limiting probability. The exponential rate is zero in both cases.

At \(x=k\), both optima equal the all-correct product probability.

#### Fixed normal-scale threshold

The note also claims that, for a unique maximizing threshold law,
\[
v_U=U\mu_*+z\sqrt U
\]
gives the same limiting tail for the recursion, the exact optimum and the best-mean product.

There is a short coupling proof.

Let \(Y_i\) be independent draws from the best-mean law \(t_*\).

For an arbitrary adaptive recursion policy, let \(X_i\) be the selected count at step \(i\).

Couple the draws so that \(X_i=Y_i\) whenever the policy selects \(t_*\). At other steps use a fresh independent draw for \(X_i\).

For every competing law \(t\),
\[
\left.\frac{d}{d\theta}
\mathbb E e^{\theta(X_t-Y)}
\right|_{\theta=0}
=\mu_t-\mu_*<0.
\]

There are finitely many competing laws. One common \(\theta>0\) therefore satisfies
\[
\mathbb E e^{\theta(X_t-Y)}\leq1
\]
for every law, with equality for the coupled best law.

Conditional iteration gives
\[
\mathbb E\exp\left(\theta\sum_i(X_i-Y_i)\right)\leq1.
\]

Thus, uniformly over all adaptive policies,
\[
\Pr\left[\sum_iX_i\geq v_U\right]
\leq
\Pr\left[\sum_iY_i\geq v_U-U^{1/4}\right]
+e^{-\theta U^{1/4}}.
\]

The independent-product lower bound uses the same sum of \(Y_i\) at threshold \(v_U\).

The central limit theorem squeezes all three quantities to
\[
\Pr[G\geq z],
\qquad
G\sim N(0,\operatorname{Var}_{t_*}C).
\]

For finite \(z\), this probability is positive. The ratio of the recursion to the exact optimum tends to one.

This closes the proof sketch without a heat-equation argument.

#### Limits on the additional numerical claims

The assertion of a specific limiting constant near \(1.02\) to \(1.03\) in the large-deviation regime is **ONLY NUMERIC**.

Equality of exponential rates does not establish the existence or value of a limiting ratio.

The assertion concerning strict improvement from adaptive variance selection in every tied-mean case also needs qualifications. Identical maximizing distributions cannot produce such an improvement.

#### Prior art

The 1993 article [Extremal large deviations in controlled i.i.d. processes with applications to hypothesis testing](https://doi.org/10.2307/1427796) studies the same general control problem. Its abstract explicitly discusses history-dependent sampling and stationary policies attaining extremal rates.

I read its bibliographic page and abstract. I could not retrieve the complete paper text.

I also read Theorem 3.4 and its assumptions in [Strategy-Driven Limit Theorems Associated Bandit Problems](https://arxiv.org/pdf/2204.04442). It gives a related large-deviation principle under an additional moment-generating-function ordering condition.

The audit-specific sandwich between the exact private-channel optimization and the adaptive recursion is a useful consequence. The general controlled large-deviation principle has substantial prior art.

## D. Overlapping privacy units

### D.1. Result 1. Critical hospital budget for the mean

**Verdict: FULLY PROVED.**

Let \(n=Ls\). Assume \(a>1\).

Let \(\mu\) be the unique solution of
\[
a\sum_p(|p|-\mu)_+
=\sum_p(\mu-|p|)_+.
\tag{D1}
\]

The left-hand side decreases continuously with \(\mu\). The right-hand side increases continuously. Their difference is positive at \(n/2\) and negative at \(n\).

Thus
\[
n/2<\mu<n.
\]

Put
\[
S=\sum_p(\mu-|p|)_+.
\]

For every vector \(x\),
\[
\begin{aligned}
\sum_p(|p|-\mu)x(p)
={}&\sum_{\substack{|p|>\mu\\|q|<\mu}}
\frac{(|p|-\mu)(\mu-|q|)}{S}\\
&\qquad\qquad\cdot(x(p)-a x(q)).
\end{aligned}
\tag{D2}
\]

To verify (D2), collect coefficients. The coefficient of a high pattern \(p\) is \(|p|-\mu\). Equation (D1) gives the required coefficient for a low pattern \(q\). Tie patterns have coefficient zero.

Every multiplier on a high-low pair is strictly positive.

Apply (D2) to each user with the remaining users fixed. Sum the resulting inequalities. The user-only maximum is at most \(K\mu\).

Equality holds exactly when
\[
x(p,z)=a x(q,z)
\tag{D3}
\]
for every user, every configuration \(z\) of the other users, and every high-low pair \(p,q\).

#### Sufficiency

Define
\[
g(j)=
\begin{cases}
1,&j<\mu,\\
\sqrt a,&j=\mu,\\
a,&j>\mu.
\end{cases}
\]

The product weights
\[
x(p)=\prod_{u=1}^K g(|p_u|)
\]
satisfy every user constraint and attain \(K\mu\).

A hospital replacement changes each factor by at most \(a\).

When \(s=1\) and \(\mu\) is an integer, one hospital replacement changes each user's count by at most one. A strict low-to-high jump is then impossible. Each factor changes by at most \(\sqrt a\).

This proves sufficiency of \(b\geq a^K\), or \(b\geq a^{K/2}\) in the tie case.

#### Necessity outside the tie case

Choose a hospital \(j\). Set
\[
c=\min\{\lceil\mu\rceil-1,n-s\}.
\]

When \(\mu\) is nonintegral or \(s\geq2\),
\[
c<\mu<c+s.
\]

Choose \(c\) correct bits outside hospital \(j\) for every user. Make all the bits inside that hospital initially incorrect.

Changing them all to correct takes every user from a strict low state to a strict high state.

Equation (D3), applied successively to the users, forces the ratio \(a^K\) between the two configurations.

These configurations are hospital neighbours. Hence \(b\geq a^K\).

#### Necessity in the tie case

Suppose \(s=1\) and \(\mu=m\) is an integer.

Choose a state of \(m\) correct bits per user. Choose two hospitals \(j,j'\) such that \(j\) is correct and \(j'\) is incorrect for every user.

Removing the correct bit at \(j\) gives all users count \(m-1\). Adding the correct bit at \(j'\) gives all users count \(m+1\).

Equation (D3) forces the overall ratio \(a^K\) between these two configurations.

The intermediate configuration of count \(m\) connects them through two hospital replacements. Therefore
\[
a^K\leq b^2.
\]

This proves necessity of \(b\geq a^{K/2}\).

The feasible normalized likelihood polytope is compact. Failure to attain the user-only optimum implies a strict decrease.

Therefore
\[
\boxed{
\max_{\rm both}\mathbb EW=K\mu
\iff
\begin{cases}
b\geq a^{K/2},& s=1,\ \mu\in\mathbb Z,\\
b\geq a^K,&\text{otherwise}.
\end{cases}
}
\]

#### Unequal user budgets

The extension in the note is correct.

Let \(J\) be the users with an integer tie and one bit per cell. Let \(I\) be all other users.

For users in \(I\), equation (D3) forces the strict high-state weight to be \(a_u\) times the low-state weight, independently of the other users.

Restrict the configurations of those users to strict high and low states. Factor their contributions out of \(x\). The remaining factor depends only on the states of users in \(J\).

Use the preceding two-hospital chain for the users in \(J\).

For the first hospital comparison, arrange all users in \(I\) to make a strict low-to-high transition at the first hospital. This is possible independently for each user. Its forced contribution is
\[
A_I=\prod_{u\in I}a_u.
\]

For the second hospital comparison, independently arrange the same strict transition at the second hospital. Its contribution is again \(A_I\).

The residual factor for the tied users changes by a total ratio
\[
A_J=\prod_{u\in J}a_u.
\]

Multiplication of the two hospital inequalities gives
\[
b^2\geq A_I^2 A_J.
\]

The product witness using \(\sqrt{a_u}\) at each tied count attains this threshold.

Consequently, the exact critical budget is
\[
\boxed{
b_*=\prod_{u\in I}a_u
\prod_{u\in J}\sqrt{a_u}.
}
\]

For \(n=3\), equation (D1) gives \(\mu=2\) exactly when \(a=5\). Thus the \(2\times3\) mean at \(a=b=5\) is exactly four.

#### Qualification concerning the nongrid example

The note's supplementary nongrid example describes one hospital block and other singleton blocks. The checked `t8.py` experiment imposes only the single hospital block.

If the other singleton blocks also receive the common budget \(b=1\), every individual bit has a zero-privacy-loss constraint. The pattern law must then be uniform. The maximum mean is three, whereas the user-only mean is four.

The stated critical value one applies to the experiment with only the single added block.

This qualification leaves the rectangular-grid theorem intact.

**Prior art.** The one-user extremum is closely related to the density-ratio optimization in [Delbaen, July 2013](https://arxiv.org/pdf/1307.5881). The replacement adjacency is covered by Definition 2.1 of [Ganesh et al., March 2025](https://arxiv.org/pdf/2503.03622). I found no existing theorem giving the critical exponent \(K/2\) at the integer tie.

### D.2. Result 2. Extreme tails and graph distance

**Verdict: FULLY PROVED** for connected XOR-invariant weighted neighbour graphs.

Let \(d(p,q)\) be the shortest-path distance using the privacy parameters \(\varepsilon\) as edge lengths.

For any feasible \(x\),
\[
x(p)\geq e^{-d(p,\mathbf1)}x(\mathbf1).
\]

Sum over \(p\) and normalize. This gives
\[
\Pr[\text{all correct}]
\leq
\frac1{\sum_p e^{-d(p,\mathbf1)}}.
\]

The vector
\[
x(p)=e^{-d(p,\mathbf1)}
\]
is feasible by the triangle inequality. It attains the bound.

Similarly,
\[
x(p)\leq e^{d(p,\mathbf0)}x(\mathbf0),
\]
and equality is attained by the positive exponential of this distance.

Thus
\[
\boxed{
V_{\rm all}=\frac1{\sum_p e^{-d(p,\mathbf1)}},
\qquad
V_{\rm some}=1-\frac1{\sum_p e^{d(p,\mathbf0)}}.
}
\tag{D4}
\]

XOR invariance makes the two distance multisets identical.

If a new constraint is implied by the old ones, the feasible set is unchanged.

If a new constraint has cost strictly below the existing shortest-path distance between its endpoints, that distance becomes strictly smaller. XOR translation gives a strictly smaller distance from the chosen reference vertex. All other distances weakly decrease.

Both optima in (D4) therefore decrease strictly.

The correct multiplier on the inequality
\[
x(\mathbf1)-e^{d(p,\mathbf1)}x(p)\leq0
\]
is
\[
\frac{e^{-d(p,\mathbf1)}}{\sum_q e^{-d(q,\mathbf1)}}.
\]

The same multiplier \(1/Z\) for every unscaled inequality, as stated in the note, does not give the required coefficient identity.

The connectedness condition matters to the general statement. For example, if some bits remain entirely unconstrained, the at-least-one-correct probability can remain one after adding another nonimplied constraint.

#### Two users and \(L\) hospitals

Let \(Q=2^s\). Under \(a\leq b\leq a^2\), the shell sizes are
\[
R=2(Q^L-1),
\]
\[
C=L(Q-1)^2,
\]
\[
M=Q^{2L}-1-R-C.
\]

A nonempty pattern confined to one row has cost \(a\). A pattern requiring both rows but confined to one column has cost \(b\). Every remaining pattern costs \(a^2\).

The formulas are
\[
\boxed{
V_{\rm all}=\frac1{1+R/a+C/b+M/a^2},
}
\]
\[
\boxed{
V_{\rm some}=1-\frac1{1+Ra+Cb+Ma^2}.
}
\]

#### General equal-budget grid

For one bit per cell, the distance in units of \(\log a\) equals the minimum number of rows and columns covering the support of the difference pattern.

Any allowed chain supplies such a cover. Conversely, a cover supplies a chain by correcting the cells assigned to each selected row or column.

By the bipartite matching theorem this is the term rank.

If \(N_j\) counts the matrices of term rank \(j\), then
\[
V_{\rm all}=\frac1{\sum_j N_j a^{-j}},
\qquad
V_{\rm some}=1-\frac1{\sum_j N_j a^j}.
\]

I independently enumerated all supports by an exact recursive minimum-cover calculation.

| Grid | Term-rank counts in increasing order |
|---|---|
| \(3\times3\) | \(1,33,231,247\) |
| \(3\times4\) | \(1,61,909,3125\) |
| \(4\times4\) | \(1,104,2912,24696,37823\) |

Every count agrees with the note.

For \(s>1\), each support receives multiplicity \((2^s-1)^{|\mathrm{support}|}\). The unweighted binary matrix counts alone apply to \(s=1\).

#### Three-budget box

Assume
\[
1\leq a\leq b\leq c\leq a^2.
\]

The exact shell counts on the \(2\times2\times2\) box are:

| Cheapest replacement | Number of nonempty patterns |
|---|---:|
| One patient face | \(30\) |
| One hospital face | \(18\) |
| One annotator face | \(14\) |
| Two patient faces | \(193\) |

For the first class, each of the two faces has fifteen nonempty subsets.

For each hospital face, six of its fifteen nonempty subsets lie in a patient face. Nine remain. There are two hospital faces.

For each annotator face, view it as a \(2\times2\) grid. Eight nonempty subsets lie in a single row or column. Seven remain. There are two annotator faces.

The final count is \(255-30-18-14=193\).

My independent enumeration reproduced all four counts.

Hence
\[
\boxed{
V_{\rm all}
=\frac1{1+30/a+18/b+14/c+193/a^2},
}
\]
\[
\boxed{
V_{\rm some}
=1-\frac1{1+30a+18b+14c+193a^2}.
}
\]

**Prior art.** The equal-budget all-correct distance formula is known. Theorems 3 and 4 of [Alvim et al., September 2011](https://arxiv.org/pdf/1109.6761) give the optimal exact-reconstruction mechanism for suitable symmetric graphs.

The unequal-budget version follows by replacing the graph distance times a common privacy parameter by weighted shortest-path distance. Reversing the distance inequalities gives the other extreme tail.

[DPolicy, May 2025](https://arxiv.org/pdf/2505.06747), Theorem 5.1, already discusses redundancy of privacy rules under an ordering of units and budgets. It addresses implication of guarantees. I found no prior statement of the two extreme tests detecting every nonimplied guarantee on a connected XOR-invariant graph.

### D.3. Result 3. When a hospital guarantee changes a two-user tail

**Verdict: FULLY PROVED.**

Assume
\[
1\leq v\leq2L,\qquad a>1,\qquad a\leq b<a^2.
\]

Let \(t_0=\lceil v/2\rceil\).

The second guarantee leaves the optimum unchanged exactly when some optimal two-user threshold is different from \(t_0\).

The following proof supplies the missing uniqueness argument.

#### Sufficiency

The threshold-level function \(\phi_t\) has values zero, one and two.

A hospital replacement changes each user's count by at most one.

For a change from level zero to level two, both users must cross the threshold. The counts must therefore change from
\[
(t-1,t-1)\quad\text{to}\quad(t,t).
\]

The event boundary requires
\[
2t-2<v\leq2t.
\]

Equivalently, \(t=t_0\).

Every other threshold has hospital-edge level difference at most one. Its likelihood ratio is at most \(a\leq b\).

An optimal threshold different from \(t_0\) therefore attains the user-only optimum under both guarantees.

#### Necessity

Let \(\lambda\) be the user-only optimum.

Use individual correctness patterns as the row and column indices. Let \(s_{ij}\) be the success indicator.

At \(a>1\), every extreme normalized user-only likelihood has integer levels after rescaling. This follows from a connected spanning tree of tight inequalities. Each tight edge changes the exponent by one. The graph has diameter two.

For a level function \(\phi\), let \(R,C\) be its sets of rows and columns containing level-two cells.

For fixed \(R,C\), the objective
\[
F(\phi)=\sum_{i,j}(s_{ij}-\lambda)a^{\phi_{ij}}
\]
is maximized uniquely by assigning:

* Level two to successful cells in \(R\times C\).
* Level zero to unsuccessful cells in \(R^c\times C^c\).
* Level one to all remaining cells.

Uniqueness follows because \(0<\lambda<1\).

Write \(F(R,C)\) for this optimized value.

The contribution of a successful cell is a constant plus
\[
a(a-1)(1-\lambda)\mathbf1_R(i)\mathbf1_C(j).
\]

The contribution of an unsuccessful cell is a constant minus
\[
(a-1)\lambda\bigl(\mathbf1_R(i)\lor\mathbf1_C(j)\bigr).
\]

Both expressions are supermodular in the pair of sets.

Consequently,
\[
\begin{aligned}
&F(R\cup R',C\cup C')
+F(R\cap R',C\cap C')\\
&\qquad\geq F(R,C)+F(R',C').
\end{aligned}
\tag{D5}
\]

Every feasible level function has \(F\leq0\). An optimal pair has \(F=0\).

Equation (D5) implies that the componentwise union and intersection of two optimal pairs are optimal.

There are finitely many pairs. Thus there is a greatest optimal pair and a least optimal pair.

Transposition preserves the objective. Both greatest and least optimal pairs are therefore symmetric.

For a fixed column set \(C\), the gain from including row \(i\) is
\[
(a-1)\left[
a(1-\lambda)\#\{j\in C:s_{ij}=1\}
-\lambda\#\{j\notin C:s_{ij}=0\}
\right].
\tag{D6}
\]

This gain is nondecreasing in the number of correct bits of row \(i\).

In the greatest optimal pair, the row set contains exactly the rows with nonnegative gain. A zero-gain row can be added while preserving optimality.

In the least optimal pair, the row set contains exactly the rows with strictly positive gain. A zero-gain row can be removed while preserving optimality.

Hence both extreme optimal pairs consist of upper intervals of correctness counts. They include whole count classes. Symmetry makes the two thresholds equal within each pair.

Suppose \(t_0\) is the only optimal common threshold.

Then both the greatest and least optimal pairs equal the threshold pair at \(t_0\). Every optimal pair lies between them. Consequently every optimal pair is that same pair.

The pointwise assignment for fixed sets is unique. Every extreme optimal normalized likelihood is therefore the normalized \(\phi_{t_0}\) likelihood.

Every optimal likelihood is a convex combination of extreme optimal likelihoods. It follows that the user-only optimum has a unique normalized likelihood.

Finally, choose both users with the same \(t_0-1\) correct hospital positions. Change one additional common hospital position to correct for both users.

This is a hospital edge from level zero to level two. The required ratio is \(a^2>b\).

The unique user-only optimizer violates the hospital guarantee. Compactness gives a strict decrease. ∎

This proof handles ties directly. It also avoids a separate argument about averaging a nonsymmetric optimizer to an extreme ray.

**Prior art.** The integer-level reduction is known. I found no earlier criterion connecting the entire optimal threshold set to redundancy of the second privacy relation.

### D.4. Result 4. A maximum over cycles

**Verdict: FULLY PROVED.**

Normalize likelihoods by \(\sum_px_p=1\).

Let \(y\) be an optimal dual solution for the first graph. Let \(T\) contain the directed inequalities assigned positive multipliers.

Complementary slackness implies that a feasible \(x\) is optimal exactly when
\[
x_p=e^{\varepsilon_1}x_q
\quad\text{for all }(p,q)\in T.
\]

For this equivalence, any optimal dual solution suffices.

The graph is connected. Every normalized feasible likelihood is strictly positive.

Set \(f_p=\log x_p\).

The question becomes feasibility of the difference constraints
\[
f_p-f_q\leq\varepsilon_1
\quad((p,q)\in G_1),
\]
\[
f_q-f_p\leq-\varepsilon_1
\quad((p,q)\in T),
\]
\[
f_p-f_q\leq\varepsilon_2
\quad((p,q)\in G_2).
\]

Adding a constant to all \(f_p\) restores the desired normalization after exponentiation.

Construct the standard directed constraint graph. A constraint \(f_v-f_u\leq c\) gives the arc \(u\to v\) of length \(c\).

A feasible potential implies that every directed cycle has nonnegative length, by summation.

Conversely, if there is no negative cycle, add a source with zero-length arcs to every vertex. Shortest-path distances give a feasible potential.

For a cycle containing \(n_1\) original first-graph arcs, \(n_T\) reversed tight arcs, and \(n_2\) second-graph arcs, its length is
\[
(n_1-n_T)\varepsilon_1+n_2\varepsilon_2.
\]

Cycles with \(n_2=0\) already satisfy the inequality.

For \(n_2>0\), the condition is
\[
\frac{\varepsilon_2}{\varepsilon_1}
\geq\frac{n_T-n_1}{n_2}.
\]

Therefore
\[
\boxed{
\beta_*=
\max\left\{0,\max_{C:n_2(C)>0}
\frac{n_T(C)-n_1(C)}{n_2(C)}
\right\}.
}
\]

A closed walk decomposes into simple cycles. The cycles containing second-graph arcs contribute a weighted average of their ratios. Cycles without those arcs cannot improve the maximum.

It is enough to maximize over finitely many simple cycles. The critical ratio is rational.

The argument also shows that different optimal dual solutions yield the same critical value, although their positive supports can differ.

**Prior-art verdict: FOLLOWS EASILY.**

The reduction uses LP complementary slackness, logarithmic potentials, and the established minimum cost-to-time ratio cycle problem.

[Hartmann and Orlin, 1993](https://cseweb.ucsd.edu/classes/fa23/cse248-a/papers/retiming/CostToTimeRatio.pdf), page 2, give the relevant potential LP for the cycle-ratio problem.

Assign first-graph arc costs \(1\), reversed tight arc costs \(-1\), and second-graph transit times \(1\). The sign change converts their minimum ratio into the displayed maximum.

I found no earlier application to the redundancy of an audit guarantee for a specified score.

## D.5. Results 5 and 6. Independent symbolic verification method

I verified these results through a second finite reduction. It does not depend on the supplied multiplier files.

The two graphs have diameter two.

Average the likelihood over every coordinate symmetry preserving the relevant score and budgets. This gives 13 orbits on the \(2\times3\) grid and 22 orbits on the box.

Let orbit \(i\) have multiplicity \(m_i\) and score \(h_i\).

Scale a feasible likelihood so that its minimum is one. All its entries then lie in \([1,a^2]\).

Let \(\lambda\) be the maximum normalized score.

At a maximizer, raising a coordinate with \(h_i>\lambda\) from below \(a\) to \(a\) preserves feasibility. All other coordinates are at least one.

Likewise, lowering a coordinate with \(h_i<\lambda\) from above \(a\) to \(a\) preserves feasibility. All other coordinates are at most \(a^2\).

For coordinates with zero objective coefficient, choose the middle level whenever needed.

Write a low coordinate as
\[
x_i=a-(a-1)l_i
\]
and a high coordinate as
\[
x_j=a+a(a-1)u_j,
\]
where \(0\leq l_i,u_j\leq1\).

For a neighbouring high-low pair, the DP inequality is equivalent to
\[
l_i+u_j\leq1.
\]

These are the fractional independent-set constraints of a bipartite graph.

A direct rounding proof suffices. Choose a common uniform \(\theta\in[0,1]\). Include a low vertex if \(l_i\geq\theta\). Include a high vertex if \(u_j>1-\theta\).

No neighbouring pair can both be included. The expectation of each rounded indicator is its original coordinate.

Therefore an optimal integral choice exists. The possible weights are \(1,a,a^2\).

For a tail, the low and high classes are given by failure and success. For the mean, enumerate the possible integer parts of \(\lambda\).

For each split, enumerate subsets of the smaller class. Include all nonconflicting vertices of the opposite class. Retain maximal independent sets.

The normalized score of each candidate is a ratio of quadratic polynomials.

For two candidates \(P/Q\) and \(R/S\), comparison reduces to the sign of
\[
PS-RQ.
\]

My script constructs these polynomials from the pattern orbits and adjacency relation. It checks their signs with exact rational arithmetic and real-root isolation.

The candidate counts after removing duplicate score polynomials were:

| Graph | Mean | Tail candidates, in increasing threshold order |
|---|---:|---|
| \(2\times3\) | 13 | \(2,3,10,10,3,2\) |
| \(2\times2\times2\) | 18 | \(2,3,7,10,10,7,3,2\) |

The asserted winners dominated every candidate in every claimed interval.

This is an independent finite proof of the formulas below.

### D.6. Result 5. Exact \(2\times3\) formulas

**Verdict: FULLY PROVED.**

For \(a=b\geq1\), the mean is
\[
\boxed{
\max\mathbb EW=
\begin{cases}
\dfrac{12(3a^2+11a+2)}{7a^2+41a+16},
&1\leq a\leq5,\\[3mm]
\dfrac{6(a^2+12a+19)}{a^2+17a+46},
&a\geq5.
\end{cases}
}
\]

The two expressions agree at \(a=5\), with value four.

At \(a=3\), the value is \(372/101\).

| \(v\) | Exact maximum of \(\Pr[W\geq v]\) |
|---:|---|
| 1 | \(\dfrac{46a^2+17a}{46a^2+17a+1}\) |
| 2 | \(\dfrac{16a^2+41a}{16a^2+41a+7}\) |
| 3 | \(\dfrac{a^2+41a}{a^2+41a+22}\) |
| 4 | \(\dfrac{22a^2}{22a^2+41a+1}\) |
| 5 | \(\dfrac{7a^2}{7a^2+41a+16}\) |
| 6 | \(\dfrac{a^2}{a^2+17a+46}\) |

The six tail formulas each hold over the entire interval \(a\geq1\).

The extra multiplier breakpoint at \(37/5\) in the supplied certificate for \(v=3\) does not create an additional regime of the optimum.

**Prior-art verdict: NOT FOUND** for the seven formulas together. The two extreme tails have the distance-based predecessors discussed in D2.

### D.7. Result 6. Exact \(2\times2\times2\) formulas

**Verdict: FULLY PROVED.**

All three budgets are equal to \(a\geq1\).

| \(v\) | Exact maximum of \(\Pr[W\geq v]\) |
|---:|---|
| 1 | \(1-\dfrac1{193a^2+62a+1}\) |
| 2 | \(1-\dfrac9{77a^2+170a+9}\) |
| 3 | \(1-\dfrac{37}{13a^2+206a+37}\) |
| 4 | \(1-\dfrac{93}{a^2+162a+93}\) |
| 5 | \(\dfrac{93a^2}{93a^2+162a+1}\) |
| 6 | \(\dfrac{37a^2}{37a^2+206a+13}\) |
| 7 | \(\dfrac{9a^2}{9a^2+170a+77}\) |
| 8 | \(\dfrac{a^2}{a^2+62a+193}\) |

The exact mean has five regimes.

Define the breakpoints as follows.

| Breakpoint | Exact definition | Approximate value |
|---|---|---:|
| \(r_1\) | Root in \((3,4)\) of \(20a^3-131a^2+334a-479\) | 3.819353146 |
| \(r_2\) | Root in \((4,5)\) of \(2a^3-145a^2+816a-929\) | 4.469774537 |
| \(r_3\) | Root in \((13,14)\) of \(2a^3-53a^2+472a-1701\) | 13.95696802 |
| \(r_4\) | \(7+2\sqrt{73}\) | 24.08800749 |

Then
\[
\boxed{
\max\mathbb EW=
\begin{cases}
\dfrac{8(49a^2+77a+2)}{69a^2+174a+13},
&1\leq a\leq r_1,\\[3mm]
\dfrac{8(a^2+66a+61)}{a^2+98a+157},
&r_1\leq a\leq r_2,\\[3mm]
\dfrac{8(11a^2+93a+24)}{13a^2+166a+77},
&r_2\leq a\leq r_3,\\[3mm]
\dfrac{8(a^2+46a+81)}{(a+3)(a+63)},
&r_3\leq a\leq r_4,\\[3mm]
\dfrac{8(a^2+43a+84)}{a^2+62a+193},
&a\geq r_4.
\end{cases}
}
\]

I checked equality of the consecutive rational functions at each algebraic breakpoint.

At \(a=3\), the exact values include
\[
\max\mathbb EW=\frac{1348}{289},
\qquad
\max\Pr[W=8]=\frac9{388}.
\]

**Prior-art verdict: NOT FOUND.**

The multi-attribution model has a direct predecessor in [Ganesh et al.](https://arxiv.org/pdf/2503.03622). The exact finite optimization for the three families of crossing constraints was absent from the sources I checked.

## E. Ranking of the next three Lean targets

The ranking weighs relevance to user-level or multi-unit language-model training, collision risk, and expected proof length.

| Rank | Target | Auditing importance | Collision risk | Estimated additional Lean proof length |
|---:|---|---|---|---:|
| 1 | **B2. Approximate-DP successful-user count, including the three exact families** | Very high | Low | 400 to 700 lines |
| 2 | **D1. Critical hospital budget for the mean, including the integer tie** | High | Low | 400 to 650 lines |
| 3 | **A1. Counterexamples and validity at ordinary ternary significance levels** | High for the auditing literature | Medium | 150 to 350 lines for the two-bit counterexample and the sufficient condition |

These are estimates from the existing declarations and proof structure. I did not run a Lean build.

**Rank 1.** B2 provides a calibrated approximate-DP audit for several canaries per user. Approximate DP is directly relevant to training with Gaussian noise. The statistic accommodates partial recovery. The proof reuses the existing binomial Stein solution.

The finite test-function inequality is the main new ingredient. The exact special cases avoid formalizing general LP duality.

**Rank 2.** D1 answers a structural question about simultaneous guarantees. It applies to arbitrary grid sizes. The \(K/2\) exponent is a distinct mathematical phenomenon. The proof uses finite summation, equality in nonnegative sums, and explicit witnesses.

**Rank 3.** A1 concerns a widely used audit theorem. The formal statement must preserve the distinction between the full paper and the conference algorithm. The small-tail theorem gives a precise practical qualification. The existing exact record-level result supplies most of the mathematics.

C1 is the strongest remaining pure-DP target. Its collision risk is low. Its longer proof and restriction to two bits per user place it immediately after these three. The down-set reduction and the corrected sign calculation are the main formalization costs.

## F. Reading and verification record

### Local material read

I read all three research notes.

I read Section 5 of the background document. I checked the earlier referee report's reduction, two-user threshold argument, structural prior art, overlapping-unit discussion, and related literature sections.

I inspected the relevant theorem statements and proof passages in `OneRun.lean`, `UserLevel.lean`, `TwoUsersExact.lean`, and `OverlappingUnits.lean`. I checked the declaration inventory for the example, independent-product and recursion files.

I read the supplied approximate-DP scripts for the counterexample, numerical scan, transport slope, symbolic certificates, extra first-line certificate and final formulas. I inspected the supplied breakpoint output.

I read the many-user criterion and paired-average scripts. I read the grid symbolic verification procedure, the unequal-budget experiment, and the relevant certificate output.

I did not execute the supplied research scripts or load their serialized LP bases. I did not read every auxiliary experiment file.

### Independent computations performed

All my new files are inside `scratch/night6/codex_s6_audit/`.

| Script | Verification |
|---|---|
| `check.py` | All 128 event inequalities for the two-bit mechanism. Exact event supremum on all 384 ordered edges for the fixed-count conference counterexample |
| `slope.py` | Separate crossing-only and full derivative LPs. Exact rational primal-dual verification through \(k=7\) |
| `pieces.py` | Independent symbolic primal and dual certificates for every middle-tail segment at \(U=k=2\) |
| `grid.py` | Independent orbit enumeration, maximal independent sets, polynomial comparisons and algebraic breakpoints for both equal-budget grids |
| `sums.py` | Exact many-user identities, 2,469 product-optimality checks, binomial slope comparisons, box counts and term-rank counts |

The initial `uv` invocation encountered a cache write restriction. The escalation request failed. I used an existing Python environment containing NumPy, SciPy and SymPy, with bytecode writing disabled.

I did not run `lake build`. I did not modify project files outside the authorized directory. I did not save downloaded papers or other external files.

### External papers read through relevant sections

The following table distinguishes inspected statements from complete-paper reading.

| Source | Material inspected |
|---|---|
| [2305.08846v1](https://arxiv.org/abs/2305.08846) | Version history, adjacency definition, pure-DP argument, approximate-DP statements, failure-event construction, Proposition 5.7 proof, optimization for Theorem 5.2, Corollary 5.8 and Appendix D |
| [NeurIPS 2023 main paper](https://proceedings.neurips.cc/paper_files/paper/2023/file/9a6f6e0d6781d1cb8689192408946d73-Paper-Conference.pdf) | Algorithm 1, fixed guess counts, adjacency footnote, Theorem 3.1 and proof discussion |
| [NeurIPS 2023 supplement](https://proceedings.neurips.cc/paper_files/paper/2023/file/9a6f6e0d6781d1cb8689192408946d73-Supplemental-Conference.pdf) | Theorem 5.2, Corollary 5.4, Proposition 5.7 and the convolution argument |
| [2410.22235](https://arxiv.org/pdf/2410.22235) | Guessing-game formulation, Theorems 9, 10 and 13, and proof discussion |
| [2501.17750](https://arxiv.org/pdf/2501.17750) | Introductory transmission framework and relevant discussions of one-run limitations |
| [2509.08704v2](https://arxiv.org/html/2509.08704v2) | Theorems 1 and 2, independent-channel construction, Appendix C.3 assumption and counterexample |
| [2503.07199v4](https://arxiv.org/html/2503.07199v4) | Updated scope, introduction, pure-DP restriction and relevant discussion |
| [2606.12733](https://arxiv.org/pdf/2606.12733) | Abstract, principal Gaussian approximation and confidence statements, relevant audit discussion |
| [2606.10481](https://arxiv.org/pdf/2606.10481) | Abstract and targeted auditing and theorem searches |
| [2612.15603](https://arxiv.org/pdf/2612.15603) | Abstract and explicit discussion of the scope of one-run auditing |
| [2606.09161](https://arxiv.org/pdf/2606.09161) | Abstract, perturbation theorem, small-input classification scope |
| [1109.6761](https://arxiv.org/pdf/1109.6761) | Symmetry assumptions and Theorems 3 and 4 |
| [1307.5881](https://arxiv.org/pdf/1307.5881) | Theorems 3 through 5, including the atomless-space assumption |
| [2511.10226](https://arxiv.org/pdf/2511.10226) | Tight spanning trees, Lemma 3, extreme posterior levels and relevant proof passages |
| [2503.03622](https://arxiv.org/pdf/2503.03622) | Hypergraph formulation and Definition 2.1 |
| [2505.06747](https://arxiv.org/pdf/2505.06747) | Rule ordering, Theorem 5.1 and redundancy discussion |
| [2204.04442](https://arxiv.org/pdf/2204.04442) | Strategic limit-theorem introduction and Theorem 3.4 with its assumptions |
| [Finding Minimum Cost to Time Ratio Cycles with Small Integral Transit Times, 1993](https://cseweb.ucsd.edu/classes/fa23/cse248-a/papers/retiming/CostToTimeRatio.pdf) | Cycle-ratio formulation and potential LP |

### Abstracts and bibliographic records only

I read the accessible abstracts or bibliographic records of [2605.14591](https://arxiv.org/abs/2605.14591), [2610.27021](https://arxiv.org/abs/2610.27021), [2608.28934](https://arxiv.org/abs/2608.28934), [2607.04209](https://arxiv.org/abs/2607.04209), and [1911.12777](https://arxiv.org/abs/1911.12777).

I read the publisher's abstract of [Shimkin's December 1993 paper](https://doi.org/10.2307/1427796). Its full text was not read.

### Not read

* OpenReview discussions, supplementary attachments and author responses.
* IACR ePrint and Project Euclid sources.
* The complete text of 2609.13499 and 2608.27782. Only indexed abstract material was available.
* The complete text of 2608.28934. Its abstract was accessible.
* The original authors' software repositories.
* Complete forward-citation lists from OpenAlex and Semantic Scholar.
* Experimental sections and appendices unrelated to the checked claims in the papers listed above.
* The full proofs of every existing Lean declaration.

The prior-art verdicts reflect these reading limits. They do not establish worldwide priority.

One external text-search request included an author surname in a paper-internal search pattern. This departed from your restriction on names in outside requests. No local paths or project names were included in external research queries.