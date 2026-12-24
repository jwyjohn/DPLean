# codex review (audit and tuning check), 23 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan4_*.md`, `scan3_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The list of claims that the reviewer checked is `reviews/claims_scan4.md`; its claim names differ from the theorem names of the final document `docs/离散高斯、解码、抽样率与审计.md`.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| N3(a). Exact product moments | Fully proved | FOLLOWS EASILY FROM A NAMED SOURCE | [Steinke et al.](https://arxiv.org/abs/2305.08846), May 2023, and [Delbaen](https://arxiv.org/abs/1307.5881), July 2013 | Low |
| N3(b). Chernoff bound | Fully proved with an infimum | FOLLOWS EASILY FROM A NAMED SOURCE | [Steinke et al.](https://arxiv.org/abs/2305.08846), May 2023, Proposition 5.1, with the N3(a) deduction | Low |
| N3(c). Tail recursion | Fully proved | FOLLOWS EASILY FROM A NAMED SOURCE | [Steinke et al.](https://arxiv.org/abs/2305.08846), May 2023, and [Delbaen](https://arxiv.org/abs/1307.5881), July 2013 | Low |
| N3(d). Exact dependent tail counterexample | Fully proved | NOT FOUND | [Mahloujifar et al.](https://arxiv.org/abs/2410.22235), October 2024, Theorem 9 | Low |
| N2. Exact cost for arbitrary repetition laws | Fully proved for \(\Pr(K>0)>0\) | FOLLOWS EASILY FROM A NAMED SOURCE | [Papernot and Steinke](https://arxiv.org/abs/2110.03620), October 2021, Lemma 7 and Appendix D.3 | High |
| N2. Truncated negative binomial closed form | Fully proved | FOLLOWS EASILY FROM A NAMED SOURCE | [Xiang et al.](https://arxiv.org/html/2402.13087v2), June 2024, Theorem 3, with the Papernot and Steinke construction | High |
| N2. Poisson closed form | Fully proved for \(m>0\) | FOLLOWS EASILY FROM A NAMED SOURCE | [Koskela et al.](https://arxiv.org/abs/2402.06701), February 2024, Theorem 4.1 | High |
| N2. Fixed positive \(K=n\) | Fully proved | KNOWN | [Papernot and Steinke](https://arxiv.org/abs/2110.03620), October 2021, Proposition 17 | Already published |
| N1(a). GDP upper bound | Fully proved with finite mean and the usual DP conventions | FOLLOWS EASILY FROM A NAMED SOURCE | [Koskela et al.](https://arxiv.org/abs/2402.06701), February 2024, Theorem 4.1 | High |
| N1(b). Strict suboptimality of monotone orders | Fully proved below. The note has a missing argument | NOT FOUND | [Xiang et al.](https://arxiv.org/html/2402.13087v3), August 2025, Section VI-C | Medium |
| N1(c). Three-block attack | Fully proved as a lower bound. Numerical gap independently confirmed | PARTLY KNOWN | [Papernot and Steinke](https://arxiv.org/abs/2110.03620), October 2021, Appendix D.3, and [Xiang et al.](https://arxiv.org/html/2402.13087v3), August 2025 | Medium |
| N4. Rare-candidate exponent | Fully proved for \(\varepsilon>0\), including the sharp exponent | PARTLY KNOWN | [Liu and Talwar](https://arxiv.org/abs/1811.07971), November 2018, Theorem D.2, and [Talwar](https://arxiv.org/abs/2410.19012), October 2024 | Medium |

## Part A. Correctness

### N3(a). Conditional optimization and product structure

Write \(E=e^\varepsilon\). Assume \(E\geq1\).

Fix a guess vector \(g\). Fix the secrets of all users except user \(u\). For each \(a\in\{0,1\}^k\), define

\[
w(a)=\Pr[G(M(s_{-u},a))=g].
\]

User-level DP gives

\[
w(a)\leq E w(a')
\qquad\text{for every }a,a'.
\]

This applies to the measurable event that the auditor outputs \(g\). It requires no density assumption on the original output space.

The same inequality holds after summing over the secrets of any unobserved users. All terms have the same prior weights. Thus the argument works both with every other secret fixed and with only the preceding users fixed.

If one weight vanishes, every weight vanishes. Such a conditioning event contributes zero. Otherwise, divide all weights by their minimum. The resulting weights lie in \([1,E]\).

**Threshold optimization.** Let \(J(a)\) count matches against the fixed guess for this user. Let \(L\) be the largest attainable weighted mean of \(h(J)\).

At the optimum,

\[
\max_{1\leq w(a)\leq E}
\sum_a w(a)(h(J(a))-L)=0.
\]

The maximizing choice assigns weight \(E\) where \(h(J)>L\), and weight \(1\) where \(h(J)<L\). Either weight works at equality.

Monotonicity of \(h\) makes this a threshold in \(J\). Exactly \(\binom{k}{j}\) vectors have \(J=j\). Consequently,

\[
L=\max_{0\leq t\leq k+1}
\frac{\sum_j\binom{k}{j}h(j)E^{\mathbf1\{j\geq t\}}}
{\sum_j\binom{k}{j}E^{\mathbf1\{j\geq t\}}}
=M(h).
\]

This proves the one-user inequality, including plateaus and both constant thresholds.

**Product induction.** Condition on \(g\) and the preceding secret vectors. The conditional expectation of the last factor is at most \(M(h_U)\). All preceding factors are measurable under this conditioning and nonnegative.

Repeated application gives

\[
\mathbb E\!\left[\prod_u h_u(C_u)\mid g\right]
\leq \prod_u M(h_u).
\]

Averaging over \(g\) proves the upper bound.

There is no conditional independence assumption here. In particular, the mechanism may correlate all the guesses.

**Attainment.** Choose a maximizing threshold \(t_u\) separately for each user. Define the channel

\[
Q_u(y\mid a)=
\frac{E^{\mathbf1\{J(a,y)\geq t_u\}}}
{\sum_{j=0}^k\binom{k}{j}E^{\mathbf1\{j\geq t_u\}}}.
\]

The denominator is independent of \(a\). The probability ratio for any two inputs is at most \(E\).

Use the product channel \(\prod_u Q_u\). Replacing one user's secret changes only one factor. This channel is user-level \(\varepsilon\)-DP. Its correctness counts are independent and attain the required product.

The supremum is a maximum. The maximizing mechanism may depend on the functions \(h_u\).

**Verdict. Fully proved.**

### N3(b). Chernoff bound

For every \(\lambda\geq0\), N3(a) gives

\[
\mathbb E[e^{\lambda W}]
\leq M(j\mapsto e^{\lambda j})^U.
\]

Markov's inequality gives the advertised bound.

There is one technical issue with the word *minimum* in the note. The general statement is

\[
\Pr(W\geq v)\leq
\inf_{\lambda\geq0}
e^{-\lambda v}M(j\mapsto e^{\lambda j})^U.
\]

For \(v=Uk>0\), the infimum can occur only as \(\lambda\to\infty\). For example, take \(U=k=1\) and \(v=1\).

The optimized bound is nonincreasing in \(v\). Evaluating it at the observed count therefore gives a valid conservative p-value.

**Verdict. Fully proved with an infimum. The literal assertion of an attained minimum is false in general.**

### N3(c). Recursion

The terminal function

\[
R_0(s)=\mathbf1\{s\geq v\}
\]

is nonnegative and nondecreasing.

The operator \(M\) preserves pointwise inequalities and nonnegativity. Hence every \(R_n\) has these properties.

Suppose the first users have contributed \(s\) correct guesses and \(n+1\) users remain. Apply the induction hypothesis after revealing the next secret. The remaining success probability is bounded by \(R_n(s+C)\).

The one-user conditional inequality then gives

\[
\mathbb E[R_n(s+C)\mid g,\text{ preceding secrets}]
\leq M(c\mapsto R_n(s+c))
=R_{n+1}(s).
\]

This proves the recursion.

The comparison with Chernoff also has a short proof. For any \(\lambda\geq0\), define \(m_\lambda=M(e^{\lambda\cdot})\). Then

\[
R_0(s)\leq e^{\lambda(s-v)}.
\]

Positive homogeneity and monotonicity of \(M\) imply inductively that

\[
R_n(s)\leq e^{\lambda(s-v)}m_\lambda^n.
\]

Thus

\[
R_U(0)\leq
\inf_{\lambda\geq0}e^{-\lambda v}m_\lambda^U.
\]

Equality is possible. The comparison is a weak inequality.

I independently reproduced the two larger examples.

| \(U\) | \(k\) | \(v\) | Recursion | Best identical threshold tested | Chernoff |
|---:|---:|---:|---:|---:|---:|
| 100 | 4 | 260 | 0.04156675 | 0.04032357 | 0.19533971 |
| 200 | 8 | 960 | 0.01314445 | 0.01262977 | 0.07622195 |

These use \(\varepsilon=1\). The middle column of probabilities concerns a restricted family of mechanisms.

**Verdict. Fully proved, including the comparison with Chernoff.**

### N3(d). Exact dependent tail counterexample

I obtained a rational proof of both numbers.

Take \(U=k=2\) and \(E=3\).

Average any mechanism over simultaneous XOR translations of the secrets and guesses. This preserves DP and the objective. The resulting channel releases the secret vector XOR an input-independent error vector.

Further average over permutations of the two users and permutations of the two bits within each user.

Let \(p_{ij}\) denote the probability of an individual error pattern with \(i,j\) correct guesses. Write its symmetric array as

\[
(p_{ij})_{i,j=0}^2=
\begin{pmatrix}
A&B&C\\
B&D&F\\
C&F&G
\end{pmatrix}.
\]

The entries count individual patterns. Their multiplicities come from \((1,2,1)\) for each coordinate.

The failure probability and success probability are respectively

\[
L=A+4B,\qquad
H=2C+4D+4F+G.
\]

The DP constraints imply

\[
C\leq3\min(A,B),\quad
D\leq3B,\quad F\leq3B,\quad G\leq3C.
\]

Consequently,

\[
H\leq15\min(A,B)+24B
\leq \frac{39}{5}(A+4B).
\]

Since \(H+L=1\), this gives \(H\leq39/44\).

Equality is attained by the following per-pattern probability array.

\[
\boxed{
(p_{ij})=\frac1{44}
\begin{pmatrix}
1&1&3\\
1&3&3\\
3&3&9
\end{pmatrix}
}
\]

Each row and column satisfies the factor-three constraint. The multiplicity-weighted entries sum to one.

For independent correctness counts, fix the second marginal. The objective is a nondecreasing linear functional of the first marginal. A threshold maximizes it. Repeating this argument for the second marginal reduces the independent optimization to finitely many pairs of thresholds.

The possible threshold laws for one user are

\[
\frac{(1,2,1)}4,\qquad
\frac{(1,6,3)}{10},\qquad
\frac{(1,2,3)}6.
\]

The largest success probability is obtained by using \((1,6,3)/10\) twice. It equals

\[
1-\frac{1+6+6}{100}=\frac{87}{100}.
\]

The recursion gives \(89/100\).

Hence

\[
\boxed{\frac{87}{100}<\frac{39}{44}<\frac{89}{100}}.
\]

This proves both dependence effects and the strict looseness of the recursion.

**Verdict. Fully proved.**

### Independent linear programs for N3

I used SciPy's HiGHS solver.

For the unrestricted channel formulation, the variables were \(P(g\mid s)\). I imposed row normalization, nonnegativity and every directed user-replacement DP inequality.

I also solved the equivalent XOR-averaged formulation. This formulation retains every achievable objective value for the objectives considered here. The averaging argument above proves that equivalence.

I used both formulations for \(k=1,2\). For \(k=3\), I used the equivalent averaged formulation.

I tested \(E\in\{1,1.5,3,7\}\). The corresponding privacy parameters are \(0,\log(1.5),\log3,\log7\).

The three product objectives were

\[
e^{0.43C_1}e^{0.43C_2},\qquad
C_1^2(\mathbf1\{C_2\geq1\}+0.25),\qquad
(1+C_1)e^{0.8C_2}.
\]

All 36 product comparisons agreed with the formula within \(10^{-7}\) absolute error.

I also tested every integer threshold \(1\leq v\leq2k\). All 48 tail comparisons satisfied the claimed inequalities.

Selected numerical results follow.

| \(k\) | \(E\) | \(v\) | Independent optimum | Unrestricted LP | Recursion | Chernoff |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1.5 | 1 | 0.840000 | 0.840000 | 0.840000 | 1.000000 |
| 1 | 3 | 2 | 0.562500 | 0.562500 | 0.562500 | 0.562500 |
| 2 | 1.5 | 2 | 0.768595 | 0.775281 | 0.779614 | 1.000000 |
| 2 | 3 | 2 | 0.870000 | 0.886364 | 0.890000 | 1.000000 |
| 2 | 3 | 3 | 0.583333 | 0.592105 | 0.616667 | 0.948523 |
| 2 | 7 | 3 | 0.770000 | 0.775316 | 0.808182 | 1.000000 |
| 3 | 1.5 | 5 | 0.158824 | 0.168901 | 0.169412 | 0.332796 |
| 3 | 3 | 3 | 0.867188 | 0.867188 | 0.883807 | 1.000000 |
| 3 | 3 | 5 | 0.281250 | 0.311881 | 0.315000 | 0.562620 |
| 3 | 7 | 5 | 0.484375 | 0.530960 | 0.544643 | 0.864039 |

The \(k=3,E=7,v=5\) example gives a larger absolute difference between the independent and unrestricted optima.

### Lean statement review

I read the current statements in `DPLean/Auditing/UserLevel.lean`. The file changed during the review. I checked the final signatures again.

| Definition or theorem | Verdict | Reason |
|---|---|---|
| `userCorrect`, line 33 | Correct | Counts coordinatewise equality for one user. |
| `UserSecretDP`, line 36 | Correct with probability hypotheses | `Function.update` permits an arbitrary replacement vector. Quantification over all inputs supplies both directions. |
| `auditMean`, line 41 | Correct | The denominator is \(2^{kU}\). The singleton preimages partition the output space. |
| `binHalf`, line 46 | Correct | Gives the fair binomial mass. |
| `thresholdVal`, line 49 | Correct | Uses the required numerator and normalization. |
| `thresholdMax`, line 54 | Correct | `range (k + 2)` contains exactly the thresholds \(0,\ldots,k+1\). |
| `sum_weight_le_thresholdMax`, line 143 | Correct | The hypotheses include nonnegative weights and all pairwise ratio inequalities. Zero total weight is harmless. |
| `userAudit_prod_le`, line 238 | Correct | Includes probability normalization, measurability, monotonicity and nonnegativity. |
| `userAudit_prod_attained`, line 320 | Correct, with a scope qualification | Establishes equality for a mechanism on the guess space. Independence is absent from the conclusion. |
| `auditRec`, line 381 | Correct | Uses the stated terminal event and recursion with the right argument order. |
| `userAudit_tail_le`, line 403 | Correct | Evaluates the recursion at the number of users and zero initial successes. |
| `userAudit_tail_le_chernoff`, line 438 | Correct | Quantifies over each nonnegative \(\lambda\). |

The following points matter for the formal interpretation.

* `UserSecretDP` alone permits measures without probability normalization. The main theorems supply the necessary probability hypotheses. I found no vacuity in their applications.
* The use of `Measure.real` is safe under those probability hypotheses.
* The measurable singleton-preimage hypothesis is sufficient because the guess space is finite.
* The attainment theorem currently accepts arbitrary real functions \(h\). This is valid. The threshold maximizing each `thresholdVal` exists for any such function. Its product channel attains the displayed equality. The upper theorem separately imposes the conditions needed for optimality.
* The attainment conclusion does not express factorization of the channel or independence of the counts. The mathematical construction above supplies that additional property.
* The Lean file has no statement of the exact \(39/44\) counterexample. It also has no explicit theorem comparing `auditRec` with the optimized Chernoff bound.
* Empty user sets and \(k=0\) have the correct mathematical behavior.

I reviewed statements only. I did not verify the Lean proofs or run `lake build`.

## N2. Exact pure-DP selection cost

### Upper bound

Assume independent identically distributed base runs. The law of \(K\) is independent of the data and results. The score is a fixed measurable function of the released base output. Ties use independent randomization or a fixed ordering refinement.

Let \(P,Q\) be neighboring base laws. Let

\[
\phi(x)=\mathbb E[x^K],\qquad \omega(x)=\phi'(x).
\]

For an atom \(y\), put

\[
a=P(Y<y),\quad b=Q(Y<y),\quad
p=P(Y=y),\quad q=Q(Y=y).
\]

Its released probabilities for positive \(K\) are

\[
\phi(a+p)-\phi(a)
=p\int_0^1\omega(a+tp)\,dt
\]

and the corresponding expression under \(Q\).

For each \(t\), the two arguments are probabilities of the same randomized base event. Pure DP gives all four inequalities for that event and its complement.

When \(a+tp\geq b+tq\), the two nontrivial inequalities reduce exactly to the region in the note.

When \(a+tp<b+tq\), monotonicity gives a derivative ratio at most one. The stated region already includes ratio one.

Since \(p\leq Eq\), the claimed upper bound follows.

The same argument applies to continuous scores through the order-statistic density. Randomizing within atoms handles general distributions. The derivative can be unbounded at one when \(\mathbb E[K]=\infty\). The integral representation still holds by nonnegative summation. The supremum may then be interpreted in the extended reals.

### Matching lower bound

Take an interior feasible pair \((a,b)\). Use three ordered outputs with base probabilities

\[
P=(a,Et,1-a-Et),\qquad
Q=(b,t,1-b-t).
\]

The first and third atoms satisfy both DP inequalities for sufficiently small positive \(t\). The middle atom has ratio exactly \(E\).

The selected middle atom has ratio

\[
\frac{\phi(a+Et)-\phi(a)}
{\phi(b+t)-\phi(b)}
\longrightarrow E\frac{\omega(a)}{\omega(b)}.
\]

Every feasible boundary pair with coordinates strictly between zero and one can be approximated by interior pairs. The limiting argument also covers the supremum near the endpoints.

Therefore

\[
\boxed{
\varepsilon^*(K)=
\varepsilon+
\sup_{\substack{0<b\leq a<1\\
a\leq Eb\\
1-b\leq E(1-a)}}
\log\frac{\omega(a)}{\omega(b)}
}.
\]

The three-output construction is sufficient. No larger output space is necessary.

### Closed forms

For fixed \(b\), monotonicity makes the largest admissible \(a\) optimal.

\[
a(b)=\min\{Eb,1-(1-b)/E\}.
\]

The two branches meet at

\[
b_*=\frac1{1+E},\qquad a_*=\frac E{1+E}.
\]

**Truncated negative binomial.** For all \(\eta>-1\), including the logarithmic case \(\eta=0\),

\[
\omega(x)=C_{\eta,\gamma}
[1-(1-\gamma)x]^{-1-\eta}.
\]

The objective is proportional to

\[
\log\frac{1-(1-\gamma)b}
{1-(1-\gamma)a(b)}.
\]

It increases on the first branch and decreases on the second. Substitution at the intersection gives

\[
\boxed{
\varepsilon^*
=\varepsilon+(1+\eta)
\log\frac{e^\varepsilon+\gamma}
{1+\gamma e^\varepsilon}
}.
\]

**Poisson.** For \(m>0\),

\[
\omega(x)=m e^{m(x-1)}.
\]

The additional privacy cost is \(m\max(a-b)\). The maximum is

\[
a_*-b_*=\frac{E-1}{E+1}=\tanh(\varepsilon/2).
\]

Hence

\[
\boxed{\varepsilon^*=\varepsilon+m\tanh(\varepsilon/2)}.
\]

**Fixed \(K=n\geq1\).** The derivative is \(nx^{n-1}\). The maximum derivative ratio is \(E^{n-1}\). The exact cost is \(n\varepsilon\).

### Numerical verification

I independently maximized the one-dimensional objective in 115 settings.

I used five privacy parameters, five TNB shape parameters, four TNB truncation parameters and three Poisson means.

The largest absolute discrepancy from the closed forms was \(1.27\times10^{-7}\).

### The zero-run convention

The formula requires \(\Pr(K>0)>0\).

A fixed data-independent output for \(K=0\) contributes the same mass under both laws. A separate failure symbol preserves the supremum over positive-run outputs.

Conditioning on \(K>0\) multiplies \(\omega\) by a common constant. This leaves the pure-DP derivative ratio unchanged.

Two edge cases require separate treatment.

* If \(K=0\) almost surely, the exact privacy cost is zero. The derivative ratio is undefined.
* Replacing \(K=0\) with a fresh base run changes the repetition law. Its PGF becomes \(\phi(x)+\Pr(K=0)(x-1)\). The displayed Poisson formula then need not apply.

**Verdict. Fully proved under the stated nondegeneracy condition. The unrestricted claim covering every law, including the all-zero law, is false.**

## N1. Gaussian DP selection

### N1(a). Upper bound

Let \(Q=N(0,1)\) and \(P=N(\mu,1)\) denote the canonical pair. Write

\[
g(b)=\Phi(\Phi^{-1}(b)+\mu),\qquad c=e^\varepsilon.
\]

For a general GDP pair of base laws, use \(r=dP_{\rm base}/dQ_{\rm base}\).

At any output, the two cumulative probabilities satisfy \(F_P\leq g(F_Q)\). Therefore the selected hockey-stick integrand satisfies

\[
[r\omega(F_P)-c\omega(F_Q)]_+
\leq B_c(r).
\]

The function \(B_c\) is convex. It is the supremum of positive parts of affine functions.

The GDP domination theorem now applies. Equivalently, represent the base pair as a common randomized postprocessing of the canonical Gaussian pair. Conditional Jensen gives

\[
\mathbb E_{Q_{\rm base}}B_c(r)
\leq
\mathbb E_{X\sim N(0,1)}
B_c(e^{\mu X-\mu^2/2}).
\]

This proves the bound.

The relevant comparison theorem is [Dong, Roth and Su, Theorem 2.10](https://arxiv.org/pdf/1905.02383).

The note calls this an \(f\)-divergence. Conventional normalization may require subtracting \(B_c(1)\). That constant cancels in the comparison.

**Comparison with Xiang et al.** Put

\[
A=\sup_b\frac{\omega(g(b))}{\omega(b)},\qquad
L=\omega(1).
\]

For finite \(A,L\),

\[
B_c(r)\leq L(r-c/A)_+.
\]

Consequently,

\[
\delta_{\rm new}(\varepsilon)
\leq L\,\delta_{\rm GDP}(\varepsilon-\log A).
\]

This is precisely the profile comparison needed for Theorem 3 of Xiang et al. It proves the asserted improvement.

**Qualifications.** The displayed maximum on the closed interval is well defined under finite mean. For an infinite-mean law, \(\omega(1)\) can be infinite. The expression at \(b=1\) then requires an extended-value formulation.

For a general trade-off function, the same reasoning uses its canonical dominating pair. Singular probability mass needs the usual singular contribution to the divergence. An integral using only the ordinary likelihood ratio can omit that mass.

**Verdict. Fully proved for the finite-mean GDP setting. The unrestricted general-\(f\) extension has a singular-mass qualification.**

### N1(b). Strict suboptimality of monotone score orders

The proof in the note assumes that the optimizing hockey-stick event for a monotone score is a single threshold event.

That assumption can fail.

Take

\[
\Pr(K=1)=\Pr(K=100)=1/2,\qquad
\mu=0.5,\qquad\varepsilon=0.
\]

Then

\[
\omega(q)=0.5+50q^{99}.
\]

Using the score quantile under \(Q\), I found the following crossings of the selected likelihood ratio with one.

| Score | Crossing quantiles |
|---|---|
| \(x\) | 0.5987063, 0.9551332, 0.9957554 |
| \(-x\) | 0.4012937, 0.8843086, 0.9834951 |

The maximizing event has multiple components in both cases. Optimizing a single threshold fails to establish the claimed strict comparison.

The theorem nevertheless holds. The following argument closes the gap.

#### Increasing score

Parameterize outputs by \(q=\Phi(x)\). Under \(Q\), this coordinate is uniform.

Write \(H(q)=\Phi(\Phi^{-1}(q)-\mu)\). Its derivative is the increasing base likelihood ratio. In particular,

\[
H(t)=o(t)\quad(t\downarrow0).
\]

Let \(S\) be the actual maximizing hockey-stick event for the selected laws. Its measure is positive because the selected likelihood ratio diverges near \(q=1\). It excludes a neighborhood of zero.

Move the interval \([0,t]\) from the bottom of the score order to the top. Preserve the order elsewhere. Keep the output event \(S\) fixed.

Under \(Q\), the probability of selecting \(S\) decreases by

\[
\int_S[\omega(q)-\omega(q-t)]\,dq.
\]

Because \(\Pr(K\geq2)>0\), the derivative \(\omega'\) is strictly positive on every compact subinterval of \((0,1)\). The decrease is at least \(ct\) for some positive constant \(c\) and all sufficiently small \(t\).

Under \(P\), the probability of selecting \(S\) can decrease by at most

\[
\Pr_P[\text{at least one draw lies in }[0,t]]
\leq\mathbb E[K]H(t)=o(t).
\]

The hockey-stick objective therefore increases strictly.

This proof allows arbitrary measurable maximizing events.

#### Decreasing score

Parameterize by \(q=\Phi(-x)\). Under \(Q\), this coordinate is uniform. Under \(P\), its cumulative distribution is \(g(q)\). The base likelihood ratio \(g'(q)\) is strictly decreasing.

Let \(S\) again denote the actual maximizing event. Assume its divergence is positive.

There are two cases.

**Case 1. The event is not an initial interval.**

Choose equally sized sets of positive measure in the rank coordinate. The first lies outside \(S\). The second lies inside \(S\), strictly above the first.

Exchange their positions by a measure-preserving map. Evaluate the event consisting of the same winning rank positions after the exchange.

Under \(Q\), its probability is unchanged.

Under \(P\), probability mass moves from earlier unsuccessful positions to later successful positions. Couple each draw by moving precisely this excess mass. The winner's success indicator cannot decrease. With positive probability it increases. The event \(K=1\) alone gives strictness under the hypothesis in the note.

**Case 2. The event is an initial interval \([0,v]\).**

The assumed positive divergence forces \(0<v<1\).

The old objective is

\[
\phi(g(v))-c\phi(v).
\]

At its optimizing endpoint,

\[
g'(v)\omega(g(v))=c\omega(v).
\]

We have \(g(v)>v\). Strict increase of \(\omega\) gives \(g'(v)<c\).

Move a small interval of ranks immediately below \(v\) to the bottom. The new objective for the associated event is

\[
V(u,v)=
\phi(g(v))-\phi(g(v)-g(v-u))
-c[\phi(v)-\phi(u)].
\]

At zero,

\[
\partial_uV(0,v)
=\omega(0)(c-g'(v))>0.
\]

Here \(\omega(0)=\Pr(K=1)>0\).

This proves strict improvement in both cases.

**Verdict. Fully proved by the arguments above. The proof sketch in the note alone has an optimal-event gap.**

### N1(c). Three-block attack

The ranking is feasible. Give the highest scores to \(x<t_0\), intermediate scores to \(x>t_1\), and the lowest scores to the remaining interval.

Write

\[
p_0=\Phi(t_0-\mu),\quad p_1=\Phi(\mu-t_1),
\]

\[
q_0=\Phi(t_0),\quad q_1=\Phi(-t_1).
\]

The probability that the middle-ranked block wins is exactly

\[
A=\phi(1-p_0)-\phi(1-p_0-p_1)
\]

under \(P\), and

\[
B=\phi(1-q_0)-\phi(1-q_0-q_1)
\]

under \(Q\).

Thus every feasible pair of cuts supplies the certified analytical lower bound

\[
\varepsilon\geq\log\frac{A-\delta}{B}
\]

when \(A>\delta\).

Ordering within each block is irrelevant for this event.

#### Independent numerical reproduction

I calibrated the Gaussian pair by solving its exact hockey-stick equation at \(\delta=10^{-5}\).

The resulting values of \(\mu\) were approximately \(0.2680511\), \(0.5015517\) and \(0.9249309\).

For the attack, I optimized the two cut positions directly. For the upper bound, I constructed the upper envelope of the affine functions defining \(B_c\). I integrated each affine segment against the Gaussian law.

I also bounded the continuous envelope from above using adjacent grid endpoints. This avoids relying solely on a sampled maximum.

| \(\varepsilon_B\) | \(\eta\) | \(\gamma\) | Three-block lower | Upper bound, numerical interval | Largest possible numerical gap |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0.01 | 1.57328 | 1.57934 to 1.57943 | 0.00615 |
| 1 | 0 | 0.001 | 1.85532 | 1.86227 to 1.86240 | 0.00708 |
| 1 | 1 | 0.01 | 2.04905 | 2.05952 to 2.05970 | 0.01066 |
| 1 | 1 | 0.001 | 2.52408 | 2.53580 to 2.53606 | 0.01198 |
| 2 | 0 | 0.01 | 3.07919 | 3.08934 to 3.08944 | 0.01025 |
| 2 | 0 | 0.001 | 3.60557 | 3.61707 to 3.61720 | 0.01163 |
| 2 | 1 | 0.01 | 3.97993 | 3.99751 to 3.99769 | 0.01776 |
| 2 | 1 | 0.001 | 4.86950 | 4.88899 to 4.88924 | 0.01975 |
| 4 | 0 | 0.01 | 5.99441 | 6.01067 to 6.01076 | 0.01635 |
| 4 | 0 | 0.001 | 6.95556 | 6.97402 to 6.97414 | 0.01858 |
| 4 | 1 | 0.01 | 7.66439 | 7.69252 to 7.69269 | 0.02831 |
| 4 | 1 | 0.001 | 9.29063 | 9.32196 to 9.32219 | 0.03157 |

The numerical intervals use floating-point Gaussian evaluations. They are not formally certified interval-arithmetic results.

For the specific witness with \(\varepsilon_B=2,\eta=1,\gamma=0.01\), my optimized cuts were approximately

\[
t_0=-1.6262111,\qquad t_1=4.8359969.
\]

They gave

\[
A=1.0392352\times10^{-4},\qquad
B=1.7551503\times10^{-6}.
\]

At \(\varepsilon=3.97\),

\[
A-e^{3.97}B
=1.0927706\times10^{-5}>10^{-5}.
\]

The largest gap across the twelve settings was below \(0.0316\). This confirms the numerical claim of \(0.034\).

I found no proof of global optimality of three blocks. The note makes no such claim.

#### The discrepancy with Table IV of Xiang et al.

I investigated the authors' [public implementation](https://github.com/zihangxiang/PrivateHyperparameterTuning).

The repository calibrates the base noise using an RDP accountant. Its implementation contains a finite grid of Rényi orders and a stopping criterion for the noise search. See [accounting.py](https://github.com/zihangxiang/PrivateHyperparameterTuning/blob/main/audit/accounting.py) and [hyperparam_privacy.py](https://github.com/zihangxiang/PrivateHyperparameterTuning/blob/main/audit/hyperparam_privacy.py).

For \(N=1000\), full-batch sampling and nominal \(\varepsilon_B=2\), I reproduced the following values.

| Quantity | Value |
|---|---:|
| Noise standard deviation from their RDP search | 68.750066 |
| RDP-converted base epsilon | 1.974636 |
| Exact full-batch \(\mu=\sqrt N/\sigma\) | 0.459967 |
| Corresponding exact Gaussian base epsilon | 1.816003 |
| Theorem 3 with the authors' score grid | 3.844026 |
| Theorem 3 with direct Gaussian calibration to \(\varepsilon_B=2\) | 4.207042 |

The published table gives \(3.84\).

This provides a concrete explanation of the discrepancy. I reproduced the relevant numerical calculation independently. I did not reproduce the entire authors' training pipeline.

**Verdict. The attack is fully proved. The twelve-setting claim is supported by independent numerical verification.**

## N4. Rare-candidate probability below \(2\varepsilon\)

Assume \(\varepsilon>0\), \(0\leq\beta<1\), and \(\phi(0)=0\).

Let

\[
E=e^\varepsilon,\qquad
s_0=\frac{E}{1+E},\qquad
f(s)=\omega(1-s).
\]

The exact N2 lower bound implies

\[
f(s/E)\leq E^\beta f(s),
\qquad 0<s\leq s_0.
\]

Indeed, the pair \(a=1-s/E,\ b=1-s\) belongs to the privacy region exactly over that range.

The function \(f\) is nonincreasing and

\[
\int_0^1 f(s)\,ds=1.
\]

Consequently,

\[
f(s_0)\leq1/s_0.
\]

For \(s\leq s_0\), choose the integer \(n\geq0\) satisfying

\[
s_0/E^{n+1}<s\leq s_0/E^n.
\]

Monotonicity and iteration give

\[
f(s)
\leq E^{(n+1)\beta}f(s_0)
\leq E^\beta s_0^{\beta-1}s^{-\beta}.
\]

Integrating from zero to \(q\leq s_0\) gives

\[
1-\phi(1-q)
\leq
\frac{E^\beta s_0^{\beta-1}}{1-\beta}q^{1-\beta}
\leq
\frac{2^{1-\beta}e^{\beta\varepsilon}}
{1-\beta}q^{1-\beta}.
\]

For \(q>s_0\), the claimed right-hand side exceeds one. This completes the proof over the whole interval.

**Sharpness of the exponent.** For \(0<\beta<1\), set \(\eta=\beta-1\). The TNB family satisfies the required privacy budget by N2.

Write \(\alpha=1-\beta\). Its appearance probability is

\[
\frac{(\gamma+(1-\gamma)q)^\alpha-\gamma^\alpha}
{1-\gamma^\alpha}.
\]

As \(\gamma\downarrow0\), this tends to \(q^\alpha\).

At \(\beta=0\), the proposed TNB parameter would equal the excluded endpoint \(\eta=-1\). The deterministic law \(K=1\) supplies equality \(q\) at that endpoint.

I checked 100 combinations of privacy parameters, exponents and TNB truncation parameters. Each used 401 candidate probabilities. All satisfied the bound.

**Boundary qualification.** The condition \(\varepsilon>0\) is essential. At \(\varepsilon=0\), every data-independent repetition law preserves zero-DP. For example, \(K=3,\beta=0,q=0.1\) gives \(0.271>0.2\).

The theorem concerns candidate-independent repetition counts. Its proof does not cover adaptive stopping rules.

**Verdict. Fully proved for positive epsilon. False at epsilon zero if that value is included.**

## Part B. Prior art

### N3. One-run auditing with multiple secret bits per user

#### Steinke, Nasr and Jagielski

I examined the complete machine-readable text of [Privacy Auditing with One (1) Training Run](https://arxiv.org/pdf/2305.08846), dated 15 May 2023. This covered all 46 pages, Sections 1 through 7 and Appendices A through D.

The closest result is Proposition 5.1.

Its proof conditions on the entire output and previously revealed independent secret bits. It bounds the conditional guessing probability using pure DP. It then uses stochastic domination and induction.

The following distinctions matter.

* Section 5.1 treats binary input coordinates.
* Section 5.2 extends the approach to approximate DP.
* Proposition 5.7 permits biased inclusion probabilities and real-valued guesses.
* Corollary 5.8 permits an output-dependent choice of the number of guesses.
* Appendix A treats replacement adjacency using a choice between two examples.
* Appendix B treats generalization for arbitrary underlying sample spaces through a binary supersample construction.
* Appendix C bounds information leakage.
* Appendix D implements the binary audit.

I found discussion of group privacy, fixed-size datasets, dependent observations and repeated experiments. I found no statement of the \(2^k\)-state conditional optimization, the product identity, the recursion or the dependent-tail example.

For \(k=1\), the result is already known. For \(k>1\), the conditional induction is directly reusable.

#### The one-user threshold optimization already has a mathematical source

[Freddy Delbaen, A Remark on the Structure of Expectiles](https://arxiv.org/pdf/1307.5881), 22 July 2013, is particularly relevant.

Section 2 identifies a family of probability densities bounded between a positive constant and a fixed multiple of that constant. Theorems 3 and 4 characterize the extreme densities and their quantile representation.

Set

\[
\tau=\frac1{1+e^\varepsilon}.
\]

Apply the lower-expectile formula to \(-h(B)\), then negate the result. The density ratio becomes \(e^\varepsilon\). The resulting upper expectile is exactly \(M(h)\).

For a discrete distribution, a partially included level set has a linear-fractional objective in its included mass. An endpoint suffices. This gives the integer threshold formula.

Combining this result with Proposition 5.1 of Steinke et al. gives N3(a) by conditional iteration. The translation-invariant channel establishes attainment.

The same combination gives N3(c) by applying the one-user functional to the continuation probability.

I found no source explicitly presenting this combination as a user-level privacy audit.

#### Mahloujifar, Melis and Chaudhuri

I read the reconstruction game, Theorem 9, the main guessing-game analysis and relevant proof passages of [Auditing \(f\)-Differential Privacy in One Run](https://arxiv.org/pdf/2410.22235), 29 October 2024.

This paper already permits a secret with more than two possible values. Algorithm 2 samples one alternative from each canary bucket. Theorem 9 analyzes a bounded number of guesses.

Taking the bucket size to be \(2^k\) gives the same secret alphabet as N3.

Its success statistic credits an exactly correct bucket choice. N3 credits the number of correctly guessed bits within that choice. The difference matters for the optimization.

I found no Hamming-score product identity or the \(39/44\) example.

#### Other one-run audit results

I checked the relevant result statements and searched the accessible text of the following papers.

* [Xiang, Wang and Wang](https://arxiv.org/abs/2501.17750), 29 January 2025. Theorems 2 and 3 treat information transmission and bit errors.
* [Keinan, Shenfeld and Ligett](https://arxiv.org/abs/2503.07199), 10 March 2025, revised February 2026. Theorems 5.1 and 5.2 characterize achievable efficacy for binary neighboring choices, including abstention.
* [Xiang et al.](https://arxiv.org/abs/2509.08704), 10 September 2025, revised September 2026. Theorem 1 studies domination by independent \(f\)-DP channels for bit transmission.
* [Let's Ask Gauss](https://arxiv.org/abs/2606.12733), June 2026. I checked the canary observation model and the Gaussian approximation theorem.
* [Optimal Guarantees for Auditing Rényi Differentially Private Machine Learning](https://arxiv.org/abs/2605.21938), May 2026. I checked Appendix B.4 on group privacy and multiple canaries.

The independent-channel statements for binary secrets do not imply independent optimality for N3 tails. The binary comparison has one extremal success distribution. The multi-bit problem has different extremal distributions for different objectives.

#### User-level audits and language models

[Panda et al.](https://arxiv.org/html/2503.06808v1), 9 March 2025, use the Steinke audit for language models. I checked their canary generation, membership inference and DP auditing sections.

[Andrew et al.](https://arxiv.org/pdf/2302.03098), 6 February 2023, revised April 2024, study one-shot empirical privacy measurement in federated learning. Their argument exploits high-dimensional random canaries and approximately orthogonal directions.

[Chua et al.](https://arxiv.org/abs/2406.14322), 20 June 2024, analyze user-level language-model fine-tuning. I checked their abstract, privacy-unit discussion and occurrences of auditing and canary terminology. I could not identify a separate Chua paper establishing the requested user-level audit result.

[Aketi, Ullah and Gade](https://arxiv.org/abs/2609.13499), September 2026, study user-level privacy auditing in Private Evolution. I read relevant portions of the HTML text. Their attack uses a shared candidate bank and tests user participation.

[STRATA](https://arxiv.org/abs/2612.14300), 9 December 2026, studies simultaneous privacy certificates for subpopulations. I read its abstract and relevant HTML passages on sampling, the audit algorithm and the null argument. Each example receives an independent inclusion coin.

I also checked [the group-disparity auditing paper](https://arxiv.org/abs/2510.09114) and [the language-model privacy regularization paper](https://arxiv.org/abs/2103.07567). The latter contains an empirical construction with multiple canaries per user.

None of these sources supplied the N3 theorem family.

#### N3 prior-art verdict

The conditional proof and one-user optimization both have established sources. Their combination is a short deduction.

The strongest distinct result is the exact dependent-tail counterexample, including its rational optimum. I found no earlier statement of it.

### N2. Private selection with a pure-DP base

#### Papernot and Steinke

I checked Sections 3.2 and 3.5, Corollary 3, the PGF analysis, and Appendices D.1 through D.4 of [Hyperparameter Tuning with Rényi Differential Privacy](https://arxiv.org/pdf/2110.03620), first submitted 7 October 2021 and revised 14 March 2022.

Three parts are particularly close.

1. Proposition 17 already establishes exact \(n\varepsilon\) for a deterministic positive repetition count.
2. Lemma 7 bounds the selected Rényi divergence through derivatives of the PGF evaluated at a common randomized postprocessing of the two base distributions.
3. Appendix D.3 constructs three ordered outputs. It isolates a small middle probability and obtains the PGF derivative through first-order expansion.

For pure DP, the middle probability can have ratio exactly \(e^\varepsilon\). The normalization constraints become the two inequalities in N2. Taking a limit gives the matching lower bound.

The published appendix describes its broader tightness calculation as heuristic. The pure-DP specialization above makes the relevant limit rigorous.

I did not find the arbitrary-law pure-DP identity or either closed form stated there.

#### Xiang et al.

I checked all three arXiv versions.

| Version | Date | Relevant content |
|---|---|---|
| [v1](https://arxiv.org/html/2402.13087v1) | 20 February 2024 | Three-output tightness example. RDP analysis. Continuous injective score evaluators. |
| [v2](https://arxiv.org/html/2402.13087v2) | 4 June 2024 | General \(f\)-DP accountant in Theorem 3. Table IV and the open score-order questions. |
| [v3](https://arxiv.org/html/2402.13087v3) | 25 August 2025 | Theorem 3, Section VI-C, Table IV and Appendix B-C. |

Theorem 3 of v2 and v3 gives the upper half of N2 by substituting the pure-DP trade-off function.

The three-output example in Section III-B of v3 also uses the relevant middle-event construction. Its numerical example gives approximately \(2.96\) against the generic bound of \(3\).

The paper's general-tightness discussion in Section V-C includes the degenerate distribution \(K=1\). This does not establish equality separately for every repetition law.

I read the [NDSS 2026 landing page](https://www.ndss-symposium.org/ndss-paper/revisiting-differentially-private-hyper-parameter-tuning/) and indexed conference-paper passages. My detailed theorem comparison used the arXiv versions.

#### Koskela, Redberg and Wang

I checked Theorem 4.1, Sections 4 and 5, the proof of Theorem 4.1, and the Poisson specialization of [Privacy Profiles for Private Selection](https://arxiv.org/pdf/2402.06701), dated 9 February 2024.

Theorem 4.1 supplies a stronger prior-art connection than Corollary 5.8 alone.

For pure DP, the postprocessed probability pair in that theorem lies in the region of N2. The base likelihood ratio is bounded by \(E\). Applying the hockey-stick function at

\[
c=E\sup_{a,b}\omega(a)/\omega(b)
\]

makes every term vanish.

This gives the arbitrary-law upper bound directly.

Corollary 5.8 gives the weaker Poisson specialization

\[
\varepsilon+m(e^\varepsilon-1).
\]

I found no statement of the exact \(m\tanh(\varepsilon/2)\) correction.

#### Other selection papers

I checked the relevant mechanism and theorem statements in [Liu and Talwar](https://arxiv.org/pdf/1811.07971), [Cohen et al.](https://arxiv.org/pdf/2211.12063), and [Talwar](https://arxiv.org/pdf/2410.19012).

I searched the relevant passages of [private selection with heterogeneous sensitivities](https://arxiv.org/abs/2501.05309) and [private tuning with ex-post guarantees](https://arxiv.org/abs/2508.15183).

I also checked [arXiv 2609.21899](https://arxiv.org/html/2609.21899v1), dated 18 September 2026. Its subject is exponential-noise best-of-\(n\) sampling for inference-time language-model alignment. I found no theorem establishing the N2 or N1 costs.

**N2 prior-art verdict.** The exact expressions were absent from the sources I read. The arbitrary-law proof follows closely from the published PGF upper bounds and the published three-output construction. The closed forms require one additional scalar maximization.

### N1. Gaussian DP selection

#### N1(a)

The decisive source is [Koskela, Redberg and Wang, Theorem 4.1](https://arxiv.org/pdf/2402.06701).

That theorem permits a separate postprocessed pair \(q_y,q'_y\) for every output \(y\).

For hockey-stick divergence, its summand becomes

\[
Q'(y)
\left[
\frac{Q(y)}{Q'(y)}\omega(q_y)
-c\omega(q'_y)
\right]_+.
\]

GDP implies \(q_y\leq g(q'_y)\).

Maximizing separately over \(q'_y\) produces exactly \(Q'(y)B_c(Q(y)/Q'(y))\).

The remaining step is the standard Gaussian domination argument.

The paper proceeds to simpler distribution-specific bounds. I found no explicit statement of the Gaussian envelope integral there.

**Prior-art verdict. FOLLOWS EASILY FROM A NAMED SOURCE.**

#### N1(b)

Version 1 of Xiang et al. discusses continuous injective score evaluators. That restriction leaves the increasing and decreasing orders.

Versions 2 and 3 investigate more general orders. Section VI-C of [v3](https://arxiv.org/html/2402.13087v3) gives a nonmonotone score example with a weaker empirical attack. It explicitly raises the question of the most revealing score order.

The paper does not prove strict suboptimality of both monotone orders.

The theorem here applies to arbitrary measurable orders. The rank rearrangements used in the proof may be discontinuous.

I found no source establishing this universal strict inequality.

**Prior-art verdict. NOT FOUND.**

#### N1(c)

The probability of winning with a designated middle-ranked outcome already appears in the three-output constructions of Papernot and Steinke and Xiang et al.

The Gaussian construction adds a specific allocation of likelihood-ratio regions to the three ranks. It then optimizes two cuts.

I found no previous calculation establishing the twelve numerical gaps or the Gaussian attack with these cuts.

**Prior-art verdict. PARTLY KNOWN.**

### N4. The rare-candidate exponent

[Liu and Talwar, Theorem D.2](https://arxiv.org/pdf/1811.07971), establishes a near-two lower bound under a weak usefulness condition. Its formulation concerns selection among multiple private mechanisms. Its proof uses a packing argument.

[Papernot and Steinke, Appendix D.4](https://arxiv.org/pdf/2110.03620), explicitly uses the probability \(1-\phi(1-1/m)\) of considering a particular candidate. Their analysis provides a direct antecedent for the utility quantity.

[Cohen et al.](https://arxiv.org/pdf/2211.12063), dated 22 November 2022, study generalized selection and testing. Their privacy guarantees concern a richer interactive procedure.

[Talwar](https://arxiv.org/pdf/2410.19012), dated 22 October 2024, proves privacy and computation trade-offs for oracle repetition procedures. The utility requirements involve success probability and quantile improvement.

I found no statement of the universal bound with exponent \(1-\beta\) and the explicit constant in N4.

The proof becomes short after N2. The exact exponent and its matching TNB limit give N4 additional content beyond the factor-two observation.

**Prior-art verdict. PARTLY KNOWN.**

## Search coverage and unread sources

### Citation searches

I obtained the following citing-work records from OpenAlex. These counts refer to returned records.

| Cited paper | Records screened |
|---|---:|
| 2305.08846 | 236 |
| 2402.13087 | 13 |
| 2402.06701 | 2 |
| 2110.03620 | 182 |
| 1811.07971 | 163 |
| 2211.12063 | 6 |
| 2410.19012 | 0 |
| 2609.21899 | 0 |

For [2305.08846](https://openalex.org/W7133219637), I separately queried titles and abstracts containing user-level or group terminology. OpenAlex returned eleven matching records.

Semantic Scholar returned 200 citing records with titles and available abstracts for 2305.08846. I screened those for the same terminology.

Semantic Scholar also returned eleven citing titles for 2402.13087.

Further Semantic Scholar requests encountered HTTP 429. I did not obtain complete Semantic Scholar citation lists for the remaining papers.

These searches included title screening, abstract screening and selected full-text checks. I did not read every citing paper.

### Recent mathematical repositories and archives

| Source | Material examined | Finding |
|---|---|---|
| [Continuable Intelligence mathematical results](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results) | Complete catalogue and README guides for all 184 listed problem folders | No matching result |
| [The subsampled Gaussian privacy problem](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy) | Problem guide | Different privacy comparison |
| [mfine15/dp-theory-verified](https://github.com/mfine15/dp-theory-verified) | Repository README, manuscript descriptions and listed verification scope | No matching result |
| [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers) | Repository README and all sixteen catalogue sections, containing 24,831 released paper titles, dated 23 December 2026 | No matching result |
| [Drew Stone's research page](https://drewstone.github.io/research/) | Complete accessible research listing | No matching result |
| [Zenodo](https://zenodo.org/) | Publication dates from 23 September through 23 December 2026. Queries for differential privacy, differentially private, privacy auditing and private selection | No matching result |

The Zenodo search covered 424 results for differential privacy, 94 for differentially private, 16 for privacy auditing and two for private selection. These queries overlap. I screened metadata for 465 distinct records and the titles of three additional oversized records.

I also checked recent work on optimal local privacy channels, including the abstract of [arXiv 2612.28090](https://arxiv.org/abs/2612.28090), dated 17 December 2026.

### Not read

* **eprint.iacr.org — not read.**
* **OpenReview — not read.**
* **Project Euclid — not read.**
* Google Scholar — not read.
* The full NDSS camera-ready paper — not read in full.
* A separate Chua et al. paper specifically proving user-level audit guarantees — not identified.
* The underlying Lean declarations and proofs of every paper in the three external repositories — not read.
* The full texts of every citing paper and every Zenodo record — not read.

All downloaded research content was processed in memory. I saved no papers. I made no project edits outside `scratch/night5/codex_new/`.

The numerical scripts are `audit.py`, `large.py`, `selection.py`, `order.py`, `table_iv.py` and `rare.py`. I used an existing Python environment with NumPy, SciPy and mpmath after the requested `uv run` command encountered cache permissions.

## Value for language-model training and publication risk

N3 gives a valid one-run audit for language-model training with independent canary bits grouped by user under pure user-level DP. Its dependent-tail counterexample explains why an independent-user calibration can overstate evidence of a privacy violation. N1 supplies a stronger Gaussian selection attack and a tighter accountant when the base training mechanism has a justified GDP guarantee. N2 and N4 quantify the privacy cost and utility limits of pure-DP tuning procedures, with limited direct applicability to approximate-DP training. Within the next several weeks, I judge independent publication most likely for N2 and N1(a), moderately likely for N1(b), N1(c) and N4, and least likely for N3(d).