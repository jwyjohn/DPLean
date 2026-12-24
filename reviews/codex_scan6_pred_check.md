# codex review (private prediction check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan6_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan6.md`; its claim names differ from the theorem names of the final document `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| 1. PMixED Theorem 5.1, without subsampling | **FALSE**. Exact counterexample | NOT FOUND | [Steinke, Lemma 33.7, October 2022](https://arxiv.org/pdf/2210.00597) | Medium |
| 1. Unbounded divergence for every finite order, positive radius and \(N\ge2\) | **FULLY PROVED** | NOT FOUND | [Mironov, Proposition 11, February 2017](https://arxiv.org/pdf/1702.07476) | Medium |
| 1. PMixED with the specific Table 1 Poisson parameters | **FULLY PROVED**, for the mathematical token mechanism and the 80 versus 79 comparison | NOT FOUND | [PMixED, June 2024](https://aclanthology.org/2024.naacl-long.247.pdf) | Low |
| 1b. DP-Fusion Algorithm 1 with deletion of a group | **FALSE** as a guarantee of the printed privacy budget | NOT FOUND | [DP-Fusion, February 2026](https://arxiv.org/pdf/2507.04531) | Medium |
| 1b. DP-Fusion Theorem 4, including its Definition 4 premise | **FALSE** as stated. A separate counterexample satisfies the premise | NOT FOUND | [ICLR 2026 proceedings](https://proceedings.iclr.cc/paper_files/paper/2026/file/f5198bc255e1d5f959edd6d1d1a86fab-Paper-Conference.pdf) | Medium |
| 2. Exact three-point extremizer under deletion | **FULLY PROVED** | FOLLOWS EASILY | [Ghazi and Issa, Theorem 4, November 2023](https://arxiv.org/pdf/2311.01553) | High |
| 2. Exact adaptive composition under deletion | **FULLY PROVED** | FOLLOWS EASILY | [Zhu, Dong and Wang, Theorems 10 and 11, June 2021](https://arxiv.org/pdf/2106.08567) | High |
| 2. Replacement formulas | **FULLY PROVED**, with a qualification concerning simultaneous extremizers | PARTLY KNOWN | [Ghazi and Issa, November 2023](https://arxiv.org/pdf/2311.01553) | Medium |
| 3. Exact finite-vocabulary softmax Rényi divergence, including unreachable odds | **FULLY PROVED** | PARTLY KNOWN | [Harrison and Manurangsi, Theorem 26, October 2025](https://arxiv.org/pdf/2510.25746) | Medium |
| 4. Adaptive softmax can exceed every fixed product | **FULLY PROVED** | FOLLOWS EASILY | [Dong, Durfee and Rogers, Lemma 6.4, September 2019](https://arxiv.org/pdf/1909.13830) | High |
| 5. Uniform mixing and its exact product curve | **FULLY PROVED** | KNOWN | [Differentially Private Decoding in Large Language Models, September 2022](https://arxiv.org/pdf/2205.13621) | High |

## Part A. PMixED

### 1. The published statement

**Verdict: THEOREM FALSE AS STATED.**

I checked [arXiv 2403.15638v3](https://arxiv.org/abs/2403.15638), dated 26 April 2024, and the [NAACL 2024 proceedings paper](https://aclanthology.org/2024.naacl-long.247.pdf), pages 4390–4404. The arXiv record lists v3 as its latest version.

The relevant definitions and assumptions are as follows.

* Section 3.2 specifies add/remove adjacency.
* Section 4.2 partitions the training dataset into disjoint subsets. Each subset produces one fine-tuned model.
* Section 5 identifies removal of a subset with removal of its model.
* The public model is shared.
* Algorithm 1 samples each model independently with probability \(q\). It uses the public distribution when the selected set is empty.
* Theorem 5.1 concerns the case \(q=1\).
* Equation (5) maximizes \(\lambda_i\in[0,1]\) subject to a symmetric Rényi constraint at one supplied order \(\alpha>1\).
* The released object is a token sampled from the arithmetic mean of the projected distributions.

Write

\[
M_\alpha(P,Q)=\sum_x P(x)^\alpha Q(x)^{1-\alpha},
\qquad
D_\alpha(P\|Q)=\frac{\log M_\alpha(P,Q)}{\alpha-1}.
\]

Write \(D_\alpha^\leftrightarrow\) for the maximum of the two directions.

For public law \(R\), the projection is

\[
U_i=\lambda_i p_i+(1-\lambda_i)R,
\qquad
D_\alpha^\leftrightarrow(U_i,R)\le\alpha\beta.
\]

For \(N>1\), Equation (6) permits

\[
\beta\le
\frac{\log(Ne^{(\alpha-1)\epsilon_G/T}+1-N)}
{4(\alpha-1)\alpha}.
\]

The theorem concludes that one token satisfies \((\alpha,\epsilon_G/T)\)-RDP.

Equivalently, its asserted upper bound at fixed \(\beta\) is

\[
B_N(\alpha,\beta)=
\frac1{\alpha-1}
\log\left(
\frac{N-1+e^{4(\alpha-1)\alpha\beta}}N
\right).
\tag{1}
\]

Both published versions contain the same problematic forward-divergence argument. The arXiv version also supplies a reverse-divergence argument using the same triangle step.

I found no assumption requiring a bound at every Rényi order. I found no positive lower bound on the mixture's public weight. The theorem allows arbitrary fine-tuning procedures. The displayed mathematical mechanism permits the counterexample.

### 2. Exact reconstruction of the note's certificate

All distributions below have two outcomes. I specify the probability of the first outcome. The second probability is its complement.

For \(x,y\in(0,1)\), define

\[
F(x,y)=
\frac{x^2}{y}+\frac{(1-x)^2}{1-y}
=1+\frac{(x-y)^2}{y(1-y)}.
\]

Thus \(F(x,y)=e^{D_2(x\|y)}\).

I used the following exact rational values.

| Distribution | First outcome |
|---|---:|
| Public \(R\) | \(1/10^8\) |
| Private \(U\) | \(22/10^6\) |
| Private \(G\) | \(21/10^{16}\) |
| Full ensemble \(P=(U+G)/2\) | \(220000000021/20000000000000000\) |
| Deleted ensemble \(Q=G\) | \(21/10^{16}\) |

Set

\[
c=\frac{1311}{1250}=1.0488,
\qquad
\alpha=2,\quad
\beta=\tfrac12\log c.
\]

The projection constraint is exactly \(F\le c\) in each direction.

The four rational checks give the following results. The decimals only display the values.

| Moment | Exact comparison | Decimal |
|---|---|---:|
| \(F(U,R)\) | \(11648400/11111111<c\) | 1.048356010484 |
| \(F(R,U)\) | \(73333331867/73331720000<c\) | 1.000021980488 |
| \(F(G,R)\) | \(<c\) | 1.000000010000 |
| \(F(R,G)\) | \(219999995800000000/209999999999999559<c\) | 1.047619027619 |

Consequently, \(\lambda_U=\lambda_G=1\). Each private distribution already satisfies the constraint.

For the claimed budget \(\epsilon_G/T=0.1\), Equation (6) holds because

\[
c^4=1.2099591683444736
<1.21
<2e^{1/10}-1.
\]

The last inequality follows from the first three terms of the positive exponential series.

The actual forward moment is

\[
\boxed{
F(P,Q)=
\frac{48400839990759999998677}
{839999999999998236}
=57620.047608047740\ldots
}
\]

The reverse moment is

\[
F(Q,P)=1.00001100012099818\ldots
\]

Therefore,

\[
D_2(P\|Q)=10.961625834879895\ldots,
\]

\[
D_2(Q\|P)=0.00001100006049729\ldots.
\]

The claimed moment bound is

\[
e^{0.1}=1.105170185988\ldots.
\]

The forward direction violates it.

The rational certificate in the note is correct.

### 3. A shorter exact certificate for Lean

A much smaller example gives the same contradiction.

Take

\[
R=\frac1{100},\qquad
U=\frac1{10},\qquad
G=\frac1{10000}.
\]

Set

\[
\alpha=2,\quad N=2,\quad
e^{2\beta}=2,\quad
e^{\epsilon_G/T}=\frac{17}{2}.
\]

All four projection inequalities hold:

\[
F(U,R)=\frac{20}{11}<2,
\qquad
F(R,U)=\frac{109}{100}<2,
\]

\[
F(G,R)=\frac{10099}{10000}<2,
\qquad
F(R,G)=\frac{200}{101}<2.
\]

The full ensemble has first probability

\[
P=\frac{1001}{20000}.
\]

Deletion gives \(Q=1/10000\).

Equation (6) holds with equality, since

\[
2\cdot\frac{17}{2}-1=16=2^4.
\]

The actual moment is

\[
\boxed{
F(P,Q)=\frac{115333}{4444}
>\frac{17}{2}.
}
\]

This certificate needs only rational arithmetic. It also refutes Lemma 4.1 directly through \(F(U,G)>16\).

### 4. The exact proof failure

PMixED uses the decomposition

\[
P=\left(1-\frac1N\right)Q+\frac1N U.
\]

Convexity gives

\[
M_\alpha(P,Q)
\le 1-\frac1N+\frac1N M_\alpha(U,Q).
\]

This step is valid.

The proof then asserts

\[
D_\alpha(U\|Q)\le4\alpha\beta.
\tag{2}
\]

This is Equation (8) of Theorem 5.1. The arXiv reverse proof uses the corresponding argument at Equation (10).

The cited result is [Steinke, Lemma 33, item 7, pages 47–48](https://arxiv.org/pdf/2210.00597).

Its concentrated-privacy conclusion requires the input inequalities at **every order greater than one**.

Its more general inequality is

\[
D_\alpha(P\|S)
\le
\frac{\alpha}{\gamma-1}
D_{\alpha(\gamma-1)/(\gamma-\alpha)}(P\|R)
+D_\gamma(R\|S),
\qquad \gamma>\alpha.
\tag{3}
\]

Both divergences on the right generally have higher orders.

[Mironov, Proposition 11](https://arxiv.org/pdf/1702.07476) gives the corresponding Hölder inequality.

PMixED's Appendix C.5 can be read as a universally quantified statement. Under that reading, the lemma itself is valid. Its application to the output of Equation (5) lacks the necessary hypotheses.

Lemma 4.1 explicitly makes the fixed-order implication. That implication is false.

### 5. Complete proof of unboundedness

Let \(N\ge2\), \(\alpha>1\), and \(R_*>0\). Set

\[
C=e^{(\alpha-1)R_*}>1.
\]

Choose \(a,b>0\) such that

\[
a^\alpha<C-1,
\qquad
b^{1-\alpha}<C-1.
\]

For \(0<\eta<1\), define binary laws with first probabilities

\[
R_\eta=\eta,
\quad
U_\eta=a\eta^{(\alpha-1)/\alpha},
\quad
G_\eta=b\eta^{\alpha/(\alpha-1)}.
\]

For sufficiently small positive \(\eta\), all three probabilities lie strictly between zero and one.

The first-outcome contributions to the four moments are

\[
U_\eta^\alpha R_\eta^{1-\alpha}=a^\alpha,
\]

\[
R_\eta^\alpha U_\eta^{1-\alpha}
=a^{1-\alpha}\eta^{(2\alpha-1)/\alpha},
\]

\[
G_\eta^\alpha R_\eta^{1-\alpha}
=b^\alpha\eta^{(2\alpha-1)/(\alpha-1)},
\]

\[
R_\eta^\alpha G_\eta^{1-\alpha}=b^{1-\alpha}.
\]

Every second-outcome contribution tends to one.

Hence the four moments converge respectively to

\[
1+a^\alpha,\quad 1,\quad 1,\quad 1+b^{1-\alpha}.
\]

All four limits are strictly below \(C\). Therefore every projection constraint holds for sufficiently small positive \(\eta\).

Take one model with law \(U_\eta\) and \(N-1\) models with law \(G_\eta\). Then

\[
P_\eta=\frac{U_\eta+(N-1)G_\eta}{N},
\qquad
Q_\eta=G_\eta.
\]

The first outcome alone gives

\[
\begin{aligned}
M_\alpha(P_\eta,Q_\eta)
&\ge
N^{-\alpha}U_\eta^\alpha G_\eta^{1-\alpha}\\
&=\frac{a^\alpha b^{1-\alpha}}{N^\alpha\eta}.
\end{aligned}
\]

The right side tends to infinity. Taking logarithms proves the claim.

For vocabulary size \(V>2\), split the second outcome into \(V-1\) positive pieces in the same proportions for every law. Every Rényi moment remains unchanged.

The same example works for replacement if the first model is replaced by another copy of \(G_\eta\).

For a fixed public law with a positive minimum probability, the feasible set is bounded away from the relevant singularities. The unboundedness concerns uniform guarantees over public laws.

### 6. The unsampled 1,024-token example

I independently verified the approximate-DP failure at the paper's other Table 1 parameters.

Use

\[
N=80,\quad \alpha=3,\quad T=1024,\quad
\epsilon=8,\quad\delta=10^{-5},\quad q=1.
\]

The RDP budget obtained from Appendix C.3 is

\[
d=\frac{8-\log(2/3)+\tfrac12\log(3\cdot10^{-5})}{1024}.
\]

Thus \(d=0.003123348164\ldots\).

Put \(K=e^{2d}\). Exact exponential-series bounds establish

\[
1.006266<K<1.006267.
\]

The following rational probabilities work:

\[
R=1.585\cdot10^{-8},
\qquad
U=\frac{299489652479}{10^{17}},
\qquad
G=\frac{306797}{5\cdot10^{16}}.
\]

For each private law \(X\), I checked the sufficient rational condition

\[
\max\{M_3(X,R),M_3(R,X)\}^4
<
1+n(1.006266-1).
\]

I used \(n=80\) for \(U\) and \(n=79\) for \(G\). Thus all models retain weight one even when the smaller ensemble recalculates its radius.

Write

\[
p=\frac{U+79G}{80},
\qquad q'=G.
\]

For the event of at least one occurrence of the first token,

\[
\begin{aligned}
\delta(8)
&\ge 1-(1-p)^{1024}
-e^8[1-(1-q')^{1024}]\\
&\ge 1024p-\binom{1024}{2}p^2-2981\cdot1024q'\\
&>1.96099\cdot10^{-5}.
\end{aligned}
\]

This exceeds the claimed \(10^{-5}\).

With a common radius calculated for \(80\), I obtained a lower bound of \(1.97114\cdot10^{-5}\).

### 7. The default Poisson configuration

The published proof of Section 5.2 is insufficient. Its base guarantee is false. Its use of a radius depending on the realized sample size also requires additional justification.

I obtained a separate proof for the specific Table 1 configuration.

**The following mathematical mechanism satisfies the stated budget:**

* An ensemble of 80 models compared with deletion of one model.
* Independent sampling with probability \(q=0.03\).
* Order three.
* The size-dependent radius rule in Section 5.2 and the public `ensemble.py` implementation.
* Exact projection.
* A fresh sampling decision for each token.
* Only the sampled token is released.

The proof does not require the disputed triangle inequality.

#### 7.1 Conditional distributions

Use densities relative to the public law. Let \(E\) denote expectation under that law.

Define

\[
\pi_s=\binom{79}{s}q^s(1-q)^{79-s},
\qquad 0\le s\le79,
\]

and put \(\pi_{80}=0\).

Let \(g_s\) be the mean density of the 79 common models projected using the radius for sample size \(s\). Set \(g_0=1\).

Let \(u_s\) be the additional model's projected density for size \(s\).

The mean over a uniformly selected subset equals the population mean. Therefore the smaller ensemble has density

\[
Q=\sum_{s=0}^{79}\pi_sg_s.
\]

Conditional on inclusion of the additional model, the density is

\[
R=\sum_{s=1}^{80}\pi_{s-1}
\left(\frac{s-1}{s}g_s+\frac1s u_s\right).
\]

The full ensemble has density

\[
P=(1-q)Q+qR.
\]

These identities hold after integrating over the sampling randomness.

#### 7.2 Rational upper bounds for the radii

Let \(z_s=e^{\beta_s}\). The size-dependent radius rule is equivalent to

\[
1+3q^2(1-q)x_s+q^3y_s\le K,
\]

where

\[
(x_s,y_s)=
\begin{cases}
(z_s^2-1,z_s^6-1),&s=1,\\[2mm]
((z_s^8-1)/s,(z_s^{24}-1)/s),&s>1.
\end{cases}
\]

For each \(s=1,\ldots,80\), let \(Z_s\) be the smallest multiple of \(10^{-6}\) in \([1,2]\) for which the left side exceeds \(1.006267\). Set \(Z_0=1\).

Monotonicity gives \(z_s<Z_s\).

The actual order-three projection constraint and Jensen's inequality give

\[
\|g_s\|_3,\ \|u_s\|_3\le Z_s^2,
\qquad
E[g_s^{-2}]\le Z_s^6.
\]

Define

\[
t=1.27,\quad w=\pi_0,\quad L=1+q(t-1).
\]

Set

\[
d_0=-tw,
\qquad d_s=\frac{s-1}{s}\pi_{s-1}-t\pi_s.
\]

Write \(R-tQ=A-C\), where

\[
A=\sum_{s=1}^{80}\frac{\pi_{s-1}}s u_s+
\sum_{s=0}^{80}(d_s)_+g_s,
\]

\[
C=\sum_{s=0}^{79}(-d_s)_+g_s.
\]

Both densities are nonnegative. In particular, \(C\ge tw\).

The following finite rational inequalities are the numerical certificate. All were checked using fractions.

| Quantity | Certified bound |
|---|---:|
| \(w\) | \(>0.09\) |
| \(a=\sum_{s=1}^{80}\pi_{s-1}Z_s^2/s+\sum_s(d_s)_+Z_s^2\) | \(<0.8374\) |
| \(b=\sum_{s=0}^{79}(-d_s)_+^2/\pi_s\) | \(<0.7342\) |
| \(J=(\sum_{s=1}^{79}\pi_s/Z_s^3)^{-2}\) | \(<6.36\) |
| \(M=\sum_{s=0}^{79}\pi_sZ_s^2\) | \(<1.847\) |
| \(E A=\sum_{s=1}^{80}\pi_{s-1}/s+\sum_s(d_s)_+\) | \(>0.442\) |

Minkowski gives \(\|A\|_3\le a\) and \(\|Q\|_3\le M\).

Pointwise Cauchy gives

\[
E[C^2/Q]\le b.
\]

Put \(Y=Q-w\). Jensen's inequality for the inverse square, using weights proportional to \(\pi_s/Z_s^3\), gives

\[
E[Y^{-2}]\le J.
\]

Indeed, write \(H=\sum_{s\ge1}\pi_s/Z_s^3\). Then

\[
Y=H\sum_{s\ge1}\frac{\pi_s/Z_s^3}{H}Z_s^3g_s.
\]

Apply convexity and use \(E[g_s^{-2}]\le Z_s^6\).

Hölder also gives

\[
EA\le(E[A/Q])^{2/3}(E[AQ^2])^{1/3},
\]

and \(E[AQ^2]\le aM^2\). Hence

\[
2E[AC/Q]\ge
2tw\frac{(EA)^{3/2}}{\sqrt a M}>0.039.
\]

#### 7.3 Forward divergence

The following scalar inequality is sufficient:

\[
\frac{x^2}{y}+0.01\frac{x^3}{y^2}
\le 2x^3+\frac{0.074}{(y-0.09)^2}
\qquad(x\ge0,\ y>0.09).
\tag{4}
\]

For fixed \(y\), maximize

\[
x^2/y-(2-0.01/y^2)x^3
\]

over \(x\ge0\). Its maximum is

\[
\frac{4y}{27(2y^2-0.01)^2}.
\]

Thus (4) follows from positivity of

\[
B(y)=27(0.074)(2y^2-0.01)^2-4y(y-0.09)^2.
\]

Here is a finite polynomial certificate.

For each interval \([a,b]\) below, substitute \(y=(a+bv)/(1+v)\), multiply by \((1+v)^4\), and take coefficients in increasing degree.

| Interval | Five coefficients |
|---|---|
| \([0.09,0.18]\) | 0.00007680312, 0.00110992896, 0.00245174688, 0.00106233984, 0.00016807392 |
| \([0.18,0.21]\) | 0.00016807392, 0.00054228096, 0.00064875168, 0.00039032064, 0.00012224952 |
| \([0.21,0.30]\) | 0.00012224952, 0.0007850304, 0.003523176, 0.00715824, 0.0048222 |

For \(y=0.3+v\), the coefficients are

\[
0.0048222,\quad0.134784,\quad1.35576,\quad5.5904,\quad7.992.
\]

Every coefficient is positive. This proves (4).

Now \(P=LQ+q(A-C)\). Expand its third moment:

\[
\begin{aligned}
M_3(P,Q)
={}&L^3-3q(t-1)L^2\\
&+3q^2L E[(A-C)^2/Q]\\
&+q^3 E[(A-C)^3/Q^2].
\end{aligned}
\]

Use \((A-C)^3\le A^3\), \(q/(3L)<0.01\), and (4).

Since \(Q-0.09\ge Y\), the resulting bound is

\[
\begin{aligned}
M_3(P,Q)
&\le L^3-3q(t-1)L^2\\
&\quad+3q^2L
\left(2a^3+0.074J+b-0.039\right)\\
&<1.006172031<K.
\end{aligned}
\]

#### 7.4 Reverse divergence

The elementary bound

\[
\frac{Y^2}{(w+Y)^3}\le\frac4{27w}
\]

implies

\[
E[Q^{-3}]\le\frac{4J}{27w}<2.19^3.
\]

Hölder gives \(E[A^2/Q]\le2.19a^2\). Therefore

\[
E[(R-Q)^2/Q]
\le 2.19a^2+b-(t-1)^2.
\]

Write \(X=q(R/Q-1)\). Then \(X\ge-q\) and \(E_Q X=0\).

Use the identity

\[
(1+X)^{-2}
=1-2X+X^2\frac{3+2X}{(1+X)^2}.
\]

The last coefficient decreases on \(X\ge-q\). Consequently,

\[
\begin{aligned}
M_3(Q,P)
&\le1+\frac{q^2(3-2q)}{(1-q)^2}
\left(2.19a^2+b-(t-1)^2\right)\\
&<1.006178443<K.
\end{aligned}
\]

Both order-three divergences are below \(d\). Adaptive RDP composition and Appendix C.3 give the stated \((8,10^{-5})\) guarantee for 1,024 tokens.

**Scope.** This proves the specific 80 versus 79 configuration. It leaves the general subsampling theorem unresolved. In fact, continuity at \(q=1\) transfers strict unsampled violations to some sampling probabilities below one.

The implementation's `np.random.choice` call uses sampling with replacement by default. The conditional mean identity above still holds for that operation. Floating-point bisection, numerical underflow and the release of evaluation statistics require separate analysis. I have proved the ideal token mechanism.

### 8. A minimal repair of Theorem 5.1

For a target order \(\alpha>1\), it suffices to impose the two directional conditions

\[
D_{2\alpha-1}(U_i\|R)\le(2\alpha-1)\beta,
\]

\[
D_{2\alpha}(R\|U_i)\le2\alpha\beta.
\]

Apply (3) with \(\gamma=2\alpha\). This gives

\[
\begin{aligned}
D_\alpha(U_i\|Q)
&\le
\frac{\alpha}{2\alpha-1}
D_{2\alpha-1}(U_i\|R)
+D_{2\alpha}(R\|Q)\\
&\le4\alpha\beta.
\end{aligned}
\]

Quasi-convexity supplies the required bounds for \(Q\). Exchanging \(U_i\) and \(Q\) gives the reverse inequality.

Joint convexity of \(M_\alpha\) now proves (1) in both directions.

This repair retains the printed bound. It needs two higher-order checks for the target order. A symmetric all-orders concentrated-privacy condition also suffices.

### 9. Public wording for PMixED

> The fixed-order projection in Equation (5) does not imply Lemma 4.1 or the privacy guarantee of Theorem 5.1. The argument at Equation (8) requires additional Rényi orders. A binary example satisfies all four projection inequalities and violates the claimed order-two guarantee. The default Poisson configuration admits a separate analysis.

## Part A. DP-Fusion

### 10. The published statement and the adjacency issue

**Verdict: THEOREM FALSE AS STATED.**

I checked [arXiv 2507.04531v4](https://arxiv.org/abs/2507.04531), dated 1 February 2026, and the [ICLR 2026 proceedings paper](https://proceedings.iclr.cc/paper_files/paper/2026/file/f5198bc255e1d5f959edd6d1d1a86fab-Paper-Conference.pdf).

The key statements agree.

Algorithm 1 takes a document partitioned into public tokens and \(m\) private groups. For each generated token it computes:

1. The public law \(R\), using the redacted document.
2. A private law for each group, revealing that group alone.
3. A maximal mixture weight satisfying the symmetric Rényi constraint against \(R\).
4. The arithmetic mean of the resulting \(m\) distributions.

The prose restricts \(\lambda_i\) to \([0,1]\). The implementation checks \(\lambda_i=1\) explicitly. The algorithm specifies \(\alpha=2\). The theorem allows \(\alpha>1\).

There is no model subsampling.

Definition 3 treats presence or absence of all tokens in a group as adjacency. Definition 4 assumes that the **output laws on adjacent documents** satisfy

\[
D_\alpha^\leftrightarrow(M(D),M(D'))\le\alpha\beta_i.
\tag{5}
\]

Theorem 4 assumes Definition 4 and claims

\[
\epsilon_i=
\frac{T}{\alpha-1}
\log\left(
\frac{m-1+e^{4(\alpha-1)\beta_i}}m
\right)
+\frac{\log(1/\delta)}{\alpha-1}.
\tag{6}
\]

The theorem gives a reference to PMixED for its proof. Both published versions print \(4\beta_i\). PMixED uses \(4\alpha\beta_i\).

The projection constraint and (5) concern different pairs of distributions.

There is a further issue. Two distinct operations are possible when a private group disappears:

* Delete its distribution and divide by \(m-1\).
* Retain its position in the ensemble and use the public distribution there.

The official multi-group [research implementation](https://github.com/spotai-mbzuai/DP-Fusion-DPI) supports the first interpretation. I read the inference source at commit `58046aa5aaf337597e3e084296ba593ea9c72972`.

The redaction function constructs private versions for entity types present in the document. The inference function divides by the number of private versions supplied.

A fixed collection of empty positions would define a different mathematical mechanism. Section 14 proves its guarantee.

### 11. Exact reconstruction of the note's example

Take

\[
m=8,\quad \alpha=2,\quad \beta_i=0.01,\quad
T=900,\quad\delta=0.001.
\]

The printed epsilon is

\[
\epsilon_*
=900\log\left(\frac{7+e^{0.04}}8\right)+\log1000
=11.487296368193\ldots.
\]

The following exact rational probabilities reproduce the stated lower bound.

| Law | First probability |
|---|---:|
| Public \(R\) | \(10^{-6}\) |
| Changed group \(U\) | \(0.00014313\) |
| Each of seven common groups \(G\) | \(0.0000000000495\) |
| Full average \(P\) | \(0.0000178912933125\) |
| Deleted average \(Q\) | \(0.0000000000495\) |

The literal rounded probabilities printed in Section 1.5 of the note, \(0.00014\) and \(5\cdot10^{-11}\), give a lower bound of approximately \(0.01124066\) at \(\epsilon_*\).

The more precise rational probabilities above give the following projection checks.

| Moment | Value |
|---|---:|
| \(F(U,R)\) | 1.020200957101 |
| \(F(R,U)\) | 1.000141157190 |
| \(F(G,R)\) | 1.000000999902 |
| \(F(R,G)\) | 1.020200020253 |

Each is strictly below

\[
e^{0.02}=1.020201340026\ldots.
\]

I certified this using rational lower bounds on the exponential series. Every weight is one.

For the neighbouring output distributions,

\[
F(P,Q)=
\frac{10512970102211393}{1407999999930304}
=7.46659808432655\ldots,
\]

\[
F(Q,P)=1.00001789151441\ldots.
\]

Hence

\[
D_2(P\|Q)=2.010439485016\ldots,
\]

\[
D_2(Q\|P)=0.00001789135436\ldots.
\]

The per-token quantity in (6) is approximately \(0.00508838\).

Use constant conditional distributions for all 900 tokens. Let \(E\) be the event that the first outcome occurs at least once.

Then

\[
P^{900}(E)=1-(1-P)^{900},
\qquad
Q^{900}(E)=1-(1-Q)^{900}.
\]

Exact rational bounds give

\[
P^{900}(E)=0.0159733589191588\ldots,
\]

\[
Q^{900}(E)=4.4549999008751\cdot10^{-8}.
\]

Consequently,

\[
\boxed{\delta(\epsilon_*)\ge0.0116310859271\ldots}
\]

and

\[
\boxed{\delta(11.49)\ge0.0116193301352\ldots.}
\]

There is also a short certificate that avoids the 900th powers. Since \(e^{11.49}<98000\),

\[
\begin{aligned}
\delta(11.49)
&\ge900P-\binom{900}{2}P^2-98000\cdot900Q\\
&=0.01160676818307984\ldots\\
&>0.0116.
\end{aligned}
\]

The first inequality uses the two-term Bonferroni bound and the union bound.

This proves failure of the advertised algorithm guarantee under deletion.

**Definition 4 excludes this particular example.** Its forward output divergence exceeds \(0.02\). The note correctly noticed this distinction.

### 12. A counterexample satisfying Definition 4

The conditional theorem also fails. The following example uses the same public law on both documents. It keeps every unaffected group distribution unchanged.

Use

\[
m=8,\quad\alpha=2,\quad\beta_i=0.01,\quad T=900.
\]

Set

\[
R=10^{-6},\qquad
U=0.00014,\qquad
G=1.6\cdot10^{-8}.
\]

Every group passes both projection constraints. The four order-two moments are

\[
1.019321019321\ldots,\quad
1.000138026467\ldots,\quad
1.000000968257\ldots,\quad
1.000060516001\ldots.
\]

Again, every weight is one.

The two output probabilities are

\[
P=\frac{U+7G}{8}=\frac{8757}{500000000},
\qquad Q=G.
\]

The output moments are

\[
F(P,Q)=\frac{4076544937}{3999999936}
=1.019136250556\ldots,
\]

\[
F(Q,P)=1.000017482321\ldots.
\]

Thus

\[
D_2(P\|Q)=0.0189554553671\ldots<0.02,
\]

\[
D_2(Q\|P)=0.0000174821680\ldots<0.02.
\]

This satisfies Definition 4.

For completeness, take a document domain containing the eight-group document and each of its eight possible single-group deletions. The documents with seven groups have no edges between themselves under Definition 3.

Deleting any one of the seven common groups yields probability

\[
P'=(U+6G)/7.
\]

I checked both additional moments:

\[
F(P,P')<1.000000313,\qquad
F(P',P)<1.000000357.
\]

Definition 4 therefore holds on every edge of this domain, for every group, at every history.

Theorem 4 permits every \(\delta\in(0,1)\). Set

\[
\delta=3\cdot10^{-7}.
\]

Let \(E_3\) be the event of exactly three occurrences of the first token.

Write

\[
B(x)=\binom{900}{3}x^3(1-x)^{897}.
\]

I certified

\[
\left(\frac{7+e^{0.04}}8\right)^{900}<98.
\]

Thus the epsilon in (6) satisfies

\[
e^{\epsilon_i}<98/\delta.
\]

The event probabilities are

\[
B(P)=6.4041349114575\cdot10^{-7},
\]

\[
B(Q)=4.9599923016791\cdot10^{-16}.
\]

The rational comparison gives

\[
\begin{aligned}
B(P)-e^{\epsilon_i}B(Q)
&>B(P)-\frac{98}{\delta}B(Q)\\
&>4.7838707595\cdot10^{-7}\\
&>\delta.
\end{aligned}
\]

This refutes the conditional guarantee.

The logical problem is that Definition 4 grants a per-token RDP budget of \(0.02\). Formula (6) charges approximately \(0.00508838\). The additional reduction requires a structural argument beyond Definition 4.

### 13. A second conditional example at the printed experimental parameters

There is a separate issue involving the public context.

The paper pads redacted spans to preserve length within a document. Definition 3 permits adding or removing tokens between documents. It does not explicitly require that every common model view remain invariant across this operation.

Consider a model whose public output is always \(1/2\). Its private output depends on the total number of positions in the padded document.

Let every private group produce \(0.535\) on an eight-group document. Let every private group produce \(0.465\) on a seven-group document.

All these distributions satisfy both projection constraints with \(\alpha\beta_i=0.02\). The entire domain can be defined by parity of the number of private positions. Every output law is one of those two distributions.

The adjacent output moments in both directions equal

\[
\frac{10147}{9951}=1.019696512913\ldots<e^{0.02}.
\]

Thus Definition 4 holds globally.

For 900 independent tokens, take the event of exactly 500 first outcomes. Its probabilities are

\[
0.0124372864680880\ldots
\]

and

\[
1.01074761312565\cdot10^{-8}.
\]

At \(\epsilon=11.49\), the event gives

\[
\delta\ge0.0114467538072\ldots>0.001.
\]

This example relies on length-dependent common views. It is excluded by an explicit assumption that the public template and every unaffected view are identical on adjacent inputs.

The example in Section 12 already establishes the failure with unchanged common laws on its specified domain.

### 14. The fixed-position interpretation

Suppose all \(m\) positions are retained. The deleted group contributes the public distribution \(R\). All other views and their mixture weights remain unchanged.

Let \(G\) be the average of the common \(m-1\) private laws. Then

\[
P=\frac{m-1}{m}G+\frac1m U,
\qquad
Q=\frac{m-1}{m}G+\frac1m R.
\]

Joint convexity of the power perspective gives

\[
M_\alpha(P,Q)
\le
\frac{m-1}{m}+\frac1m M_\alpha(U,R).
\]

The reverse inequality follows by exchanging \(U\) and \(R\).

Therefore the correct per-token upper bound is

\[
\boxed{
\frac1{\alpha-1}\log
\left(
\frac{m-1+e^{(\alpha-1)\alpha\beta_i}}m
\right).
}
\tag{7}
\]

At \(\alpha=2\), this is stronger than (6).

For the precise rational example of Section 11, retaining the public position gives

\[
D_2(P\|Q)=0.00252106223\ldots.
\]

The claimed order-two bound then holds.

For arbitrary \(\alpha>1\), replacing \(4\beta_i\) by \(\alpha\beta_i\) in the exponent of (6) supplies the correct fixed-position formula.

The unrestricted order quantifier matters. For example, take \(m=1,\alpha=8\), private probability \(0.9\), public probability \(0.1\), and \(8\beta=\log9\). The projection and Definition 4 both hold. With \(T=10,\delta=0.1\), formula (6) permits a likelihood multiplier below \(2\cdot3^{10}\). The event of ten first outcomes gives

\[
0.9^{10}-2\cdot3^{10}0.1^{10}
=0.3486666303>0.1.
\]

This last example concerns the general-order wording of the theorem. Algorithm 1 itself specifies order two.

### 15. Proof failure and repairs

There are three distinct issues.

1. The projection checks divergence against the public distribution. Definition 4 checks divergence between neighbouring outputs.
2. Under deletion, the cited PMixED proof invokes the invalid fixed-order triangle step.
3. Theorem 4 uses \(4\beta_i\) in the exponent. The cited PMixED bound uses \(4\alpha\beta\). Heterogeneous group budgets also require control over the other groups.

A valid consequence of Definition 4 alone is

\[
\boxed{\epsilon_i=T\alpha\beta_i+
\frac{\log(1/\delta)}{\alpha-1}.}
\]

This follows from adaptive RDP composition and conversion.

The fixed-position mechanism of Section 14 permits the stronger bound (7). It requires a shared public template and invariant common distributions.

For actual deletion, a common density-ratio constraint gives the exact result in Part B.

I also checked the released research implementation's divergence calculation. It clamps probabilities below \(10^{-10}\) during the divergence computation. The sampling law uses the original mixtures. Consequently, the numerical predicate can differ from the mathematical projection predicate. The implementation also supplies the bisection routine with a divergence threshold directly. I have not equated its command-line parameter convention with the paper's \(\beta_i\) convention.

### 16. Public wording for DP-Fusion

> Under group deletion with renormalization, Algorithm 1's per-group projection does not imply Definition 4. Explicit binary distributions violate the advertised 900-token guarantee at the reported order and budget. A separate example satisfies Definition 4 and violates Theorem 4's composition formula. Retaining an empty group's public distribution gives a valid order-two bound under invariant common views.

### 17. Search for earlier reports

I found no public report of either exact counterexample.

The closest sources I checked are as follows.

**AdaPMixED.** [ArXiv 2410.02016, 2 October 2024](https://arxiv.org/pdf/2410.02016). Theorem 3.1 repeats the PMixED bound. Appendix A.5 repeats the triangle statement. Its proof uses the same fixed-order argument. Its discussion recognizes looseness. It gives no correction to the order quantifier.

The directly calculated divergence between a given ensemble and its removal remains a meaningful numerical quantity. The analytical upper bound on that calculation fails.

**PAC-private generation.** [ArXiv 2609.05676, September 2026](https://arxiv.org/html/2609.05676v1). I read the accessible PMixED comparison and accounting passages. They discuss budget sharing, deployment horizons and accounting conventions. I found no report of this counterexample in those passages.

**DP-Diffuse.** [ArXiv 2612.33609, December 2026](https://arxiv.org/html/2612.33609). I read the DP-Fusion comparison and the relevant mixture passages. Its comparison of a private mixture with a public law avoids the particular multi-group divergence step examined here.

**Review of private synthetic generation.** [ArXiv 2512.03238, December 2025](https://arxiv.org/pdf/2512.03238). I checked the PMixED and AdaPMixED passages. I found no erratum there.

**Issue trackers.** I obtained the complete issue and pull-request lists returned by the GitHub API on 24 December 2026.

| Repository | Open and closed records found | Relevant report |
|---|---:|---|
| [PMixED](https://github.com/james-flemings/pmixed/issues) | 1 closed pull request | None |
| [DP-Fusion research code](https://github.com/spotai-mbzuai/DP-Fusion-DPI/issues) | 1 open issue | None |
| [DP-Fusion library](https://github.com/rushil-thareja/dp-fusion-lib/issues) | 0 | None |

**Citation search.** OpenCitations returned nine citing records for the NAACL DOI, including one duplicated work across publication formats. I read all nine metadata records. I checked the searchable arXiv texts of [2508.20452](https://arxiv.org/pdf/2508.20452), [2509.14594](https://arxiv.org/pdf/2509.14594), [2510.06719](https://arxiv.org/pdf/2510.06719) and [2602.17483](https://arxiv.org/pdf/2602.17483) for PMixED.

OpenAlex returned work identifiers and citation counts of 58 and 20 for the two records I queried. Its citing-work requests returned HTTP 429. Semantic Scholar also returned HTTP 429. OpenCitations returned no citing records for the two arXiv DOIs.

The citation search is incomplete. In particular, I could not inspect all 58 or all 20 citing works. The prior-art verdict for the counterexamples remains NOT FOUND.

## Part B. Density-ratio repair

### 18. Precise statement

Fix \(r>0\), and put

\[
h=e^r,\quad l=h^{-1},\quad
\theta=\frac1{1+h},\quad \rho=\frac mN.
\]

Assume \(0<m<N\).

At every history, every participating distribution has density in \([l,h]\) relative to the same public law \(R\).

A deletion removes the \(m\) affected models. The other models and their distributions remain unchanged.

Let \(U\) be the average law of the affected models. Let \(Q\) be the average law of the remaining models.

Then

\[
P=(1-\rho)Q+\rho U.
\]

Define the following three laws:

\[
R_*=(\theta,\theta,1-2\theta),
\]

\[
U_*=(\theta h,\theta l,(1-2\theta)l),
\]

\[
Q_*=(\theta l,\theta h,(1-2\theta)l).
\]

Finally, define

\[
P_*=(1-\rho)Q_*+\rho U_*.
\]

The note's formulas are correctly normalized because

\[
l+\theta(h-l)=1.
\]

The three-point construction attains the worst case when the vocabulary has at least three elements and the public law may vary over the admissible class.

For a prescribed public law, the result remains an upper bound. Attainment requires sufficient freedom to realize the required masses.

### 19. Complete proof for every convex divergence

Let

\[
g=\frac{dQ}{dR},\qquad u=\frac{dU}{dR}.
\]

Then

\[
l\le g,u\le h,\qquad Eg=Eu=1.
\]

For a convex \(f\), define

\[
\Phi(g,u)=g f\left(1-\rho+\rho\frac ug\right).
\]

The forward divergence is \(E\Phi(g,u)\).

The perspective of a convex function is convex. Composition with the linear map

\[
(g,u)\mapsto ((1-\rho)g+\rho u,g)
\]

preserves convexity. The function \(\Phi\) is also positively homogeneous.

For a point \((g,u)\) in the square, define

\[
a=\frac{g-l}{h-l},\qquad
b=\frac{u-l}{h-l}.
\]

Apply convexity twice:

\[
\begin{aligned}
\Phi(g,u)\le{}&
(1-a)(1-b)\Phi(l,l)\\
&+(1-a)b\Phi(l,h)\\
&+a(1-b)\Phi(h,l)\\
&+ab\Phi(h,h).
\end{aligned}
\]

Integrate over the public law.

Since

\[
Ea=Eb=\frac{1-l}{h-l}=\theta,
\]

the corner distribution has equal upper marginals.

Let \(x\) be the corner mass at \((l,h)\). The four corner masses are forced to be

| Corner | Mass |
|---|---:|
| \((l,l)\) | \(1-\theta-x\) |
| \((l,h)\) | \(x\) |
| \((h,l)\) | \(x\) |
| \((h,h)\) | \(\theta-x\) |

Because \(\theta\le1/2\), the feasible interval is \(0\le x\le\theta\).

The objective is affine in \(x\). Its slope is

\[
\Phi(l,h)+\Phi(h,l)-\Phi(l,l)-\Phi(h,h).
\]

Convexity and positive homogeneity imply subadditivity:

\[
\Phi(v+w)\le\Phi(v)+\Phi(w).
\]

Therefore,

\[
\Phi(l,h)+\Phi(h,l)
\ge\Phi(l+h,l+h)
=\Phi(l,l)+\Phi(h,h).
\]

The slope is nonnegative. The maximum occurs at \(x=\theta\).

The resulting corner distribution places masses

\[
\theta,\quad\theta,\quad1-2\theta
\]

at \((l,h),(h,l),(l,l)\). These are exactly the densities of the stated three-point construction.

For the reverse divergence, use

\[
\Psi(g,u)=
((1-\rho)g+\rho u)
f\left(\frac{g}{(1-\rho)g+\rho u}\right).
\]

This is another convex, positively homogeneous perspective. The same calculation applies.

Thus

\[
D_f(P\|Q)\le D_f(P_*\|Q_*),
\]

\[
D_f(Q\|P)\le D_f(Q_*\|P_*).
\]

The extremizing pair is independent of \(f\).

For \(V>3\), split any of the three outcomes proportionally.

### 20. Complete proof of adaptive composition

A direct induction is available for finite alphabets.

For \(c\ge0\), define

\[
H_c(P,Q)=\sum_x(P(x)-cQ(x))_+.
\]

The preceding proof applies to \(f_c(t)=(t-c)_+\). It establishes domination for every \(c\ge0\), including \(c<1\).

Let \(P^{(T)},Q^{(T)}\) denote arbitrary adaptive transcript laws. Each pair of conditional laws must satisfy the one-token assumptions at the same history.

Define

\[
G_t(c)=H_c(P_*^{\otimes t},Q_*^{\otimes t}).
\]

For \(t=0\), put \(G_0(c)=(1-c)_+\).

Suppose the result holds for \(t-1\). Let \(P_1,Q_1\) be the current conditional laws.

Condition on the first token:

\[
\begin{aligned}
H_c(P^{(t)},Q^{(t)})
&=\sum_x P_1(x)
H_{cQ_1(x)/P_1(x)}
(P_{2:t|x},Q_{2:t|x})\\
&\le\sum_xP_1(x)
G_{t-1}(cQ_1(x)/P_1(x)).
\end{aligned}
\]

Expand \(G_{t-1}\) using product outcomes \(z\):

\[
\sum_{x,z}
\left(
P_1(x)P_*^{\otimes(t-1)}(z)
-cQ_1(x)Q_*^{\otimes(t-1)}(z)
\right)_+.
\]

For each fixed \(z\), this is a nonnegative multiple of a one-token hockey-stick divergence. Apply one-token domination. The result is

\[
G_t(c).
\]

The reverse direction follows by exchanging the two laws throughout the induction.

Consequently, the exact two-sided adaptive privacy curve is

\[
\boxed{
\delta_T(\epsilon)=
\max\left\{
H_{e^\epsilon}(P_*^{\otimes T},Q_*^{\otimes T}),
H_{e^\epsilon}(Q_*^{\otimes T},P_*^{\otimes T})
\right\}.
}
\]

Equality is attained by using the same extremal construction independently at every history.

This proof also handles externally chosen adaptive public queries. The common-history assumption remains essential.

### 21. Exact one-token formulas

Put

\[
A=1+\rho(h^2-1),
\qquad
B=1+\rho(h^{-2}-1).
\]

The likelihood ratios \(P_*/Q_*\) are \(A,B,1\).

Since

\[
AB=1+\rho(1-\rho)(h-h^{-1})^2\ge1,
\]

the larger pure-DP loss is the forward one.

Thus

\[
\boxed{
\epsilon_{\rm pure}=\log(1+\rho(e^{2r}-1)).
}
\]

For \(c=e^\epsilon\ge1\),

\[
H_c(P_*,Q_*)=\theta l(A-c)_+,
\]

\[
H_c(Q_*,P_*)=\theta h(1-cB)_+.
\]

The forward value is at least the reverse value. Where both are positive, their difference is

\[
\theta l(1-\rho)(h^2-1)(c-1)\ge0.
\]

When the forward value vanishes, \(AB\ge1\) implies that the reverse value also vanishes.

Therefore

\[
\boxed{
\delta_1(\epsilon)=
\frac{e^{-r}}{1+e^r}
\left[1+\rho(e^{2r}-1)-e^\epsilon\right]_+.
}
\]

At zero,

\[
\operatorname{TV}(P_*,Q_*)=\rho(1-e^{-r}).
\]

The forward Rényi moment is

\[
\boxed{
M_\alpha(P_*,Q_*)=
1+\theta\left(lA^\alpha+hB^\alpha-h-l\right).
}
\]

The reverse moment is

\[
M_\alpha(Q_*,P_*)=
1+\theta\left(lA^{1-\alpha}
+hB^{1-\alpha}-h-l\right).
\]

Both formulas follow immediately from the three atoms.

The forward moment dominates the reverse moment for \(\alpha>1\). One proof uses the integral representation of a convex divergence by hockey-stick divergences. The difference equals

\[
\alpha(\alpha-1)\int_1^\infty
\left(c^{\alpha-2}-c^{-\alpha-1}\right)
\left(H_c(P_*,Q_*)-H_c(Q_*,P_*)\right)\,dc.
\]

Both factors inside the integral are nonnegative. This representation follows by integrating the second derivative of \(t^\alpha\) separately above and below one and changing variables \(c\mapsto1/c\) below one.

For fixed \(\alpha,\rho\), Taylor expansion gives

\[
D_\alpha(P_*\|Q_*)
=2\alpha\rho^2r^2+O(r^3).
\]

Indeed, writing \(L=P_*/Q_*\),

\[
E_{Q_*}(L-1)=0,\qquad
E_{Q_*}(L-1)^2=4\rho^2r^2+O(r^3).
\]

Expanding \(L^\alpha\) proves the coefficient.

All dependence on the ensemble sizes occurs through \(\rho=m/N\).

### 22. Prior art for the density-ratio result

The strongest collision I found is **Ghazi and Issa, [Total Variation Meets Differential Privacy](https://arxiv.org/pdf/2311.01553)**, first submitted 2 November 2023, revised 29 April 2024.

Their Equation (7) gives a three-outcome dominating mechanism. Their Theorem 4 establishes simultaneous extremality for convex divergences under a pure-DP constraint and a total-variation constraint.

Apply their result with

\[
\epsilon_0=2r,\qquad
\eta=1-e^{-r}.
\]

Every admissible \(U,Q\) satisfies

\[
e^{-2r}\le U/Q\le e^{2r}
\]

and

\[
\operatorname{TV}(U,Q)
=1-\sum_x\min(U(x),Q(x))
\le1-e^{-r}.
\]

Their extremal pair has unequal masses

\[
\frac{\eta}{e^{2r}-1}
=\frac{l}{1+h},
\]

\[
\frac{e^{2r}\eta}{e^{2r}-1}
=\frac{h}{1+h}.
\]

The common remaining mass equals \((1-2\theta)l\).

These are exactly \(U_*,Q_*\).

The pair is feasible for the density-ratio problem using the public law \(R_*\). To obtain the mixture, apply their theorem to the convex function

\[
t\mapsto f(1-\rho+\rho t).
\]

The reverse divergence follows from the corresponding perspective.

This proves the note's central extremal result directly from existing literature.

There is also an independent derivation from [Dong, Roth and Su, Gaussian Differential Privacy, Theorem 2.14](https://arxiv.org/pdf/1905.02383), May 2019.

The three distributions \(U,R,Q\) form a path of length two. Each edge has pure privacy parameter \(r\). The exact group trade-off is the second iterate of

\[
x\mapsto\min\{hx,1-(1-x)/h\}.
\]

Its slopes are \(h^2,1,h^{-2}\). Its breakpoints generate the same three atoms.

For mixture and composition, [Zhu, Dong and Wang, Theorems 10 and 11](https://arxiv.org/pdf/2106.08567) supply the relevant transformations. In particular, the removal transformation of a dominating pair is precisely

\[
(U_*,Q_*)\mapsto((1-\rho)Q_*+\rho U_*,Q_*).
\]

Other relevant sources:

* [Local Differential Privacy for Sampling, AISTATS 2020, Equations (5) and (6)](https://proceedings.mlr.press/v108/husain20a/husain20a.pdf). Defines the relative density-ratio mollifier and its pairwise guarantee.
* [Locally Private Sampling with Public Data, November 2024, Definition 2](https://arxiv.org/pdf/2411.08791). Explicitly uses a public prior and the same ratio interval.
* [Minimax-optimal private sampling, October 2024](https://arxiv.org/pdf/2410.22699). Uses density clipping and bounds based on density ratios.
* [Kairouz, Oh and Viswanath, Theorem 3.3 and Equation (16)](https://arxiv.org/pdf/1311.0776). Establishes the randomized-response extremal approach and exact adaptive composition for standard DP.
* [Durfee and Rogers, Definition 4.2, May 2019](https://arxiv.org/pdf/1905.04273). Defines bounded range through the oscillation of privacy loss.
* [SubMix, January 2022, Section 3 and Algorithm 2](https://arxiv.org/pdf/2201.00971). Uses disjoint training partitions, public mixing, leave-one-part comparisons and a data-dependent privacy filter.

The identifier `1905.10201` in the note points to an unrelated paper on model validation using mutated training labels. The AISTATS proceedings paper above contains the intended mollifier definition.

My prior-art verdict is **FOLLOWS EASILY**. The explicit application to private language-model ensembles may still be useful. The simultaneous three-point extremizer already has a close published theorem.

### 23. Replacement of affected models

The replacement statement needs a qualification.

Let \(g,u,v\) be densities of the common, old and new model averages. All three have mean one and lie in \([l,h]\).

Define

\[
P=(1-\rho)g+\rho u,\qquad
Q=(1-\rho)g+\rho v.
\]

Use a normalized convex divergence generator with \(f(1)=0\). Define

\[
a_x=(1-\rho)x+\rho h,\qquad
b_x=(1-\rho)x+\rho l,
\]

\[
A_x=b_x f(a_x/b_x),\qquad
B_x=a_x f(b_x/a_x).
\]

The exact worst divergence is

\[
\boxed{
\theta(A_l+B_l)
-(3\theta-1)_+
\min\{A_l-A_h,B_l-B_h\}.
}
\tag{8}
\]

For the Rényi moment, take \(f(t)=t^\alpha-1\) and add one to (8).

**Proof.** Apply the corner reduction to the three coordinates \(g,u,v\). Each coordinate has upper marginal \(\theta\).

Let \(x\) be the mass at \(u=h,v=l\). The opposite mismatch also has mass \(x\).

Matched points contribute zero. On mismatched points, increasing \(g\) adds the same positive quantity to both arguments of the perspective. Subadditivity and \(f(1)=0\) show that both costs decrease weakly.

There is matched mass \(1-2x\). Place the required upper mass \(\theta\) of \(g\) there first.

The remaining upper mass is

\[
k(x)=(2x+\theta-1)_+.
\]

Since \(x\le\theta\le1/2\), we have \(k(x)\le x\). Allocate this remaining mass to whichever mismatch has the smaller loss.

The objective becomes

\[
x(A_l+B_l)-k(x)\min\{A_l-A_h,B_l-B_h\}.
\]

One may subtract a supporting affine function from \(f\) at one. This preserves the divergence and makes both mismatch costs nonnegative.

The objective is nondecreasing in \(x\). Indeed, where \(k(x)>0\), its slope is at least

\[
A_l+B_l-2\min(A_l,B_l)\ge0.
\]

Set \(x=\theta\). This proves (8).

For hockey-stick divergence with \(c\ge1\), only one mismatch contributes. The required upper mass of \(g\) can be assigned to the other mismatch. The resulting pure and one-token approximate-DP costs equal the deletion formulas.

There are two regimes.

* **\(h\ge2\).** Then \(3\theta\le1\). The high mass of \(g\) fits entirely on matched outcomes. A single pair simultaneously maximizes all convex divergences. The common density on the matched outcome may be averaged to preserve a three-point realization.
* **\(1<h<2\), \(0<\rho<1\).** Then \(3\theta>1\). Positive high mass of \(g\) must fall on a mismatch. The two directional hockey-stick objectives require opposite allocations. A universal pair generally does not exist.

Thus the note's unrestricted statement about absence of a simultaneous replacement extremizer is **FALSE**. Its two-regime Rényi calculation is correct.

I checked (8) independently by exact enumeration of rational corner distributions for \(h=3/2,2,3\), two values of \(\rho\), both order-three directions and hockey-stick divergence.

## Part C. Finite-vocabulary softmax

### 24. Claim 3, including the conjectured case

**Verdict: FULLY PROVED.**

I obtained a proof for the case where the optimal bounded-range odds are unreachable.

Let \(V\ge2\), \(0<b\le a\), \(\alpha>1\), and

\[
h=e^b,\quad K=e^a.
\]

Write the two unnormalized weight vectors as \(x_i,y_i\). The box conditions are equivalent to

\[
1\le x_i,y_i\le K,\qquad
h^{-1}\le x_i/y_i\le h.
\]

Define

\[
X=\sum_i x_i,\qquad Y=\sum_i y_i,\qquad
S=\sum_i x_i^\alpha y_i^{1-\alpha}.
\]

The Rényi moment is

\[
F=\frac{SY^{\alpha-1}}{X^\alpha}.
\]

I prove that every maximizer has \(x_i/y_i\in\{h,h^{-1}\}\).

#### 24.1 Eliminate unsaturated interior coordinates

Fix all variables except \(x_i\). With \(y_i\) fixed, the objective has the form

\[
C\frac{A+Bx_i^\alpha}{(D+x_i)^\alpha}
\]

with positive constants.

The derivative has the sign of

\[
BDx_i^{\alpha-1}-A.
\]

It changes only from negative to positive. There is no interior maximum.

Fixing \(x_i\) and varying \(y_i\) gives the same conclusion. The derivative has the sign of a strictly increasing function of \(y_i\).

Therefore every coordinate at a global maximum either saturates the ratio constraint or lies at \((1,1)\) or \((K,K)\).

The maximum exceeds one because \(b>0\) and \(V\ge2\).

#### 24.2 Eliminate \((K,K)\)

At a neutral coordinate \(x_i=y_i\), the signs of the partial derivatives of \(\log F\) are the signs of

\[
1/S-1/X,\qquad 1/Y-1/S.
\]

At \((K,K)\), both signs must be nonnegative. Hence

\[
Y\le S\le X.
\]

Jensen's inequality gives

\[
S\ge X^\alpha Y^{1-\alpha}\ge X.
\]

Equality throughout forces \(F=1\), a contradiction.

#### 24.3 Eliminate \((1,1)\)

At this corner, the derivative conditions give

\[
X\le S\le Y.
\tag{9}
\]

At least one coordinate must have ratio \(h\). Otherwise every term in \(S\) is bounded by the corresponding \(x_i\), with strict inequality somewhere.

Consequently \(X\ge h+1\).

Write \(s=\alpha-1\), \(d=h-1\). Consider moving the neutral coordinate to \((h,1)\) or \((1,h)\).

If neither move increases the objective, then

\[
S\ge
\frac{h^\alpha-1}{(1+d/X)^\alpha-1}
=c_xX,
\tag{10}
\]

and

\[
S\le
\frac{1-h^{-s}}{1-(1+d/Y)^{-s}}
=c_y(Y)Y.
\tag{11}
\]

The function

\[
c_y(v)=
\frac{1-h^{-s}}{v[1-(1+d/v)^{-s}]}
\]

is decreasing in \(v\). This follows from concavity of \(z\mapsto1-(1+z)^{-s}\), which vanishes at zero.

Since \(Y\ge X\),

\[
S\le c_y(X)Y.
\tag{12}
\]

The chord of \(t^\alpha\) on \([h^{-1},h]\) gives

\[
S\le AX-CY,
\]

where

\[
A=\frac{h^\alpha-h^{-\alpha}}{h-h^{-1}},
\qquad
C=\frac{h^s-h^{-s}}{h-h^{-1}}.
\]

Together with (10) and (12), this implies

\[
1\le A/c_x-C/c_y(X).
\tag{13}
\]

I now prove the strict opposite inequality.

Set

\[
z=1+d/X,\qquad
G(v)=v^\alpha+v^{1-\alpha}-v-1.
\]

Direct substitution shows that

\[
A/c_x-C/c_y(X)<1
\]

is equivalent to

\[
G(z)+G(z/h)<G(1/h).
\tag{14}
\]

Because \(X\ge h+1\),

\[
1<z\le\frac{2h}{h+1}\le\sqrt h,
\qquad
z\le2-\frac1h.
\]

Write \(u=z^s\) and \(v=(h/z)^s\). Then \(v\ge u>1\).

Factor the three quantities:

\[
G(z)=(u-1)(z-u^{-1}),
\]

\[
G(z/h)=(v-1)(1-(z/h)^{s+1}),
\]

\[
G(1/h)=(uv-1)(1-h^{-s-1}).
\]

The inequality

\[
z-u^{-1}\le v(1-h^{-s-1})
\]

follows from

\[
v+(1-h^{-1})u^{-1}
\ge u+(1-h^{-1})u^{-1}
\ge2-h^{-1}
\ge z.
\]

Also,

\[
1-(z/h)^{s+1}<1-h^{-s-1}.
\]

Multiply the first inequality by \(u-1\), the second by \(v-1\), and add. The coefficient becomes

\[
v(u-1)+(v-1)=uv-1.
\]

This proves (14), contradicting (13).

Hence a maximizing coordinate cannot equal \((1,1)\).

Every coordinate therefore has ratio \(h\) or \(h^{-1}\).

#### 24.4 Exact formula

Let \(k\) coordinates have ratio \(h\). Their \(Q\)-odds belong to

\[
I_k=
\left[
\frac{k}{V-k}e^{-a},
\frac{k}{V-k}e^{a-2b}
\right].
\]

Every odds value in this interval is attainable. Choose constant \(y_i\) within each group and vary the ratio of those two constants continuously between the permitted endpoints.

Let

\[
H=e^{2b},\quad c=H-1,\quad p=H^\alpha-1.
\]

For up-group probability \(u=o/(1+o)\), the Rényi divergence is

\[
L(u)=
\frac{\log(1+pu)-\alpha\log(1+cu)}
{\alpha-1}.
\]

Its derivative has the sign of

\[
p-\alpha c-(\alpha-1)pcu.
\]

Therefore the unique unconstrained maximizer is

\[
u_*=\frac{p-\alpha c}{(\alpha-1)pc},
\qquad o_*=\frac{u_*}{1-u_*}.
\]

For each \(k\), let \(o_k\) be \(o_*\) clamped to \(I_k\).

The exact answer is

\[
\boxed{
\max_{1\le k<V}
L\left(\frac{o_k}{1+o_k}\right).
}
\]

This includes the unreachable case. Selecting the best endpoint requires comparing objective values. Ordinary distance between odds need not rank endpoints correctly.

The bounded-range optimum is attained exactly when \(o_*\) belongs to the union of the intervals.

The consecutive intervals overlap precisely when

\[
2(a-b)\ge
\log\frac{(k+1)(V-k)}{k(V-k-1)}
\]

for each relevant \(k\). The largest ratio occurs at an endpoint. This yields the sufficient condition in the note.

My independent numerical values were:

| \(V\) | \(a\) | \(b\) | \(\alpha\) | Exact formula evaluated numerically |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 3 | 0.846726830485 |
| 3 | 1 | 1 | 2 | 0.854028332615 |
| 4 | 1.5 | 1 | 8 | 1.485676418682 |
| 50000 | 2 | 2 | 3 | 3.054797770865 |

I separately enumerated the coordinate vertices for small vocabularies. The proof above covers the continuous optimization.

**Prior art.** [Harrison and Manurangsi, Section 6, Theorem 26](https://arxiv.org/pdf/2510.25746) gives the unrestricted bounded-range optimum. Their Theorem 24 gives the corresponding exact zCDP constant. I found no source proving the finite-box saturation argument or the resulting unreachable-odds formula.

### 25. Claim 4. Exact adaptive separation

**Verdict: FULLY PROVED.**

The note's numerical example admits an analytic proof.

Take

\[
V=3,\quad a=2,\quad b=1,\quad T=2,\quad\epsilon=0.
\]

Put \(H=e^2\).

For any bounded-range pair, its likelihood ratio lies in an interval

\[
[1/w,H/w],\qquad 1\le w\le H.
\]

The endpoint experiment places probability

\[
q=\frac{w-1}{H-1}
\]

on the high-likelihood outcome under \(Q\), and probability

\[
p=\frac{Hq}{w}
\]

under \(P\).

For every convex function of likelihood ratio, the chord inequality bounds the original experiment by this endpoint experiment.

#### Fixed pairs

For two endpoint experiments with parameters \(w_1,w_2\), the mixed outcomes have likelihood ratio \(H/(w_1w_2)\).

If \(w_1w_2\ge H\), only the double-high outcome contributes to total variation. Its contribution equals

\[
\frac{(w_1-1)(w_2-1)}{(H-1)^2}
\left(\frac{H^2}{w_1w_2}-1\right).
\]

At fixed product \(w_1w_2\), this is maximized when \(w_1=w_2\), by the arithmetic-geometric mean inequality.

The other case follows by exchanging hypotheses.

Hence it suffices to maximize

\[
\frac{(w-1)^2}{(H-1)^2}
\left(\frac{H^2}{w^2}-1\right)
\]

over \(w\ge\sqrt H\).

Differentiation gives \(w^3=H^2\).

Therefore

\[
\boxed{\delta_{\rm fixed}(0)=0.534134865815784\ldots.}
\]

This bound covers two distinct fixed pairs as well as the repeated identical pair.

#### Adaptive pairs

Let the first likelihood ratio be \(L\).

The optimal conditional contribution from the second experiment is

\[
\max_{1\le w\le H}
\frac{w-1}{H-1}\left(\frac{HL}{w}-1\right)
=
\frac{(\sqrt{HL}-1)^2}{H-1},
\]

since \(L\in[H^{-1},H]\). The maximizer is \(w=\sqrt{HL}\).

The total value is consequently

\[
\frac{H+1-2\sqrt H E_Q\sqrt L}{H-1}.
\]

For the first experiment, concavity of the square root makes the endpoint law minimize the expectation.

Its expectation equals

\[
E_Q\sqrt L=
\frac{w+\sqrt H}{(1+\sqrt H)\sqrt w}.
\]

The minimum occurs at \(w=\sqrt H\). It equals

\[
\frac{2H^{1/4}}{1+\sqrt H}.
\]

Hence

\[
\boxed{
\delta_{\rm adaptive}(0)=
\frac{H+1-4H^{3/4}/(1+\sqrt H)}{H-1}
=0.558425020664232\ldots.
}
\]

The optimizing first experiment has \(w=H^{1/2}\). The two conditional experiments use \(w=H^{1/4}\) and \(H^{3/4}\).

The corresponding odds are approximately

\[
0.36787944,\quad0.11301105,\quad1.19754026.
\]

The optimal fixed pair has odds approximately \(0.77701426\).

For this vocabulary and box,

\[
I_1=[1/(2H),1/2],\qquad I_2=[2/H,2].
\]

Their union contains all four odds. The extremizers are realizable by the required softmax scores.

Thus the strict separation holds in the actual finite box.

**Prior art.** [Dong, Durfee and Rogers, Section 6, Lemma 6.4](https://arxiv.org/pdf/1909.13830) proves a strict adaptive advantage for two bounded-range calls whenever the global epsilon lies inside the specified half-range interval. Their Theorem 4 states the broader result for larger numbers of calls.

The finite-box realization requires checking the optimizer odds. The adaptive phenomenon is known.

### 26. Claim 5. Uniform mixing

**Verdict: FULLY PROVED.**

Let \(u\) be uniform on \(V\ge2\) outcomes and \(0\le\lambda<1\).

For an arbitrary private law \(p\), the released law is

\[
M(p)=\lambda p+(1-\lambda)u.
\]

Every output probability lies in

\[
\left[\frac{1-\lambda}{V},
\frac{1+(V-1)\lambda}{V}\right].
\]

Two distinct point masses attain the opposite endpoints.

Therefore the exact pure-DP cost of \(T\) tokens is

\[
\boxed{
T\log\frac{1+(V-1)\lambda}{1-\lambda}.
}
\]

For any two private laws \(p,q\),

\[
(M(p),M(q))
=\sum_{i,j}p_iq_j(M(e_i),M(e_j)).
\]

Joint convexity gives

\[
D_f(M(p)\|M(q))
\le\sum_{i,j}p_iq_jD_f(M(e_i)\|M(e_j)).
\]

Every distinct pair of point masses gives the same divergence by permutation symmetry. Equal point masses give zero for normalized divergences.

Thus distinct point masses simultaneously attain the worst value of every convex divergence.

The adaptive composition proof of Section 20 applies directly.

The extremal experiment is \(V\)-ary randomized response. After merging the \(V-2\) unchanged outcomes, it becomes a three-outcome experiment.

[Majmudar et al., Theorem 1 and Appendix A](https://arxiv.org/pdf/2205.13621) gives the pure-DP bound. The exact product result follows from the point-mass argument and established dominating-pair composition.

## 27. Lean proof ranking

| Rank | Formalization target | Reason |
|---:|---|---|
| 1 | PMixED rational counterexample from Section 3 | Very short. Directly tests a published theorem. No limiting argument |
| 2 | General fixed-order unboundedness from Section 5 | Establishes the full mathematical obstruction for every finite order |
| 3 | Finite-box Rényi saturation and exact formula from Section 24 | Completes the numerical conjecture. Closely connected to the existing softmax library |
| 4 | DP-Fusion algorithm counterexample from Section 11 | Short rational moment checks and a two-term probability bound |
| 5 | DP-Fusion conditional counterexample from Section 12 | Distinguishes failure of the algorithm guarantee from failure of the conditional theorem |
| 6 | Convex homogeneous corner reduction from Section 19 | Useful general finite-dimensional lemma. Strong prior-art overlap |
| 7 | Adaptive composition induction from Section 20 | Reusable for both density-ratio and uniform mixing |
| 8 | Exact replacement formula from Section 23 | Additional result with a genuine two-regime distinction |
| 9 | Exact Table 1 Poisson guarantee from Section 7 | Substantial bookkeeping. Mathematically valuable because it resolves the main experimental configuration |
| 10 | Adaptive softmax separation from Section 25 | Exact and verifiable. Strong prior-art overlap |
| 11 | Uniform mixing from Section 26 | Straightforward existing result |

The shortest Part A statement is entirely rational.

Define

\[
F(x,y)=1+\frac{(x-y)^2}{y(1-y)}.
\]

Let

\[
r=\frac1{100},\quad
u=\frac1{10},\quad
g=\frac1{10000}.
\]

Prove the conjunction

\[
\begin{gathered}
0<r,u,g<1,\\
F(u,r)\le2,\qquad F(r,u)\le2,\\
F(g,r)\le2,\qquad F(r,g)\le2,\\
2^4=2(17/2)-1,\\
F((u+g)/2,g)>17/2.
\end{gathered}
\]

The entire certificate is suitable for rational normalization.

The translation to the published theorem requires the binary Rényi-moment identity, monotonicity of logarithms, and the observation that a feasible endpoint \(\lambda=1\) is the maximal feasible weight.

The DP-Fusion algorithm certificate also admits a finite rational formulation. Use the four inequalities against a rational lower bound on \(e^{0.02}\), the multiplier upper bound \(98000\), and

\[
900P-\binom{900}{2}P^2-98000\cdot900Q>0.0116.
\]

The conditional certificate needs binomial event probabilities with exponent 897. Its arithmetic is finite, although the integers are larger.

## 28. Reading and verification record

### Local material read

* The complete `scan6_private_prediction.md` research note.
* Section 3 of `离散高斯、解码、抽样率与审计.md`, including H1 through H10 and the unfinished decoding results.
* `pmixed_counter.py`, `dpfusion.py`, `extra.py`, `subsampled_code.py`, `box_renyi.py`, and the relevant portions of `followup.py`.
* The relevant numerical outputs of the PMixED, DP-Fusion, follow-up and subsampling scripts.

I did not independently review the entire existing Lean library. I did not run a Lean build.

### Primary literature read

| Source | Material examined |
|---|---|
| [PMixED v3](https://arxiv.org/pdf/2403.15638) | Definitions, Sections 4 and 5, Algorithm 1, Theorems 5.1 and 5.2, Table 1, Appendices B and C |
| [PMixED NAACL proceedings](https://aclanthology.org/2024.naacl-long.247.pdf) | Corresponding mechanism, theorem, proof and appendix passages |
| [DP-Fusion v4](https://arxiv.org/pdf/2507.04531) | Sections 2, 4 and relevant parts of 5 and 6, Algorithm 1, Definitions 3–5, Theorem 4 and its proof reference |
| [DP-Fusion ICLR proceedings](https://proceedings.iclr.cc/paper_files/paper/2026/file/f5198bc255e1d5f959edd6d1d1a86fab-Paper-Conference.pdf) | Corresponding algorithm, definitions, theorem, proof reference and experimental parameters |
| [Steinke 2210.00597](https://arxiv.org/pdf/2210.00597) | Lemma 33.7, its proof, Theorem 34 and surrounding assumptions |
| [Mironov 1702.07476](https://arxiv.org/pdf/1702.07476) | Proposition 11 and surrounding divergence properties |
| [AdaPMixED 2410.02016](https://arxiv.org/pdf/2410.02016) | Theorem 3.1, analytical accounting discussion, Appendix A.5 and the related proof passages |
| [Ghazi and Issa 2311.01553](https://arxiv.org/pdf/2311.01553) | Three-point mechanism, Equation (7), composition argument, Theorem 4 |
| [Gaussian Differential Privacy 1905.02383](https://arxiv.org/pdf/1905.02383) | Section 2.5, Theorem 2.14 and surrounding tightness discussion |
| [Zhu, Dong and Wang 2106.08567](https://arxiv.org/pdf/2106.08567) | Definition 7, Theorems 10 and 11 |
| [Kairouz, Oh and Viswanath 1311.0776](https://arxiv.org/pdf/1311.0776) | Theorem 3.3, randomized-response construction and optimality discussion |
| [Local Differential Privacy for Sampling](https://proceedings.mlr.press/v108/husain20a/husain20a.pdf) | Relative mollifier construction, Equations (5) and (6), private sampling discussion |
| [2411.08791](https://arxiv.org/pdf/2411.08791) | Definition 2 and public-prior sampling passages |
| [2410.22699](https://arxiv.org/pdf/2410.22699) | Density clipping and divergence-bound passages |
| [1905.04273](https://arxiv.org/pdf/1905.04273) | Definition 4.2 and bounded-range composition passages |
| [1909.13830](https://arxiv.org/pdf/1909.13830) | Theorem 4, Section 6, Lemma 6.4 and relevant composition passages |
| [2510.25746](https://arxiv.org/pdf/2510.25746) | Section 6, Theorem 26, optimization proof and Theorem 24 discussion |
| [SubMix 2201.00971](https://arxiv.org/pdf/2201.00971) | Section 3, Algorithm 2, Equation (2), Proposition 3.1 statement |
| [Uniform mixing 2205.13621](https://arxiv.org/pdf/2205.13621) | Mechanism, Theorem 1 and Appendix A |

I also examined the follow-up and citation passages identified in Section 17, and relevant passages of [2607.14406](https://arxiv.org/html/2607.14406) concerning all-orders group privacy.

### Code and numerical verification

I read the relevant portions of [PMixED's public inference implementation](https://github.com/james-flemings/pmixed/blob/main/ensemble.py) and its prediction experiment code. I checked the current repository source at commit `4003fad99b2b26d17ce26cb35696663e055ee657`.

I read the DP-Fusion research implementation's group construction, projection, divergence computation, averaging, token sampling and privacy-accounting functions. I also inspected the separate library repository's documentation and issue history.

I wrote and ran five independent scripts under `scratch/night6/codex_s6_pred/`. All five completed successfully in the final verification run.

| Script | Verification |
|---|---|
| `certificates.py` | Exact binary projection moments, neighbouring outputs, DP-Fusion event inequalities and conditional counterexamples |
| `poisson.py` | Exploration of the independent Poisson bound |
| `poisson_exact.py` | Rational Poisson certificate, polynomial inequalities and unsampled 1,024-token counterexample |
| `box.py` | Finite-box formula, small-vocabulary vertex enumeration and adaptive separation |
| `ratio.py` | Exact corner enumeration for deletion and replacement |

The exact certificates use Python rational arithmetic. Decimal calculations display their values.

Only the permitted scratch directory received files. I saved no downloaded papers or other external files. I ran no language models and no `lake build`.

### Not read

* **OpenReview discussion and reviews of DP-Fusion: not read.** The forum presented a browser verification challenge. The published proceedings paper and separately accessible paper text were available.
* **eprint.iacr.org: not read.**
* **Project Euclid: not read.**
* The complete Semantic Scholar and OpenAlex citation lists: not read. Both services returned rate-limit responses for the relevant requests.
* The complete non-arXiv texts of the remaining OpenCitations records: not read.
* The full PAC-private generation paper and the full DP-Diffuse paper: not read. I examined their relevant passages.
* The complete SubMix Appendix C conversion argument: not read.
* The full texts of the two public-prior sampling papers beyond the passages identified above: not read.
* The Zenodo record mentioned in the note: not read.
* The full production implementation of the separate DP-Fusion Python library: not read.
* The empirical model checkpoints, private training datasets and experiment outputs: not examined.

The correctness verdicts concern the stated mathematical mechanisms and the explicit assumptions identified in each proof. The negative prior-art verdicts are limited by the citation coverage described above.