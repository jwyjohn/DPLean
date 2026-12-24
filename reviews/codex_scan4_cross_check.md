# codex review (sampling comparison check), 23 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan4_*.md`, `scan3_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The list of claims that the reviewer checked is `reviews/claims_scan4.md`; its claim names differ from the theorem names of the final document `docs/离散高斯、解码、抽样率与审计.md`.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| X2a. \(F_K(p)/p\) is nonincreasing | **Fully proved.** Strict for \(K\ge2\) | **NOT FOUND** | [Ganesh, 13 March 2024](https://arxiv.org/html/2401.10294v2) | Low |
| X2b. Exact failure interval at \(\varepsilon=0\) | **Fully proved** | **NOT FOUND** outside this project | [Charles et al., 10 July 2024](https://arxiv.org/html/2407.07737v1), Conjecture 1 | Medium |
| X2′. Unique positive threshold at fixed noise | **Fully proved** | **NOT FOUND** | [Charles et al., 10 July 2024](https://arxiv.org/html/2407.07737v1) | Medium |
| X1. One crossing from the mixing weights | **Fully proved** on the stated domain | **FOLLOWS EASILY FROM A NAMED SOURCE** | [Continuable Intelligence, 5 December 2026](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy), Lemma 11 | High |
| X1. Application to structured subsampling | **Fully proved** for the specified pairs | **PARTLY KNOWN** | [Schuchardt et al., 29 May 2025](https://arxiv.org/html/2502.02410v2), §§4.5 and 5.1 | Medium |
| X3a. Circular versus nested, order 3, \(2K\le M\) | **Fully proved** | **NOT FOUND** | [McKenna and Ganesh, 24 November 2026](https://arxiv.org/html/2610.12712v2), Appendix B | Low to medium |
| X3b. Order 3 for all \(K\le M\le12\) | **Fully proved by finite computation** | **NOT FOUND** | Same source | Low |
| X3b. Order 3 for unrestricted \(2K>M\) | **Open. The proposed coefficient condition is false** | **NOT FOUND** | Same source | Low to medium |
| X3c. All integer orders at least 4 | **Open. Exact tests reproduced** | **NOT FOUND** | [Che and Xu, 1 September 2026](https://arxiv.org/html/2609.01944v1), Lemma 3.1 | Medium |
| X3d. High noise at fixed real order and KL | **Proved.** Analytic justification supplied below | **FOLLOWS EASILY FROM A NAMED SOURCE** together with the project's order 2 result | [Che and Xu, 1 September 2026](https://arxiv.org/html/2609.01944v1) | Medium |
| X3d. All noise levels, real orders and the whole privacy curve | **Open. Numerical evidence only** | **NOT FOUND** | [McKenna and Ganesh, 24 November 2026](https://arxiv.org/html/2610.12712v2), Appendix B | Medium |
| X4a. Many epochs at fixed \(\delta\), remove direction | **Fully proved** under the stated integrability and distinctness assumptions | **FOLLOWS EASILY FROM A NAMED SOURCE** | [Chua et al., 31 March 2025](https://arxiv.org/html/2412.16802), Lemma D.2 | Medium |
| X4b. Interior maximizer for fixed-size replacement | **Numerically confirmed independently** | **PARTLY KNOWN** | [Bok, 12 October 2026](https://arxiv.org/html/2610.17120), Equation (5) | Low |

## Part A. Correctness

### 1. X2. Definitions and quantifiers

Write \(Q=N(0,1)\). Let \(Z\sim Q\) be independent of every random shift.

For a shift \(V\), define

\[
P_V=\operatorname{Law}(Z+V),\qquad
L_V(z)=\mathbb E\exp(Vz-V^2/2).
\]

Use the hockey-stick divergence

\[
H_t(V)=\mathbb E_Q[(L_V-t)_+].
\]

In particular,

\[
\operatorname{TV}(V)
=H_1(V)
=\frac12\mathbb E_Q|L_V-1|.
\]

Let \(a=1/\sigma>0\), \(J\sim\operatorname{Binom}(K,p)\), and \(B\sim\operatorname{Bernoulli}(p)\). Put

\[
A(a)=2\Phi(a/2)-1,\qquad
F_K(p)=\operatorname{TV}(aJ/K).
\]

Thus \(F_K(p)\) depends on \(a\). The notation suppresses this dependence.

The comparison at equal scaled noise is between

\[
\begin{aligned}
\text{ELS at }K\sigma &: P_{aJ/K},Q,\\
\text{ULS at }\sigma &: P_{aB},Q.
\end{aligned}
\]

The ULS total variation equals \(pA(a)\).

These definitions agree with Sections 4 and 5 of the background document, the Lean definitions `mixTV`, `binomWeight` and `tvNoise`, and the preprint's calibration formulas.

The quantifiers in X2 are essential. The result concerns one step, positive calibrated tolerance \(\delta\), and noise multipliers defined through infima.

### 2. X2a. Audit of the monotonicity proof

**Verdict: fully proved.** The multiplier argument survives all the cases I checked.

The proof also establishes strict decrease of \(F_K(p)/p\) for \(K\ge2\).

#### 2.1 The derivative identity

For \(j\ge0\), put

\[
h(j)=\Phi(aj/K-\tau)-\Phi(-\tau),
\qquad G(\tau,p)=\mathbb E_p h(J).
\]

The likelihood ratio is strictly increasing. The best event consequently has the form \(z>\tau\). Hence

\[
F_K(p)=\max_\tau G(\tau,p).
\]

Set

\[
s=a^2/K^2,\quad C=K\tau/a,\quad
y(u)=e^{s(Cu-u^2/2)},\quad
b_i=\int_{i-1}^i y(u)\,du.
\]

Then

\[
h(j)-h(j-1)=\kappa b_j,
\qquad \kappa=\phi(\tau)a/K.
\]

Differentiating the binomial probabilities gives

\[
p\partial_pG
=\mathbb E_p[J(h(J)-h(J-1))].
\]

The term at \(J=0\) contributes zero.

For \(J\ge1\), define

\[
D(J)=\sum_{i=1}^{J-1}(b_i-b_J),
\qquad D(0)=0.
\]

Therefore

\[
\partial_p\frac{G(\tau,p)}p
=-\frac{\kappa}{p^2}\mathbb E_p D(J).
\]

The signs and the factor \(p^{-2}\) are correct.

#### 2.2 The optimizing threshold

The unique optimum satisfies

\[
\mathbb E_p y(J)=1.
\]

The derivative of the likelihood ratio with respect to \(\tau\) is positive for every \(p>0\).

At the two thresholds \(a/(2K)\) and \(a/2\), the respective likelihood ratios are at most and at least one. Consequently,

\[
\frac12\le C\le\frac K2.
\]

For \(K\ge2\) and \(0<p<1\), both bounds are strict.

This supplies the compactness needed later in the note. It also handles the limit \(p\to1\).

#### 2.3 The multiplier lemma

The required inequality is

\[
D(J)\ge\lambda(1-y_J)
\]

for one common \(\lambda\ge0\) and every integer \(J\ge0\).

I checked the construction separately in all three ranges of \(m=\lfloor2C\rfloor\).

Write

\[
\beta(x)=\int_0^1 y(x+v)\,dv,\qquad
\mu=\frac{\int_0^1v y(v)\,dv}{b_1}.
\]

Here \(0<\mu<1\). The function \(\beta\) is symmetric about \(C-1/2\). Its monotonicity on the two sides also follows directly from

\[
\beta'(x)=y(x+1)-y(x).
\]

**Case \(J>2C\).**

Put \(r=J-2C>0\). Reflection gives

\[
b_J=\beta(-r),\qquad y_J=e^{-srJ/2}.
\]

The identity

\[
y(v-r)=y(v)y_J e^{srv}
\]

is exact. Convexity of the exponential on the unit interval gives

\[
b_J\le b_1y_J[1+\mu(e^{sr}-1)].
\]

Since \(J\ge2\),

\[
\frac{e^{sr}-1}{e^{srJ/2}-1}\le\frac2J.
\]

This proves

\[
b_1-b_J\ge b_1(1-y_J)(1-2\mu/J).
\]

The first \(m\) intervals have \(b_i\ge b_1\). Every remaining interval before \(J\) has \(b_i\ge b_J\). Thus

\[
D(J)\ge m b_1(1-2\mu/J)(1-y_J).
\]

All inequalities have the required orientation.

**Case \(2\le J\le2C\).**

Put

\[
\rho=\min(J-1,2C-J).
\]

Then \(b_J=\beta(\rho)\).

Whenever \(i<J\) and \(b_i<b_J\), symmetry and monotonicity imply \(i-1<\rho\).

The ratio

\[
\frac{y(\rho+v)}{y(i-1+v)}
\]

decreases in \(v\). Also \(y(i-1)\ge1\). Integration therefore gives

\[
b_J-b_i
\le\frac{b_i}{y(i-1)}(y(\rho)-1)
\le b_1(y_J-1).
\]

The final comparison uses \(y(\rho)\le y_J\). In the reflected case there is equality.

The count of unfavorable indices is valid. In the first case \(J-1<C\). In the second case their number is at most

\[
\lceil2C\rceil-J
\le \lceil C\rceil-1.
\]

The ceiling identity used here holds on both sides of a half-integer and at the half-integer itself.

Writing \(N=\lceil C\rceil-1\), this proves

\[
-D(J)\le N b_1(y_J-1).
\]

**Choice of multiplier.**

| Range | Multiplier | Check |
|---|---:|---|
| \(m=1\) | \(0\) | All \(J\ge2\) have \(D(J)>0\). |
| \(m=2\) | \(b_1(1-\mu)\) | The special chord bound for \(J=2\) works throughout \(1\le C<3/2\). |
| \(m\ge3\) | \(Nb_1\) | \(m(m-1)/(m+1)\ge m/2\ge N\). |

I checked the delicate middle case explicitly.

With \(\theta=2C-2\in[0,1)\),

\[
b_2=\int_0^1y(v)y_2e^{-s\theta v}\,dv.
\]

The exponential chord gives

\[
b_2\le b_1y_2[1-(1-1/y_2)\mu].
\]

Rearrangement yields precisely

\[
b_2-b_1\le b_1(1-\mu)(y_2-1).
\]

This also works at \(\theta=0\).

The cases \(J=0,1\) require only the definitions and \(y_1\ge1\).

I found no gap in the multiplier lemma.

#### 2.4 Passing from the fixed threshold to the maximum

The partition argument in the note is valid.

For any compact interval \([p_{\min},1]\), the threshold remains in \([a/(2K),a/2]\). The multiplier is uniformly bounded there. The binomial expectation in the error term is a polynomial in \(p\) with uniformly bounded derivative.

Thus the local error is bounded below by \(-c(p_2-p_1)^2\), with one common \(c\). Summing over equally spaced intervals makes the total error tend to zero.

There is also a direct way to check strictness.

The implicit function theorem applies to the optimizing threshold on \(0<p<1\). The threshold derivative disappears because \(\partial_\tau G=0\). Hence

\[
\frac{d}{dp}\frac{F_K(p)}p
=-\frac{\kappa}{p^2}\mathbb E_pD(J).
\]

At the optimum,

\[
\mathbb E_pD(J)
\ge\lambda\mathbb E_p(1-y_J)=0.
\]

For \(K\ge2\), the inequality is strict.

* When \(m=1\), the outcome \(J=2\) has positive probability and \(D(2)>0\).
* When \(m\ge2\), the multiplier is positive. The outcome \(J=1\) has positive probability, \(D(1)=0\), and \(y_1>1\).

It follows that

\[
\boxed{\displaystyle
\frac{d}{dp}\frac{F_K(p)}p<0
\quad(K\ge2,\ 0<p<1).}
\]

For \(K=1\), the ratio is constant.

This settles the strict comparison against \(F_K(1)=A(a)\) throughout the interval.

### 3. X2b. Both sampling-rate regimes

#### 3.1 The argument for \(p\ge1/2\)

The chord proof is correct.

Let

\[
h(x)=\Phi(a(x-1/2))
\]

and let \(\ell\) be its chord from zero to one. The difference \(g=h-\ell\) satisfies

\[
g(1-x)=-g(x),\qquad
g(x)\ge0\quad (x\in[1/2,1]).
\]

The binomial mass ratio is

\[
\frac{\Pr(J=j)}{\Pr(J=K-j)}
=\left(\frac p{1-p}\right)^{2j-K}.
\]

For \(j>K/2\) and \(p\ge1/2\), it is at least one.

Therefore the test \(z>a/2\) gives ELS an advantage at least as large as ULS total variation.

The strictness argument is valid even at \(p=1/2\) and \(K=2\). At this threshold,

\[
L_{aJ/K}(a/2)
=\mathbb E\exp\left(\frac{a^2}{2}
\frac JK\left(1-\frac JK\right)\right)>1.
\]

The likelihood ratio remains greater than one on a nonempty interval immediately to the left. Including that interval strictly improves the ELS test.

#### 3.2 The argument for \(p<1/2\)

The pairing inequality reverses weakly in this range. The fixed threshold alone gives insufficient information.

The multiplier theorem covers the entire range. In particular,

\[
F_K(p)\ge 2pF_K(1/2)>pA(a).
\]

The strict derivative result above establishes the same conclusion directly.

#### 3.3 Exact rational computations

I wrote and ran `tv_cert.py` independently of the original numerical script.

Gaussian probabilities generally have irrational values. I used rational interval bounds for the exponentials and Gaussian integrals. Every sign decision used integer or rational arithmetic.

The computation used the following parameters.

| Quantity | Values tested |
|---|---|
| \(K\) | Every integer from 1 through 12 |
| \(a\) | \(1/64,\ 1,\ 4,\ 12\) |
| Ordinary rates | \(j/128\), \(1\le j\le128\) |
| Endpoint rates | \(10^{-j}\) and \(1-10^{-j}\), for \(j=2,3,4,6,8,10,12,15,18\) |
| Total parameter triples | 7,008 |
| Strict interior derivative checks | 6,380 |
| Rational precision | 420 fractional binary digits |
| Threshold bracket width | At most \(a2^{-170}\) |

The method used the likelihood polynomial in

\[
u=\exp[-a^2(1/2-\tau/a)/K].
\]

It enclosed the unique threshold by bisection. It then enclosed each Gaussian integral by a Taylor series with directed rounding and a remainder bound. The common factor \(1/\sqrt{2\pi}\) cancels in the comparisons.

The following values are the smallest certified lower bounds encountered for

\[
\sqrt{2\pi}\left(F_K(p)/p-A(a)\right),
\]

over the nontrivial interior cases.

| \(a\) | Smallest lower bound, rounded |
|---:|---:|
| \(1/64\) | \(1.19209\times10^{-43}\) |
| \(1\) | \(3.12907\times10^{-38}\) |
| \(4\) | \(2.76220\times10^{-36}\) |
| \(12\) | \(1.09433\times10^{-29}\) |

Every consecutive comparison of the enclosed ratios passed. Every interior derivative check was strictly negative.

The endpoint limits provide two additional checks:

\[
\lim_{p\downarrow0}\frac{F_K(p)}p=K A(a/K),
\qquad
\lim_{p\uparrow1}\frac{F_K(p)}p=A(a).
\]

The first follows by expanding the binomial weights at zero. Strict concavity of \(A\) makes the first limit larger for \(K\ge2\).

The endpoint \(K=2,\ p\uparrow1\) is particularly sensitive to floating-point cancellation. The first derivative of the ratio vanishes at \(p=1\) in that case. The very small certified gaps are consistent with this behavior.

### 4. X2b. The calibrated failure interval

Define

\[
q_K=1-(1-p)^K.
\]

For ULS,

\[
\delta_{\rm ULS}(0;\sigma)=pA(1/\sigma).
\]

For ELS,

\[
\delta_{\rm ELS}(0;\sigma)
=\operatorname{TV}(J/\sigma).
\]

Both functions are continuous and strictly decreasing in positive noise.

For strictness, fix the optimal threshold at the larger noise level. Increasing the standardized positive shifts strictly increases the probability of exceeding that threshold. The reference Gaussian probability stays fixed.

The small-noise limits are \(p\) and \(q_K\). The large-noise limits are zero.

The ELS small-noise limit follows by separating the zero component from all the positive components. The upper bound is the total weight of the positive components. A threshold halfway between the zero shift and the smallest positive shift attains that bound in the limit.

The three calibration ranges are therefore exact.

| Tolerance | ULS infimum | ELS infimum | Conjecture 1 |
|---|---:|---:|---|
| \(0<\delta<p\) | Positive | Strictly greater than \(K\sigma_{\rm ULS}\) | Fails |
| \(p\le\delta<q_K\) | Zero | Positive | Fails |
| \(\delta\ge q_K\) | Zero | Zero | Holds |

For the first row, put

\[
s=\frac{1}{2\Phi^{-1}((1+\delta/p)/2)}.
\]

Then \(\delta_{\rm ULS}(0;s)=\delta\), while

\[
\delta_{\rm ELS}(0;Ks)>\delta.
\]

Continuity supplies the strict inequality between the infima.

Consequently,

\[
\boxed{\displaystyle
\sigma_{\rm ELS}>K\sigma_{\rm ULS}
\iff 0<\delta<1-(1-p)^K.}
\]

This is valid for every \(K\ge2\) and \(0<p<1\), with \(T=1,\varepsilon=0\).

At \(K=1\), \(p=0\), or \(p=1\), the scaled comparison is equality.

The exclusion of \(\delta=0\) matters. For nonzero sampling and finite noise, exact zero tolerance is infeasible. The real-valued Lean infimum has a special convention for an empty feasible set.

The small-positive-\(\varepsilon\) corollary is also correct. The strict gap at the ULS calibration persists by continuity when \(\delta<p\). For \(p\le\delta<q_K\), the small-noise limits give failure at every finite \(\varepsilon\).

### 5. X1. Exactly one crossing

**Verdict: fully proved with the stated hypotheses.**

Let \(V,W\) have finite support in \([0,\infty)\). Let the nonzero differences

\[
c(x)=\Pr(W=x)-\Pr(V=x)
\]

form exactly three nonempty sign blocks \(+,-,+\) in increasing order of \(x\).

Assume \(c(0)>0\). Put

\[
t_0=\Pr(V=0),\qquad
d(t)=H_t(W)-H_t(V).
\]

No equality of means is required.

#### 5.1 Likelihood-ratio crossings

The expression

\[
R(z)=L_W(z)-L_V(z)
=\sum_xc(x)e^{-x^2/2}e^{xz}
\]

is a generalized polynomial in \(e^z\).

Its coefficients have exactly two sign changes. The generalized Descartes rule bounds its number of real zeros by two, counting multiplicities.

There is a short direct proof for this particular pattern. Choose \(r\) strictly between the first positive block and the negative block. Differentiate \(e^{-rz}R(z)\). The resulting coefficients have one sign change. After a second exponential rescaling between its negative and positive blocks, the resulting function is strictly increasing. Rolle's theorem gives the required bound.

The sign of \(R\) is positive at both ends. At the right endpoint, the relevant exponent is the largest shift with a **nonzero difference of weights**. Common components cancel.

Also,

\[
\int R\,dQ=0.
\]

Thus \(R\) must be strictly negative somewhere. Both roots exist. Both are simple. Its signs are exactly \(+,-,+\).

#### 5.2 From likelihood ratios to hockey-stick divergences

Define

\[
D(t)=Q(L_W>t)-Q(L_V>t).
\]

Both likelihood ratios are continuous and strictly increasing. Their distributions under \(Q\) have no atoms.

Therefore

\[
d'(t)=-D(t).
\]

For \(t\le t_0\), both hockey-stick divergences equal \(1-t\).

For \(t>t_0\), let \(z=L_V^{-1}(t)\). Then

\[
\operatorname{sign}D(t)=\operatorname{sign}R(z).
\]

This remains true when \(t\) is below the lower endpoint of the distribution of \(L_W\). The \(W\) tail then has probability one.

The two zeros of \(R\) produce \(t_1<t_2\). The function \(d\) decreases, increases, and decreases on the three resulting intervals.

The limiting conditions are

\[
d(t_0)=0,\qquad \lim_{t\to\infty}d(t)=0.
\]

The first decreasing interval forces \(d(t_1)<0\). The final strictly decreasing interval forces \(d(t_2)>0\).

There is exactly one root \(t_*\in(t_1,t_2)\).

The precise statement is

\[
\begin{array}{ll}
d(t)=0 & 0\le t\le t_0,\\
d(t)<0 & t_0<t<t_*,\\
d(t)=0 & t=t_*,\\
d(t)>0 & t>t_*.
\end{array}
\]

This is exactly one strict crossing on \((t_0,\infty)\). The whole nonnegative axis contains the initial interval of zeros.

#### 5.3 The restriction \(\varepsilon\ge0\)

For the general unequal-mean theorem, the physical privacy domain can contain zero or one crossing in its interior.

Indeed,

\[
t_*>1\iff \operatorname{TV}(W)<\operatorname{TV}(V).
\]

For example, take

\[
V=1,\qquad W=2\operatorname{Bernoulli}(0.9).
\]

The weight signs are \(+,-,+\), while

\[
\operatorname{TV}(W)=0.9A(2)\approx0.614421,
\qquad
\operatorname{TV}(V)=A(1)\approx0.382925.
\]

Here \(t_*<1\). There is no crossing at positive \(\varepsilon\).

Equality at \(t_*=1\) is possible too. In the same example, replace \(0.9\) by \(A(1)/A(2)\).

This explains the unequal-mean numerical cases in which the positive-\(\varepsilon\) grid sees only one sign.

The sign condition must include all three blocks. Allowing fewer sign changes destroys the existence argument. The common Gaussian variance and the nonnegative shifts are also used in the proof.

#### 5.4 The same-mean corollary

Let \(J\) be a nonnegative integer-valued variable of finite support, with mean \(m\le1\) and positive probability above one.

Then

\[
\begin{aligned}
c(0)&=\sum_{j\ge2}(j-1)\Pr(J=j)>0,\\
c(1)&=-\sum_{j\ge2}j\Pr(J=j)<0.
\end{aligned}
\]

The remaining coefficients are nonnegative.

Convexity of total variation and strict concavity of \(A\) give

\[
\operatorname{TV}(aJ)
\le\mathbb E A(aJ)
<mA(a).
\]

Thus \(t_*>1\).

The strict conclusions about \(\varepsilon\) apply throughout the usual domain \(\varepsilon\ge0\). Over all real \(\varepsilon\), the initial equality region must be retained.

### 6. X2′. Fixed-noise threshold

For ELS against ULS,

\[
W=aB,\qquad V=aJ/K.
\]

The weight differences at the two extremes are

\[
c(0)=(1-p)-(1-p)^K>0,
\qquad
c(a)=p-p^K>0.
\]

Every intermediate weight difference is negative.

X1 therefore gives a unique crossing after \(t_0=(1-p)^K\). X2 places it strictly above one.

Writing \(\varepsilon_*=\log t_*\), one obtains

\[
\boxed{\displaystyle
\delta_{\rm ELS}(\varepsilon;K\sigma)
\le\delta_{\rm ULS}(\varepsilon;\sigma)
\iff \varepsilon\ge\varepsilon_*.}
\]

Equality holds at \(\varepsilon_*\). Both surrounding inequalities are strict.

#### 6.1 The two directions

For \(P=P_V\),

\[
H_t(Q\Vert P)=1-t+tH_{1/t}(P\Vert Q).
\]

Consequently, the add-direction difference has the sign of the remove-direction difference at \(1/t\).

For \(t\ge1\), ELS is weakly worse in the add direction. The inequality is strict precisely when

\[
t^{-1}>(1-p)^K.
\]

The symmetric comparison also follows. I checked the additional A7 ingredient independently for these pairs.

For a nonnegative Gaussian shift mixture with positive mass at zero, \(\log L\) is convex. Compare \(L\) with a deterministic Gaussian likelihood ratio \(Y_b=e^{bz-b^2/2}\), choosing \(b\) to match their hockey-stick values at \(1/t\).

The set where \(\log L-\log Y_b<0\) is an interval. The tail difference is positive near zero. The nonnegative-after part of the Continuable Intelligence crossing lemma therefore compares their hockey-stick values at \(t\).

The deterministic Gaussian pair is symmetric. This gives remove dominance for the mixture. The case where the add divergence vanishes is immediate.

Thus the symmetric curve has the threshold claimed in X2′.

#### 6.2 Independent numerical recomputation

I solved the two likelihood equations and then the crossing equation using Gaussian tail probabilities. These computations used floating-point arithmetic.

| \(K\) | \(p\) | \(\sigma\) | Recomputed \(\varepsilon_*\) |
|---:|---:|---:|---:|
| 2 | 0.01 | 1 | 0.0013103790 |
| 2 | 0.5 | 1 | 0.0326980792 |
| 5 | 0.01 | 1 | 0.0010325960 |
| 5 | 0.1 | 2 | 0.0025189743 |
| 10 | 0.01 | 0.5 | 0.0040439838 |
| 10 | 0.5 | 1 | 0.0576594366 |
| 20 | 0.001 | 1 | 0.0000894265 |

All seven agree with the note.

For \(K=2,p=0.5,\sigma=1\), I obtained

| \(\varepsilon\) | ELS at noise 2 | ULS at noise 1 |
|---:|---:|---:|
| 0 | 0.1930032115 | 0.1914624613 |
| 1 | 0.0172331649 | 0.0288676178 |

This gives the explicit calibrated counterexample \(\delta=0.192\) at \(\varepsilon=0\).

The small thresholds in the table have no uniform interpretation. For fixed \(K\ge2\) and \(0<p<1\),

\[
\lim_{\sigma\downarrow0}\varepsilon_*(K,p,\sigma)=\infty.
\]

Indeed, at every fixed finite \(\varepsilon\), the two remove divergences converge respectively to \(q_K\) and \(p\). Their difference stays strictly positive for sufficiently small noise.

X2′ fixes the noise throughout the comparison. It leaves the calibrated positive-\(\varepsilon\) region unresolved.

### 7. X3a. Order 3 for \(2K\le M\)

**Verdict: fully proved.**

The assumptions are \(T=bM\), \(C=I\), aligned unit inputs, \(1\le K\le M\), and independent copies of the sampler. The comparison concerns the remove direction.

The circular law is uniform over the \(K\)-subsets satisfying separation \(b\), including the wraparound gap.

The nested law chooses a uniform residue class modulo \(b\), followed by a uniform \(K\)-subset of that class.

For \(t=e^{a^2}\),

\[
\mathbb E_Q L^\alpha
=\mathbb E t^{\sum_{i<j}|S_i\cap S_j|}.
\]

This identity holds for positive integer \(\alpha\). It follows by integrating the product of the Gaussian likelihood ratios.

#### 7.1 Inclusion probabilities

Write

\[
g(n)=\frac{(K)_n}{(M)_n}
\]

for \(n\le K\), and set \(g(n)=0\) for \(n>K\).

For a nonempty set \(J\), put \(\pi_{|J|}=g(|J|)/b\).

I inspected the relevant counting and probability arguments in `DPLean/Correlated/CircularNested.lean`.

With \(A=T-K(b-1)\), the circular family has size

\[
\frac TK\binom{A-1}{K-1}.
\]

The number containing a fixed nonempty \(J\) of size \(j\le K\) is bounded by

\[
\binom{A-j}{K-j}.
\]

Since \(A\ge M\), division gives

\[
P_{\rm circ}(J)\le
\frac KT\frac{(K-1)_{j-1}}{(M-1)_{j-1}}
=\pi_j.
\]

For nested sampling the inclusion probability is exactly \(\pi_j\) when \(J\) lies in one residue class. Otherwise it is zero.

Both laws satisfy

\[
\sum_{|J|=j}P(J)=\binom Kj.
\]

It follows that

\[
\sum_{|J|=j}P_{\rm circ}(J)^2
\le
\sum_{|J|=j}P_{\rm nest}(J)^2.
\]

For \(b\ge2\) and \(2\le K<M\), the inequality is strict at \(j=2\).

#### 7.2 Expansion over the three edges

Put \(u=t-1\ge0\). Expand each factor using

\[
t^{|S_i\cap S_j|}
=\sum_{J_{ij}\subseteq S_i\cap S_j}u^{|J_{ij}|}.
\]

The resulting terms have the form

\[
u^{|A|+|B|+|C|}
P(A\cup B)P(A\cup C)P(B\cup C).
\]

The four cases in the note are exhaustive.

* **No occupied edge.** The contribution is one.
* **One occupied edge.** The order 2 argument applies directly.
* **Two occupied edges.** Bounding the two single-set probabilities by \(\pi_{n_1}\pi_{n_2}\) works. The remaining sum is \(\binom K{n_1}\binom K{n_2}\). Nested sampling attains the bound.
* **Three occupied edges.** Bounding one union probability produces the stated function \(\Psi(o)\), where \(o=|S_1\cap S_2|\). Nested sampling again attains the bound because a nonempty common edge forces both sets into the same residue class.

The last equality condition is essential. It holds exactly as used.

#### 7.3 Newton coefficients

For fixed nonempty edge sizes \(n_1,n_2\), let \(n=n_1+n_2\) and \(q=|J_1\cap J_2|\).

The finite difference identity is

\[
g(n-q)=\sum_{\ell=0}^q
c_\ell\binom q\ell,
\]

with

\[
c_\ell
=\sum_{i=0}^\ell(-1)^i\binom\ell i g(n-\ell+i)
=\frac{(K)_{n-\ell}(M-K)_\ell}{(M)_n}.
\]

For \(n\le M\), the final identity also follows by sampling a uniform \(K\)-subset of an \(M\)-element population. Require \(n-\ell\) designated elements to be present and another \(\ell\) designated elements to be absent. Inclusion-exclusion gives the first expression. Direct counting gives the second.

This interpretation proves nonnegativity, including the cases where the probability is zero.

The counting identity

\[
\sum_{J_1,J_2}\binom{|J_1\cap J_2|}{\ell}
=
\binom o\ell
\binom{K-\ell}{n_1-\ell}
\binom{K-\ell}{n_2-\ell}
\]

is correct.

Products of the basis polynomials \(\binom oi\) have nonnegative coefficients in the same basis. Counting pairs of subsets according to their union proves this fact.

All steps apply when \(2K\le M\). The single-edge contribution at size two gives strictness for the nontrivial parameters.

Hence

\[
D_3(P_{\rm circ}\Vert Q)
\le D_3(P_{\rm nest}\Vert Q),
\]

strictly for \(b\ge2,\ K\ge2,\ t>1\) in the theorem's range.

### 8. X3b. A counterexample to the proposed proof method

**The missing Newton positivity condition is false in general.**

There are two separate failures. One concerns coefficients as polynomials in \(u\). The other concerns their actual values at positive \(u\).

Let

\[
\Psi(o)=((1+u)^o-1)H(o)
=\sum_{\ell=0}^K\psi_\ell(u)\binom o\ell,
\]

where \(H(o)\) is the second factor in Section 3.3 of the note.

#### 8.1 Negative polynomial coefficient

For

\[
K=15,\qquad M=16,\qquad \ell=15,
\]

I obtained

\[
\boxed{[u^{33}]\psi_{15}(u)=-\frac{14870765}{16}.}
\]

The adjacent coefficients are

| Degree | Coefficient |
|---:|---:|
| 32 | \(498607515/16\) |
| 33 | \(-14870765/16\) |
| 34 | \(124215/16\) |
| 35 | \(91306215/16\) |

I reproduced these values by two independent finite-sum formulas.

The exact polynomial scan covered all 378 pairs

\[
1\le K\le28,\qquad K<M<2K.
\]

There were 46 triples \((K,M,\ell)\) with at least one negative polynomial coefficient.

All cases in the note's stated range \(M\le12\) passed.

#### 8.2 Negative Newton coefficient at a positive argument

A negative polynomial coefficient alone leaves open the possibility that \(\psi_\ell(u)\ge0\) for every positive \(u\).

That stronger possibility also fails.

At

\[
K=25,\qquad M=26,\qquad \ell=25,\qquad t=4,\quad u=3,
\]

I obtained exactly

\[
\boxed{
\psi_{25}(3)=
-\frac{21018705023865411343319339274365156102163}{26}.
}
\]

Equivalently,

\[
\frac{26\psi_{25}(3)}{3^{25}}
=-24807019461388630237001305041.
\]

Two independent integer calculations agreed.

Here is a compact reproducible certificate. Define the linear operator

\[
\mathcal L(x^r)=g(r).
\]

Counting the choices in the overlap and outside it gives

\[
H(o)=\mathcal L\left[
(1+(2u+u^2)x)^o(1+ux)^{2K-2o}
-2(1+ux)^K+1
\right].
\]

For \(K=25,M=26,u=3\), one has \(26g(r)=26-r\) for \(0\le r\le25\). Therefore

\[
\begin{aligned}
26\psi_{25}(3)
={}&\sum_{o=0}^{25}(-1)^{25-o}\binom{25}o(4^o-1)\\
&\quad\cdot
\sum_{r=0}^{25}(26-r)[x^r]\left[
(1+15x)^o(1+3x)^{50-2o}
-2(1+3x)^{25}+1
\right].
\end{aligned}
\]

This produces the negative integer displayed above.

I also evaluated the same quantity using

\[
\binom MK\mathcal L(f)
=[z^K](1+z)^Mf\left(\frac z{1+z}\right).
\]

That calculation uses the finite difference in \(o\) before extracting the coefficient of \(z^K\).

#### 8.3 Direct check of the actual order 3 inequality

The negative Newton coefficient does not decide the sign of the final expectation.

I directly enumerated both sampling laws at the two parameter choices above, with \(b=2\). I used rotation symmetry and integer overlap histograms.

| \(b\) | \(M\) | \(K\) | Circular sets | Nested sets | Result |
|---:|---:|---:|---:|---:|---|
| 2 | 16 | 15 | 256 | 32 | Every coefficient of degree at least two is positive |
| 2 | 26 | 25 | 676 | 52 | Every coefficient of degree at least two is positive |

The coefficients here belong to the complete nested minus circular third moment in \(u=t-1\).

For the second case, at \(t=4\), the exact moment difference is

\[
\frac{
2948020653184253285540580639559368348805197987840
}{371293}>0.
\]

Thus both examples satisfy the desired strict order for all \(t>1\).

The unrestricted dense case remains open. The particular proof route requiring all \(\psi_\ell(u)\ge0\) has a counterexample.

### 9. X3c. Independent exact enumeration

I reconstructed the circular family from the possible integer gaps. I reconstructed the nested family separately. I checked their cardinalities against the closed formulas.

For each order \(r\), I counted occupancy vectors \(N\) across independent copies. The histogram exponent is

\[
h(N)=\sum_c\binom{N_c}{2}.
\]

The coefficient of \(u^j\) in the moment is exactly

\[
\frac{1}{|\mathcal F|^r}
\sum_N \operatorname{count}(N)\binom{h(N)}j.
\]

All computations used integers and `Fraction`.

The independently reproduced counts match the note.

| Rényi order | Cases checked | Negative coefficients of nested minus circular |
|---:|---:|---:|
| 2 | 54 | 0 |
| 3 | 34 | 0 |
| 4 | 18 | 0 |
| 5 | 11 | 0 |
| 6 | 7 | 0 |
| 7 | 5 | 0 |
| 8 | 4 | 0 |
| 9 | 3 | 0 |
| **Total** | **136** | **0** |

I also used direct enumeration of unordered tuples with their exact permutation multiplicities. That check covered 90 small order 3 cases, including boundary cases.

Two explicit third-moment differences are

\[
\begin{aligned}
(b,M,K)=(2,3,2):\quad&
\frac{u^2}{6}+\frac{181u^3}{486}
+\frac{u^4}{4}+\frac{5u^5}{54}
+\frac{5u^6}{324},\\
(b,M,K)=(2,4,2):\quad&
\frac{u^2}{10}+\frac{373u^3}{2250}
+\frac{9u^4}{100}+\frac{2u^5}{75}
+\frac{u^6}{225}.
\end{aligned}
\]

I independently computed the connected contributions through the moment-cumulant recurrence. The 66 cases identified in the note all passed. The connected comparison also passed on the full set of 136 cases.

The proposed induction for arbitrary integer orders still has a genuine gap. The disjointness conditions arising during vertex removal can generate negative coefficients. Positive contributions from the remaining terms would need a separate argument.

The approximate expression involving \(x\approx K/M\) in Section 3.5 supplies useful intuition. It supplies no finite-parameter proof.

### 10. X3d. Real orders, KL and the privacy curve

#### 10.1 High-noise expansion

The stated leading coefficient is correct.

Let

\[
X_a=L_a-1,\qquad
\Delta=\sum_{|J|=2}
\big(P_{\rm nest}(J)^2-P_{\rm circ}(J)^2\big).
\]

For \(b\ge2\) and \(2\le K<M\), the order 2 inclusion argument gives \(\Delta>0\).

Both samplers have the same singleton marginals and fixed cardinality \(K\).

Write

\[
L_a=1+aU+a^2V+O(a^3)
\]

in every fixed finite \(L^r(Q)\) space. With \(q=K/T\),

\[
U=q\sum_c Z_c,
\qquad
V=\frac12\mathbb E_S
\left[\left(\sum_{c\in S}Z_c\right)^2-K\right].
\]

The second moment follows directly from the overlap formula:

\[
\mathbb E L_a^2
=\mathbb E e^{a^2|S_1\cap S_2|}.
\]

The difference of these second moments is

\[
\Delta a^4+O(a^6).
\]

For the third centered moment, the coefficient of \(a^4\) is \(3\mathbb E U^2V\). This is common to both samplers. Indeed, the covariance between \(U\) and \(\sum_{c\in S}Z_c\) is always \(qK\).

For the fourth centered moment, the coefficient is \(\mathbb E U^4\). That is common too.

Taylor expansion at one now yields

\[
\boxed{
\mathbb E_Q L_{\rm nest}^{\alpha}
-\mathbb E_Q L_{\rm circ}^{\alpha}
=
\frac{\alpha(\alpha-1)}2\Delta a^4+o(a^4).
}
\]

The differentiations under the Gaussian integral are justified. The support is finite. On a compact interval of \(a\), each derivative through the required order is bounded by a polynomial in \(\|Z\|\) times \(e^{c\|Z\|}\). Negative powers of \(L_a\) admit the same type of bound by retaining a single positive mixture component.

For KL, use \(f(x)=x\log x\). Its second derivative at one equals one. The coefficient becomes \(\Delta/2\).

The same argument applies to reverse KL using \(f(x)=-\log x\). It also applies to the reverse Rényi moment using \(f(x)=x^{1-\alpha}\).

Thus the high-noise comparison holds in both directions at every fixed real order above one. The neighborhood of zero may depend on the order and sampling parameters.

#### 10.2 Independent simulation

I inspected the original `x3_curve.py`.

Its proposal distribution is the mixture \(0.75Q+0.25P_{\rm circ}\). The importance weight is correct. Its real-order calculation covers forward moments. Its two KL calculations cover both directions.

The standard errors for large moments deserve caution. The likelihood ratios have lognormal tails. Ordinary sample standard errors can be misleading when the dominant observations are rare.

I ran a separate conditional Gaussian simulation. It integrates the component along the all-ones vector analytically and samples the orthogonal component.

The independent simulation used 64,000 samples for each of the six original triples at \(a=0.7\). It covered eight hockey-stick thresholds, both KL directions and three Rényi orders in both directions.

All 96 point estimates had the predicted sign. Some were within one estimated standard error of zero.

For total variation, the estimates of nested minus circular were

| \((b,M,K)\) | Estimated difference | Estimated standard error |
|---|---:|---:|
| \((2,3,2)\) | 0.002287 | 0.000441 |
| \((2,4,2)\) | 0.001998 | 0.000350 |
| \((2,4,3)\) | 0.007859 | 0.000587 |
| \((3,3,2)\) | 0.003726 | 0.000405 |
| \((2,5,3)\) | 0.007281 | 0.000628 |
| \((2,5,4)\) | 0.015119 | 0.001621 |

I did not reproduce the original two-million-sample experiment at all five noise levels.

#### 10.3 Implications between the statements

The full hockey-stick comparison would imply Blackwell dominance of the nested binary experiment over the circular experiment. For binary experiments, the complete family of hockey-stick inequalities characterizes the testing region.

That would imply the comparison for both Rényi directions, both KL directions and independent compositions.

The integer moment inequalities alone do not establish this conclusion. The high-noise expansion also leaves the general hockey-stick comparison open.

The structural objections in Section 3.2 are valid in the nontrivial range \(b\ge2,\ 2\le K<M\).

For convex order, a martingale coupling supported on cube vertices must be constant conditionally on each vertex. Distinct laws on those vertices therefore cannot be comparable.

For supermodular order, a separated pair in different residue classes gives a direct obstruction.

For mixtures of relabelled nested samplers, every block of \(M\) points would have to be \(b\)-separated on a circle of length \(bM\). All gaps must equal \(b\). Such blocks are residue classes.

### 11. X4. Additional checks

#### 11.1 Many epochs

I read Section 3 of `scan3_sampling_accounting.md`.

For distinct output laws and matched marginals,

\[
D_{\rm KL}(P_\pi\Vert Q)
=D_{\rm KL}(P_\pi\Vert P_{\rm Pois})
+D_{\rm KL}(P_{\rm Pois}\Vert Q).
\]

This follows from the product structure of \(Q\) and \(P_{\rm Pois}\).

For independent epochs and integrable privacy loss, the strong law gives

\[
\frac{\varepsilon_E(\delta)}E
\longrightarrow D_{\rm KL}(P\Vert Q)
\]

in the remove direction at every fixed \(0<\delta<1\).

One can derive this directly from

\[
H_{e^\varepsilon}(P^E\Vert Q^E)
=\mathbb E_{P^E}(1-e^{\varepsilon-L_E})_+.
\]

Setting \(\varepsilon/E\) strictly below or above the KL limit makes this expression tend respectively to one or zero.

Strict KL separation therefore proves eventual strict separation of the calibrated privacy parameters.

The quantifier on the number of epochs depends on the sampler and \(\delta\). The add direction for uniform allocation uses an additional argument.

#### 11.2 Fixed-size replacement

I independently evaluated Equation (5) of [Bok, §§4.1 and 4.2](https://arxiv.org/html/2610.17120).

For \(\alpha=1.05,\Delta=3,p=0.1\), I integrated

\[
\frac1{\alpha-1}\log
\mathbb E\left[
(1-p+pe^{3X-9/2})^\alpha
(1-p+pe^{3(uX+\sqrt{2u-u^2}Y)-9u})^{1-\alpha}
\right],
\]

where \(X,Y\) are independent standard Gaussians.

Three different uniform quadrature meshes on \([-14,14]^2\) agreed.

| \(u\) | Recomputed divergence |
|---:|---:|
| 0 | 0.2492528094 |
| 0.2 | 0.2527490084 |
| 0.36 | 0.2549201261 |
| 0.45 | 0.2544266221 |
| 0.5 | 0.2536441769 |

The interior value exceeds both endpoint values. This is strong numerical evidence for an interior maximizer. I did not construct a rigorous quadrature error certificate.

Bok's Proposition 2 gives sufficient conditions for endpoint solutions. The displayed parameters fall outside those conditions.

## Part B. Prior art

### 12. Charles et al., arXiv 2407.07737

I checked the [submission history](https://arxiv.org/abs/2407.07737) and the [complete v1 HTML](https://arxiv.org/html/2407.07737v1).

The submission history contains one version, dated 10 July 2024.

I read the following passages directly.

* Theorems 1 and 2 and their symmetric hockey-stick formulas.
* The observation preceding Theorem 2 that the ULS pair is obtained by setting the ELS group size to one.
* The fixed-compute discussion and the experimental sampling caveat.
* Section 3, including the two infimum definitions, Conjecture 1, Lemma 1 and the explanatory paragraphs.
* Figures 1, 2 and 9 through their captions and surrounding discussion.
* Appendix A.1 on accounting and calibration.
* Appendix B on noise variance.
* Appendix C, including the Jensen argument.
* The limitations paragraph.

The conjecture applies to all five parameters. The two accounting theorems explicitly include \(\varepsilon=0\).

The paper's comparison fixes \(G_{\rm ULS}=G_{\rm ELS}=K\) and \(p=q\). Lemma 1 concerns integer-order forward Rényi divergence.

Appendix C has a minor indexing issue. Its displayed Jensen calculation selects a column uniformly from \(\{0,\ldots,K\}\). The averaging identity requires exactly \(K\) Bernoulli columns. With that convention, the argument is valid.

I found no separately titled Remark in the complete HTML. I checked the explanatory observation preceding Theorem 2 and the discussion following Lemma 1.

Figures 2 and 9 use \(K=32\), \(T=1000\), and \(N=1024\). Appendix B fixes \(\delta=10^{-6}\). Their evidence does not address the one-step TV regime.

I found no monotonicity theorem for \(F_K(p)/p\), no exact failure interval, and no positive fixed-noise crossing theorem.

The later publication is [Learning with User-Level Differential Privacy under Fixed Compute Budgets, IEEE SaTML 2025](https://satml.org/2025/accepted-papers/). I verified its title, authors and conference abstract. I also read the [Google Research discussion](https://research.google/blog/fine-tuning-llms-with-user-level-differential-privacy/). I could not inspect the complete IEEE text. The project's statement that the published paper omits the conjecture remains independently unverified here.

**Prior-art verdict for X2 and X2′: NOT FOUND.**

The elementary failure region \(p\le\delta<q_K\) follows easily from the two source formulas. The positive-infimum region requires the TV comparison or another substantive argument.

### 13. Group privacy and Gaussian mixture accounting

#### 13.1 Ganesh, arXiv 2401.10294

I read [Theorems 3.1 and 3.3 and the surrounding arguments](https://arxiv.org/html/2401.10294v2), dated 13 March 2024.

The Poisson-sampled group mechanism has binomial random sensitivity. Fixed-size sampling produces a hypergeometric sensitivity with the relevant replacement factor.

The exact ELS mixture experiment is established prior art.

I found no comparison of its normalized TV against a Bernoulli shift at the same mean.

#### 13.2 Jiang et al., arXiv 2408.09943

I read the [abstract and version history](https://arxiv.org/abs/2408.09943).

There are two versions, dated 19 and 24 August 2024.

I attempted the unversioned HTML, v1 HTML and v2 HTML. None was readable. A direct request to the v2 HTML endpoint also returned HTTP 404.

I read indexed excerpts of the [VLDB publication, Section 4.1](https://www.vldb.org/pvldb/vol18/p322-jiang.pdf#page=6), including the statements surrounding Theorems 4.1 and 4.2.

Those passages concern Rényi group-privacy bounds and the improvement over generic group conversion. They discuss binomial moments.

**The complete paper was not read.** I cannot exclude an additional relevant observation in an unread section.

#### 13.3 Other sampling comparisons

| Source | Passages checked | Relevance |
|---|---|---|
| [Zhu, Dong and Wang, 31 May 2022](https://arxiv.org/html/2106.08567) | Lemma 9, Theorems 10 and 11, Proposition 30 and the related appendix discussion | Dominating pairs, adaptive composition and separate add/remove sampling formulas |
| [Lebeda et al., 8 April 2025](https://arxiv.org/html/2405.20769v2) | Proposition 11, Conjecture 12, Section 6 | Poisson versus sampling without replacement and directional dominance |
| [Chua et al., 6 June 2024](https://arxiv.org/html/2403.17673v2) | Theorem 4.2, proof sketch, Conjecture 4.3 and Figure 2 | Opposite privacy orders at small and large \(\varepsilon\) for deterministic and Poisson batches |
| [Chua et al., 6 November 2024](https://arxiv.org/html/2411.04205) | Abstract and sampler comparisons | Multi-epoch shuffling and Poisson accounting |
| [Chua et al., 31 March 2025](https://arxiv.org/html/2412.16802) | Appendix D, Theorem D.1 and Lemma D.2 | Opposite signs for allocation versus Poisson and the KL product-marginal argument |
| [Birrell et al., 19 August 2024](https://arxiv.org/abs/2408.10456) | Abstract | Fixed-size sampling with and without replacement, RDP bounds and leading-order comparisons |
| [Räisä et al., 2024](https://arxiv.org/html/2402.03990) | Sections 5 and 6, especially Conjecture 6.3 | Effective noise as a function of Bernoulli sampling rate |
| [Kalinin, September 2024](https://arxiv.org/html/2409.04636) | Sampled Gaussian formula and proof of the sufficient condition | Effective-noise monotonicity under conditions on \(\varepsilon,q,\delta\) |
| [Bok, 12 October 2026](https://arxiv.org/html/2610.17120) | Section 4, Equation (5), Proposition 2 | Fixed-size replacement and two-dimensional Gaussian mixtures |

Some mathematical expressions in the Lebeda HTML were missing from the extracted text. I checked the surrounding statements and the corresponding characterization in the Continuable Intelligence repository.

The closest potential confusion is the effective-noise work of Räisä et al. and Kalinin. Their parameter varies the Bernoulli sampling probability and calibrates Gaussian noise to a prescribed privacy target. X2a varies a binomial mixing law of fixed support and fixes the Gaussian scale.

I found no deduction of X2a from those results.

### 14. Schuchardt et al., arXiv 2502.02410

I checked the [version history](https://arxiv.org/abs/2502.02410). It has three versions.

| Version | Date | Material read |
|---|---|---|
| [v1](https://arxiv.org/html/2502.02410v1) | 4 February 2025 | §§4.5 and 5.1, Figure 4 discussion |
| [v2](https://arxiv.org/html/2502.02410v2) | 29 May 2025 | §§4.5 and 5.1, Figure 2 discussion, from the directly retrieved HTML |
| [v3](https://arxiv.org/html/2502.02410) | 4 August 2025 | §§4.5 and 5.1, Figure 2 discussion, Appendix C.1 and Theorem F.7 |

The v2 HTML was accessible through a direct text request even though the web reader failed to open that specific URL.

All three versions discuss the trade-off.

At one training step, their numerical example gives the smaller \(\delta\) for \(\lambda=1\) when \(\varepsilon\ge0.1\). After 100 compositions, the advantage extends across the small-\(\varepsilon\) range studied.

The authors explicitly leave an analytical investigation of this behavior open.

For the lower-bound pair, define

\[
J_\lambda
=\operatorname{Bernoulli}(\rho_\lambda)
  \operatorname{Binom}(\lambda,r),
\qquad
\rho_\lambda=\frac{\lfloor\Lambda/\lambda\rfloor}{N},
\]

with independence between the two factors.

The same-mean X1 corollary applies directly when

\[
\lambda\rho_\lambda=\rho_1.
\]

This includes the exactly divisible batch-size case. The floor in the published definition can break equality of means for arbitrary \(\Lambda\).

The general X1 sign argument still applies in the usual nondegenerate floor case. With \(\rho_1=\Lambda/N\), one has

\[
\lambda\rho_\lambda r\le \rho_1r.
\]

The zero mass is then larger for \(J_\lambda\), the mass at one is smaller, and there is positive mass above one. The TV comparison follows from the same concavity argument with the weak mean inequality.

This establishes an exact crossing for the stated comparison pairs.

For \(\lambda>1\), Theorem F.7 supplies a lower bound on the mechanism's privacy profile. Section 4.5 explicitly discusses the difficulty of obtaining tight bounds there.

Consequently, the large-\(\varepsilon\) advantage of \(\lambda=1\) transfers to the mechanism. The small-\(\varepsilon\) advantage of the other pair alone cannot establish the corresponding mechanism inequality.

**Prior-art verdict: PARTLY KNOWN.** The numerical phenomenon and the analytical question are public. I found no crossing lemma in the passages or keyword searches of these versions.

### 15. The crossing lemma dated 5 December 2026

I identified the exact source.

**Continuable Intelligence, _Privacy curves of the subsampled Gaussian mechanism: one crossing and the order of remove and add_.**

The publication commit is [`99d5fe0f8f9ecbcbea3342c853abe22b1d46f9ee`](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/99d5fe0f8f9ecbcbea3342c853abe22b1d46f9ee), dated 5 December 2026 at 01:06:13 UTC.

I read the [problem README](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy), the [Lean proof guide](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/main/problems/subsampled-gaussian-privacy/lean/README.md), and the complete [Crossing.lean](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/main/problems/subsampled-gaussian-privacy/lean/SubsampledGaussian/Crossing.lean).

The mathematical argument is labeled Lemma 11.

The relevant Lean declarations are

* `SubsampledGaussian.CrossingData`
* `CrossingData.nonneg_after`
* `CrossingData.pos_of_tail`
* `CrossingData.neg_before`
* `CrossingData.exists_crossing`

The generic lemma assumes a function \(\Delta\) starting at zero and tending to zero at infinity. Its increments are integrals of \(-D\). The function \(D\) is positive near zero. Its negative set is an interval. Positivity of \(D\) near infinity gives the strict crossing result.

The formal statement includes the initial positivity condition. This condition matters for X1 because of its interval of initial equality.

The exact deduction is to define

\[
\widetilde\Delta(s)=d(t_0+s),\qquad
\widetilde D(s)=D(t_0+s).
\]

The likelihood-ratio sign argument proves the two endpoint positivity conditions and the interval condition. The hockey-stick derivative supplies the integral identity. The generic theorem gives the strict signs on both sides of a threshold. Continuity gives equality at the threshold.

This deduction needs no equality of shift means.

The public repository's main application compares a product of Poisson steps with a deterministic step. Its generic crossing lemma applies to the scalar laws in X1.

**Prior-art verdict for the integration argument: KNOWN.**

**Prior-art verdict for X1 as a theorem about the mixing weights: FOLLOWS EASILY FROM A NAMED SOURCE.**

The placement of the ELS crossing strictly above one still requires X2 or an independent TV inequality.

### 16. Classical variation-diminishing theory and mixture testing

I checked the bibliographic record of [Karlin, _Total Positivity_, 1968](https://books.google.com/books/about/Total_Positivity.html?id=z-EpAQAAMAAJ) and the publisher record of [Jameson, July 2006](https://www.cambridge.org/core/journals/mathematical-gazette/article/abs/counting-zeros-of-generalised-polynomials-descartes-rule-of-signs-and-laguerres-extensions/CCA0F4742F4040DE65C7378D337DE475).

I did not read either complete work.

I read the Gaussian variation-diminishing statement and proof in [Zhang and Zhang, 19 October 2026, Appendix B, Lemmas B.6 and B.7](https://arxiv.org/html/2610.27265). They explicitly identify Karlin's Chapter 5 as the classical source.

Lemma B.6 applies directly to the signed measure

\[
\nu=\sum_xc(x)\delta_x.
\]

Gaussian convolution gives

\[
(\phi*\nu)(z)=\phi(z)R(z).
\]

Since \(\phi(z)>0\), the sign-change bound transfers to \(R\).

This is the classical part of X1. The exponential-polynomial proof additionally controls zero multiplicities.

I searched for earlier formulations through Gaussian mixture testing, single-crossing mixtures, stop-loss transforms, call prices, likelihood-ratio crossings and stochastic orders.

I also checked the abstracts of [Cai and Wu, 9 November 2012](https://arxiv.org/abs/1211.2265) on sparse mixture detection and [Davies et al., 2022](https://proceedings.mlr.press/v167/davies22a.html) on TV lower bounds for two-component Gaussian mixtures.

I found related density-crossing arguments and asymptotic detection results. I found no source stating the precise X2a monotonicity.

The strict decrease of normalized binomial Gaussian-mixture TV is the component with the strongest independent novelty evidence in this review.

### 17. Circular sampling, nested sampling and matrix mechanisms

#### 17.1 McKenna and Ganesh, arXiv 2610.12712

I read the [v2 HTML](https://arxiv.org/html/2610.12712v2), including Section 3, Appendix B.1 and Appendix B.2. The initial submission was 8 October 2026. The revision was 24 November 2026.

The distinction between the two appendices is important.

Appendix B.1 explains how randomizing the residue class gives nested sampling from cyclic sampling. It invokes Blackwell informativeness for that comparison.

It also discusses the empirical preference for Min Sep RA over Nested RA. The authors explain why the same randomization proof does not immediately establish this comparison.

Appendix B.2 introduces the wraparound constraint to eliminate the nonuniform endpoint participation probabilities. Theorem 8 gives the uniform circular sampling law and its cardinality.

The circular law of X3 is precisely this modified law.

The ordinary linear Min Sep RA law in Section 3 has nonuniform marginals. The X3 proof relies on uniform singleton marginals. Its conclusions therefore have the narrower circular scope.

I found no theorem comparing the two circular and nested laws at Rényi order 3.

#### 17.2 Che and Xu, arXiv 2609.01944

I read [Lemma 3.1, Theorem 3.2, the crossing discussion in Section 6 and the open questions](https://arxiv.org/html/2609.01944v1).

Lemma 3.1 gives the exact integer moment identity used by X3.

Theorem 3.2 compares negatively associated sampling with independent Bernoulli sampling at matched marginals.

That theorem does not supply the nested comparison. Nested sampling can create positive dependence within a residue class.

Conjecture 6.3 concerns uniqueness of the crossing between random allocation and Poisson sampling over an epoch. Its likelihood ratios are multivariate. X1 requires scalar monotone likelihood ratios.

I found no resolution of that conjecture through the X1 argument.

#### 17.3 Related matrix-accounting papers

I examined the following additional sources.

* [Choquette-Choo et al., arXiv 2410.06266, revised 20 March 2025](https://arxiv.org/html/2410.06266). I read the sampling overview, the Monte Carlo accounting discussion and the statements around Theorem 2.2.
* [Dong and Ganesh, arXiv 2602.09338](https://arxiv.org/html/2602.09338). I checked the minimum-separation construction and the comparison with cyclic Poisson sampling.
* [Dong and Özgür, 8 May 2026](https://arxiv.org/html/2605.07072). I read the high-noise discussion in Section 3.3. It analyzes marginals and participation-count fluctuations.
* [Sampling-Free Privacy Accounting for Matrix Mechanisms under Random Allocation, arXiv 2601.21636](https://arxiv.org/html/2601.21636). I checked the main accounting theorem and searched for the circular and nested comparisons.
* [Feldman and Shenfeld, arXiv 2502.08202](https://arxiv.org/html/2502.08202) and [arXiv 2602.17284](https://arxiv.org/html/2602.17284). I checked their random-allocation comparisons and accounting results.

I found no source containing the X3a triangle expansion and the resulting circular versus nested order 3 inequality.

The high-noise argument has a more direct derivation from the known integer overlap formula and the project's order 2 inclusion comparison. For integer orders, the coefficient of \(a^4\) comes from two identical edges or two different edges. The different-edge expectations agree by fixed cardinality and uniform marginals. The coefficient is polynomial in the order, and the finite-mixture Taylor calculation in Section 10 extends it to real orders.

**Prior-art verdict for X3a: NOT FOUND.**

**Prior-art verdict for X3d at high noise: FOLLOWS EASILY FROM A NAMED SOURCE, conditional on the project's order 2 result.**

### 18. Citation tracing

I queried OpenAlex for the preprint and the published paper independently.

| OpenAlex work | Reported citations | Titles inspected |
|---|---:|---:|
| [Charles et al., arXiv preprint](https://openalex.org/W4400601193) | 75 | 75 |
| [Charles et al., SaTML publication](https://openalex.org/W4410609246) | 8 | 8 |
| [Schuchardt et al.](https://openalex.org/W4407186397) | 9 | 9 |
| [McKenna and Ganesh](https://openalex.org/W7221555571) | 0 | 0 |
| [Che and Xu](https://openalex.org/W7207730170) | 0 | 0 |

The default OpenAlex query returned 69 citing records for the Charles preprint. Including XPAC records supplied the six remaining titles.

I also screened the indexed abstract terms for the 65 default records with available abstract indexes.

I inspected the relevant passages of three citing papers directly.

* [Learning Privately from Graphs, 27 November 2026](https://arxiv.org/html/2611.37840), on structured subsampling.
* [JAX-Privacy, 19 February 2026](https://arxiv.org/html/2602.17861), on supported accounting mechanisms.
* [It's My Data Too, March 2025](https://arxiv.org/html/2503.03622), on multi-user training examples.

I read the [abstract of arXiv 2601.22320](https://arxiv.org/abs/2601.22320) on user-level continual mean estimation. Its HTML was unavailable.

The Semantic Scholar citation API returned HTTP 429. **Semantic Scholar's citation list was not read.**

No inspected citation supplied the X2 monotonicity or the exact crossing results. Most citing works received title screening. The search does not establish that every passage in every citing work is unrelated.

### 19. Recent AI-assisted mathematical work

#### 19.1 Continuable Intelligence

I enumerated all **184 problem folders** in the [public repository](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems).

I checked that every folder appeared in the repository's result index. I screened the index for privacy, Gaussian sampling, likelihood ratios, variation diminution, Rényi divergence and related terminology.

I inspected the folder listings of the potentially relevant mathematical problems. I read the subsampled Gaussian privacy material identified in Section 15.

The December 5 crossing lemma is directly relevant. I found no indexed result on X2 or X3.

I did not read all 184 complete mathematical manuscripts or all their Lean source files.

#### 19.2 `mfine15/dp-theory-verified`

I inspected the [repository tree and manuscript index](https://github.com/mfine15/dp-theory-verified), covering all 32 manuscript entries.

I searched the TeX text for manuscripts 18, 19, 22 and 30. These cover iteration amplification, multi-epoch shuffling, heterogeneous user privacy and shuffled banded DP-FTRL.

Manuscript 30 is closest to X3. Its subject includes hidden permutations and adaptive Gaussian comparisons. I found no circular versus nested third-moment theorem.

#### 19.3 Google DeepMind

I inspected the [InformationTheory library](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/InformationTheory), including the complete DifferentialPrivacy filename listing.

I examined the theorem declarations in [SubsampledGaussian.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/SubsampledGaussian.lean) and [TotalVariationAmplification.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/TotalVariationAmplification.lean).

The first develops subsampled Gaussian moment bounds. The second develops generic privacy amplification through the TV distance between mixing laws.

I found no theorem giving X2a or X3a.

#### 19.4 SampCert

I inspected the [SampCert README and complete repository filename tree](https://github.com/leanprover/SampCert).

The verified discrete Gaussian sampler, concentrated differential privacy and verified query constructions are relevant background. I found no matching sampling-comparison theorem in the index.

#### 19.5 Drew Stone

I read the full [research index](https://drewstone.github.io/research/), including the entry dated 15 December 2026 on the stronger-clone shuffling result.

The linked individual article was unavailable through the web reader. Its index description concerns locally private randomized channels and shuffling.

I found no entry stating X1, X2 or X3.

#### 19.6 Zenodo

I searched records with publication dates from **23 September through 23 December 2026**, inclusive.

I inspected all 94 returned titles for the title query `differential privacy`. I also searched for privacy amplification, DP-SGD, Rényi privacy, privacy accounting, random allocation, Poisson subsampling, group privacy, user-level sampling, minimum separation, BandMF, Gaussian mixtures, binomial mixtures, hockey-stick divergence and the Charles arXiv identifier.

I read record descriptions for the following particularly relevant works.

| Record | Date | Relevant result |
|---|---|---|
| [23244258](https://zenodo.org/records/23244258) | 8 October | Certified adaptive shuffled Gaussian accounting |
| [24215419](https://zenodo.org/records/24215419) | 14 November | Counterexample to a shuffled DP-SGD dominating pair |
| [24961121](https://zenodo.org/records/24961121) | December | Extremal representations for bounded likelihood-ratio moments |
| [25009690](https://zenodo.org/records/25009690) | 9 December | Cubic majorant for fifth-order Rényi privacy |
| [25102316](https://zenodo.org/records/25102316) | December | Asymptotic adaptive shuffled Gaussian worst cases |
| [25511847](https://zenodo.org/records/25511847) | December | Finite rational \(f\)-DP and Poisson mixture identities in Lean |
| [25511848](https://zenodo.org/records/25511848) | 22 December | Random allocation and Poisson subsampling comparisons, including Lean proofs |
| [25552475](https://zenodo.org/records/25552475) | 23 December | Extremal inputs for shuffle privacy |
| [25568877](https://zenodo.org/records/25568877) | 23 December | Exact order 2 Rényi amplification by shuffling |

Jagrit Vats's December 22 record is particularly relevant to collision risk. It contains forward integer Rényi comparisons, finite Blackwell incomparability results, reverse Rényi work and a KL argument.

Its stated subjects differ from X2 and X3. I found no exact claim collision in the inspected record descriptions.

The attached Zenodo manuscripts and proof archives were not read.

### 20. Search limits and reproducibility

I ran multiple rounds of general web and academic literature searches. They covered the following query families.

* The Charles title and arXiv identifier with Conjecture 1, ELS, ULS, proof, counterexample, resolved and Lean.
* Gaussian mixture TV with binomial shifts, sparse alternative testing, monotonicity, thinning and concentration functions.
* Gaussian variation diminution, generalized Descartes rules, density crossings, likelihood ratios and stop-loss transforms.
* Poisson sampling against fixed-size, group and random-allocation sampling.
* Circular minimum separation, nested random allocation, wraparound, third moments, integer Rényi orders and Blackwell dominance.
* Recent public formalizations, preprints and Zenodo records.

I read all sections of `scan4_crossings.md`, Sections 4 and 5 of `docs/提取风险与凸序定理.md`, and the complete `DPLean/Sampling/UserSamplingConjecture.lean`.

I additionally inspected the relevant parts of `CircularNested.lean`, `ElsUlsDefs.lean`, the preceding sampling-accounting note, and the original X3 testing scripts and output.

The project Lean file proves the \(p=1/2\) TV and calibration results. It does not contain the all-rate multiplier theorem or the new third-moment theorem. I did not compile it or run `lake build`.

My independent scripts are confined to `scratch/night5/codex_cross/`.

| Script | Computation |
|---|---|
| `tv_cert.py` | Rational enclosures for TV, normalized ratios and derivatives |
| `crossing.py` | Independent fixed-noise crossing calculations |
| `overlap.py` | Direct tuple enumeration and exact Newton coefficient scan |
| `triangle.py` | Independent negative-coefficient certificates |
| `dense.py` | Direct third moments in the two dense counterexample cases |
| `orders.py` | Exact integer-order and connected contributions |
| `curves.py` | Conditional Gaussian simulation of both directions |
| `replace.py` | Independent fixed-size replacement quadrature |

I changed no project file outside that directory. I saved no downloaded paper or PDF.

**Not read:** eprint.iacr.org, OpenReview, Project Euclid, the complete IEEE publication, the complete Jiang et al. paper, the complete Karlin book, the complete Jameson article, Semantic Scholar's citation list, Google Scholar, the inaccessible individual Drew Stone article, and the full texts of every citation and repository manuscript screened by title.

The figure checks used captions and accompanying textual discussions. I did not inspect graphical images.

All prior-art verdicts are bounded by these access and coverage limits. Collision ratings are qualitative judgments as of 23 December 2026.

## Value for language models and publication risk

X2 gives user-level DP training accountants an exact answer for one step, including the positive-noise regime where both calibrations are meaningful.  
X2′ identifies when the ordering reverses, although the seven tested thresholds are small and the multi-step calibration problem remains open.  
X3 establishes a useful higher-order comparison for repeated participation under independent Gaussian noise, with limited direct coverage of correlated DP-FTRL training.  
For DP language-model inference, the results apply to Gaussian mixture releases with matching sampling assumptions, and their implications for adaptive token generation remain unproved.  
I assess the risk of independent publication within weeks as high for X1, medium for the Charles counterexample and crossing result, and low to medium for the exact X2a multiplier theorem and X3a.