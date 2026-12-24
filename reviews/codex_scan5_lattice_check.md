# codex review (integer noise check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan5_*.md`, `scan4_*.md`), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan5.md`; its claim names differ from the theorem names of the final document `docs/离散高斯、解码、抽样率与审计.md`. Claims that are not in the final documents were not used.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| S2. Curvature criterion and strict shortening | **Fully proved** | **NOT FOUND** | [Awan and Ramasethu, November 2024](https://www.jmlr.org/papers/v25/23-1624.html) | Medium |
| S2. Reduction to windows | **Fully proved** | **FOLLOWS EASILY FROM A NAMED SOURCE** | [Su, Su and Wang, 11 October 2024](https://arxiv.org/abs/2410.09296), Theorem A.7, and Neyman–Pearson theory | High |
| S2. Exact central window for every shift | **Fully proved** | **PARTLY KNOWN** | [Awan and Ramasethu, November 2024](https://arxiv.org/html/2308.08343v3), Theorem 32, and the project's scalar Gaussian proof | Medium |
| S1. Exact Skellam GDP parameter | **Fully proved**, for \(s>0\) | **NOT FOUND** | [Agarwal, Kairouz and Liu, 11 October 2021](https://arxiv.org/abs/2110.04995) | Medium |
| S1. Vector GDP bound | **Fully proved** | **FOLLOWS EASILY FROM A NAMED SOURCE**, conditional on the scalar result | [Dong, Roth and Su, 7 May 2019](https://arxiv.org/abs/1905.02383), Corollary 3.3 | High |
| S1. Bessel double ratio increases with order | **Fully proved**, including arbitrary real order increments | **FOLLOWS EASILY FROM A NAMED SOURCE** | [Segura, 6 May 2021](https://arxiv.org/abs/2105.02524), Theorem 6 and its differential equations | High |
| S1. \(\mu_{\rm Sk}^2\le 1/s+3/(5s^2)\) | **Fully proved**, with a finite rational certificate supplied below | **NOT FOUND** | [Agarwal, Kairouz and Liu, October 2021](https://arxiv.org/abs/2110.04995) | Medium |
| S3. Arbitrary independent discrete Gaussians | **Proved up to a named gap** | **NOT FOUND** | [Kairouz, Liu and Steinke, 12 February 2021](https://arxiv.org/abs/2102.06387), Proposition 13 | Medium |
| S3. Two or three summands of equal scale | **Computer-assisted proof obtained in this review** | **NOT FOUND** | [Kairouz, Liu and Steinke, February 2021](https://arxiv.org/abs/2102.06387), Theorem 11 | Medium |
| S4. Both asymptotic expansions | **Fully proved** | **FOLLOWS EASILY FROM A NAMED SOURCE**, conditional on the exact parameters | [NIST DLMF, §§7.17 and 10.40](https://dlmf.nist.gov/7.17), [Canonne, Kamath and Steinke, 31 March 2020](https://arxiv.org/abs/2004.00010) | High |
| S5. No finite GDP for additive binomial noise | **Fully proved** | **FOLLOWS EASILY FROM A NAMED SOURCE** | [Jin et al., 19 February 2023](https://arxiv.org/abs/2302.09624), Theorem 1 | Very high |
| S5. Central binomial cell is shortest | **Fully proved below**, with the parity qualification | **NOT FOUND** | [Jin et al., February 2023](https://arxiv.org/abs/2302.09624) | Low |

## 1. S2. The general curvature criterion

### 1.1 Assumptions and log-concavity

Write
\[
\ell_j=\log p_j,\qquad r_j=\ell_{j+1}-\ell_j.
\]
Then \(s_j=r_j-r_{j-1}\).

Assume symmetry, positive mass at every integer, total mass one, and
\[
s_{j+1}\ge s_j\qquad(j\ge0).
\]

Suppose \(s_m>0\) for some \(m\ge0\). Then
\[
r_{m+k}\ge r_{m-1}+(k+1)s_m.
\]
Eventually every increment is positive. The masses cannot tend to zero. This contradicts summability.

Consequently \(s_j\le0\) on the nonnegative integers. Symmetry extends this to all integers.

In fact \(s_0<0\). Otherwise all the \(s_j\) vanish, and symmetry forces constant masses.

Strict log-concavity everywhere is unnecessary. The discrete Laplace example genuinely uses the permitted equality.

Positivity matters. It makes every logarithm and finite quantile well defined. It excludes the endpoint problem of S5.

### 1.2 Likelihood ratios and the reduction to windows

For positive integer \(n\), define
\[
L(k)=\frac{p_{k-n}}{p_k}.
\]
Its logarithmic increment is
\[
\log L(k+1)-\log L(k)=r_{k-n}-r_k\ge0.
\]

Thus upper thresholds are Neyman–Pearson tests. Ties cause no difficulty.

For the test \(X>j\), the two probabilities are
\[
1-F(j)=\Phi(-g(j)),\qquad
1-F(j-n)=\Phi(-g(j-n)).
\]

The GDP inequality at these probabilities is equivalent to
\[
g(j)-g(j-n)\le\mu.
\]

Conversely, the optimal testing curve is linear between adjacent threshold knots, including collinear knots from ties. The map
\[
u\longmapsto\Phi(\Phi^{-1}(u)+\mu)
\]
is concave for \(\mu\ge0\). Checking every knot therefore suffices.

The reflection \(x\mapsto n-x\) exchanges the two distributions.

This verifies the generalization of `Tradeoff.lean`. The explicit exponential likelihood ratio can be replaced by its monotonicity and the identity \(p_{j-n}=L(j)p_j\).

The discrete Gaussian instance is already implicit in [Su, Su and Wang, Theorem A.7](https://arxiv.org/pdf/2410.09296). I checked the displayed knot formula and the randomized threshold proof.

### 1.3 The contradiction argument

I checked `Centre.lean` against the proposed generalization.

Define
\[
M_\delta(c)=\Phi(c+\delta/2)-\Phi(c-\delta/2)
\]
and
\[
S_\delta(c)=\log M_\delta(c+\delta)
-2\log M_\delta(c)+\log M_\delta(c-\delta).
\]

The result `cellLogDiff_strictAntiOn` says that \(S_\delta\) strictly decreases on \([0,\infty)\) for every \(\delta>0\).

Its hypotheses are exactly the ones needed here.

Suppose that for some \(j\ge0\),
\[
d_{j-1}\ge d_j,\qquad d_{j+1}\ge d_j.
\]
Put
\[
\delta=d_j,\qquad c=\frac{g(j)+g(j-1)}2.
\]

Symmetry gives \(c\ge0\). The three mass comparisons are
\[
M_\delta(c)=p_j,\qquad
M_\delta(c-\delta)\le p_{j-1},\qquad
M_\delta(c+\delta)\le p_{j+1}.
\]

Taking logarithms gives
\[
S_\delta(c)\le s_j.
\]

Now define
\[
e_k=\log M_\delta(c+k\delta)-\log p_{j+k},
\qquad k\ge0.
\]

We have \(e_0=0\) and \(e_1\le0\). For every \(k\ge0\),
\[
\begin{aligned}
e_{k+2}-2e_{k+1}+e_k
&=S_\delta(c+(k+1)\delta)-s_{j+k+1}\\
&<S_\delta(c)-s_j\\
&\le0.
\end{aligned}
\]

**This is the exact use of the nondecreasing hypothesis in `false_of_neighbours`.** The required direction is
\[
s_{j+k+1}\ge s_j.
\]

The first differences of \(e\) strictly decrease. Hence \(e_k\le0\) for every \(k\), with \(e_2<0\).

It follows that
\[
M_\delta(c+k\delta)\le p_{j+k}
\]
for all \(k\ge1\), with strict inequality at \(k=2\).

But the two sides have identical total mass:
\[
\sum_{k\ge1}M_\delta(c+k\delta)
=1-\Phi(g(j))
=\sum_{k\ge1}p_{j+k}.
\]

This is the contradiction.

The note's short explanation of exceeding total mass is valid. The equality of these two right-tail masses is the precise justification.

There are two separate uses of condition C in S2.

1. Summability and C imply log-concavity.
2. C propagates the curvature comparison along the outward grid.

Both uses are correct.

### 1.4 From the local contradiction to every shift

At \(j=0\), symmetry gives \(d_{-1}=d_1\). Therefore \(d_1\ge d_0\) would contradict the preceding result.

For the inductive step, suppose \(d_{j-1}>d_j\). Then \(d_{j+1}\ge d_j\) would again contradict it.

Thus
\[
d_0>d_1>d_2>\cdots.
\]

Symmetry gives \(d_{-j}=d_j\).

Write
\[
W_n(j)=g(j)-g(j-n).
\]
Then
\[
W_n(j+1)-W_n(j)=d_{j+1}-d_{j+1-n}.
\]

The sign follows directly from the absolute values of the two indices. This proves the central-window formula.

For odd \(n=2r+1\), the unique maximizing window has value \(2g(r)\).

For even \(n=2r\), two adjacent windows tie. Their common value is \(g(r)+g(r-1)\).

The note's exact GDP statement is correct, including the reversed pair.

### 1.5 A weaker sufficient condition

There is a clean relaxation that removes one curvature inequality.

Assume
\[
s_1\le s_2\le s_3\le\cdots
\]
and put \(b=\Phi^{-1}((1+p_0)/2)\). Require only
\[
\boxed{p_1<\Phi(3b)-\Phi(b).}
\]

This last condition is exactly \(d_1<d_0\).

Summability gives \(s_j\le0\) for \(j\ge1\). The displayed mass condition implies \(p_1<p_0\), since the normal interval \((b,3b]\) has less mass than \((-b,b]\). Thus \(s_0<0\).

The contradiction argument now applies starting at \(j=1\). The base case is already supplied.

This condition is strictly weaker than C. It retains all the conclusions of S2.

There is a second useful observation. C is the standard property of **ratio log-convexity** on the appropriate half-sequence, with the extra symmetry condition at the origin. Indeed \(p_{j+1}/p_j\) is log-convex precisely when the successive log curvatures increase. This terminology appears in [Chen, Guo and Wang, 2013](https://arxiv.org/abs/1304.5160).

The mathematical contribution is the resulting comparison with Gaussian quantile cells.

### 1.6 A small violation that breaks the conclusion

Consider
\[
p_k\propto\exp\left(-\frac{k^2}{2\sigma^2}
-\eta\,\mathbf 1_{\{k=0\}}\right).
\]

The curvatures are exactly
\[
s_0=-\sigma^{-2}+2\eta,\qquad
s_1=-\sigma^{-2}-\eta,\qquad
s_j=-\sigma^{-2}\quad(j\ge2).
\]

There is exactly one violation of C. Its size is \(3\eta\).

For \(\sigma=100\) and \(\eta=10^{-10}\), the distribution is symmetric, positive and strictly log-concave.

I obtained
\[
d_0-d_1=-9.999524784222261\times10^{-13}.
\]

The central threshold therefore understates the exact GDP parameter.

For the unperturbed distribution at the same scale,
\[
d_0-d_1=1.041713584278137\times10^{-17}.
\]

For \(\eta=10^{-20}\), the difference remains positive. This gives an example satisfying the weaker condition above while violating C.

The violations can be arbitrarily small. Write \(h=1/\sigma\). At \(\eta=0\),
\[
d_0-d_1=\frac{h^7}{960}+O(h^9).
\]
Differentiation of the two quantiles with respect to \(\eta\) gives
\[
\left.\frac{\partial(d_0-d_1)}{\partial\eta}\right|_{\eta=0}
=-h+O(h^2).
\]

Taking \(\eta=h^6\) therefore reverses the ordering for sufficiently small \(h\), while preserving strict log-concavity.

This also shows why a numerical tolerance in C cannot establish the theorem uniformly over scales.

### 1.7 Numerical tests

I used 90 decimal digits for the main calculations. I accumulated survival probabilities directly and increased precision for the inverse normal calculations.

| Distribution | Parameters | \(d_0\) | \(d_0-d_1\) |
|---|---:|---:|---:|
| Discrete Gaussian | \(\sigma=1\) | 1.045760119516 | 0.001646954516 |
| Discrete Gaussian | \(\sigma=5\) | 0.200334505064 | \(1.35761723\,10^{-8}\) |
| Discrete Gaussian | \(\sigma=100\) | 0.010000041667 | \(1.04171358\,10^{-17}\) |
| Discrete Laplace | \(\epsilon=0.05\) | 0.062662905541 | 0.002945340221 |
| Discrete Laplace | \(\epsilon=1\) | 1.232035385345 | 0.560426662775 |
| Exponential power | \(c=0.05,\ q=1.5\) | 0.188669305200 | 0.006109098794 |
| Exponential power | \(c=0.05,\ q=2.1\) | 0.341476312647 | −0.002843283268 |
| Skellam | \(s=1\) | 1.243092139213 | 0.303196476209 |
| Skellam | \(s=100\) | 0.100167571294 | \(1.27500254\,10^{-6}\) |

I also checked the successive drops through 11 positive cells for the Gaussian perturbations and through 19 for the other infinite-support families.

The upper support cutoff was well beyond the tested cells. The high-precision calculations agreed with the analytic signs.

### 1.8 Which distributions satisfy C?

| Distribution | Verdict | Reason |
|---|---|---|
| Discrete Gaussian | Yes | \(s_j=-1/\sigma^2\). |
| Discrete Laplace | Yes | \(s_0=-2\epsilon\), followed by zeros. |
| Skellam | Yes | Strict Bessel ratio monotonicity, proved below. |
| Rounded Gaussian | No | Its curvature is \(S_{1/\sigma}(j/\sigma)\), strictly decreasing. |
| Symmetric binomial | Outside the stated hypotheses | It has finite support. Its interior log curvature becomes more negative outward. |
| Equal-scale sum of at least two discrete Gaussians | No | Its positive, nonconstant periodic modulation forces curvature oscillation. |
| Unequal-scale sum of at least two discrete Gaussians | No | The corresponding modulation is generally almost periodic. The same obstruction applies. |

For the last row, put \(V=\sum_i\sigma_i^2\). Completing the square on the affine lattice \(\sum_i x_i=k\) gives
\[
p_k=C e^{-k^2/(2V)}R(k).
\]

Here \(R(k)\) is a Gaussian theta sum on a translated lattice in dimension \(n-1\). Its translation depends linearly on \(k\).

Poisson summation shows \(R(k)\le R(0)\). Equality holds precisely when the translation belongs to the lattice. In particular \(R(1)<R(0)\), since all \(\sigma_i^2/V\) lie strictly between zero and one.

The sequence \(\log R(k)\) is bounded and recurrent under translations. Its second difference is also recurrent. A nondecreasing recurrent second difference must be constant. Boundedness would then force \(\log R(k)\) to be constant, a contradiction.

One qualification concerns the note's interpretation in terms of heavy tails. Tail decay alone does not establish the central-test conclusion. A finite modification of the central masses can change the largest cell while leaving the asymptotic tails unchanged.

## 2. S1. Skellam noise

### 2.1 Checking the proposed Riccati proof

Let
\[
w_\nu(x)=\frac{I_{\nu-1}(x)I_{\nu+1}(x)}{I_\nu(x)^2}.
\]

Take \(m=\nu+1\ge1\), and let \(y=I_{m-1}(x)/I_m(x)\).

The adjacent-order recurrence gives
\[
w_m=y^2-\frac{2m}{x}y,
\]
and
\[
w_{m-1}=\frac1{y^2}+\frac{2(m-1)}{xy}.
\]

Consequently
\[
w_m-w_{m-1}
=\frac{xy^4-2my^3-2(m-1)y-x}{xy^2}.
\]

The numerator in the note is correct.

The differentiation identity is also correct:
\[
y'=1+\frac{2m-1}{x}y-y^2.
\]

Write the numerator as \(G\). I independently differentiated \(G\), substituted the Riccati equation, and eliminated \(m\) using \(G=0\). Symbolic factorization gave
\[
\left.\frac{dG}{dx}\right|_{G=0}
=\frac{4y^3(y-1)(y+1)}{x(y^2+1)^2}.
\]

The strict inequality \(y>1\) holds for the stated order range. It also follows directly from the Riccati equation. Initially \(y\) is large. At any point where \(y=1\), its derivative is \((2m-1)/x>0\).

The small-argument expansion is
\[
y=\frac{2m}{x}+\frac{x}{2(m+1)}+O(x^3).
\]
It yields
\[
G=\frac{4m}{(m+1)x}+O(x).
\]

Therefore \(G\) starts positive. Its derivative at every zero is positive. A first zero is impossible.

The proof works for every real \(m\ge1\), including \(m=1\).

**The exact conclusion of this proof is**
\[
w_{\nu+1}(x)>w_\nu(x)\qquad(\nu\ge0).
\]

This suffices for S1. The wording that \(w_\nu\) increases in the real order requires one additional argument.

### 2.2 Proof for arbitrary real order increments

There is a shorter proof that gives the stronger property.

Define
\[
P_\nu(x)=x\frac{I_\nu'(x)}{I_\nu(x)}.
\]

The standard identities are
\[
P_\nu^2=\nu^2+x^2w_\nu,\qquad
P_\nu'=x(1-w_\nu).
\]

In particular \(0<w_\nu<1\) for \(\nu\ge0\), \(x>0\). These facts are available in [Segura, 2021, Theorem 6 and the preceding equations](https://arxiv.org/pdf/2105.02524). I checked that theorem directly.

Differentiating the first identity gives
\[
w_\nu'=\frac2x\big[P_\nu(1-w_\nu)-w_\nu\big].
\]

Fix arbitrary real orders \(b>a\ge0\). At any point where \(w_b=w_a=w\),
\[
P_b=\sqrt{b^2+x^2w}>
\sqrt{a^2+x^2w}=P_a.
\]

Hence
\[
(w_b-w_a)'=\frac2x(P_b-P_a)(1-w)>0.
\]

At the origin,
\[
\lim_{x\downarrow0}w_\nu(x)=\frac{\nu}{\nu+1},
\]
including the value zero at \(\nu=0\).

Thus \(w_b-w_a\) starts positive and cannot have a first zero.

This proves
\[
\boxed{w_b(x)>w_a(x)\quad\text{for every }b>a\ge0,\ x>0.}
\]

The proof uses the same kind of first-zero argument as the note. It avoids the quartic numerator and the unit-step restriction.

My prior-art verdict for this lemma is **FOLLOWS EASILY FROM A NAMED SOURCE**. I found no explicit statement of the full order-monotonicity result in the sources examined.

### 2.3 Bessel numerical checks

I evaluated orders
\[
0,\frac18,\frac28,\ldots,10,\quad30.3,\quad100.1.
\]

I checked both consecutive sampled orders and the unit increment at each sampled order.

| \(x\) | Smallest sampled \(w_{\nu+1}-w_\nu\) | Smallest difference between successive sampled orders |
|---:|---:|---:|
| \(10^{-6}\) | \(9.6877540\,10^{-5}\) | \(1.0449321\,10^{-3}\) |
| 0.1 | \(9.6877401\,10^{-5}\) | \(1.0448154\,10^{-3}\) |
| 1 | \(9.6863646\,10^{-5}\) | \(1.0333621\,10^{-3}\) |
| 10 | \(9.5504240\,10^{-5}\) | \(9.9283912\,10^{-6}\) |
| 100 | \(5.1021140\,10^{-7}\) | \(7.9726621\,10^{-9}\) |
| 10,000 | \(5.0010002\,10^{-13}\) | \(7.8140629\,10^{-15}\) |

All differences were positive at 90 decimal digits.

### 2.4 Exact scalar parameter

The symmetric Skellam distribution has
\[
p_k=e^{-s}I_{|k|}(s),\qquad s>0.
\]

For nonnegative integer \(j\),
\[
s_j=\log w_j(s).
\]

At zero this identity uses \(I_{-1}=I_1\).

The proved Bessel inequality gives strict increase of \(s_j\). S2 applies immediately.

Therefore
\[
\boxed{
\mu_{\rm Sk}(s)=
2\Phi^{-1}\left(\frac{1+e^{-s}I_0(s)}2\right).
}
\]

This is the exact unit-shift parameter in both directions.

All the integer-shift formulas in S2 also apply.

At \(s=0\), the distribution degenerates. The unit-shift parameter is infinite.

### 2.5 Vector statement

For an integer shift vector \(D\), let
\[
m_i=\mu_{\rm Sk}(|D_i|;s)
\]
denote the exact scalar parameter for that coordinate, with \(m_i=0\) for zero shift.

Independence and GDP composition give
\[
\mu_{\rm vector}\le
\sqrt{\sum_i m_i^2}
\le \mu_{\rm Sk}(s)\|D\|_2.
\]

Thus an integer query with \(\ell_2\) sensitivity \(\Delta_2\) has the claimed guarantee.

The proof requires independent noise coordinates. It requires the sensitivity to be measured in the integer units of the released query.

If sensitivity one is attained, every attaining vector has exactly one nonzero coordinate, equal to \(1\) or \(-1\). Projection onto that coordinate gives the matching lower bound.

There is no claim of general vector exactness justified by composition alone.

I checked the composition statement in [Dong, Roth and Su, Corollary 3.3](https://arxiv.org/pdf/1905.02383). I also read the project's `Vector.lean`, which already contains the general product-pair lemma `indist_gdp_pi`.

The consequence for Rényi DP is valid for every real \(\alpha>1\):
\[
D_\alpha(P\|Q)
\le\frac{\alpha}{2}\Delta_2^2\mu_{\rm Sk}(s)^2.
\]

Blackwell ordering and data processing justify this step. The relevant comparison theorem is Theorem 2.10 of Dong, Roth and Su.

### 2.6 Proof of the auxiliary \(3/5\) bound

The note leaves the following inequality open:
\[
\mu_{\rm Sk}(s)^2\le \frac1s+\frac{3}{5s^2},
\qquad s\ge\frac14.
\]

I obtained a proof with a short finite certificate.

Put
\[
v(s)=\frac{s+3/5}{s^2},\quad
A(s)=\sqrt{\frac{v(s)}{2\pi}}e^{-v(s)/24},\quad
F(s)=e^{-s}I_0(s).
\]

The Jensen argument in the note is correct. It reduces the claim to \(F(s)\le A(s)\).

**The interval \(1/4\le s\le3\).**

Partition this interval into 275 intervals \([a,b]\) of length \(1/100\).

The function \(F\) decreases. The function \(\sqrt v e^{-v/24}\) has a unique maximum and therefore takes its minimum on each interval at an endpoint.

For each interval, define
\[
h=\frac{a^2}{4},\qquad
U=\sum_{j=0}^{12}\frac{h^j}{(j!)^2}
+\frac{h^{13}}{(13!)^2(1-h/196)}.
\]

The positive power series and its geometric remainder give \(I_0(a)\le U\).

For each endpoint \(x\in\{a,b\}\), put
\[
t=2a-\frac{v(x)}{12},\qquad
E=\sum_{j=0}^{19}\frac{t^j}{j!}.
\]

Taylor's theorem gives \(E\le e^t\), including negative \(t\).

I checked the following 550 inequalities using exact rational arithmetic:
\[
2\frac{355}{113}U^2<v(x)E.
\]

All passed. The smallest ratio of the right side to the left side exceeded \(1.0068328\).

These inequalities imply \(F(s)<A(s)\) throughout the compact interval.

**The interval \(s\ge3\).**

The modified Bessel equation gives
\[
\mathcal L F=0,\qquad
\mathcal L f=sf''+(2s+1)f'+f.
\]

Direct differentiation gives
\[
\frac{\mathcal L A}{A}
=-\frac{P(s)}{14400s^5(5s+3)^2},
\]
where
\[
\begin{aligned}
P(s)={}&96000s^6-236400s^5-85225s^4\\
&+76590s^3+22995s^2-1620s-324.
\end{aligned}
\]

All coefficients of \(P(3+x)\) are strictly positive. I verified the factorization symbolically.

Consequently \(\mathcal L A<0\) for \(s\ge3\).

Set \(R=F/A\). At an interior critical point of \(R\),
\[
sA R''=-R\mathcal L A>0.
\]

So \(R\) cannot have an interior local maximum. We already have \(R(3)<1\). The standard large-argument expansion gives \(R(s)\to1\).

Hence \(R(s)\le1\) for all \(s\ge3\).

This completes the proof of the advertised bound.

The certificate uses exact rational calculations on the compact interval. It has no dependence on floating-point evaluations of \(I_0\) or \(\Phi^{-1}\).

### 2.7 Numerical constants and comparisons

For
\[
B(s)=s^2\mu_{\rm Sk}(s)^2-s,
\]
I found a stationary maximum numerically at
\[
s=1.289946634607336,\qquad
B(s)=0.5633241459383266.
\]

The value \(0.5632\) in the note is too small to serve as a uniform upper bound.

The proved \(0.6\) bound suffices for the comparison with the first branch of Agarwal, Kairouz and Liu for integer orders \(\alpha\ge2\) and \(s\ge1/4\).

Their first correction term has coefficient
\[
\frac{2\alpha-1}{4}\Delta_2^2+\frac32\Delta_1.
\]
The new correction has coefficient at most
\[
0.3\alpha\Delta_2^2.
\]

The first is larger for all integer \(\alpha\ge2\).

I independently reproduced the unit-shift crossing
\[
s_0=0.07823100974122142.
\]

There is also a way to establish uniqueness of the crossing. Let
\[
G(s)=2\Phi(1/(2\sqrt{s}))-1.
\]
In terms of \(y=1/(8s)\), the sign of \(\mathcal LG\) is the sign of
\[
\int_0^1 e^{y(1-u^2)}\,du-(1-2y+4y^2).
\]

Its power series has a positive linear coefficient, a negative quadratic coefficient, and positive coefficients thereafter. After division by \(y\), its derivative is strictly increasing. It has at most two positive zeros.

The expression is positive near both ends and negative at \(y=1\). The Wronskian
\[
s e^{2s}(F'G-FG')
\]
has derivative \(-e^{2s}F\mathcal LG\). Its sign changes therefore give at most one upward and one downward turning point of \(F/G\). The endpoint expansions \(F/G=1-s+o(s)\) at zero and \(F/G=1+1/(6s)+O(s^{-2})\) at infinity force exactly one crossing of one.

I also reproduced the unit-shift Rényi divergence at \(s=1,\alpha=16\) by direct summation:
\[
D_{16}=1.957296971792.
\]
The GDP-derived upper bound is approximately \(12.36\).

This is a substantial limitation of the scalar GDP summary for large Rényi orders.

## 3. S3. Sums of discrete Gaussians

### 3.1 General facts

Let
\[
X=\sum_{i=1}^n X_i,\qquad
X_i\sim D_{\mathbb Z,\sigma_i}
\]
independently, with the convention of the note.

Log-concavity is preserved under convolution. This is the Keilson–Gerber theorem, stated as Theorem 4.1(a) in [Saumard and Wellner, 2014](https://arxiv.org/pdf/1404.5886).

It follows that the exact unit-shift parameter is
\[
\sup_j d_j.
\]

The theta representation from Section 1.8 gives a further useful fact. With \(h=1/\sqrt V\),
\[
c_1e^{-h^2j^2/2}\le p_j\le c_2e^{-h^2j^2/2}
\]
for fixed positive constants \(c_1,c_2\).

Standard normal tail bounds then give
\[
g(j)=h(j+1)+O\left(\frac{\log j}{j}\right).
\]

In particular,
\[
\lim_{j\to\infty}d_j=h.
\]

The same theta representation gives
\[
p_0\ge
\left(\sum_{j\in\mathbb Z}e^{-h^2j^2/2}\right)^{-1}.
\]

The project's scalar discrete Gaussian result therefore implies \(d_0>h\).

Consequently the supremum is attained at a finite integer. The general problem concerns a finite, scale-dependent set of potentially competing cells.

**The remaining gap is a uniform comparison between these off-centre cells and \(d_0\) for arbitrary component scales and arbitrary \(n\).**

### 3.2 High-precision tests

I tested all unordered pairs and triples drawn with repetition from
\[
\{0.1,0.25,0.5,0.7,1,2,5\}.
\]

This gives 28 pairs and 84 triples. I checked cells \(0,\ldots,15\) in each case.

| \(n\) | Common \(\sigma\) | \(d_0\) | Largest tested \(d_j,\ j>0\) | Gap |
|---:|---:|---:|---:|---:|
| 2 | 0.1 | 19.207333224 | 8.260478608 | 10.946854616 |
| 2 | 0.5 | 1.835908374 | 1.598361704 | 0.237546670 |
| 2 | 0.7 | 1.075606844 | 1.063017086 | 0.012589758 |
| 2 | 1 | 0.722597764 | 0.722328155 | \(2.6960871\,10^{-4}\) |
| 2 | 5 | 0.141539414 | 0.141539413 | \(1.1891851\,10^{-9}\) |
| 3 | 0.1 | 19.123602087 | 7.179354198 | 11.944247889 |
| 3 | 0.5 | 1.478167470 | 1.283945073 | 0.194222397 |
| 3 | 0.7 | 0.857906245 | 0.851491601 | 0.006414644 |
| 3 | 1 | 0.585618631 | 0.585582994 | \(3.5637444\,10^{-5}\) |
| 3 | 5 | 0.115534279 | 0.115534279 | \(2.8682964\,10^{-10}\) |

No tested unequal-scale combination failed.

I reproduced the oscillation at \(n=2,\sigma=0.5\):
\[
1.8359083743,\quad1.3455233384,\quad
1.5983617045,\quad1.3977683811.
\]

Thus the stronger conclusion of S2 genuinely fails for these sums.

### 3.3 A proof for two and three equal-scale summands

I obtained a computer-assisted proof covering every positive common scale for \(n=2,3\).

The reduction uses the special form of the periodic modulation. The final compact interval is certified by outward error bounds. This is a paper proof with a numerical certificate. I did not formalize it in Lean.

#### Step 1. Reduce the modulation to one parameter

Set
\[
h=\frac1{\sqrt n\,\sigma},\qquad
q_j=\frac{e^{-h^2j^2/2}}{Z}.
\]

For \(n=2,3\), symmetry and periodicity leave only two values of the modulation. Consequently
\[
p_j=
\begin{cases}
Aq_j,&n\mid j,\\
Arq_j,&n\nmid j,
\end{cases}
\qquad 0<r<1,\quad A>1.
\]

Here \(Ar<1\).

Write \(d_j^q\) for the reference Gaussian cells, and \(\delta=d_0\) for the sum's central cell.

If \(n\nmid j\) and \(j>0\), then
\[
p_j<q_j,\qquad
\frac{\sum_{k>j}p_k}{p_j}
\ge\frac{\sum_{k>j}q_k}{q_j}.
\]

Let \(Q=1-\Phi\). For fixed cell mass \(m\) and upper-tail ratio \(c\), the corresponding cell length is
\[
Q^{-1}(cm)-Q^{-1}((c+1)m).
\]

On the positive half-line this increases in \(m\) and decreases in \(c\). This follows by differentiating, using the increasing normal hazard rate.

Thus
\[
d_j\le d_j^q<d_0^q<\delta
\qquad(n\nmid j).
\]

Only the positive multiples of \(n\) remain.

#### Step 2. A uniform bound for the remaining cells

Define the standard normal hazard function
\[
H(x)=\frac{\phi(x)}{Q(x)}.
\]

For \(x\ge0\), one has \(H'(x)\ge1/2\).

A short proof uses the residual normal variable \(Y=Z-x\mid Z>x\). Its mean is \(m=H(x)-x\). Its log-concave survival function gives \(\operatorname{Var}(Y)\le m^2\). The identities
\[
H'=1-\operatorname{Var}(Y)=H m
\]
then imply \(H'\ge1/2\).

Consequently,
\[
\log\frac{Q(x)}{Q(H(x))}
=\int_x^{H(x)}H(u)\,du
\ge H(x)(H(x)-x)\ge\frac12.
\]

Suppose \(A<1.6<e^{1/2}\).

Every sum tail is between \(Ar\) and \(A\) times the reference tail. The preceding inequality implies that the normal hazard at the smaller of the two corresponding quantiles exceeds the reference quantile whenever the sum tail is larger.

The reference cells satisfy \(d_i^q>h\), by `Basic.lean`. Hence
\[
g_q(j-1)>(j-\tfrac12)h.
\]

Integrating the derivative of \(Q^{-1}\) with respect to the logarithm of the survival probability now gives
\[
d_j\le d_j^q+
\frac{\log(1/r)}{(j-\tfrac12)h}.
\]

Since \(d_j^q\) strictly decreases, it suffices to establish the single inequality
\[
\boxed{
(n-\tfrac12)h(\delta-d_n^q)>\log(1/r).
}
\tag{1}
\]

This controls every positive multiple of \(n\), including arbitrarily distant cells.

#### Step 3. Large common scale

Consider \(0<h\le1/2\).

Poisson summation on the one-dimensional or two-dimensional constraint lattice bounds the nonconstant Fourier coefficients by a sum \(S\) satisfying
\[
S\le\frac{6u}{(1-u)^2},\qquad
u=e^{-4\pi^2/(9h^2)}.
\]

For two summands the available exponent is even larger.

For three summands the dual quadratic form is proportional to \(a^2+ab+b^2\). The hexagonal shell of radius \(k\) has \(6k\) points, each with quadratic form at least \(k\). This gives the displayed bound.

Therefore
\[
A\le\frac{1+S}{1-S}<1.6,\qquad
\log(1/r)<13e^{-4\pi^2/(9h^2)}.
\]

The required scalar Gaussian gap has the elementary lower bound
\[
d_0^q-d_1^q>\frac{h^7}{2000}
\qquad(0<h\le1/2).
\]

Here is the polynomial certificate for that estimate. Define
\[
J(x)=\int_0^x e^{-t^2/8}\,dt
\]
and use
\[
J^{-1}(x)\ge
x+\frac{x^3}{24}+\frac{7x^5}{1920}
+\frac{127x^7}{322560}.
\]

Put \(z=h^2\) and
\[
u_0=3\left(1+\frac z{24}+\frac{7z^2}{1920}
+\frac{127z^3}{322560}\right).
\]

The polynomial
\[
\sum_{k=0}^5
\frac{(-z)^ku_0^{2k+1}}{8^kk!(2k+1)}
-1-2\sum_{k=0}^4\frac{(-z/2)^k}{k!}
\]
has first nonzero coefficient \(1/480\) at degree three. Bounding every negative higher coefficient at \(z=1/4\) leaves more than \(0.00168105z^3\). I verified this with exact symbolic coefficients.

The theta normalization correction is bounded by \(3e^{-2\pi^2/h^2}\) in relative value. It is smaller than the slack in the displayed \(h^7/2000\) bound throughout this range. Applying the increasing inverse of \(J\), whose derivative is at least one, gives the gap.

Finally,
\[
13e^{-4\pi^2/(9h^2)}
<(n-\tfrac12)\frac{h^8}{2000}.
\]
It suffices to check the right endpoint, since the exponential divided by \(h^8\) increases on this interval.

This proves (1) for \(h\le1/2\).

#### Step 4. Small common scale

Put \(a=1/\sigma\). For \(a\ge3.5\), a direct argument works for both \(n=2,3\).

Let \(g_D\) denote the quantiles of one summand.

The union bound gives
\[
P(X\ge1)\le
\frac{n e^{-a^2/2}}{1-e^{-3a^2/2}}
<Q(2a/3).
\]

The last inequality follows from the lower Mills bound
\[
Q(x)\ge\phi(x)\frac{x}{1+x^2}
\]
at \(a=3.5\), followed by monotonicity of the ratio.

Hence \(g(0)>2a/3\).

Also \(g_D(1)<2a\). The mass at two alone exceeds \(Q(2a)\).

Take any positive cell of the sum. Its two probabilities arise from a test of the single-summand shift pair, followed by independent addition of the other noises.

If the larger probability is at most \(P(X_1\ge1)\), the optimal scalar Gaussian testing curve on that range is bounded by the parameter \(d_1^D\). This follows from the scalar decreasing-cell theorem and interpolation between thresholds.

Otherwise the smaller probability is at least \(P(X_1\ge2)\), by the same optimal testing curve.

These two cases give
\[
d_j\le g_D(1)-g(0)<2g(0)=d_0.
\]

This covers \(h\ge 5/2\) for two summands and \(h\ge17/8\) for three summands.

#### Step 5. The compact scale intervals

The remaining intervals are
\[
[1/2,5/2]\quad(n=2),\qquad
[1/2,17/8]\quad(n=3).
\]

For reproducibility, the following is the complete structure of the interval certificate.

Write
\[
w_k=e^{-h^2k^2/2},\quad
Z=\sum_k w_k,\quad C=\sum_{n\mid k}w_k,\quad B=Z-C.
\]
Let \(Z_p=1/p_0\). Then
\[
Z_p=C+rB,\qquad A=Z/Z_p.
\]

For the individual summands use \(v_k=w_k^n\).

The exact formulas are
\[
Z_p=
\frac{(\sum_k v_k)^n}{D_n},
\]
with
\[
D_2=\sum_kv_k^2
\]
and
\[
D_3=1+6\sum_{k\ge1}v_k^2+
6\sum_{a,b\ge1}v_av_bv_{a+b}.
\]

For each interval \([l,u]\), the following bounds are available:
\[
\begin{aligned}
A&\le Z(l)/Z_p(u),\\
r&\ge \frac{Z_p(u)-C(l)}{B(l)},\\
\delta-d_n^q&\ge
2g_p(0;l)+g_q(n-1;l)-g_q(n;u).
\end{aligned}
\]

The monotonicity of \(Z_p\) follows from convolution preserving the peakedness ordering of symmetric unimodal laws. For this particular application, each individual law becomes more concentrated about zero as \(h\) increases. Convolution with another symmetric unimodal law preserves the probability ordering of centred intervals.

There is an additional bound
\[
r\ge e^{-(n-1)h^2/2}.
\]
To obtain it, shift one coordinate of a tuple conditioned to have sum zero, and apply Jensen to its conditional exponential moment.

I used the stronger available lower bound on each interval. I subdivided until both \(A<1.6\) and (1) were certified over the entire interval.

| Summands | Accepted intervals | Smallest interval width |
|---:|---:|---:|
| 2 | 24,080 | \(2^{-18}\) |
| 3 | 7,931 | \(2^{-17}\) |

I evaluated \(w_k\) through \(k=32\). The double sum for \(D_3\) used \(1\le a,b\le16\). At \(h=1/2\), the omitted contributions are already below \(10^{-45}\), by Gaussian geometric tail bounds. They decrease throughout the interval.

I used 100-digit decimal arithmetic for the exponential and logarithmic evaluations. Normal quantile candidates came from SciPy. Every candidate was independently bracketed to within \(10^{-12}\) using a fixed-point Taylor evaluation of the normal CDF with 85 decimal places. Each bracket included an additional probability allowance of \(10^{-45}\). The Taylor terms were evaluated through a maximum of 209 terms, with the remaining term bounded before accepting the bracket.

I repeated the interval calculation with a stricter requirement on the denominator of the logarithmic bound. The accepted interval counts were unchanged.

Together, the five steps prove the equal-scale result for two and three summands, subject to the ordinary trust assumptions for the stated numerical certificate. The calculation is reproducible in `equal.py` under the authorized scratch directory.

### 3.4 What remains open

The two-value property of the modulation is essential to this certificate.

Four equal-scale summands can already have three distinct modulation values. With unequal scales, the modulation generally has infinitely many values.

I have no proof that condition (1), or an adequate replacement for it, holds for every such modulation.

I found no counterexample to the general S3 statement.

### 3.5 Comparison with the published bound

I checked both branches of [Kairouz, Liu and Steinke, Proposition 13](https://arxiv.org/pdf/2102.06387). For sensitivity one, set
\[
u=\frac1{\sqrt n\,\sigma},\qquad
\tau=10\sum_{k=1}^{n-1}e^{-2\pi^2\sigma^2k/(k+1)}.
\]

Their zCDP parameter in the note's convention is
\[
\epsilon=\min\{\sqrt{u^2+2\tau},\,u+\tau\}.
\]

| \(\sigma\) | \(n\) | Published minimum | Central-cell parameter |
|---:|---:|---:|---:|
| 0.5 | 2 | 1.922524 | 1.835908 |
| 0.5 | 100 | 4.409344 | 0.216578 |
| 0.6 | 32 | 1.116995 | 0.299672 |
| 0.7 | 100 | 0.334271 | 0.143162 |
| 0.8 | 8 | 0.464003 | 0.445692 |
| 1 | 100 | 0.100548 | 0.100042 |
| 1 | 2 | 0.707624 | 0.722598 |

I independently calculated the published minimum in all seven rows. The central values for \(n>3\) in this table come from the note and remain conjectural as exact GDP parameters.

The apparent improvement at \((0.5,100)\) remains large after evaluating the other branch.

## 4. S4. Asymptotic expansions

Let
\[
q=\sqrt{2\pi}\,p_0.
\]

The exact parameter obeys
\[
q=\int_0^\mu e^{-t^2/8}\,dt
=\mu-\frac{\mu^3}{24}+\frac{\mu^5}{640}
-\frac{\mu^7}{21504}+O(\mu^9).
\]

Series reversion gives
\[
\boxed{
\mu=q+\frac{q^3}{24}+\frac{7q^5}{1920}
+\frac{127q^7}{322560}+O(q^9).
}
\]

I checked this by symbolic substitution. The coefficients also follow from [NIST DLMF §7.17(ii)](https://dlmf.nist.gov/7.17#ii).

### 4.1 Discrete Gaussian

Poisson summation gives
\[
q=\frac1\sigma
\left(1+2\sum_{k\ge1}e^{-2\pi^2\sigma^2k^2}\right)^{-1}.
\]

Therefore
\[
\boxed{
\mu_D=\frac1\sigma+
\frac1{24\sigma^3}+
\frac7{1920\sigma^5}+
\frac{127}{322560\sigma^7}
+O(\sigma^{-9}).
}
\]

The parameter \(\sigma\) and the actual standard deviation of a discrete Gaussian differ. This distinction does not change the displayed polynomial asymptotics.

Differentiation of the normalizing theta sum gives
\[
\operatorname{Var}(X)=\sigma^2+
O(\sigma^4e^{-2\pi^2\sigma^2}).
\]

Thus the leading excess over reciprocal actual standard deviation also has coefficient \(1/24\).

I independently reproduced the scaled excesses at \(\sigma=1,5,30\):
\[
0.045760119516,\quad
0.041813132986,\quad
0.041670718079.
\]

### 4.2 The proposed finite-scale Gaussian bound

The bound in the note holds for every \(\sigma\ge1\):
\[
\frac1{24\sigma^3}
<\mu_D-\frac1\sigma
<\frac1{24\sigma^3}+\frac1{200\sigma^5}.
\]

Here is a direct proof.

Set \(x=1/\sigma\le1\), \(L=x+x^3/24\), and \(U=L+x^5/200\).

For \(J(t)=\int_0^t e^{-u^2/8}\,du\), Taylor inequalities give
\[
J(L)\le L-L^3/24+L^5/640
\]
and
\[
J(U)\ge U-U^3/24+U^5/640-U^7/21504.
\]

Expanding the first expression gives a value below \(x-0.0035x^5\). Expanding the second gives a value above \(x+0.00078x^5\). These bounds follow by adding the unfavorable higher coefficients at \(x=1\). I checked the coefficients symbolically.

The theta correction satisfies
\[
0<x-q<3x e^{-2\pi^2/x^2}<0.0035x^5.
\]

Hence \(J(L)<q<J(U)\), as required.

The lower bound cannot extend to all positive \(\sigma\). Its right-hand growth as \(\sigma\downarrow0\) exceeds that of the exact parameter.

### 4.3 Skellam

The standard Bessel expansion gives
\[
\sqrt{2\pi s}\,e^{-s}I_0(s)
=1+\frac1{8s}+\frac9{128s^2}+O(s^{-3}).
\]

See [NIST DLMF §10.40.1](https://dlmf.nist.gov/10.40#E1).

With \(t=1/\sqrt s\),
\[
q=t+\frac18t^3+\frac9{128}t^5+O(t^7).
\]

Substitution yields
\[
\boxed{
\mu_{\rm Sk}(s)
=t+\frac16t^3+\frac{43}{480}t^5+O(t^7).
}
\]

The fifth-order coefficient is
\[
\frac9{128}+\frac1{64}+\frac7{1920}
=\frac{43}{480}.
\]

My corresponding scaled fifth-order quantities at \(s=10,100,1000\) were
\[
0.099844473165,\quad
0.090462736571,\quad
0.089670116156.
\]

They approach \(43/480=0.089583333333\ldots\).

The factor of four in the comparison of excesses is asymptotic. It does not hold as an exact finite-variance ratio.

## 5. S5. Symmetric binomial noise

### 5.1 No finite GDP

Let \(P\) be the law of any bounded-support additive integer noise. Let \(b\) be the largest support point and let \(Q\) be the law after a unit shift.

Then
\[
P(\{b+1\})=0,\qquad Q(\{b+1\})=P(\{b\})>0.
\]

The Gaussian power curve at zero is zero for every finite \(\mu\). GDP therefore fails.

For the symmetric binomial, the violating probability is \(2^{-N}\).

The argument applies equally to the half-integer lattice obtained after centring an odd binomial.

This follows immediately from the GDP definition and from the endpoint of the [binomial trade-off curve in Jin et al., Theorem 1](https://arxiv.org/pdf/2302.09624).

### 5.2 The shortest-cell statement

There is a proof of the additional assertion in the ranking table.

For even \(N\ge2\), the central cell is the unique shortest cell. For odd \(N\ge3\), the two central cells tie for shortest. The extreme cells are infinite.

Here are the details.

Let \(\delta\) denote the central cell length. For odd \(N\), use the cell centred at \(1/2\).

An elementary bound is
\[
\delta^2\le\frac5N.
\]

For even \(N\), use the Wallis bound on the central binomial coefficient and Jensen's lower bound on the central Gaussian interval.

For odd \(N\), the central mass equals the central mass of the even binomial with \(N+1\) trials. Apply the same Wallis bound and
\[
\Phi(t)-\tfrac12\ge\frac{t}{\sqrt{2\pi}}e^{-t^2/6}.
\]
This gives the claim for odd \(N\ge5\). The case \(N=3\) follows directly.

Now let \(M(c)=M_\delta(c)\). Write
\[
\log M(c)=-c^2/2+K(c)+\text{constant}.
\]

The derivatives of \(K\) are cumulants of a tilted normal restricted to an interval of length \(\delta\).

The third-derivative result in `Cell.lean` implies
\[
0\le K''(c)\le K''(0)\le\delta^2/12.
\]

The bounded support of this tilted law gives
\[
|K'''(c)|\le\delta^3/12,\qquad
K''''(c)\ge-2K''(c)^2\ge-\delta^4/72.
\]

Define
\[
B(u)=\log M((u-\tfrac12)\delta)
-\log M((u+\tfrac12)\delta).
\]

The preceding bounds imply
\[
B'(u)\ge\delta^2(1-\delta^2/12),\qquad
|B''(u)|\le\delta^6/12,\qquad
B'''(u)\le\delta^8/72.
\]

Since \(B\) is odd,
\[
\frac{d}{du}\frac{B(u)}u\le\frac{\delta^8u}{216}.
\]

For the symmetric binomial, the negative adjacent log ratio is
\[
A(u)=2\operatorname{atanh}\frac{2u}{N+1},
\quad u=j+\tfrac12.
\]

Its series gives
\[
\frac{d}{du}\frac{A(u)}u
\ge\frac{32u}{3(N+1)^3}.
\]

The bound \(\delta^2\le5/N\) implies
\[
\frac{\delta^8}{216}<
\frac{32}{3(N+1)^3}
\]
for \(N\ge2\).

Thus \((B(u)-A(u))/u\) strictly decreases.

The same holds for
\[
\frac{B(u+b)-A(u)}u,\qquad b\ge0.
\]
Indeed the difference contributed by a shift is
\[
\frac1u\int_0^b B'(u+t)\,dt.
\]
It decreases because \(uB''(u+t)<B'(u+t)\) throughout the required range \(u\le N/2\), by the derivative bounds above.

Now compare the binomial masses with a normal grid of width \(\delta\) shifted by \(b\delta\). The logarithmic increments of their mass ratio change sign at most once, from positive to negative.

At the first central cell the mass ratio is at least one. Hence the subsequent mass differences have at most one sign change, from positive to negative.

The corresponding CDF differences start nonpositive at the central cut and approach zero from above at the far endpoint. Each horizontal level of
\[
g(j)-(j+\tfrac12)\delta
\]
on the nonnegative half of the lattice can therefore be crossed upward at most once. The unshifted comparison starts with equality and is strict thereafter. This proves that the displayed sequence increases outward, and hence \(d_j\ge\delta\), with strict inequality beyond the central cell or cells.

I checked the finite-cell ordering numerically for \(N=3,4,5,6,7,20,99,100,200\).

For \(N=100\), the central length was \(0.199832632668\). The last finite cell had length \(0.405943412686\).

The argument above proves the minimum statement. The stronger assertion that every finite cell strictly increases outward is supported by these calculations. I have not established that stronger assertion for every \(N\).

### 5.3 Poisson-binomial mechanisms

The support obstruction concerns translated additive noise.

The Poisson-binomial mechanism of [Chen et al., July 2022](https://arxiv.org/abs/2207.09916) changes the Bernoulli probabilities. With strictly interior probabilities, neighboring laws can have identical finite support.

The endpoint argument therefore does not carry over. I checked their scalar Rényi guarantee and the reduction to extreme biases in Theorem 3.3 and Lemma 3.5.

I did not establish an exact GDP formula for that mechanism.

## 6. Prior-art findings

### 6.1 S2 and canonical noise

The closest source is [Awan and Ramasethu, JMLR 25, November 2024](https://www.jmlr.org/papers/volume25/23-1624/23-1624.pdf).

There is an important numbering difference.

| Result | JMLR text | [arXiv v3 HTML](https://arxiv.org/html/2308.08343v3) |
|---|---:|---:|
| Discrete CND construction by rounding | Proposition 19 | Proposition 23 |
| Uniqueness at sensitivity one | Proposition 20 | Proposition 26 |
| Stochastic optimality at sensitivity one | Theorem 24 | Theorem 32 |

The published Example 8 gives the rounded/discrete Gaussian distinction and the central test. Example 10 discusses stochastic dominance even when a different scale provides GDP.

The stochastic-optimality theorem gives the central lower bound on the GDP parameter. It does not assert that this lower bound suffices for a general symmetric law.

S2 supplies that missing sufficiency under a shape restriction.

The rounded Gaussian claim S6 is **KNOWN**. Its unit-shift optimality is covered by the cited result. Its exact parameter for arbitrary integer shifts follows directly from the equally spaced Gaussian quantiles.

The discrete Laplace unit-shift result has weak novelty. Its trade-off curve coincides with the pure-DP trade-off curve at the matching parameter. The central knot and the two linear pieces give
\[
\mu=2\Phi^{-1}\left(\frac{e^\epsilon}{1+e^\epsilon}\right).
\]

This follows easily from the discrete Laplace canonical-noise example and the Gaussian testing curve.

The more general curvature result appears appreciably stronger.

### 6.2 S1 and the existing Skellam literature

I found the following directly relevant statements.

| Source | What the source establishes |
|---|---|
| [Valovich and Aldà, 29 July 2015](https://arxiv.org/abs/1507.08071), Theorem 7 | Approximate DP for additive symmetric Skellam noise. |
| [Valovich and Aldà, 3 October 2017](https://arxiv.org/abs/1710.02036), Theorem 10 | Skellam mechanism and approximate-DP guarantee. |
| [Agarwal, Kairouz and Liu, 11 October 2021](https://arxiv.org/abs/2110.04995), Theorem 3.5 and Corollary 3.6 | Integer-order scalar and vector RDP bounds, with an explicit \(\Delta_1\) correction. |
| [Bao et al., 8 December 2022](https://arxiv.org/abs/2212.04371), Theorems 3 and 4 | Scalar and vector RDP bounds for restricted orders, without an explicit \(\Delta_1\) term. |
| [Shvets, 10 March 2026, v1](https://arxiv.org/html/2603.10073v1), Theorem 4.1 | A limiting Skellam shift experiment for shuffled binary reports. |
| [Wang et al., 3 December 2026, v2](https://arxiv.org/html/2612.01647), Lemma 1 | The earlier integer-order Skellam RDP bound in a secure-aggregation setting. |

The identifier 1710.00901 supplied for Valovich and Aldà belongs to [Prochlo, Bittau et al., 2017](https://arxiv.org/abs/1710.00901). I located the Valovich and Aldà papers separately.

Bao et al. deserve particular attention. Their Theorem 4 gives, in the present variance notation,
\[
D_\alpha\le
\frac{1.09\alpha+0.91}{2}\frac{\|D\|_2^2}{s},
\]
subject to
\[
\alpha<1+\frac{s}{\Delta_\infty}.
\]

Thus the absence of a \(\Delta_1\) term was already achieved in one RDP analysis. The new statement combines an exact scalar GDP parameter, unrestricted real Rényi orders, and the asymptotically correct leading Gaussian constant.

I also verified the version dependence of the Shvets citation. The March v1 Theorem 4.1 states the Skellam shift limit with Poisson means \((1-\pi)/c^2\) and \(\pi/c^2\). The balanced case gives the variance in the note. The [October v2](https://arxiv.org/html/2603.10073) reorganizes the paper. Its binary experiment is developed in Section 3.

I found no source establishing the exact Skellam GDP parameter.

### 6.3 Bessel prior art

The closest papers I inspected were the following.

* [Baricz and Ponnusamy, 2010 preprint](https://arxiv.org/abs/1010.3346). Turán inequalities, adjacent-order ratios and order monotonicity for \(I_\nu K_\nu\).
* [Segura, February 2011](https://www.sciencedirect.com/science/article/pii/S0022247X10007742). Bounds on adjacent ratios and associated Turán inequalities.
* [Baricz, 2012 preprint, revised 2013](https://arxiv.org/abs/1202.4853). Bounds for normalized Turánians.
* [Properties of the Turánian of modified Bessel functions, 2016](https://arxiv.org/abs/1611.00438). Series and integral representations and bounds.
* [Segura, May 2021](https://arxiv.org/abs/2105.02524). The double ratio \(w_\nu(x)\), its differential equation and strict monotonicity in \(x\).
* [Segura, August 2024](https://arxiv.org/abs/2408.05573), Section 4.2.2. The same differential-equation framework and trigonometric bounds.
* [Salazar, July 2026](https://arxiv.org/html/2607.05538). Riccati reductions and other modified Bessel ratio properties.
* [Optimized bounds for the product and ratios of modified Bessel functions, 14 December 2026](https://link.springer.com/article/10.1186/s13660-026-03569-7). Improved product and ratio bounds.

The usual Turán inequality establishes \(w_\nu<1\). That is a different strength of information from \(w_{\nu+1}>w_\nu\).

The monotonicity in \(x\) in Segura's Theorem 6 also has a different independent variable. Nevertheless, the displayed differential equations give the order monotonicity in a few lines, as proved in Section 2.2.

A recent AI-assisted result is especially close in wording. [Eriksson, Zenodo, 29 November 2026](https://zenodo.org/records/24659578) studies a weighted Bessel unit-step inequality. Its quantity is
\[
\frac{(m-1)I_{m-1}^2+(m+1)I_{m+1}^2}{m I_m^2}.
\]

I inspected the record description and its [AIRR publication page](https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/). The stated weighted inequality does not directly establish the desired double-ratio ordering.

I also checked the Bessel argument in [Shmalo's discrete-torus hitting-time manuscript](https://github.com/yspennstate/torus-hitting-robustness/blob/main/paper/main.tex). Its special case uses ordinary Turán log-concavity.

The Bessel lemma has limited independent priority value given the short deduction from Segura.

### 6.4 S3 and distributed discrete Gaussian noise

The closest privacy result is [Kairouz, Liu and Steinke, February 2021](https://arxiv.org/abs/2102.06387).

Theorem 11 compares a convolution with a discrete Gaussian of the corresponding combined scale. Corollary 12 extends that comparison to many summands. Proposition 13 derives privacy guarantees.

None of those statements locates the largest Gaussian quantile cell.

[Canonne, Kamath and Steinke, 2020](https://arxiv.org/abs/2004.00010) provide the individual discrete Gaussian RDP and zCDP results and the theta-summation machinery.

[Su, Su and Wang, October 2024](https://arxiv.org/abs/2410.09296) give the exact trade-off expression for the scalar Gaussian lattice pair. Their composition calculations concern related testing problems. I found no general central-cell theorem for the convolution law.

[Chen, Pandey and Awan, 31 October 2026](https://arxiv.org/html/2611.01218) explicitly identify direct GDP analysis of the discrete Gaussian as an open direction in Section 4.

I also examined [Su et al., October 2026](https://arxiv.org/html/2610.02414), particularly the exact information-gap formulas for discrete Laplace and discrete Gaussian privacy losses. These concern cumulant-generating functions and zCDP.

The equal-scale \(n=2,3\) argument in this report was derived independently during the review.

### 6.5 S4 and S5

Both asymptotic expansions use standard analytic expansions once the exact scalar parameters are available.

The appropriate prior-art classification is conditional easy deduction. I found no earlier source stating the two GDP excess constants together.

For S5, any positive probability outside the other law's support precludes finite GDP. The binomial trade-off calculation of Jin et al. makes this consequence immediate.

I searched for results on Gaussian quantile coupling of binomial distributions, including the literature surrounding Tusnády's inequality. I found no explicit statement of the global shortest-central-cell property.

## 7. Search coverage and reading record

### Local material read

I read all 185 lines of `scan5_lattice_noise.md`, including the ranking, every claim, S6 and the search log.

I read Section 2 of `docs/离散高斯、解码、抽样率与审计.md`, lines 66 through 180.

I read all six Lean files under `DPLean/DiscreteGaussian/`.

| File | Lines | Material checked |
|---|---:|---|
| `Basic.lean` | 366 | Masses, CDF, symmetry, quantiles and the lower cell bound |
| `Cell.lean` | 321 | Truncated-normal third moment, strict concavity and grid curvature |
| `Centre.lean` | 248 | Every step of `false_of_neighbours` and the shortening induction |
| `Shift.lean` | 158 | Window maximization, parity, shift exactness |
| `Tradeoff.lean` | 312 | Likelihood ratios, threshold tests, interpolation and reflection |
| `Vector.lean` | 207 | Product composition, sensitivity bound and projection lower bound |

I did not compile the Lean files. I did not run `lake build`.

### External papers read in relevant sections

I read the theorem statements, formulas and nearby arguments relevant to this review. I did not read every page of every paper.

* Awan and Ramasethu, arXiv v3 HTML and JMLR text. Discrete CND construction, uniqueness, the Gaussian and Laplace examples, stochastic optimality, and the qualification concerning integer centres.
* Su, Su and Wang, arXiv 2410.09296. Section A.3, including Theorem A.7 and its proof.
* Chen, Pandey and Awan, arXiv 2611.01218. Theorem 7 and Section 4.
* Canonne, Kamath and Steinke, arXiv 2004.00010. Theorem 4, Proposition 5, Lemma 6 and the Poisson-summation argument.
* Kairouz, Liu and Steinke, arXiv 2102.06387. The convolution bounds and Proposition 13, including both branches.
* Agarwal, Kairouz and Liu, arXiv 2110.04995. Theorem 3.5, Corollary 3.6 and the surrounding analysis.
* Valovich and Aldà, arXiv 1507.08071 and 1710.02036. The additive Skellam privacy statements and relevant distribution descriptions.
* Bao et al., arXiv 2212.04371. Theorems 3 and 4, their restrictions and the referenced proof material.
* Chen et al., arXiv 2207.09916. Scalar mechanism, Theorem 3.3 and the extreme-bias reduction.
* Dong, Roth and Su, arXiv 1905.02383. Blackwell comparison and Gaussian composition.
* Jin et al., arXiv 2302.09624. Theorem 1, its trade-off formula and the beginning of its appendix proof.
* Segura, arXiv 2105.02524 and 2408.05573. Double-ratio equations, Theorem 6 and the corresponding later discussion.
* Baricz and Ponnusamy, arXiv 1010.3346. Relevant Turán inequalities and historical attributions.
* Baricz, arXiv 1202.4853. Theorem 1 and surrounding normalized Turán bounds.
* arXiv 1611.00438. Relevant representations and bounds on the Turánian.
* Saumard and Wellner, arXiv 1404.5886. The discrete convolution theorem.
* Chen, Guo and Wang, arXiv 1304.5160. Ratio log-convexity definitions and related sequence results.
* NIST DLMF §§7.17, 10.29 and 10.40. Inverse error-function coefficients, Bessel recurrences and large-argument asymptotics.

### Recent sources examined

I accessed the 2026 arXiv pages directly. The following checks included HTML text or theorem passages.

* [2603.10073v1](https://arxiv.org/html/2603.10073v1) and [2603.10073v2](https://arxiv.org/html/2603.10073). The Skellam limit and the version-dependent theorem structure.
* [2606.29835](https://arxiv.org/html/2606.29835). The census privacy-accounting description and discrete Gaussian sections located by text search.
* [2607.05538](https://arxiv.org/html/2607.05538). Abstract and ratio-related statements.
* [2608.03633](https://arxiv.org/html/2608.03633). Product and ratio bounds, including the December journal publication.
* [2608.27766](https://arxiv.org/html/2608.27766). Relevant mechanism references.
* [2610.02414](https://arxiv.org/html/2610.02414). Discrete Laplace and Gaussian cumulant formulas.
* [2610.07933](https://arxiv.org/html/2610.07933). Product and logarithmic-derivative scope.
* [2611.28790](https://arxiv.org/html/2611.28790). GDP envelopes, the continuous Laplace calculation in Appendix C.3, and the census discussion.
* [2612.01647v2](https://arxiv.org/html/2612.01647). Lemma 1, its integer-order restriction, variance convention and sensitivity terms.
* [2507.19116](https://arxiv.org/html/2507.19116). Appendix A.4, including the stated lattice GDP bound in Lemma 4.
* [2512.00734](https://arxiv.org/html/2512.00734). Abstract, introductory GDP discussion and keyword screening.
* [2602.06518](https://arxiv.org/html/2602.06518), [2609.16895](https://arxiv.org/html/2609.16895) and [2611.38389](https://arxiv.org/html/2611.38389). Targeted screening for the relevant lattice-law results.

Several long HTML responses were truncated by the available reader. My findings concern the portions inspected.

### Citation searches

I used web search, full-text literature search, arXiv search and OpenAlex citation records.

The arXiv searches included the exact combinations of discrete Gaussian and privacy, Skellam and privacy, Gaussian differential privacy, trade-off functions and privacy, sums of discrete Gaussians, and modified Bessel ratios and order.

I examined the following OpenAlex citation-result counts. These are retrieved metadata records. They are not counts of papers read in full.

| Cited work | Retrieved records |
|---|---:|
| Awan and Ramasethu | 10 |
| Su, Su and Wang | 18 |
| Chen, Pandey and Awan | 1 |
| Agarwal, Kairouz and Liu | 164 |
| Kairouz, Liu and Steinke | 343 |
| Canonne, Kamath and Steinke | 139 |
| Bao et al. | 24 |
| Chen et al., Poisson-binomial mechanism | 10 |
| Segura, 2021 | 34 |
| Dong, Roth and Su | 600 |

The Awan and Ramasethu citation search is particularly relevant. I recovered the ten citing records attached to the arXiv work in OpenAlex and inspected their titles. The relevant recent hits included the zCDP conversion paper and its subsequent citation.

The Dong, Roth and Su search covered the 600 most recent retrieved records. Other citation sets had small discrepancies between the advertised totals and the returned records.

Semantic Scholar returned a rate-limit response for the Awan and Ramasethu citation request. OpenAlex also rate-limited some later independent title searches.

### AI-assisted work and repositories

**[Continuable Intelligence](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results).** I checked the root catalogue and retrieved the README from every one of the 202 problem folders. All 202 requests succeeded. I searched the guides for privacy, Skellam, discrete and rounded Gaussian, Bessel, binomial mechanism, lattice noise and log-concavity terminology. I read the subsampled Gaussian privacy entry separately. I did not read the 202 PDF research notes or all Lean declarations.

**[mfine15/dp-theory-verified](https://github.com/mfine15/dp-theory-verified).** I read the index and searched the actual TeX source of all 32 manuscripts. All 32 requests succeeded. I inspected the relevant passages in [paper 07](https://github.com/mfine15/dp-theory-verified/blob/main/papers/07-continual-counting-constants/paper.tex). Its discrete Gaussian construction uses zCDP. Its GDP construction uses rounded Gaussian noise. I found no exact Skellam parameter or S2 criterion.

**[Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers).** I read the repository organization and scope, inspected the 2026 repository and checked direct paper-folder paths for 18 relevant arXiv identifiers. I found and inspected the [formalization of Salazar's Bessel paper](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.05538). The large recursive tree response was truncated. A subsequent PaperLib listing returned an access error. I did not exhaustively inspect all annual repositories or PaperLib declarations.

**[Drew Stone's research page](https://drewstone.github.io/research).** I checked the current page and its 11 dated entries, including the December shuffle-privacy entry. I found no matching lattice GDP theorem.

**Zenodo.** I searched records created from 24 September through 24 December 2026. I checked all 30 title matches in a combined search for Skellam, discrete Gaussian, Gaussian differential privacy and secure aggregation. I also retrieved nine records from a more targeted title search involving Bessel ratios, Turán inequalities, binomial privacy, canonical noise, f-DP and Lean. A further modified-Bessel description search returned six records. I examined the relevant descriptions, including the weighted Bessel result and the discrete-torus manuscript. I did not download the attachments.

### Sources not read

* **eprint.iacr.org, OpenReview and Project Euclid — not read.** I did not attempt to pass their bot checks.
* Google Scholar citation lists — not read.
* The complete Semantic Scholar citation lists — not read.
* Amos's original 1974 paper — not read in full. I saw indexed excerpts and its attribution in later Bessel papers.
* Lorch's original 1994 paper — not read in full. I checked its bibliographic record and the specific historical attribution in Baricz and Ponnusamy.
* Segura's 2011 paper — abstract and publisher description read. Full proof not read.
* The complete texts of all retrieved citing works — not read.
* The full set of DeepMind annual formalization repositories — not read.
* The Zenodo PDF attachments — not read.

The **NOT FOUND** verdicts describe this search coverage as of 24 December 2026. They do not establish priority against inaccessible manuscripts or unpublished work.

### Verification environment

I confined my file changes to `scratch/night6/codex_lattice/`. The five scripts there are `check.py`, `bounds.py`, `profiles.py`, `equal.py` and `extras.py`.

The sandbox prevented the requested `uv run` invocation from opening its dependency cache. I ran the scripts with an existing Python environment containing the requested scientific libraries. I used `-B` to suppress bytecode writes.

I saved no downloaded papers. I used no visual inspection, no project build, and no process-termination command.

## 8. Value for differentially private language-model training and publication risk

The exact Skellam parameter gives distributed language-model training a closed-form accountant for independent integer noise under secure aggregation.  
Its practical advantage is greatest when quantization leaves small integer sensitivities and the noise variance is moderate.  
The general convolution result would have greater practical value because it could tighten existing distributed discrete Gaussian guarantees at small local scales.  
Subsampling, quantization error, modular aggregation and repeated training still require separate analysis before these improvements can be translated into end-to-end training guarantees.  
I judge the chance of independent publication within weeks to be moderate for S1 and S2, lower for the full S3 conjecture, and high for the elementary consequences and Bessel deduction.