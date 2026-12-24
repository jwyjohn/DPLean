# codex review (discrete Gaussian check), 23 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan4_*.md`, `scan3_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The list of claims that the reviewer checked is `reviews/claims_scan4.md`; its claim names differ from the theorem names of the final document `docs/离散高斯、解码、抽样率与审计.md`.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| (a) Exact unit-shift GDP parameter | Fully proved | **NOT FOUND** | [Su, Su and Wang, Theorem A.7, April 2026](https://arxiv.org/html/2410.09296v4), [Chen, Pandey and Awan, October 2026](https://arxiv.org/html/2611.01218v1) | Medium to high |
| (a') Strict decrease of \(d_j\) | Fully proved | **NOT FOUND** | [Su, Su and Wang, April 2026](https://arxiv.org/html/2410.09296v4) | Medium |
| (b) Every \(d_j>1/\sigma\) | Fully proved | **NOT FOUND** | [Awan and Ramasethu, 2024](https://www.jmlr.org/papers/v25/23-1624.html) | Medium |
| (b-centre) \(\mu_*>1/\sigma\) | Fully proved | **PARTLY KNOWN** | [Awan and Ramasethu, Examples 8 and 10, 2024](https://www.jmlr.org/papers/volume25/23-1624/23-1624.pdf#page=17) | High |
| Exact parameter for integer shift \(D\) | Fully proved | **NOT FOUND** | [Su, Su and Wang, April 2026](https://arxiv.org/html/2410.09296v4) | Medium |
| (c) Vector guarantee \(\Delta\mu_*\) | Fully proved | **NOT FOUND** for this constant | [Dong, Roth and Su, 2022](https://arxiv.org/html/1905.02383v3), [Guo et al., March 2026](https://arxiv.org/html/2507.19116v3) | High conditional on (a) |
| (d) Failure at \(\|D\|_2/\sigma\) for every nonzero vector | Fully proved | **FOLLOWS EASILY FROM A NAMED SOURCE** | [Canonne, Kamath and Steinke, Proposition 5, 2020](https://arxiv.org/html/2004.00010v6), [Dong, Roth and Su, Theorem 2.10, 2022](https://arxiv.org/html/1905.02383v3) | High |
| (e) Sharp constants and cubic upper bound | Fully proved | **PARTLY KNOWN** | [Canonne et al., Facts 19 and 20, 2020](https://arxiv.org/html/2004.00010v6), [Chen et al., Theorems 6 and 7, October 2026](https://arxiv.org/html/2611.01218v1) | High |
| Lemma 4, strict negative third cumulant | Fully proved | **KNOWN** | [Almanidis, Qian and Sickles, January 2010](https://www.uh.edu/~cmurray/TCE15/Papers/Almanidis.pdf#page=8) | Already published |

## Part A. Correctness

I read Sections 0 through 8 of `scan4_discrete_gaussian.md`. I checked the arguments independently and ran five new numerical verification scripts. All the principal mathematical claims survive the review.

There are three qualifications concerning the interpretation of the results. They concern randomized tests between knots, repeated sensitivity-one releases, and the application to the actual Census mechanism.

### 1. Lemma 1. Reduction to normal quantile increments

**Verdict: fully proved.**

Write \(P(k)=p_k\) and \(Q(k)=p_{k-D}\), with \(D\geq1\). Then

\[
\frac{Q(k)}{P(k)}
=\exp\left(a^2Dk-\frac{a^2D^2}{2}\right).
\]

The ratio is strictly increasing. Both distributions assign positive probability to every integer.

The Neyman–Pearson test at an arbitrary interior significance level has the form

\[
\psi(x)=
\begin{cases}
1&x>j,\\
r&x=j,\\
0&x<j,
\end{cases}
\qquad 0\leq r\leq1.
\]

Its two errors are

\[
\alpha=1-F(j)+rp_j,\qquad
\beta=F(j-D)-rp_{j-D}.
\]

This establishes the linear interpolation exactly, including the slope and its sign.

Every \(\alpha\in(0,1)\) belongs to some interval

\[
[1-F(j),1-F(j-1)].
\]

Indeed, the sequence of right tail probabilities decreases strictly from 1 to 0. The countably infinite collection of chords leaves no uncovered interior points.

At each knot,

\[
T(P,Q)(1-F(j))=F(j-D).
\]

The GDP condition at this knot is equivalent to

\[
g(j-D)\geq g(j)-\mu.
\]

For sufficiency, let \(G_\mu\) denote the Gaussian trade-off function. Its derivative on the open interval is

\[
G_\mu'(\alpha)
=-\exp\left(\mu\Phi^{-1}(1-\alpha)-\frac{\mu^2}{2}\right).
\]

This derivative increases with \(\alpha\), so \(G_\mu\) is convex. The chord argument therefore has the correct direction.

At \(\alpha=0\), mutual absolute continuity forces every size-zero test to have zero power. At \(\alpha=1\), the always-reject test has zero type II error. Both endpoint values agree with the Gaussian curve.

Finally, reflection about \(D/2\) exchanges the two distributions. This proves the reverse direction exactly.

The argument also works for a general full-support lattice distribution with monotone likelihood ratio for the specified shift. Symmetry supplies the convenient identification of the two directions here.

### 2. Theorem 2. The central cell

**Verdict: fully proved.**

Let

\[
M=\int_{-a/2}^{a/2}\phi(t)\,dt.
\]

The normal probability of the interval centered at \(ak\) is

\[
\begin{aligned}
m_k
&=\int_{-a/2}^{a/2}\phi(ak+t)\,dt\\
&=e^{-a^2k^2/2}
\int_{-a/2}^{a/2}\phi(t)\cosh(akt)\,dt.
\end{aligned}
\]

The second equality uses the symmetry of the integration interval. For every \(k\neq0\), the integrand exceeds \(\phi(t)\) except at one point.

Consequently,

\[
1=\sum_km_k>M\sum_ke^{-a^2k^2/2}=M\theta.
\]

The inequality is strict even for extremely small \(a\). Therefore

\[
p_0>M,\qquad
2\Phi^{-1}\left(\frac{1+p_0}{2}\right)>a.
\]

There is no missing normalization factor.

**Rounded Gaussian corollary.** The ratio of the rounded Gaussian mass to the discrete Gaussian mass is

\[
\theta\int_{-a/2}^{a/2}\phi(t)\cosh(akt)\,dt.
\]

It increases strictly with \(|k|\). Passing from the signed distributions to their absolute values preserves this ratio. Both distributions have positive mass on both sides of every positive integer cutoff.

The resulting stochastic dominance is strict at every cutoff. This proves the corollary as written.

### 3. Theorem 3. Every cell exceeds \(1/\sigma\)

**Verdict: fully proved.**

I checked the cancellation in the crucial identity explicitly.

Put

\[
c=g(j)-a/2,\qquad
m_k=\int_{-a/2}^{a/2}\phi(c+t+ka)\,dt.
\]

Then

\[
\frac{p_j}{p_{j+k}}
=\exp\left(a^2jk+\frac{a^2k^2}{2}\right).
\]

Also,

\[
\frac{\phi(c+t+ka)}{\phi(c+t)}
=\exp\left(-ka(c+t)-\frac{a^2k^2}{2}\right).
\]

Their product is

\[
\exp\bigl(ka(aj-c-t)\bigr).
\]

Hence

\[
m_k\frac{p_j}{p_{j+k}}
=\int_{-a/2}^{a/2}\phi(c+t)e^{ky(t)}\,dt
=R(k).
\]

The sign of \(k\), the coefficient of \(j\), and both quadratic terms are correct.

The hypothesis \(d_j\leq a\) gives

\[
g(j)-a\leq g(j-1).
\]

This is exactly where the assumed short cell is used. It implies that \(J_0\) contains cell \(j\), and therefore \(m_0\geq p_j\).

For \(k\neq0\), the affine function \(ky(t)\) vanishes at most once. Thus

\[
R(k)>m_0+kA
\]

is strict.

**Case \(A\geq0\).** For every positive \(k\),

\[
m_k>p_{j+k}.
\]

The intervals \(J_k\), \(k\geq1\), partition \((g(j),\infty)\), up to null endpoints. Summing gives

\[
1-\Phi(g(j))>1-F(j).
\]

This contradicts the definition of \(g\).

**Case \(A\leq0\).** For every negative \(k\), again \(kA\geq0\). Therefore

\[
m_k>p_{j+k}.
\]

These intervals partition the half-line ending at \(g(j)-a\). Thus

\[
\Phi(g(j)-a)>F(j-1)=\Phi(g(j-1)).
\]

Strict monotonicity of \(\Phi\) gives \(d_j>a\), contradicting the hypothesis.

The case \(A=0\) satisfies both arguments. Infinite summation preserves strictness because the differences are positive and their sums are finite.

This proof is self-contained and works for every integer \(j\).

### 4. Lemma 4. Negative third cumulant

**Verdict: fully proved, with one minor explanatory omission.**

The sign convention deserves attention. The note defines

\[
K(u)=\log\int_{-h}^{h}\phi(t)e^{-ut}\,dt.
\]

Changing variables \(t\mapsto-t\) gives the identical function with \(e^{ut}\). Differentiating this representation gives

\[
K'(u)=m,\qquad
K''(u)=\operatorname{Var}(T),\qquad
K'''(u)=\mathbb E[(T-m)^3].
\]

Every differentiation is justified by compact support.

The inequality \(m>0\) follows from \(K'(0)=0\) and \(K''>0\). The inequality \(m<h\) follows directly from the positive density on the interior of the support. The note compresses these two justifications into one sentence.

For the normalized density,

\[
f'(t)=(u-t)f(t)
\]

on the interior, so

\[
u-m=f(h)-f(-h)>0.
\]

Here the boundary values are the interior limits of the density.

In particular,

\[
0<m<\min(u,h).
\]

For \(0<s<h-m\), both reflected points belong to the support, and

\[
\log\frac{f(m+s)}{f(m-s)}=2s(u-m)>0.
\]

For \(h-m<s<h+m\), only \(m-s\) remains in the support. The difference \(D(s)\) is therefore negative there. For larger \(s\), both densities vanish.

The two nonempty intervals have precisely the signs required for

\[
\int_0^\infty
s\bigl(s^2-(h-m)^2\bigr)D(s)\,ds<0.
\]

Since the mean condition gives \(\int sD(s)\,ds=0\), this is the third central moment.

The proof also covers \(u>h\). That regime causes no change in signs or support geometry.

### 5. Lemma 5. Strict decrease of \(S\)

**Verdict: fully proved.**

Set \(L=K'\). Lemma 4 makes \(L\) strictly concave on the positive half-line, with \(L(0)=0\). This extends to strict concavity on the closed half-line.

For \(x,y>0\), strict concavity gives

\[
L(x)>\frac{x}{x+y}L(x+y),
\qquad
L(y)>\frac{y}{x+y}L(x+y).
\]

Adding proves strict subadditivity.

For \(u\geq\delta\), strict midpoint concavity yields

\[
S'(u)=L(u+\delta)-2L(u)+L(u-\delta)<0.
\]

This includes \(u=\delta\).

For \(0<u<\delta\), oddness gives

\[
S'(u)=L(u+\delta)-2L(u)-L(\delta-u).
\]

The two strict inequalities needed are

\[
L(u+\delta)<L(u)+L(\delta),
\]

\[
L(\delta)<L(u)+L(\delta-u).
\]

Combining them yields the claimed sign.

At zero, \(S'(0)=0\) by evenness. This is compatible with strict decrease on \([0,\infty)\).

### 6. Theorem 6. The unique maximum occurs at the centre

**Verdict: fully proved.**

This is the most important proof in the note. I found no circular dependence or missing induction hypothesis.

Suppose \(d_{j+1}\geq d_j\), and write \(\delta=d_j\).

For \(j\geq1\), the induction hypothesis gives \(d_{j-1}>d_j\). For \(j=0\), symmetry gives

\[
d_{-1}=d_1\geq d_0.
\]

Both neighbors therefore have length at least \(\delta\), including in the base case.

The cell midpoint satisfies

\[
c=\frac{g(j)+g(j-1)}2\geq0.
\]

At \(j=0\), it equals zero. For \(j\geq1\), both endpoints are positive.

The translated intervals \(J_1\) and \(J_{-1}\) share an endpoint with the original cell. Their containment in the neighboring cells gives

\[
e_1\leq0,\qquad e_{-1}\leq0.
\]

The two containments serve distinct purposes. The right containment controls the initial forward difference. The left containment supplies the second difference at zero.

For \(c_k=c+k\delta\),

\[
e_k=-\frac{c_k^2}{2}+K(c_k)
+\frac{a^2(j+k)^2}{2}+\log\theta.
\]

Taking second differences gives exactly

\[
e_{k+1}-2e_k+e_{k-1}
=a^2-\delta^2+S(c_k).
\]

In particular,

\[
a^2-\delta^2+S(c)
=e_1+e_{-1}\leq0.
\]

Since \(c_k>c\geq0\) for \(k\geq1\), Lemma 5 gives strictly negative second differences thereafter.

Writing \(b_k=e_k-e_{k-1}\), we obtain

\[
b_1\leq0,\qquad b_{k+1}<b_k\quad(k\geq1).
\]

Consequently,

\[
e_1\leq0,\qquad e_k<0\quad(k\geq2).
\]

The right-hand interval masses therefore satisfy

\[
\sum_{k\geq1}m_k
<
\sum_{k\geq1}p_{j+k}.
\]

Both sides equal \(1-F(j)\). This completes the contradiction.

An important structural observation is that Theorem 6 is independent of Theorem 3. Its proof does not require the lower bound \(\delta>a\).

### 7. Theorem 7, the infimum, and arbitrary integer shifts

**Verdict: fully proved.**

Lemma 1 and Theorem 6 immediately give

\[
\boxed{\mu_*=2\Phi^{-1}\left(\frac{1+p_0}{2}\right).}
\]

The maximum occurs uniquely at \(j=0\).

The argument for the infimum is abbreviated in the note. The omitted tail calculation is elementary. For \(j\geq0\),

\[
p_{j+1}\leq1-F(j)
\leq
\frac{p_{j+1}}{1-e^{-a^2(j+3/2)}}.
\]

It follows that

\[
-\log(1-F(j))
=\frac{a^2(j+1)^2}{2}+\log\theta+o(1).
\]

The standard normal tail asymptotic gives

\[
-\log\overline\Phi(x)\sim \frac{x^2}{2}.
\]

Hence \(g(j)/j\to a\). Since \(d_j\) decreases to a limit, its Cesàro averages converge to that same limit. Telescoping identifies the limit as \(a\).

For an integer shift \(D\geq1\), define

\[
W_D(j)=g(j)-g(j-D)=\sum_{i=j-D+1}^{j}d_i.
\]

Then

\[
W_D(j+1)-W_D(j)=d_{j+1}-d_{j-D+1}.
\]

Symmetry and strict decrease in absolute index determine the sign. The maximizing windows are precisely the central ones.

The exact formulas are

\[
\boxed{
\begin{aligned}
\mu(2r+1)&=2g(r),\\
\mu(2r)&=g(r)+g(r-1).
\end{aligned}}
\]

Odd shifts have one maximizing window. Even shifts have two.

Every summand exceeds \(a\). Every summand is at most \(\mu_*\), with equality at exactly one index. Therefore

\[
\frac{D}{\sigma}<\mu(D)\leq D\mu_*.
\]

Equality on the right holds exactly for \(D=1\). Negative shifts have parameter \(\mu(|D|)\), and the zero shift has parameter zero.

**Qualification concerning the implied parameter.** The statement about decreasing toward \(1/\sigma\) applies to the threshold knots. An extension to every randomized test would be false.

For example, take \(\sigma=1\). Reject above zero and randomize with probability \(1/2\) at zero. This gives

\[
\alpha=0.5,\qquad
\beta=0.1795434992543388423.
\]

The corresponding implied Gaussian separation is approximately \(0.9171061885\), below \(1/\sigma\). This has no effect on the supremum or the GDP theorem.

### 8. Theorem 8. Vector queries and adaptive composition

**Verdict: fully proved under the stated independent-noise assumptions.**

The precise source is [Dong, Roth and Su, Theorem 3.2 and Corollary 3.3](https://arxiv.org/html/1905.02383v3#S3.SS1).

Theorem 3.2 gives adaptive composition of possibly different trade-off functions. Corollary 3.3 specializes this to

\[
G_{\mu_1}\otimes\cdots\otimes G_{\mu_n}
=G_{\sqrt{\sum_i\mu_i^2}}.
\]

The application to a fixed pair of neighboring datasets is valid. One can restrict the input space to those two datasets and apply the composition theorem there.

For each coordinate,

\[
T(P_i,Q_i)\geq G_{\mu(|D_i|)}
\geq G_{|D_i|\mu_*}.
\]

Reflection sends a negative shift to the corresponding positive shift. A zero coordinate contributes an identity trade-off function. Independence makes the joint experiment a product.

Consequently, the pair satisfies the stronger bound

\[
\mu_{\mathrm{pair}}
\leq \sqrt{\sum_i\mu(|D_i|)^2}
\leq \|D\|_2\mu_*.
\]

Taking the supremum over neighboring datasets proves the claimed sensitivity bound.

The adaptive version also follows, provided the sensitivity and scale bounds hold conditionally for every possible previous transcript. For deterministic per-round bounds,

\[
\mu_{\mathrm{total}}
\leq
\sqrt{\sum_t\Delta_t^2\mu_*(\sigma_t)^2}.
\]

A fixed grid spacing \(\gamma\) is handled by rescaling the query and noise into integer units.

**The example of strict slack is correct.** For \(D=(1,1)\) and \(\sigma=1\), I obtained

\[
\mu_{\mathrm{pair}}
=1.444925918355135279833768534\ldots
\]

and

\[
\frac{\mu_{\mathrm{pair}}}{\sqrt2}
=1.021716915181115875554557330\ldots.
\]

The composition bound gives \(1.0457601195159672\) after division by \(\sqrt2\).

I verified the finite central range with interval arithmetic. I also bounded the infinitely many remaining thresholds, as detailed below.

### 9. Theorem 9. The strict vector lower bound

**Verdict: fully proved. The proof also admits a shorter derivation from published results.**

Let \(P\) be the product noise law, \(Q\) its translate, and \(\nu=a\|D\|_2\). Then

\[
\log\frac{P(x)}{Q(x)}
=a^2\left(\frac{\|D\|_2^2}{2}-D\cdot x\right).
\]

Taking expectation gives

\[
D_{\mathrm{KL}}(P\|Q)=\frac{\nu^2}{2}.
\]

The reverse divergence is identical by reflection.

For the convention

\[
H_\gamma(P,Q)=\int(p-\gamma q)_+,
\]

the cited identity is correct for natural logarithms:

\[
D_{\mathrm{KL}}(P\|Q)
=\int_1^\infty
\left(
\frac{H_\gamma(P,Q)}{\gamma}
+\frac{H_\gamma(Q,P)}{\gamma^2}
\right)d\gamma.
\]

This is [Sason and Verdú, 2016, equation (428)](https://arxiv.org/pdf/1508.00335#page=60). It also appears in [Hirche and Tomamichel, equation (1.2)](https://arxiv.org/html/2306.12343).

A direct verification uses \(r=p/q\).

For \(r\geq1\),

\[
\int_1^r\frac{r-\gamma}{\gamma}\,d\gamma
=r\log r-r+1.
\]

For \(0<r\leq1\),

\[
\int_1^{1/r}\frac{1-\gamma r}{\gamma^2}\,d\gamma
=r\log r-r+1.
\]

Integrating against \(Q\) gives KL. Tonelli applies because the original integrands are nonnegative.

The lower integration endpoint, both powers of \(\gamma\), the order of the two arguments, and the constant are correct.

If the lattice pair satisfied \(\nu\)-GDP, its two hockey-stick divergences would be bounded above by the corresponding Gaussian divergences. This follows from the testing characterization of GDP, or directly from Blackwell's theorem.

The integrals coincide. Each weighted difference is nonnegative. Every hockey-stick divergence is continuous in \(\gamma\), in fact 1-Lipschitz. Thus equality of the integrals implies equality separately at every \(\gamma\geq1\).

For the lattice pair, the likelihood ratio belongs to

\[
\left\{\exp\left(a^2\left(k-\|D\|_2^2/2\right)\right):k\in\mathbb Z\right\}.
\]

These values are locally isolated on \((0,\infty)\). Between neighboring values the maximizing event remains fixed, so the hockey-stick divergence is affine.

For the Gaussian pair, the likelihood ratio under \(Q\) has a lognormal density that is strictly positive on \((0,\infty)\). Consequently,

\[
H_\gamma''(P_G,Q_G)>0
\]

for every positive \(\gamma\).

The two functions cannot agree. The contradiction is complete.

**A shorter proof from prior art.** By [Canonne et al., Proposition 5](https://arxiv.org/html/2004.00010v6), the discrete Gaussian pair has exactly the Gaussian Rényi divergence at order 2. Product additivity gives

\[
\mathbb E_Q\left[\left(\frac{dP}{dQ}\right)^2\right]
=e^{\nu^2}.
\]

Assume \(\nu\)-GDP. [Dong, Roth and Su, Theorem 2.10](https://arxiv.org/html/1905.02383v3#S2.SS3) supplies a Markov kernel sending the Gaussian experiment to the lattice experiment.

Let \(L\) be the Gaussian likelihood ratio and \(Y\) the resulting lattice output. The output likelihood ratio is \(\mathbb E[L\mid Y]\). Equality of second moments gives

\[
\mathbb E\operatorname{Var}(L\mid Y)=0.
\]

Therefore \(L\) is a function of the countably valued \(Y\). This contradicts its continuous lognormal distribution.

This proof also works with different coordinate scales. In that case the impossible parameter is

\[
\sqrt{\sum_iD_i^2/\sigma_i^2}.
\]

**Qualification concerning repeated releases.** The assertion that \(k\) sensitivity-one releases necessarily fail at \(\sqrt{k}/\sigma\) needs a quantifier.

The theorem proves failure for a repeated query admitting one neighboring pair with a unit shift at every release. It also disproves the proposed universal accounting guarantee.

The assertion for every sequence of sensitivity-one queries is false. For example, take the domain \(\{0,1,2\}\) with consecutive values adjacent, and queries

\[
q_1(x)=\mathbf1_{\{x\geq1\}},\qquad
q_2(x)=\mathbf1_{\{x=2\}}.
\]

Both have exact sensitivity one. Every adjacent pair changes exactly one coordinate. At \(\sigma=1\), the joint parameter is \(1.0457601\ldots<\sqrt2\).

**Qualification concerning Terada et al.** Theorem 9 establishes failure at the Gaussian calibration corresponding to the exact divergence of a specified product pair. Applying it to a published aggregate Census budget requires a neighboring pair that realizes that budget. Postprocessing can also reduce distinguishability. Theorem 9 alone leaves those application-specific questions unresolved.

### 10. Theorem 10. Uniform and asymptotic bounds

**Verdict: fully proved.**

Poisson summation gives

\[
\theta=\frac{\sqrt{2\pi}}a
\left(1+2\sum_{k\geq1}e^{-2\pi^2k^2/a^2}\right).
\]

Every nonzero-frequency term is positive. Thus \(p_0<a\phi(0)\).

For the upper bound \(\mu_*<2a\), put \(q=e^{-a^2/2}\).

When \(q\geq1/2\), strict decrease of the normal density on the positive half-line gives

\[
2\Phi(a)-1>2a\phi(a)
=2a\phi(0)q\geq a\phi(0)>p_0.
\]

When \(q<1/2\), put \(s=\sum_{k\geq1}q^{k^2}\). Then

\[
1-p_0=\frac{2s}{1+2s}
>\frac{2q}{1+2q}>q.
\]

The remaining Gaussian tail inequality follows directly from

\[
\overline\Phi(a)
=e^{-a^2/2}\int_0^\infty\phi(t)e^{-at}\,dt
<\frac12e^{-a^2/2}.
\]

Both cases are sound.

For \(0<a\leq1\), integrating \(e^{-t^2/2}\geq1-t^2/2\) yields

\[
2\Phi(x/2)-1\geq\phi(0)(x-x^3/24).
\]

With \(x=a+a^3/20\),

\[
x-x^3/24
\geq
a+a^3\left(\frac1{20}-\frac{1.05^3}{24}\right).
\]

The parenthesis equals \(0.001765625>0\). Hence the cubic bound holds, in fact strictly.

The large-\(\sigma\) expansion follows by inversion of the normal CDF near zero:

\[
\mu_*
=a+\frac{a^3}{24}+\frac{7a^5}{1920}+O(a^7).
\]

The exponentially small theta correction does not affect these coefficients.

For small \(\sigma\),

\[
\overline\Phi(\mu_*/2)
=\frac{1-p_0}{2}
\sim e^{-a^2/2}.
\]

The normal tail asymptotic implies \(\mu_*/(2a)\to1\).

Both uniform constants are sharp.

### 11. Independent numerical verification

I used `mpmath` with 90 decimal digits for the principal checks. Quantiles were evaluated using upper tails and Newton iteration on the logarithm of the survival probability. I used 250-digit interval arithmetic for the two-dimensional example.

#### Recomputed conversion table

I solved the equation in Chen et al. independently,

\[
t\tanh(t/2)=\frac1{2\sigma^2},
\qquad
\mu_{\rm zCDP}=2\Phi^{-1}\left(\frac1{1+e^{-t}}\right).
\]

| \(\sigma\) | \(\sigma\mu_{\rm zCDP}\) | \(\sigma\mu_*\) |
|---:|---:|---:|
| 0.3 | 1.607213319321071 | 1.599690711498095 |
| 0.5 | 1.383722503070139 | 1.244190952113115 |
| 1 | 1.283912540113371 | 1.045760119515967 |
| 2 | 1.260816134058778 | 1.010650872938558 |
| 5 | 1.254507733751860 | 1.001672525319424 |
| 20 | 1.253388661825794 | 1.000104189459279 |

All six rows agree with the note at its displayed precision.

Additional values from the note and the wider test range follow.

| \(\sigma\) | \(\sigma\mu_*\) |
|---:|---:|
| 0.05 | 1.980366938030121 |
| 0.1 | 1.934965056722471 |
| 0.2 | 1.792126515806031 |
| 3 | 1.004675187277761 |
| 10 | 1.000417031644196 |
| 40 | 1.000026043090916 |
| 50 | 1.000016667250025 |

For \(\sigma=1\), the integer-shift parameters are as follows.

| \(D\) | \(\mu(D)\) |
|---:|---:|
| 1 | 1.045760119515967 |
| 2 | 2.089873284515478 |
| 3 | 3.133986449514989 |
| 4 | 4.173977974800644 |
| 5 | 5.213969500086299 |
| 6 | 6.248872527984704 |
| 7 | 7.283775555883108 |

#### Stress tests

| Check | Independent coverage | Result |
|---|---|---|
| Lemma 1 and Theorem 7 | 40 scales from 0.05 to 50, shifts 1 through 11, thresholds from \(-160\) through 160, randomized threshold tests | Passed |
| Theorems 2, 3 and 6 | All nonnegative indices through 160 at all 40 scales | Passed |
| Far tails | 72 combinations of 12 scales and indices from 200 to \(10^6\) | Passed |
| Rounded Gaussian dominance | 161 thresholds at each of 40 scales | Passed |
| Theorem 3 integral identity | 162 direct numerical integrations with positive and negative shifts | Passed |
| Theorem 3 exponential tangent bound | 5,760 choices of scale, cell, centre and translation | Passed |
| Lemmas 4 and 5 | 396 deterministic cases and 20,000 randomized tilts, including intervals of length 40 | Passed |
| Lemma 4 moment formula | 36 independent direct quadratures | Passed |
| Theorem 6 second differences | 1,280 identities across the scalar grid | Passed |
| Theorem 8 and Theorem 9 | 50 product experiments, nine scales, mixed signs, zero coordinates, dimensions through 16 | Passed |
| KL integral | Exact integration of the discrete affine pieces, plus six numerical Gaussian integrations | Passed |
| Theorem 10 | Both uniform inequalities, cubic correction and dual theta representation | Passed |
| Arbitrary rejection events | 122,880 tests in both directions, floating-point arithmetic | Passed |

The strict difference \(d_{160}-d_{161}\) at \(\sigma=50\) was approximately \(4.27984\times10^{-13}\).

At \(\sigma=0.3\) with sixteen unit shifts, the largest separation among the tested knots divided by \(\sqrt{16}/\sigma\) was \(1.25190933729623225\). This covers the numerical case skipped in Section 7 of the note.

For the Poisson correction at very large \(\sigma\), I evaluated the positive dual series separately. Direct subtraction of two nearly equal normalizing constants cannot resolve that correction at 90 digits.

#### Verification of the global maximum for \(D=(1,1)\)

Let \(S=X_1+X_2\) at \(\sigma=1\). Its probabilities have the form

\[
\Pr(S=k)=C_{k\bmod2}e^{-k^2/4}.
\]

The likelihood ratio depends only on \(S\).

I enclosed the normal quantiles for thresholds \(0\) through \(39\) using interval arithmetic. The coordinate sums were truncated at absolute value 70, with an explicit omitted-mass bound. The normal CDF evaluation used a convergent positive series with a bounded remainder.

The central maximum was

\[
1.44492591835513527983\ldots
\]

The largest other value in the finite range was

\[
1.44446658932713776835\ldots.
\]

For completeness, write \(T_j=\Pr(S>j)\) and \(v=\overline\Phi^{-1}(T_{j-2})\). The parity coefficients satisfy \(C_i<1\) and \(C_i/C_{1-i}<4\), directly from their Gaussian sums.

For \(j\geq40\), successive mass ratios give

\[
\frac{T_j}{T_{j-2}}>0.999e^{-j}.
\]

With \(z=(j-1)/\sqrt2\), the normal Mills bound gives \(v>z-1/2\). Indeed, \(T_{j-2}<2e^{-z^2/2}\), while \(\overline\Phi(z-1/2)\) exceeds this upper bound throughout that range.

Taking \(B=1.444\),

\[
\frac{\overline\Phi(v+B)}{\overline\Phi(v)}
\leq e^{-Bv-B^2/2}
<0.999e^{-j}.
\]

The last inequality already has a logarithmic margin exceeding \(0.14\) at \(j=40\), and the margin increases thereafter.

Hence every remaining quantile separation is below \(1.444\). Symmetry covers the opposite tail. This establishes the global comparison underlying the example.

The independent scripts are `scalar.py`, `moments.py`, `products.py`, `example.py`, and `extra.py`, all under `scratch/night5/codex_dgauss/`. I changed no other project files and ran no Lean build.

## Part B. Prior art through 23 December 2026

### 12. A previously published negative GDP result

The most consequential discovery is [Awan and Ramasethu, *Optimizing Noise for f-Differential Privacy via Anti-Concentration and Stochastic Dominance*, JMLR 25(351), 2024](https://www.jmlr.org/papers/v25/23-1624.html).

I read Section 5 of the [arXiv text](https://arxiv.org/html/2308.08343) and checked the example numbering against the published article.

**Example 8, pages 16 and 17**, explicitly considers the discrete Gaussian with \(\sigma=1/\mu\) and states that it fails \(\mu\)-GDP. It identifies the central testing point

\[
c_{\rm DG}=\frac{1-p_0}{2}.
\]

At \(\sigma=1\), it compares approximately \(0.301\) with \(\Phi(-1/2)\approx0.309\). Figure 6 illustrates the violation.

**Example 10, page 19**, recalls the same failure and discusses the implications of changing the scale.

The published paper states the scalar failure in general terms. The mathematical demonstration I found establishes the numerical example at \(\sigma=1\). I found no proof there of the strict central inequality for every positive scale.

This changes the novelty assessment in three ways.

* The failure of the continuous Gaussian calibration for the unit-shift discrete Gaussian is already a published observation.
* The central testing statistic and its expression through \(p_0\) are already published.
* The proof that this test determines the entire GDP parameter remains a distinct result.

Their discrete canonical noise theory also proves that rounding a continuous Gaussian produces the unique discrete canonical noise distribution for GDP at sensitivity one. That is a different distribution from the exponential-weight discrete Gaussian studied here.

### 13. The two November 2026 papers

#### Chen, Pandey and Awan, arXiv 2611.01218

I checked the [version history](https://arxiv.org/abs/2611.01218). Only v1 was listed, submitted 31 October 2026.

I read Theorems 6 and 7, the discussion of conversion order, and [Section 4](https://arxiv.org/html/2611.01218v1#S4). I searched the complete available HTML text for references to the discrete Gaussian.

Section 4 identifies direct GDP analysis of this mechanism as an unresolved question. The paper obtains the optimal general conversion over all mechanisms obeying a fixed zCDP budget.

The strict increase and limiting value in Theorem 7 imply, for finite \(\sigma\),

\[
\mu_{\rm zCDP}\left(\frac1{2\sigma^2}\right)<\frac2\sigma.
\]

This already supplies the upper half of the uniform sandwich for the discrete Gaussian.

There is also an elementary proof that the exact parameter in the note strictly improves the general conversion at every finite scale.

The central threshold produces a symmetric Bernoulli experiment with total variation \(p_0\). Put

\[
t=\log\frac{1+p_0}{1-p_0}.
\]

Its KL divergence equals \(t\tanh(t/2)\). Strict data processing gives

\[
t\tanh(t/2)<\frac1{2\sigma^2},
\]

because the likelihood ratio varies within each of the two threshold regions. Theorem 6 of Chen et al. then gives

\[
\mu_*<\mu_{\rm zCDP}\left(\frac1{2\sigma^2}\right).
\]

This confirms the strict improvement independently of the numerical table.

#### Terada et al., arXiv 2611.28790

The [version history](https://arxiv.org/abs/2611.28790) lists v1 dated 21 November and v2 dated 24 November 2026.

I read the relevant Census analysis in [v1](https://arxiv.org/html/2611.28790v1) and [v2](https://arxiv.org/html/2611.28790v2), including Sections 5.1, 5.4 and 6.4.

Both versions use the Gaussian approximation with

\[
\mu=\sqrt{2\rho}=2.293978746\ldots
\]

for the published Census budget. Both versions explicitly acknowledge the absence of a proof that this curve bounds testing power for the relevant composition.

Theorem 9 resolves the mathematical question for a product pair whose exact KL divergence equals the reported \(\rho\). The applicability qualification in Part A remains necessary for the specific Census release.

### 14. Exact trade-off functions and direct GDP bounds

#### Su, Su and Wang, arXiv 2410.09296

I read [v4, revised 17 April 2026](https://arxiv.org/html/2410.09296v4), including the material around Theorems A.7 and A.8.

Theorem A.7 gives the exact discrete Gaussian trade-off function for an integer shift. It explicitly identifies the values at the knots and the interpolation correction.

Lemma 1 therefore follows immediately from this source and convexity of \(G_\mu\).

Theorem A.8 treats two identical mechanisms under composition. Its formula separates the even and odd values of the sum of the two noises. This agrees with the parity representation used in my independent vector check.

I found no theorem identifying the central knot as the global GDP maximum, no monotonicity theorem for \(d_j\), and no closed formula for the optimal GDP parameter.

#### Guo et al., arXiv 2507.19116

I read [v3, revised 24 March 2026](https://arxiv.org/html/2507.19116v3), Theorem 5.4 and its proof in Appendix A.4, including Propositions 3 through 5 and Lemmas 4 and 5.

Their Lemma 4 states a direct guarantee of

\[
\frac{\Delta+2t}{\sigma}\text{-GDP}
\]

for a discrete Gaussian on a grid of spacing \(t\). For unit sensitivity and unit spacing this gives \(3/\sigma\).

The direct bound is relevant prior art. I found several defects in its published justification.

1. The CDF inequality displayed as equation (47) has the wrong direction at zero. A centered discrete Gaussian satisfies \(F_X(0)=(1+p_0)/2>1/2\).
2. The proof assumes that an exact deterministic threshold exists for every significance level. Randomization is required between knots.
3. Proposition 3 asserts exact closure of independent discrete Gaussians under addition. This is false in general. The parity formula already supplies a counterexample.
4. Equation (64) assigns the full \(K\mathbb Z\) lattice to a variable supported on \(2K\mathbb Z\).
5. The claimed postprocessing in Proposition 5 explicitly uses the original data and noise. Its status as a common Markov kernel requires additional justification.

The scalar bound itself follows from stronger valid results. For example, Theorem 2 and its corollary imply

\[
aj<g(j)<a(j+1),\qquad j\geq0.
\]

The upper inequality follows by comparing \(p_k\) with the normal mass on \([ak,a(k+1)]\), using \(p_0>\int_0^a\phi(t)\,dt\). Symmetry extends the required cell bounds to negative indices. Lemma 1 then gives a bound of \((D+1)/\sigma\) for positive integer \(D\).

The paper establishes publication priority for the idea of a direct GDP bound. Its Appendix A.4 does not establish the exact formula in the reviewed note.

### 15. Discrete Gaussian and Census accounting literature

| Source | Material read | Relevance |
|---|---|---|
| [Canonne, Kamath and Steinke, 2004.00010v6](https://arxiv.org/html/2004.00010v6) | Theorems 4, 7, 14 and 15, Proposition 5, Lemma 6, Section 3, Facts 19 and 20, Propositions 25 and 26 | Exact divergence calculations, zCDP, multivariate privacy loss, Poisson normalization and rounded comparisons |
| [Kairouz, Liu and Steinke, 2102.06387v4](https://arxiv.org/html/2102.06387v4) | Introduction, Theorems 10 and 11, Corollary 12, Propositions 13 and 14 | Convolution error and concentrated privacy guarantees for distributed noise |
| [Agarwal, Kairouz and Liu, 2110.04995v2](https://arxiv.org/html/2110.04995v2) | Introduction, Theorem 3.5 and Corollary 3.6 | Rényi guarantees for scalar and vector Skellam noise |
| [Su, Su and Wang, 2606.29835v1](https://arxiv.org/html/2606.29835v1) | Introduction, Propositions 3.3 and 3.4, numerical formulation and related passages | Exact numerical accounting for heterogeneous discrete Gaussian compositions |
| [Kifer et al., 2209.03310v1](https://arxiv.org/html/2209.03310v1) | Example 5.12, discussion of discrete Gaussian curves, Section 6.3 and related passages | Monte Carlo comparison of continuous and discrete Gaussian testing power |
| [Su, Yang, Su and Wang, 2610.02414](https://arxiv.org/html/2610.02414) | Theorem 2.1, Proposition 4.6 and the privacy-profile representation | Exact equivalence of privacy descriptions and periodic Rényi gaps for lattice Gaussian noise |

Canonne et al. describe the rounded Gaussian tail dominance from numerical comparisons. Proposition 26 proves

\[
\Pr(X\geq m)\leq
\Pr(Y\geq m)+\frac12\Pr(X=m).
\]

The positive correction term is present in the current version. The strict inequality proved by the note's rounded Gaussian corollary is stronger.

The October 2026 paper by Su et al. is particularly relevant to claim (d). Proposition 4.6 explicitly computes the discrete Gaussian KL divergence and the periodic gap between its Rényi curve and the zCDP envelope. Together with the testing-order characterization, these facts give another short route to the vector obstruction.

### 16. General lattice laws and canonical noise

I examined the following additional sources.

* [Dong, Roth and Su, Gaussian Differential Privacy](https://arxiv.org/html/1905.02383v3), especially Theorem 2.10, Theorem 3.2, Corollary 3.3 and Proposition A.3.
* [Zhu, Dong and Wang, Optimal Accounting of Differential Privacy via Characteristic Function](https://arxiv.org/html/2106.08567), especially the discussion after Proposition 8 concerning the dominating pair of the discrete Gaussian.
* [Liu, Sun, Kong and Jiang, Identification, Amplification and Measurement](https://arxiv.org/html/2210.09269), especially Theorems 4.1 through 4.3 on the GDP transform.
* [Awan and Vadhan, Canonical Noise Distributions and Private Hypothesis Tests](https://arxiv.org/html/2108.04303), particularly the canonical noise construction.
* [Awan and Dong, Log-Concave and Multivariate Canonical Noise Distributions](https://arxiv.org/html/2206.04572), particularly the relationship between infinite divisibility and log-concave canonical noise.
* [Jin et al., Breaking the Communication-Privacy-Accuracy Tradeoff with f-Differential Privacy](https://arxiv.org/html/2302.09624), Theorem 1, Lemma 2 and Remark 9.

Jin et al. explicitly discuss extension of their binomial testing method to discrete Gaussian noise in Remark 9. Zhu et al. already identify the extremal integer-shift pair using log-concavity.

The existing literature therefore makes the reduction to threshold tests straightforward.

For a symmetric, full-support log-concave integer law with CDF \(F\), the general parameter at unit sensitivity is

\[
\sup_{j\in\mathbb Z}
\left[
\Phi^{-1}(F(j))-\Phi^{-1}(F(j-1))
\right],
\]

possibly infinite. This follows from the monotone likelihood ratio and the interpolation argument.

I found no general theorem reducing this supremum to the central cell.

In fact, such a central maximum is false for general symmetric, strictly log-concave lattice laws. Consider

\[
p_k\propto
\exp\bigl(-\epsilon k^2-M(|k|-1)_+\bigr).
\]

For \(\epsilon>0\), the sequence is strictly log-concave. As \(M\) becomes large with small fixed \(\epsilon\), the distribution approaches a law concentrated on \(\{-1,0,1\}\). The central quantile increment remains bounded, while the increment at \(j=1\) diverges.

The quadratic structure of the discrete Gaussian is consequently essential to the theorem proved in Section 4.

### 17. Lemma 4 and the GHS literature

**The strict sign is a published result.**

The closest explicit reference I found is [Almanidis, Qian and Sickles, *Bounded Stochastic Frontiers with an Application to the US Banking Industry*, version dated 30 January 2010, page 8](https://www.uh.edu/~cmurray/TCE15/Papers/Almanidis.pdf#page=8).

They consider a normal variable with location parameter \(\mu\), truncated to \([0,B]\). They give the skewness formula and state that its sign is negative for \(B<2\mu\), positive for \(B>2\mu\).

Translate the variable in Lemma 4 by \(h\). The translated variable has the law

\[
N(u+h,1)\mid[0,2h].
\]

Their criterion becomes

\[
2h<2(u+h),
\]

which holds precisely when \(u>0\). Translation preserves the third central moment, and its sign is the sign of skewness.

The same sign criterion appears in [Sickles and Almanidis, May 2009, slide 23](https://sites.uclouvain.be/ISBA-Archives/ISBAevents/archive/EmeritatLS/Speechworkshop/RS_SkewnessProbleminSFM.pdf#page=23).

I found an explicit statement and moment formula in these sources. I did not find a detailed proof of the sign comparable to the short argument in the note.

**The general statistical mechanics reference** is [Ellis, Monroe and Newman, *The GHS and other correlation inequalities for a class of even ferromagnets*, 1976](https://link.springer.com/article/10.1007/BF01608495), Theorem 1.2.

I verified its relevant compact-support criterion through [Eichelsbacher and Löwe, Section 7](https://arxiv.org/html/0908.1909), which states the criterion and attributes it to that theorem.

The criterion covers a symmetric density \(g\) supported on a bounded interval, positive and continuously differentiable in the interior, with \(g'/g\) concave on the positive half.

For the truncated Gaussian,

\[
\frac{g'(t)}{g(t)}=-t.
\]

This is affine and satisfies the criterion. The GHS conclusion gives \(K'''(u)\leq0\).

The strict inequality follows from the argument in Lemma 4. Ordinary log-concavity alone is insufficient to establish this sign for general tilted distributions.

### 18. Citation searches and recent public results

I checked both citation indexes for the two November papers.

| Paper | OpenAlex | Semantic Scholar |
|---|---:|---:|
| 2611.01218 | 1 citation | 1 citation |
| 2611.28790 | 0 citations | 0 citations |

Both indexes identified [2611.38389](https://arxiv.org/html/2611.38389), concerning exponential mechanism asymptotics, as the citation of Chen et al. I checked the abstract, relevant GDP passages and citation context.

I also retrieved OpenAlex citation metadata for all nine papers specified in the request. The combined search returned 586 distinct citing records. I screened titles and followed relevant records. The additional search for Awan and Ramasethu returned ten citing records.

I searched arXiv directly with combinations of discrete Gaussian, privacy, Gaussian differential privacy, Gaussian DP, f-DP and canonical noise. The six result sets contained 22, 43, 10, 15, 20 and 11 entries respectively, with overlaps.

I inspected additional recent texts for relevant terminology and sections, including [2610.17249](https://arxiv.org/html/2610.17249), [2610.33333](https://arxiv.org/html/2610.33333), [2610.26442](https://arxiv.org/html/2610.26442), [2602.06756](https://arxiv.org/html/2602.06756), [2512.00734](https://arxiv.org/html/2512.00734), [2612.07928](https://arxiv.org/html/2612.07928), and [2612.28307](https://arxiv.org/html/2612.28307).

The relevant passages concern composition, privacy filters, Rényi accounting, approximation, debiasing, and release of hierarchical counts. I found no further exact discrete Gaussian GDP formula.

For Zenodo, I searched both publication dates and creation dates from 23 September through 23 December 2026. The publication-date searches returned 31 records for the discrete Gaussian phrase and eight for Gaussian differential privacy. I additionally searched combinations involving GDP, zCDP, privacy and trade-off functions. I examined the relevant metadata and descriptions.

The recent [TradeOff-Lean record](https://zenodo.org/records/25511847) concerns finite experiments, including a renormalized five-atom Gaussian example. Its stated scope excludes an untruncated Gaussian mechanism.

### 19. GitHub and personal research pages

| Repository or page | Coverage | Finding |
|---|---|---|
| [Continuable Intelligence mathematical results](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results) | All 184 problem folders and all 184 individual README files | One relevant privacy problem, concerning subsampled continuous Gaussian privacy curves |
| [mfine15/dp-theory-verified](https://github.com/mfine15/dp-theory-verified) | 51 Lean files and 78 Markdown or TeX files searched | The continual-counting work separates discrete Gaussian zCDP from rounded Gaussian GDP |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/InformationTheory/DifferentialPrivacy) | All 48 Lean files in the differential privacy directory, plus selected Gaussian lattice and tail files | General GDP definitions and composition results. No matching theorem connecting the discrete mechanism to the exact parameter |
| [leanprover/SampCert](https://github.com/leanprover/SampCert) | All 108 Lean files searched | Discrete Gaussian sampling and zCDP proofs. No matching GDP theorem |
| [Drew Stone's research page](https://drewstone.github.io/research/) | Current research listings and privacy-related description | The relevant listing concerns shuffling |

The repository searches included theorem names and contents. The complete collections of mathematical proofs and accompanying papers were outside the full-text reading coverage. In particular, my DeepMind search covered the DP directory and selected related files. I did not independently locate the particular discrete Gaussian subgaussian theorem mentioned in the request.

### 20. What I did not read

* **eprint.iacr.org — not read.**
* **OpenReview — not read.**
* **Project Euclid — not read.**
* Google Scholar citation pages — not read.
* The complete original 1976 Ellis, Monroe and Newman paper — not read. I read its publisher abstract and the explicit compact-support criterion in Eichelsbacher and Löwe.
* Every citing paper returned by OpenAlex — not read. The citation search used metadata screening followed by targeted reading.
* Semantic Scholar citation lists for the older papers — not read. The API repeatedly returned HTTP 429. I successfully retrieved the two November citation results.
* Every unrelated appendix of every arXiv paper — not read. The coverage consisted of the specified sections, relevant proofs, related discussion, and full-text terminology searches.
* Repository PDFs and Zenodo attachments — not read. I used public HTML, source files and record metadata.

I saved no downloaded papers or other downloaded files to disk. The prior-art classifications reflect the material actually accessible on 23 December 2026. A **NOT FOUND** verdict remains a search result, with the usual uncertainty about unpublished and unindexed work.

## Part C. Value

The exact scalar parameter is a useful accounting result because it removes an asymptotic factor of \(\sqrt{\pi/2}\approx1.2533\) from the optimal generic zCDP conversion.  
Its strongest mathematical contribution is the strict monotonicity theorem, which identifies the worst testing threshold and yields every integer-shift parameter.  
For language-model training, the immediate practical benefit is moderate because common discretizations have large noise scales in integer units, where the correction to continuous Gaussian accounting is small.  
Distributed training with secure aggregation still requires analysis of sums of discrete Gaussians, together with subsampling, rounding and the actual sensitivity calculation.  
I assess collision risk within weeks as **medium to high for the exact formula**, high for the lower-bound observations, and medium for an independent proof of the complete monotonicity theorem.