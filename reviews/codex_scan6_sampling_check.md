# codex review (two-level sampling check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan6_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan6.md`; its claim names differ from the theorem names of the final document `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| A1. Hospital TV and exact noise threshold | **FULLY PROVED** | PARTLY KNOWN | [2401.10294](https://arxiv.org/abs/2401.10294), March 2024. Local J1 to J3, December 2026 | Low |
| A1. Unique positive crossing | **FULLY PROVED** | NOT FOUND | [2407.07737](https://arxiv.org/abs/2407.07737), July 2024 | Low |
| A1. Strict Rényi and KL comparison | **FULLY PROVED** | FOLLOWS EASILY | [2407.07737](https://arxiv.org/abs/2407.07737), July 2024, and local convex-order results | Medium |
| A2. Patient TV equality | **FULLY PROVED** | FOLLOWS EASILY | [2205.01556](https://arxiv.org/abs/2205.01556), May 2022 | Medium |
| A2. Exact supremum over hospital sizes | **FULLY PROVED** | PARTLY KNOWN | [2205.01556](https://arxiv.org/abs/2205.01556), §§5.1 and 5.2, May 2022 | Medium |
| A2. Released-indicator Rényi bound | **FULLY PROVED** | KNOWN | [2401.16251v3](https://arxiv.org/html/2401.16251v3), June 2024, Lemma 2 | High |
| A2. Small-rate factor \(1/\sqrt h\) | **FULLY PROVED** | FOLLOWS EASILY | [1911.11607](https://arxiv.org/abs/1911.11607), July 2020, and 2401.16251 | High |
| A3. Failure of the common aligned direction | **FULLY PROVED** | NOT FOUND | [2205.01556](https://arxiv.org/abs/2205.01556), Appendix A.1, May 2022 | Low |
| A3. Theorem 4.1 of 2205.01556 | **FALSE** | NOT FOUND for the counterexample | [2205.01556v1](https://arxiv.org/pdf/2205.01556), May 2022 | Low |
| A4. Hospital limit \(K\mu\)-GDP | **FULLY PROVED** | FOLLOWS EASILY | [2403.04867v3](https://arxiv.org/abs/2403.04867), October 2024, and 1911.11607 | Medium to high |
| A5. Integral contribution selection | **FULLY PROVED** | FOLLOWS EASILY | [2507.23432](https://arxiv.org/abs/2507.23432), July 2025, and integral max flow | High |
| Theorem 2 of 2509.25906 | **FALSE** | NOT FOUND for the counterexample | [2509.25906v2](https://arxiv.org/html/2509.25906v2), May 2026 | Low |
| B1. DP-SPD Theorem 4.2 | **FALSE** | PARTLY KNOWN | [PoPETs 2025, §4.1](https://petsymposium.org/popets/2025/popets-2025-0081.php), 2025 | Medium |
| B1. Quantitative Laplace lower bound | **FULLY PROVED** | PARTLY KNOWN | [2304.05007v5](https://arxiv.org/abs/2304.05007), July 2024, §5 | Medium |
| B2. DP-Diffuse certificate and improvement | **FULLY PROVED** | FOLLOWS EASILY | [1502.06428](https://arxiv.org/abs/1502.06428), March 2015, and [2610.19573](https://arxiv.org/html/2610.19573v1), October 2026 | High |
| B3. DP-Prefix single epoch | **FULLY PROVED** | KNOWN | [2612.23651v1](https://arxiv.org/html/2612.23651v1), December 2026, Theorem 1 | High |
| B3. Count-defined epochs, Gaussian count vectors | **FULLY PROVED** | NOT FOUND | [2612.23651v1](https://arxiv.org/html/2612.23651v1), December 2026 | Medium |
| B3. Exact GDP claim for the actual sparse output | **FALSE** | FOLLOWS EASILY | Same paper, Algorithm 1 and Appendix A | Medium |
| B4. Noise-free LoRA counterexample | **FULLY PROVED** | KNOWN | [2601.21719](https://arxiv.org/abs/2601.21719), January 2026 | High |

## A1. Hospital privacy

### Model

The comparison holds under the following assumptions.

* The observer receives the Gaussian-noised sum, or a fixed transformation of it.
* The hospital indicator and the individual sampling indicators remain hidden.
* The number of sampled patients is hidden.
* Every patient contributes a vector of norm at most one.
* There is no further clipping of the hospital sum.
* All sampling probabilities are fixed independently of the protected data.
* Neighbours differ by adding or removing the hospital.
* The comparison uses one step, with the same noise standard deviation.

Both samplers have expected contribution count \(Khu\) from the hospital. Over a fixed population, they have the same expected total batch size.

Their batch-size distributions differ.

A deterministic normalization by the expected batch size preserves the comparison. Normalization by the realized batch size requires another analysis.

The observability assumption matters. For example, releasing the identity of every participating hospital under hospital removal can itself reveal the presence of the protected hospital.

### Dominating pairs

Write

\[
q=hu,\qquad F\sim\operatorname{Bin}(K,q),
\qquad W=BJ,
\]

where \(B\sim\operatorname{Ber}(h)\) and \(J\sim\operatorname{Bin}(K,u)\) are independent.

For either count \(C\), define

\[
P_C=\sum_{j=0}^K \Pr(C=j)N(j,\sigma^2),
\qquad Q=N(0,\sigma^2).
\]

These are exact dominating pairs.

Here is a direct argument. Condition on the contributions of all other hospitals. Their distribution is common to the two datasets. Subtract their contribution.

For any measurable event of probability \(a\) under the centered Gaussian, a shift of norm at most \(j\) gives event probability at most

\[
\Phi\bigl(\Phi^{-1}(a)+j/\sigma\bigr).
\]

This is the Gaussian likelihood-ratio test. Its maximizing event is a half-space.

Average this inequality over the sampled subsets. The upper bound is attained simultaneously for every subset by taking all protected gradients equal to the same unit vector. The maximizing half-spaces then share their normal direction.

This proves domination in the remove direction. Taking complementary events gives the corresponding domination in the add direction.

The same conditional argument applies at every history of adaptive training. Composition of the dominating pairs gives a valid transcript bound. Constant aligned gradients attain the product experiment when the noisy steps are observed.

The flat-sampling part is already established in [2401.10294, Lemma 2.9, Theorem 3.1 and §3.3](https://arxiv.org/pdf/2401.10294). The two-level extension changes the count distribution.

### Strict TV comparison

Put \(d=1/\sigma\). Work in standard Gaussian coordinates.

Write

\[
L_r(z)=\sum_{j=0}^K b_j(r)
             \exp(jdz-j^2d^2/2),
\]

where \(b_j(r)\) is the binomial mass.

Let \(V(r)=\operatorname{TV}(P_{\operatorname{Bin}(K,r)},Q)\).

The mixture likelihood ratio is strictly increasing. Its optimal TV threshold \(\tau\) satisfies \(L_r(\tau)=1\).

For \(0<r<1\) and \(K\ge2\),

\[
d/2<\tau<Kd/2.
\]

Indeed, at \(d/2\), the terms for \(j=0,1\) equal one. Every term for \(j\ge2\) is strictly smaller. At \(Kd/2\), the endpoint terms equal one and all interior terms exceed one.

Define

\[
g_j=\Phi(jd-\tau)-\Phi(-\tau),\qquad
y_j=\exp(jd\tau-j^2d^2/2).
\]

At this threshold,

\[
V(r)=\mathbb E_r g_J,\qquad \mathbb E_r y_J=1.
\]

The local theorem `elsTV_div_antitoneOn` establishes that \(V(r)/r\) is nonincreasing. The strict result needs an equality argument.

I checked the multiplier construction in `BinomialTVRatio.lean`. In these coordinates, put

\[
T=2\tau/d,\quad m=\lfloor T\rfloor,\quad
f(v)=\exp\bigl(d^2(Tv-v^2)/2\bigr),
\]

\[
I_0=\int_0^1 f(v)\,dv,\qquad
I_1=\int_0^1 vf(v)\,dv.
\]

The multiplier furnished by the construction is

\[
\lambda=d\phi(\tau)m
\left(I_0-\frac{2I_1}{m+1}\right).
\]

It satisfies

\[
D_j:=g_j-j(g_j-g_{j-1})\ge\lambda(1-y_j)
\]

for \(j\ge1\), with \(D_0=0\).

The multiplier is strictly positive. Indeed \(m\ge1\), \(I_1<I_0\), and \(2/(m+1)\le1\).

For completeness, the multiplier inequality follows as follows. Let

\[
C_j=\int_{j-1}^j f(v)\,dv.
\]

Then \(g_j-g_{j-1}=d\phi(\tau)C_j\). Reflection of the integral gives, for \(j\ge2\),

\[
C_j=\int_0^1 f(v)y_j^{1-2v/j}\,dv.
\]

Convexity of the exponential gives

\[
C_j-C_1\le
\left(I_0-\frac{2I_1}{j}\right)(y_j-1).
\]

For \(2\le j\le T\), all \(C_i\) with \(1\le i\le j\) are at least \(C_1\). Consequently,

\[
\sum_{i=1}^j(C_i-C_j)
\ge (j-1)(C_1-C_j).
\]

The coefficient \((j-1)(I_0-2I_1/j)\) is at most \(m(I_0-2I_1/(m+1))\). Here \(1-y_j\le0\).

For \(j>T\), the first \(m\) cells are at least \(C_1\). The subsequent cells through \(j\) are at least \(C_j\), by monotonicity on the descending side of the Gaussian. Thus

\[
\sum_{i=1}^j(C_i-C_j)\ge m(C_1-C_j).
\]

Now \(1-y_j\ge0\) and \(I_0-2I_1/j\ge I_0-2I_1/(m+1)\).

These two cases give the multiplier inequality. The cases \(j=0,1\) follow directly.

At \(j=1\), there is strict inequality:

\[
D_1=0>\lambda(1-y_1),
\]

because \(\tau>d/2\). The binomial mass at one is positive. Therefore

\[
\mathbb E_rD_J>0.
\]

For fixed \(\tau\), differentiation of the finite binomial sum gives

\[
\frac{d}{dr}\frac{\mathbb E_r g_J}{r}
=-\frac{\mathbb E_rD_J}{r^2}<0.
\]

Suppose \(V(r)/r\) had equal values at two different positive rates. By J1 it would be constant between them. Choose an interior rate and its optimal threshold. The fixed-threshold gain divided by the rate would have a local maximum there. Its derivative would vanish. This contradicts the preceding strict inequality.

Hence \(V(r)/r\) is strictly decreasing on \((0,1]\).

Finally,

\[
\operatorname{TV}(P_W,Q)=hV(u)
<h u\frac{V(hu)}{hu}=V(hu).
\]

This also proves the endpoint \(u=1\).

The explicit positive multiplier eliminates the need for a separate equality analysis at \(K=2\).

### Exact noise threshold

For each count law, TV is continuous and strictly decreasing in \(\sigma>0\).

Strictness follows by fixing an optimal threshold in standard Gaussian coordinates. Increasing \(d=1/\sigma\) strictly increases every positive-shift contribution to that test.

The limiting values are

\[
\begin{aligned}
\lim_{\sigma\downarrow0}\operatorname{TV}(P_W,Q)
   &=h[1-(1-u)^K],\\
\lim_{\sigma\downarrow0}\operatorname{TV}(P_F,Q)
   &=1-(1-hu)^K.
\end{aligned}
\]

For the lower limits, use the event that the original output exceeds \(1/2\). The matching upper bound is the probability of a positive count.

Both curves tend to zero as \(\sigma\to\infty\).

Strict convexity of \(x\mapsto x^K\) gives

\[
h[1-(1-u)^K]<1-(1-hu)^K.
\]

Below the smaller limit, both noise infima are positive. The strict TV comparison at either optimum orders them strictly.

Between the two limits, the two-level infimum is zero and the flat infimum is positive.

At and above the larger limit, both infima are zero.

Thus, for \(\delta>0\),

\[
\boxed{\sigma_{\rm two}(\delta)<\sigma_{\rm flat}(\delta)
\iff \delta<1-(1-hu)^K.}
\]

This uses the same infimum convention as local J3.

### Unique crossing

Let \(w_j=\Pr(W=j)\), \(f_j=\Pr(F=j)\), and \(c_j=w_j-f_j\).

Strict convexity gives \(c_0>0\). Also \(c_K>0\).

For \(j\ge1\) and \(u<1\),

\[
\frac{w_j}{f_j}
=h^{1-j}\left(\frac{1-u}{1-hu}\right)^{K-j}.
\]

The ratio of successive terms is

\[
\frac{1-hu}{h(1-u)}>1.
\]

The signs of \(c_j\), ignoring zeros, are therefore positive, negative, positive. For \(u=1\), every interior coefficient is negative.

Write \(L_W,L_F\) for the likelihood ratios in standard Gaussian coordinates.

Their difference is

\[
R(z)=\sum_{j=0}^K c_j e^{-j^2d^2/2}e^{jdz}.
\]

Set \(x=e^{dz}\). This gives a polynomial \(p(x)\) with the same coefficient signs.

There are exactly two positive roots.

Here is a proof that avoids a general polynomial root-counting theorem. The nonzero coefficients of \(p'\) have one sign change, from negative to positive. Divide \(p'\) by the power of \(x\) corresponding to its first positive coefficient. The negative terms have negative powers. Their derivatives are positive. The positive terms have nonnegative powers. The resulting function is strictly increasing on \(x>0\). It starts negative and ends positive.

Consequently \(p\) decreases and then increases. It starts positive and ends positive.

Moreover,

\[
\int R(z)\phi(z)\,dz=0.
\]

Since \(R\) is continuous and nonzero, it must be negative somewhere. This gives exactly two roots \(z_1<z_2\), with signs \(+,-,+\).

Put

\[
t_i=L_W(z_i)=L_F(z_i),\qquad i=1,2.
\]

For \(t>0\), define

\[
D(t)=H_t(P_W\|Q)-H_t(P_F\|Q).
\]

Each likelihood ratio is strictly increasing. Let \(a_C(t)\) be its inverse threshold, with value \(-\infty\) below its lower endpoint.

Differentiating the positive-part integral gives

\[
D'(t)=\Phi(a_W(t))-\Phi(a_F(t)).
\]

There are no atoms in either likelihood-ratio distribution.

For \(t\le f_0\), both divergences equal \(1-t\), so \(D(t)=0\).

The signs of \(R\) now give:

* \(D'<0\) on \((f_0,t_1)\).
* \(D'>0\) on \((t_1,t_2)\).
* \(D'<0\) on \((t_2,\infty)\).

The initial interval includes the region where only \(a_W\) equals \(-\infty\).

Thus \(D(t_1)<0\). Since both divergences tend to zero at infinity, strict decrease after \(t_2\) implies \(D(t_2)>0\).

There is exactly one zero in \((t_1,t_2)\).

The strict TV result gives \(D(1)<0\). Therefore this zero satisfies \(t_*>1\).

With \(\varepsilon_*=\log t_*\),

\[
\boxed{
\begin{aligned}
0\le\varepsilon<\varepsilon_*&\implies\delta_W<\delta_F,\\
\varepsilon=\varepsilon_*&\implies\delta_W=\delta_F,\\
\varepsilon>\varepsilon_*&\implies\delta_W>\delta_F.
\end{aligned}}
\]

There is a minor wording issue in the note's proof. Uniqueness of the zero on the entire domain \(t>0\) would be incorrect. There is an initial interval of equality. The asserted uniqueness on \(t\ge1\) is correct.

### Add direction and the two-sided curve

For every pair,

\[
H_t(Q\|P)=1-t+tH_{1/t}(P\|Q).
\]

Therefore the add-direction difference is \(tD(1/t)\le0\) for \(t\ge1\).

It remains to justify that the remove direction controls the two-sided curve.

A short one-dimensional proof is available. Let \(A\ge0\) be the random standardized shift. Define

\[
F(a)=\mathbb E\Phi(\Phi^{-1}(a)+A).
\]

This is the optimal shifted probability for a test of Gaussian probability \(a\).

Write \(g(x)=\Phi^{-1}(\mathbb E\Phi(x+A))\). Then \(g'(x)\le1\). Indeed, the function \(v\mapsto\phi(\Phi^{-1}(v))\) is concave, so Jensen's inequality gives

\[
\mathbb E\phi(x+A)\le\phi(g(x)).
\]

For an add test of value \(1-a-t(1-F(a))\), consider two cases.

If \(a+F(a)\le1\), the remove test at \(a\) is at least as good. The difference is \((t-1)(1-a-F(a))\).

Otherwise put \(x=\Phi^{-1}(a)\). Then \(-g(x)\le x\). The Lipschitz inequality gives

\[
g(-g(x))\ge -x.
\]

Hence \(F(1-F(a))\ge1-a\). The remove test at \(1-F(a)\) dominates the given add test.

Taking suprema proves the required direction comparison.

The local `remove_dominates_add_sampler` already covers a more general setting.

### Strict Rényi and KL comparison

The two count laws have equal means. The coefficient signs established above imply strict convex order for every strictly convex test function.

To see this, choose two real numbers separating the negative coefficient block from the positive blocks. Draw the affine line through the graph of the convex function at those two numbers.

The function lies below this line inside the interval and above it outside. Multiplying by the respective coefficients and summing gives a nonnegative result. The affine contribution vanishes because the laws have equal mass and mean. Strict convexity gives strict inequality.

Now let

\[
\psi(x)=x^\alpha,\quad \alpha>1,
\]

or \(\psi(x)=x\log x\).

Convexity gives

\[
\mathbb E_Q[\psi(L_W)-\psi(L_F)]
\ge\mathbb E_Q[\psi'(L_F)(L_W-L_F)].
\]

The right side equals

\[
\sum_j c_j G(jd),\qquad
G(v)=\mathbb E[\psi'(L_F(Z+v))].
\]

The logarithm of \(L_F\) is strictly convex. Its second derivative is the variance of the shifts under the exponentially tilted finite distribution. That variance is positive.

For KL, \(\psi'(L_F)=1+\log L_F\) is strictly convex.

For Rényi, \(\psi'(L_F)=\alpha\exp((\alpha-1)\log L_F)\) is strictly convex.

Gaussian integration preserves strict convexity here. All expectations are finite by the finite support of the shifts.

Strict convex order gives \(\sum_jc_jG(jd)>0\).

This proves

\[
D_\alpha(P_W\|Q)>D_\alpha(P_F\|Q)
\]

for every real \(\alpha>1\), and the analogous KL inequality.

The result extends to every positive number of independent repetitions by additivity. It also compares the transcript guarantees obtained from adaptive domination.

The direction restriction matters. For example, as \(\sigma\downarrow0\),

\[
D_\alpha(Q\|P_C)\longrightarrow-\log\Pr(C=0).
\]

The reverse-direction ordering then favors two-level sampling.

The existing Lean theorems `mixMoment_le_of_convexLE` and `mixEntropy_le_of_convexLE` supply the weak inequalities. The strict tangent argument supplies the missing strictness.

### Independent integration

I integrated the positive part of the difference of the Gaussian mixture densities directly. I used adaptive quadrature. I located crossings by scalar root finding.

| \(K,h,u,\sigma\) | TV two | TV flat | \(\varepsilon_*\) | \(\delta_*\) |
|---|---:|---:|---:|---:|
| \(10,.1,.1,1\) | .03272498 | .03766639 | .06554888 | .02341627 |
| \(20,.1,.05,2\) | .01864624 | .01963308 | .01472131 | .01458840 |
| \(10,.1,.1,.4\) | .05465026 | .07587134 | 1.21203721 | .03487428 |
| \(2,.5,1,1\) | .34134475 | .35328362 | .14918828 | .31852494 |

At \(\varepsilon=1\), the first row gives .00557785 against .000555242.

At the same \(\varepsilon\), the third row gives .03639074 against .03878607.

The crossing position depends materially on the noise.

### Prior art

[2407.07737v1](https://arxiv.org/pdf/2407.07737) gives the ELS and ULS accountants, Conjecture 1 and the integer-order Rényi comparison in Lemma 1.

Its ULS comparison corresponds to the \(u=1\) boundary after rescaling the user contribution.

[2403.04867v3, Theorem 3.8](https://arxiv.org/pdf/2403.04867) gives the general tight Gaussian group-mixture formula. Appendix N.5 gives asymptotic RDP bounds.

[2408.09943, Theorem 4.1](https://arxiv.org/pdf/2408.09943) gives an RDP bound involving the binomial average of the conditional Gaussian moments.

[2502.02410v3, §4.5](https://arxiv.org/html/2502.02410v3) explicitly identifies the analytical trade-off between the two sampling levels. Its setting uses structured subsequence sampling.

I found no external statement of the strict TV comparison for arbitrary \(u\), its exact noise interval, or the unique crossing for the two mixtures.

The strict TV extension and Rényi comparison are short consequences of the local results. The crossing proof is the most distinct contribution in A1.

## A2. Patient privacy

### Exact experiment

Fix a target patient with gradient \(v\), \(\|v\|\le1\).

Let \(S\) denote the sum of the independently sampled co-patient gradients conditional on hospital participation.

Write \(B\sim\operatorname{Ber}(h)\), \(b\sim\operatorname{Ber}(u)\).

The two outputs are

\[
X=B(S+bv)+\sigma Z,\qquad
Y=BS+\sigma Z.
\]

Other hospitals can be conditioned on and subtracted, as in A1.

The hospital exists on both sides of this adjacency. Its indicator has the same distribution under both inputs.

For a sampling rate \(r>0\), define

\[
P_r=(1-r)Q+rN(1,\sigma^2).
\]

Let

\[
G(s)=H_s(N(1,\sigma^2)\|Q).
\]

Then

\[
\delta_r(\varepsilon)
=rG\left(1+\frac{e^\varepsilon-1}{r}\right).
\]

This is an exact density identity. The remove direction is the larger direction by the preceding argument.

### Finite-size bounds

Setting all co-patient gradients to zero gives

\[
\delta_{\rm two}(\varepsilon;K)\ge\delta_{hu}(\varepsilon).
\]

For the upper bound, augment the output with \(B\) and the sampled co-patient subset.

When \(B=0\), the two conditional distributions coincide.

When \(B=1\), subtract \(S\). The remaining experiment is precisely the rate-\(u\) single-patient experiment, with shift norm at most one.

Hockey-stick divergence of a joint experiment with a common discrete auxiliary law is the average of its conditional divergences. Dropping the auxiliary information cannot increase divergence.

Consequently,

\[
\boxed{\delta_{hu}(\varepsilon)
\le\delta_{\rm two}(\varepsilon;K)
\le h\delta_u(\varepsilon).}
\]

This proves the upper bound in both directions.

At zero privacy level,

\[
\delta_r(0)=r[2\Phi(1/(2\sigma))-1].
\]

The two bounds agree. Therefore

\[
\boxed{\delta_{\rm two}(0;K)
=hu[2\Phi(1/(2\sigma))-1].}
\]

This is a statement about the supremum over allowed gradients. Particular co-patient configurations can have smaller TV.

### Exact supremum over hospital sizes

The orthogonal construction in the note is valid. There is also a scalar construction. It avoids any dimensional restriction.

Take \(n=K-1\) co-patients. Set every co-patient gradient equal to \(n^{-3/4}\), and the target gradient equal to one.

Conditional on participation,

\[
S_n=n^{-3/4}J_n,\qquad J_n\sim\operatorname{Bin}(n,u).
\]

Put \(m_n=un^{1/4}\). Then

\[
m_n\to\infty,\qquad
\mathbb E|S_n-m_n|
\le\sqrt{u(1-u)}\,n^{-1/4}\to0.
\]

A pair of equal-variance Gaussians with means differing by \(a\) has TV at most \(|a|/(\sigma\sqrt{2\pi})\).

Therefore replacing \(S_n\) by \(m_n\) changes each output law by TV tending to zero.

For the resulting ideal experiment, define a deterministic decoder

\[
D_n(x)=
\begin{cases}
(0,x),&x\le m_n/2,\\
(1,x-m_n),&x>m_n/2.
\end{cases}
\]

Under either input, the probability that the decoder recovers the wrong indicator tends to zero. This follows from Gaussian tail convergence.

On correct decoding, its output is exactly the corresponding released-indicator experiment,

\[
(B,Bb+\sigma Z),\qquad(B,\sigma Z).
\]

Thus the decoded laws converge in TV to the released-indicator pair.

For fixed \(t\),

\[
|H_t(P\|Q)-H_t(P'\|Q')|
\le\operatorname{TV}(P,P')+t\operatorname{TV}(Q,Q').
\]

Apply this inequality and data processing to the decoder. Together with the upper bound, it gives

\[
\boxed{\sup_{K\ge1}\delta_{\rm two}(\varepsilon;K)
=h\delta_u(\varepsilon).}
\]

The argument works for either directional divergence separately.

It also works for every fixed number of steps. The probability of any decoding error is bounded by the sum of the individual error probabilities.

### Strict comparison for positive privacy levels

The Gaussian likelihood ratio has positive probability above every finite threshold. Therefore \(G\) is strictly decreasing.

For \(0<h<1\), \(u>0\), \(\varepsilon>0\),

\[
1+\frac{e^\varepsilon-1}{hu}
>
1+\frac{e^\varepsilon-1}{u}.
\]

Multiplication by \(hu\) gives

\[
\boxed{\delta_{hu}(\varepsilon)<h\delta_u(\varepsilon).}
\]

The finite-hospital supremum also exceeds the flat curve whenever \(K\ge2\).

To prove this, retain one co-patient with scalar gradient \(c\ge0\). Set all remaining co-patient gradients to zero. Use the flat optimal threshold \(z\), in original output units.

Differentiate the remove-direction test gain at \(c=0\). The derivative is

\[
\frac{hu}{\sigma}
\left[
u\phi((z-1)/\sigma)
+(1-u-e^\varepsilon)\phi(z/\sigma)
\right].
\]

The flat optimality equation gives

\[
\frac{\phi((z-1)/\sigma)}{\phi(z/\sigma)}
=1+\frac{e^\varepsilon-1}{hu}.
\]

Substitution makes the derivative

\[
\frac{u(1-h)(e^\varepsilon-1)}{\sigma}\phi(z/\sigma)>0.
\]

A sufficiently small positive co-patient gradient therefore improves that test.

This establishes the precise strict finite-size statement suggested in the note.

### Rényi bound and asymptotic factor

The released-indicator experiment has moment

\[
M_\alpha^{\rm vis}=1-h+hM_\alpha(u).
\]

This follows by conditioning on \(B\).

[2401.16251v3, Lemma 2](https://arxiv.org/html/2401.16251v3) already proves this type of inequality, including composition over local steps.

Write

\[
V=e^{1/\sigma^2}-1.
\]

The released-indicator likelihood ratio under the reference distribution is

\[
1+uB\left(e^{Z/\sigma-1/(2\sigma^2)}-1\right).
\]

Its centered second moment is \(hu^2V\). Its absolute third centered moment is \(O(hu^3)\).

The triangular-array argument in A4 therefore gives GDP parameter

\[
u\sqrt{ThV}
\]

in the small-rate regime. Flat sampling gives \(hu\sqrt{TV}\).

Their ratio is \(1/\sqrt h\).

This comparison concerns the released-indicator bound and the supremum over hospital sizes. A fixed finite hospital need not attain it.

### Independent integration

I integrated the joint two-dimensional density by conditioning on the coordinate parallel to the co-patient gradient. The remaining positive-part integral is a one-dimensional Gaussian tail expression.

For \(h=u=.1,\sigma=1\):

| \(K\) | Orthogonal, \(\varepsilon=.1\) | Orthogonal, \(\varepsilon=.5\) |
|---:|---:|---:|
| 1 | .0000729004 | .000000221452 |
| 21 | .000789222 | .0000643099 |
| 30 | .001109444 | .000103333 |
| 41 | .001390332 | .000140020 |
| 81 | .001782375 | .000194059 |
| 201 | .001847127 | .000203244 |
| Supremum | .001847193 | .000203254 |

Every tested hospital size gave .00382924923 at zero.

### Prior art

The closest source is [2205.01556, §§3 to 5](https://arxiv.org/pdf/2205.01556).

It has the same independent client and record sampling, per-record clipping, Gaussian-noised sum and hidden client identities. It uses deterministic batch normalization.

Its Theorem 5.2 gives the released-client upper bound in different notation. Section 5.2 explicitly discusses convergence to this bound as the client's dataset grows. Section 5.4 compares fixed products of the two sampling probabilities.

The paper's proof of its stronger finite-size bound has a separate problem, established in A3. The released-client formula survives by the direct conditional proof above.

[2007.12674v2, §5](https://arxiv.org/pdf/2007.12674) establishes the cluster-identification effect in the pure-DP survey setting. It discusses multi-stage sampling within clusters.

[2408.07006, §3](https://arxiv.org/pdf/2408.07006) also explains why useful amplification in many survey designs comes mainly from the final individual-selection stage.

I found the qualitative large-hospital conclusion already stated. I found no complete proof of this exact Gaussian supremum, or the strict finite-\(K\) comparison above.

## A3. Random co-patients and Theorem 4.1 of 2205.01556

**The note identifies a counterexample to a published mathematical bound.** The relevant step is Equation (27) in Appendix A.1 of [2205.01556v1](https://arxiv.org/pdf/2205.01556).

The paper couples the common sampling randomness. It obtains norm bounds on the Gaussian mixture centers. It then substitutes aligned scalar shifts into both mixtures and asserts an upper bound.

Diagonal covariance and separate norm bounds do not justify that substitution. The randomness of the co-patient count is shared across the comparison.

### Independent numerical results

Take \(K=30,h=u=.1,\sigma=1,\varepsilon=.1\).

| Configuration | Remove divergence |
|---|---:|
| Aligned, unit co-patient gradients | .0001610072 |
| Aligned, optimized common magnitude near .38198 | .0009591423 |
| \(75^\circ\), unit co-patient gradients | .0012369286 |
| \(90^\circ\), unit co-patient gradients | .0011094438 |

The note's grid maximum at .375 is consistent with the continuous numerical optimum.

### Certified counterexample to the 2022 theorem

A one-dimensional construction suffices.

Use its notation \(p=q=.1\), \(d=29\), \(C=\sigma=1\). Set all other-client gradients to zero.

Let

\[
w_j=\binom{29}{j}.1^j.9^{29-j},\qquad t=e^{.1}.
\]

Choose

\[
\varepsilon'=\log(1+100(t-1)).
\]

This is approximately \(2.44383217614\). It gives precisely \(\varepsilon=.1\) under Equation (5).

Substitution into the theorem's expression gives the aligned positive-part integral

\[
\int\left[
.01\sum_j w_j\phi(x-j-1)
-.1(t-.9)\sum_jw_j\phi(x-j)
-.9(t-1)\phi(x)
\right]_+dx.
\]

I independently evaluated Equations (6) and (7). The threshold is approximately \(6.3439693873\). The resulting claimed \(\delta\) is .00016100720174.

A rigorous upper bound needs no Gaussian quadrature.

Drop the last negative term. Use \(t>1.105\). Combine equal Gaussian means and use subadditivity of positive parts:

\[
\delta_{\rm paper}
\le\sum_{j=0}^{30}
[.01w_{j-1}-.0205w_j]_+
<.000279,
\]

where \(w_{-1}=w_{30}=0\).

The finite sum consists entirely of rational numbers. I evaluated it exactly. Its value is approximately .00027823322801.

Now choose all 29 co-patient gradients equal to \(3/8\). The target gradient equals one. These gradients satisfy every clipping assumption.

Use the event \(X>3\). Its hockey-stick gain is

\[
\begin{aligned}
&.01\sum_jw_j\Phi(3j/8-2)\\
&\quad-.1(t-.9)\sum_jw_j\Phi(3j/8-3)
-.9(t-1)\Phi(-3).
\end{aligned}
\]

Using \(t<1.1052\), I certified this quantity above .00094768 by rational arithmetic.

Thus

\[
\boxed{\delta_{\rm actual}>.00094768>.000279>\delta_{\rm paper}.}
\]

The mechanism can be instantiated by a scalar linear loss producing the specified gradients. One training step and a fixed nonzero learning rate preserve the distinguishing event after rescaling.

This refutes Theorem 4.1 as stated. It leaves Theorem 5.2 valid.

### Certified angular counterexample

The stronger comparison against every common collinear magnitude can also be certified.

Let the first coordinate point along the co-patient direction. At \(75^\circ\), the target has components

\[
a=\cos75^\circ>.258,\qquad b=\sin75^\circ>.965.
\]

Use the rectangle

\[
X>2.2,\qquad Y>1.3.
\]

Write \(S(x)=\sum_jw_j\Phi(j-x)\).

Its gain is bounded below by

\[
.01S(2.2-.258)\Phi(.965-1.3)
-\left[.02052S(2.2)+.09468\Phi(-2.2)\right]\Phi(-1.3).
\]

My rational calculation gives a lower bound of .00113064070.

For the Gaussian CDF certificates, I used symmetry and

\[
\Phi(z)=\frac12+
\frac1{\sqrt{2\pi}}
\sum_{i=0}^\infty
\frac{(-1)^iz^{2i+1}}{2^ii!(2i+1)}.
\]

For \(0\le z\le5\), partial sums through indices 80 and 81 bound the integral on opposite sides. The remaining alternating terms decrease. I used rational bounds .398942 and .398943 for the normalizing constant. Beyond 5, the elementary Gaussian tail bound gives \(\Phi(z)>.999999\).

For a common collinear magnitude \(c\in[-1,1]\), define

\[
f_c(x)=
.01\sum_jw_j\phi(x-cj-1)
-.0205\sum_jw_j\phi(x-cj)
-.0945\phi(x).
\]

The true remove divergence is at most \(\int[f_c]_+\).

Here are the details of the uniform upper certificate.

1. Truncate both sums at \(j=11\). The discarded positive contribution is below \(1.01\cdot10^{-7}\).
2. Restrict the integral to \([-18,19]\). The omitted positive Gaussian tails contribute less than \(2\cdot10^{-11}\).
3. Use a grid of spacing \(1/50\) for both \(c\) and \(x\).
4. Bound each exponential \(e^{-y}\) between \((1-y/2^{30})^{2^{30}}\) and \((1+y/2^{30})^{-2^{30}}\). Repeated squaring with outward integer rounding at scale \(10^{24}\) gives certified endpoint values.
5. Use .4 as an upper bound for the common Gaussian normalizer.

The largest resulting grid integral upper bound was .000963081075.

For interpolation in \(x\), the integrated error of linear interpolation is at most

\[
\frac{\Delta x^2}{8}\int|f_c''(x)|\,dx.
\]

This follows by integrating the Green function for linear interpolation on each cell. The positive-part function is convex and 1-Lipschitz.

Since \(\|\phi''\|_1\le2\), this contributes at most

\[
\frac{.02^2}{8}\,2(.01+.0205+.0945)=.0000125.
\]

For interpolation in \(c\), use the same argument with values in \(L^1\). The upper bound is

\[
\frac{.02^2}{8}\,2(.0305)\mathbb E[J^2].
\]

Here \(\mathbb E[J^2]=11.02\), so this contributes less than .00003362.

The remove divergence for every common collinear magnitude is therefore below .001010.

For the reverse direction, drop the negative terms directly to obtain

\[
H_t(Y\|X)\le h[1-t(1-u)]_+<.00055.
\]

Hence

\[
\boxed{
\sup_{-1\le c\le1}\delta_{\rm collinear}(c)
<.001010<.00113064
\le\delta_{75^\circ}.
}
\]

This establishes the angular counterexample with an explicit numerical certificate.

The claim concerns a common co-patient gradient. The exact supremum over arbitrary individual co-patient vectors remains unresolved.

### Prior art

I found no earlier counterexample to Equation (27). The 2022 paper's own upper bound makes this result more consequential than indicated by the note.

The direct scalar refutation has a much shorter formal proof than the uniform angular certificate.

## A4. Small-rate hospital limit

The flat hospital claim is correct for fixed \(K\) and fixed \(\sigma>0\).

Let

\[
Y_j=\exp(jZ/\sigma-j^2/(2\sigma^2)),
\qquad Z\sim N(0,1).
\]

The likelihood ratio under the reference Gaussian is

\[
L_q=\sum_{j=0}^K b_j(q)Y_j=1+X_q.
\]

Since the binomial coefficients are polynomials in \(q\), for every fixed finite \(p\),

\[
X_q=Kq(Y_1-1)+O_{L^p}(q^2).
\]

Each \(Y_j\) has moments of every finite order. The implied constants may depend on \(K,\sigma,p\).

Thus

\[
\mathbb E X_q=0,
\quad
\mathbb E X_q^2=K^2q^2V+O(q^3),
\quad
\mathbb E|X_q|^3=O(q^3),
\]

with \(V=e^{1/\sigma^2}-1\).

Let \(Tq^2V\to\mu^2\).

### Complete triangular-array argument

For small \(q\),

\[
L_q\ge(1-q)^K\ge1/2.
\]

Taylor's theorem therefore gives

\[
\log(1+X_q)=X_q-X_q^2/2+R_q,
\qquad |R_q|\le C|X_q|^3.
\]

For \(T\) independent copies, the sum of remainders tends to zero in \(L^1\), since \(Tq^3\to0\).

Also,

\[
\mathbb E\sum_{i=1}^T X_{q,i}^2
\to K^2\mu^2,
\]

and its variance is bounded by \(T\mathbb E X_q^4=O(Tq^4)\to0\).

For the linear sum, the Lyapunov third-moment condition holds because

\[
\sum_{i=1}^T\mathbb E|X_{q,i}|^3=O(Tq^3)\to0.
\]

For \(\mu>0\), its total variance tends to \(K^2\mu^2>0\). Hence the central limit theorem applies. For \(\mu=0\), convergence to zero follows from the second moment.

Therefore the total log likelihood under the reference law converges to

\[
N(-K^2\mu^2/2,K^2\mu^2).
\]

For fixed \(t>0\), use the bounded continuous functions

\[
H_t(P\|Q)=1-\mathbb E_Q\min(e^L,t),
\]

\[
H_t(Q\|P)=\mathbb E_Q(1-te^L)_+,
\]

where \(L\) denotes the total log likelihood.

Both directional curves converge to the corresponding Gaussian-shift curves. In particular,

\[
\boxed{
\delta(\varepsilon)\to
\Phi\left(\frac{K\mu}{2}-\frac{\varepsilon}{K\mu}\right)
-e^\varepsilon
\Phi\left(-\frac{K\mu}{2}-\frac{\varepsilon}{K\mu}\right).
}
\]

For \(K=1\), the limit is \(\mu\)-GDP.

Convergence also holds for the trade-off curves. At each interior test size, likelihood-ratio thresholds converge because the limiting log likelihood has a continuous strictly increasing distribution. The identical argument under the tilted law follows from the bounded truncated likelihood integrals. Continuity of the limiting trade-off curve upgrades pointwise convergence to uniform convergence by monotonicity and a finite partition.

The symmetric trade-off guarantees converge uniformly as well. Taking the lower convex envelope preserves uniform error bounds when the limit is convex.

The group conversion is a finite iteration of the map \(1-f\). Uniform convergence and uniform continuity of the limit preserve this iteration. By [Gaussian Differential Privacy, Theorem 2.14](https://arxiv.org/pdf/1905.02383), its limiting result is exactly \(K\mu\)-GDP.

This closes the convergence gap in the note.

The released-indicator patient calculation in A2 follows by replacing \(X_q\) with \(uB(Y_1-1)\). The third- and fourth-moment estimates become \(O(hu^3)\) and \(O(hu^4)\).

### Scope and prior art

[1911.11607, §3](https://arxiv.org/pdf/1911.11607) already gives the Poisson-sampled Gaussian limit for one record. The group extension follows by the first-order binomial expansion above.

The equal-\(\varepsilon\) TV upper bound in the note also follows directly:

\[
V(q)\le\mathbb E A(J/\sigma)
<KqA(1/\sigma),
\]

where \(A(x)=2\Phi(x/2)-1\). Strictness follows from strict concavity on positive arguments and positive probability of \(J\ge2\).

The two stated asymptotic ratios follow from the derivative of \(A\) at zero and the probability of a nonzero count.

The GDP limit concerns fixed \(K\). It gives no finite-\(q\) upper bound.

## A5. Integral contribution selection

The optimization claim is correct.

Construct a network with a source, one vertex per patient, one vertex per hospital, and a sink.

* The source-to-patient capacities are \(k_p\).
* Every record gives a patient-to-hospital edge of capacity one.
* The hospital-to-sink capacities are \(k_h\).

Parallel record edges are permitted.

Every feasible fractional weighting gives a feasible flow of the same value. Every feasible flow induces a feasible fractional weighting.

The integral-flow theorem produces an integral optimal flow for integral capacities. Each record edge therefore has value zero or one.

This is the standard bipartite matching reduction with vertex capacities. See [CMU algorithms notes, §§12.2 and 12.3, 2025](https://www.cs.cmu.edu/~15451-s25/notes.pdf).

For the \(2\times2\) grid, summing the constraints gives the upper bound

\[
\min(4,2k_p,2k_h).
\]

Assigning every edge weight \(\min(1,k_p/2,k_h/2)\) attains it.

The triangle example has fractional optimum \(3/2\) and integral optimum one. Three owner types with capacity one contain three-dimensional matching.

[2503.03622](https://arxiv.org/pdf/2503.03622) studies contribution bounding on shared-owner hypergraphs. [2507.23432](https://arxiv.org/pdf/2507.23432) expressly formulates the general problem as capacitated hypergraph matching.

There is an important qualification on the DP interpretation. The sensitivity \(k_p\) or \(k_h\) follows for fixed weights or an appropriate stable selection rule. An optimizer recomputed after a unit is removed can change the selected records of other units.

For example, two patients can compete for a hospital of capacity one. Removing the selected patient can cause the other patient to be selected. Opposite unit gradients then change the sum by two.

Thus the combinatorial theorem is fully proved. The unconditional sensitivity claim for arbitrary data-dependent optimization is false.

## A6. Training and the audit

The note makes no impossibility claim here.

Its full-participation Gaussian mechanism has unbounded privacy loss for every nonzero sensitivity. Consequently the pure-DP audit assumptions do not directly apply.

## Theorem 2 of 2509.25906

**There is a real proof gap. The theorem also admits explicit counterexamples.**

The newest version is [v2, 29 May 2026](https://arxiv.org/html/2509.25906v2). I checked [v1](https://arxiv.org/html/2509.25906v1) separately.

### The proof gap

Definition 2 protects neighbouring datasets differing in one sample.

In v2, Definition 1 also explicitly uses sample-level neighbouring local datasets.

Appendix A introduces a comparison in which client \(i\) contributes no update. Equation (A.1) compares the original aggregate with this client-absent experiment.

Appendix B, Equation (B.4), applies local sample-level privacy to compare an aggregate containing the client with an aggregate lacking it.

Local sample-level privacy supplies no such inequality. Removing the client also changes the aggregate denominator and the Gaussian noise variance.

There is another problem in Equation (B.2). Conditioning on the participating set excluding \(i\) cannot generally be dropped from the probability of that set. Conditioning on the total participation count being near its mean can also create dependence.

Theorem 1 additionally assumes \(\epsilon_\ell\le1\). Theorem 2 does not restate that restriction.

Both counterexamples below use \(\epsilon_\ell=.5\).

### Counterexample for v2, with one public coordinate

Use two clients, each with four records. Take one local SGD step and batch size one, without replacement. Thus \(q_1=q_2=.25\).

Let \(p_1=p_2=.001\). Initialize the public coordinate at zero.

All records produce update zero except one record of client 1. That record produces \(+1/2\) on one dataset and \(-1/2\) on its replacement neighbour.

These updates arise from linear losses. A private coordinate can remain fixed. Use clipping threshold \(1/2\).

The base sensitivity is one. Set

\[
\epsilon_\ell=.5,\quad\delta_\ell=10^{-6},\quad
s=\sqrt{8\log(1250000)}=10.59760505\ldots.
\]

This is the paper's Gaussian calibration. Each local mechanism satisfies the required LDP guarantee.

Version 2 averages the participating updates. An empty round retains the previous model.

Take \(\beta=.75\). The expected participant count is .002. The bad-count event in Equation (18) occurs exactly when both clients participate. Thus \(\delta'=10^{-6}\).

The theorem gives

\[
e^{\epsilon_c}\le
1+\frac{.001}{1-10^{-6}}(e^{.25}-1)
=1.00028402570\ldots,
\]

\[
\delta_c=1.00025000025\cdot10^{-6}.
\]

Observe only whether the released public coordinate is strictly positive.

Let \(p=.001,q=.25\). The difference in event probabilities is

\[
D=pq\left[
(1-p)(2\Phi(1/(2s))-1)
+p(2\Phi(1/(2\sqrt2s))-1)
\right].
\]

The empty round contributes zero to the event. All unchanged nonempty cases contribute probability \(1/2\).

By symmetry,

\[
P=\frac{p(2-p)+D}{2},\qquad
Q=\frac{p(2-p)-D}{2}.
\]

My calculation gives

\[
P=.00100420244891,\qquad Q=.00099479755109.
\]

At the theorem's claimed upper level,

\[
P-e^{\epsilon_c}Q
=.00000912234975
>\delta_c.
\]

A coarse analytic certificate suffices. Since \(s<11\) and \(\phi(x)>.39\) on \([0,.05]\), the first summand alone gives \(D>8.8\cdot10^{-6}\). The multiplicative correction costs less than \(3\cdot10^{-7}\).

The violation follows with room to spare.

The adversary uses only the final aggregate. It does not require the participant count or the client identities.

### Counterexample covering v1 and v2

The versions use different empty-round and aggregation rules. The following example avoids empty rounds entirely.

Take \(N=2\), \(p_1=.001,p_2=1\), \(q_1=1,q_2=.001\).

These rates arise with one local step, batch size one, and dataset sizes one and 1000. Use sampling without replacement.

Use 1025 public coordinates. Client 1 has noiseless update \(+e_1/2\) or \(-e_1/2\), depending on the changed record. Client 2's actual update is zero.

Use the same sensitivity, clipping and Gaussian calibration as above. The record domain allows updates of norm at most \(1/2\) for either client.

Since client 2 always participates, the correction factor \(\nu\) in v1 equals one. Both versions release the participating-client average.

Take \(\beta=3\). The v1 Hoeffding bound is \(2e^{-36}<5\cdot10^{-16}\). In v2 the actual bad-count probability is zero. Both theorem bounds are covered by

\[
e^{\epsilon_c}<1.001719,\qquad
\delta_c<1.001\cdot10^{-9}.
\]

Consider the event

\[
X_1>0,\qquad
\sum_{j=2}^{1025}X_j^2<.75(1024)s^2.
\]

When client 1 is absent, the probability of the second condition is

\[
a=\Pr(\chi^2_{1024}<768).
\]

When present, it is

\[
b=\Pr(\chi^2_{1024}<1536).
\]

This uses the fact that averaging two independent Gaussian vectors divides the coordinate variance by two.

The two event probabilities are

\[
P=(1-p)a/2+pb\Phi(1/(2\sqrt2s)),
\]

\[
Q=(1-p)a/2+pb\Phi(-1/(2\sqrt2s)).
\]

I obtained

\[
P=.00051330704070,\quad Q=.00048669324725.
\]

Their hockey-stick gain is approximately \(2.57775\cdot10^{-5}\).

For a proof without special-function numerics, the standard chi-square Chernoff bounds give

\[
a\le(.75e^{.25})^{512}<10^{-8},\qquad
1-b\le(1.5e^{-.5})^{512}<10^{-20}.
\]

Together with \(s<11\), these imply \(P-Q>2.4\cdot10^{-5}\). The multiplier penalty is below \(1.73\cdot10^{-6}\).

This refutes the stated bound in both versions.

I found no prior published counterexample in the searches performed.

## B1. DP-SPD

**Verdict: THEOREM FALSE AS STATED.**

### Exact statement and assumptions

The [arXiv submission history](https://arxiv.org/abs/2611.25669) lists v1, dated 19 November 2026. I checked the history directly.

I read Definitions 3.2 to 3.4, Algorithm 1, §4.2, Theorems 4.1, 4.2 and 4.4, Remark 4.3, and Appendices A, B and C of [2611.25669v1](https://arxiv.org/html/2611.25669v1).

The relevant assumptions are:

* The local randomizer satisfies metric privacy.
* The suffix pair has distance \(c=\|\boldsymbol s-\boldsymbol s'\|\).
* The privatized prefix is fixed in the suffix analysis.
* Dummies are generated from that prefix independently of the real suffix.
* The dummy distribution is common to the neighbouring inputs.
* Candidate perturbations are independent.
* The shuffle is uniform.
* The embedding-access deployment sends noisy embeddings to the server.

The theorem imposes no upper bound on \(c\), the metric diameter, or the dummy distances. It imposes no lower bound on \(k\).

The continuation model is an input to the algorithm. The theorem does not specify a likelihood or proximity requirement for its outputs.

The example with a deterministic continuation token at 20 satisfies these assumptions. A one-token suffix with a one-dimensional embedding is sufficient. The embedding vocabulary can contain the three values \(0,5,20\).

The explicit Laplace density satisfies metric privacy by the triangle inequality.

The proof's output guarantee is the approximate-DP hockey-stick inequality. I use that interpretation.

### Failure in the proof

The actual premise of [the clones paper, Lemma 3.3](https://arxiv.org/pdf/2012.12803) requires a common mixture component. In the present setting, each dummy law must dominate

\[
\frac p2\bigl(R(s)+R(s')\bigr).
\]

Pairwise metric privacy between the two real inputs establishes their randomized-response decomposition. It provides no universal lower bound \(p=e^{-\epsilon}\) for the dummy laws.

For example, near zero in the proposed instance, the density ratio of a dummy to the real input at zero is approximately \(e^{-20}\).

The proof also invokes Lemma A.1, which requires

\[
p(k+1)\ge16\log(2/\delta).
\]

The appendix states this condition. The theorem omits it.

The counterexample satisfies the condition with the paper's chosen \(p=e^{-1}\).

A sufficient distance-dependent clone probability would be \(e^{-\epsilon R_{\max}}\) if every dummy is within \(R_{\max}\) of both real inputs. This follows immediately by averaging the two metric-privacy lower bounds.

### Independent numerical certificate

Use

\[
\epsilon=1,\quad c=5,\quad k=9999,\quad R=20,\quad\delta=10^{-5}.
\]

At the published level, write \(M=e^{c\epsilon''}\). Then

\[
M=1+\frac{e^5-1}{e^5+1}
\left(8\sqrt{\frac{e\log400000}{10000}}+
\frac{8e}{10000}\right).
\]

I evaluated the expressions at 75 decimal digits.

| Quantity | Value |
|---|---:|
| Required \(k+1\) under the proof's condition | 530.872727507131 |
| Actual \(k+1\) | 10000 |
| \(c\epsilon''\) | .384936810487803 |
| \(M\) | 1.469521460163015 |
| \(P(A)\) | .954646175431471 |
| \(Q(A)\) | .037246155432806 |
| \(P(A)-MQ(A)\) | **.899912150714395** |

The event \(A\) is that some reported suffix embedding is below \(2.4\). It is invariant under shuffling.

Write \(x=2.4\) and

\[
U=(1-e^{x-20}/2)^{9999}.
\]

Independence gives exactly

\[
P(A)=1-\tfrac12e^{-x}U,
\]

\[
Q(A)=1-(1-\tfrac12e^{x-5})U.
\]

These formulas establish the advertised violation.

Even rough inequalities suffice. We have \(M<1.5\), \(P(A)>.95\), and \(Q(A)<.038\). The gain exceeds .893.

The theorem requires it to be at most .00001.

### Quantitative lower bound

Let \(R\ge c>0\), local Laplace parameter \(\epsilon>0\), and comparison level \(t\ge0\). Define

\[
a=e^{-\epsilon c}+ke^{-\epsilon R}.
\]

For \(0\le x\le c\), let \(A_x\) be the event that some report is below \(x\).

Under the first input,

\[
P(A_x)\ge1-\tfrac12e^{-\epsilon x}.
\]

Under the second input, a union bound gives

\[
Q(A_x)\le\tfrac12ae^{\epsilon x}.
\]

Therefore

\[
H_{e^t}(P\|Q)\ge
1-\tfrac12e^{-\epsilon x}
-\tfrac12e^tae^{\epsilon x}.
\]

Choose

\[
x=-\frac{\log(e^ta)}{2\epsilon}.
\]

The condition \(e^{-2\epsilon c}\le e^ta\le1\) places \(x\) in \([0,c]\). It follows that

\[
\boxed{
H_{e^t}(P\|Q)\ge
1-\sqrt{e^t(e^{-\epsilon c}+ke^{-\epsilon R})}.
}
\]

In the numerical instance, this lower bound is **.900341363753580**. It is slightly stronger than the fixed-threshold certificate.

For fixed \(k\), taking \(R\to\infty\) gives the lower limit \(1-e^{(t-\epsilon c)/2}\) when \(0\le t\le\epsilon c\).

Adding independent dummy reports and shuffling is a randomized post-processing of the real report. The original Laplace hockey-stick divergence, evaluated at the optimal threshold \((c-t/\epsilon)/2\), gives the matching upper bound.

Thus the limit is exact.

The bound also gives a necessary dummy count for a target \((t,\delta)\):

\[
k\ge e^{\epsilon R}
\left[(1-\delta)^2e^{-t}-e^{-\epsilon c}\right]
\]

whenever the bracket is positive.

The exponential dependence is meaningful for fixed privacy targets. The note's assertion about the best placement of dummies is unproved. A calculation with all dummies at \(s'\) establishes that particular placement only.

### Prior art

The most important prior source is [Enhancing Metric Privacy With a Shuffler, PoPETs 2025, §4.1](https://crysp.petsymposium.org/popets/2025/popets-2025-0081.pdf).

It explicitly describes the failure of directly shuffling geometric-noise reports. Its example has one very distant input and all other inputs at zero. The outlying report remains identifiable. The paper develops unary encoding and truncation to address this problem.

This establishes the qualitative failure mechanism before DP-SPD.

[2304.05007v5, §4.3](https://arxiv.org/pdf/2304.05007) incorporates the maximum distance to the two protected inputs through its variation-ratio parameter \(q=e^{d_{\max}}\). It also gives the one-dimensional Laplace TV parameter.

Its §5, especially Theorem 5.1, develops lower bounds by counting distinguishing output symbols and choosing the other users' inputs adversarially. The theorem is stated for finite output domains. Thresholding the Laplace reports gives such a domain.

I found no printed instance of the specific square-root formula. The distinguishing-event technique and the distant-input obstruction have clear precedents.

The claim of a new qualitative phenomenon has high collision risk. The exact defect in DP-SPD Theorem 4.2 and the explicit numerical refutation have lower risk.

## B2. DP-Diffuse

I checked [2612.33609v1, §V](https://arxiv.org/html/2612.33609v1), including both per-step propositions, the envelope in Theorem 2 and the relevant appendix arguments.

The RDP certificate is valid under the declared document-to-redaction adjacency and the specified history dependence.

The improved constants are correct.

### Exact sensitivity for every order

Define

\[
F(a,b)=a^\alpha b^{1-\alpha}
+(1-a)^\alpha(1-b)^{1-\alpha}.
\]

Each summand is a perspective of a convex power function. Thus \(F\) is jointly convex.

Assume \(a\ge b\), and write \(D=a-b\). Then

\[
\begin{aligned}
\max(F(a,b),F(b,a))
&\ge\frac{F(a,b)+F(1-b,1-a)}2\\
&\ge F((1+D)/2,(1-D)/2).
\end{aligned}
\]

The symmetric pair attains equality. Boundary probabilities follow by continuity or infinite divergence.

Its divergence increases strictly with \(D\in[0,1)\). For example, write \(D=\tanh z\). The corresponding moment is

\[
\frac{\cosh((2\alpha-1)z)}{\cosh z},
\]

whose logarithmic derivative is strictly positive for \(z>0\).

This gives a unique root for every positive finite budget.

At \(\alpha=8,\beta=.01\), I obtained

\[
\Delta_{8,.01}=.0773739488243.
\]

The paper's general upper bound is .2.

This follows easily from the classical extremal result for symmetric \(f\)-divergences in [1502.06428, Theorem 1](https://arxiv.org/pdf/1502.06428). Apply it to the symmetrized Rényi moment, and bound the maximum by the symmetric average from below.

### Exact bounded-range constant

Let the likelihood ratio take values in \([s,s/A]\), with

\[
A=e^{-r},\qquad B=e^{(\alpha-1)r}.
\]

Its expectation under the reference law is one. Therefore \(A\le s\le1\).

The chord inequality for \(x^\alpha\) gives

\[
\mathbb E L^\alpha\le
s^{\alpha-1}
\frac{(B-A)-s(B-1)}{1-A}.
\]

Equality holds for a suitable two-point law on the endpoints.

Differentiating gives the maximizer

\[
s_*=\frac{(\alpha-1)(B-A)}{\alpha(B-1)}.
\]

It lies in \([A,1]\). This also follows from the fact that both endpoint values of the objective equal one and interior values exceed one.

Substitution gives exactly the note's formula,

\[
\log\frac{(\alpha-1)(B-A)}{\alpha(B-1)}
+\frac1{\alpha-1}
\log\frac{B-A}{\alpha(1-A)}.
\]

The reverse direction has the same range width. At \(r=0\), use continuity.

[2610.19573v1, Corollary 5](https://arxiv.org/html/2610.19573v1) already prints this formula.

This is the exact worst case over bounded-range experiments. It is an upper bound for the particular DP-Diffuse scheduler.

### Numerical verification

For the paper's example, \(\alpha=2,\beta=.01,\eta=30\),

\[
\Delta=.070886933132879,\qquad r=30\Delta.
\]

The exact range cost simplifies to \(2\log\cosh(r/2)\).

| Quantity | Published calculation | Sharper calculation |
|---|---:|---:|
| Token cost | 295.6800 | 295.6800 |
| Selection cost per nondeterministic step | 1.13061539 | .96561532 |
| Selection cost over 434 steps | 490.68708 | 419.07705 |
| Converted \(\varepsilon\) | 798.79630 | 727.18627 |

I also reconstructed the fixed-draft example. With 64 positions, \(k=1,\kappa=10\), and 26 positions of the first type, the divergence is .96551814.

The 9% reduction is correct. It remains a large certificate. The calculation only establishes near-attainment for fixed drafts.

One convention matters for the general conversion formula. When the printed conversion expression is negative, the usual nonnegative privacy parameter is obtained by taking its maximum with zero. This has no effect on the numerical example.

## B3. DP-Prefix

I read [2612.23651v1, Algorithm 1, §IV-A and Appendix A](https://arxiv.org/html/2612.23651v1).

Theorem 1 is correct for one call with a fixed common input cache.

### Single epoch

Each query adds at most \(k\) distinct coordinates, each of magnitude one. The \(\ell_2\) sensitivity is at most \(\sqrt{k}\).

For common-support coordinates, the stated Gaussian calibration gives \((\varepsilon,\delta_G)\)-DP.

At most \(k\) new coordinates can exist on only one side. Each has count one. The probability that any is released is at most

\[
1-(1-p)^k,\qquad p=\Pr(1+\sigma Z>\tau).
\]

The threshold assumption bounds this by \(\delta_\tau\).

Decompose the output according to whether any unique coordinate is released. On the complementary event, the common-coordinate experiment supplies the Gaussian privacy bound. Independence of the Gaussian coordinates gives the same additive failure bound in both directions.

This proves the paper's \((\varepsilon,\delta_G+\delta_\tau)\) guarantee.

### Count-defined epochs

Consider a fixed observation horizon of \(E\) complete epochs of \(N\) arrivals. The neighbouring streams differ by insertion of one query. Both streams must contain enough subsequent queries.

After insertion, each affected epoch can gain one query and lose one query.

Let their contribution vectors be \(v,w\in\{0,1\}^{\mathcal P}\), with at most \(k\) ones each. Then

\[
\|v-w\|_2^2
=\|v\|_2^2+\|w\|_2^2-2\langle v,w\rangle
\le2k.
\]

The concatenated vector has squared sensitivity at most \(2kE\).

For attainment, choose distinct query types with disjoint sets of \(k\) prefixes. Arrange that the final query of each original epoch is of the type gained by the following epoch. Insert a fresh type at the beginning.

Each epoch then has one disjoint gain and loss. Every squared difference is \(2k\).

For independent Gaussian noise on every coordinate of a fixed universe,

\[
\boxed{\mu=\frac{\sqrt{2kE}}{\sigma}.}
\]

Under fixed time intervals, only one epoch changes when arrival times remain fixed. The corresponding count-vector parameter is \(\sqrt{k}/\sigma\).

These statements concern the ideal full Gaussian histogram experiment.

### Actual sparse release

The actual algorithm enumerates only prefixes with positive true count. Therefore its output has support differences.

Even one unique prefix produces an event with positive probability under one input and zero probability under the other.

Every finite GDP experiment has mutually absolutely continuous laws. Consequently the actual sparse mechanism has no finite exact GDP parameter under unrestricted add/remove adjacency.

The note's visible-count calculation describes an informative Gaussian component. It does not give an exact GDP characterization of the published algorithm.

There is also a direct stream lower bound for the sparse mechanism.

Choose \(E+1\) distinct query types with disjoint \(k\)-prefix sets. Arrange that each epoch's last query has a type absent from all earlier epochs. Fill the remaining positions with unrelated queries. Insert a different query at the beginning.

In the original stream, those last-query prefixes first occur in their respective epochs. In the shifted stream, each such type first occurs one epoch later.

Consider the event that any of these prefixes is released in its original first-occurrence epoch.

The shifted stream has probability zero for this event. With independent noise, the original stream has probability

\[
1-(1-p)^{kE}.
\]

The prefixes are fresh, so existing cache contents do not invalidate the construction.

Thus any stream guarantee must satisfy

\[
\boxed{\delta\ge1-(1-p)^{kE}.}
\]

The sparse-release term can accumulate across count-defined epochs.

For popular coordinates, the note's Gaussian growth can also be justified as a limiting experiment. Use fresh popular types in successive windows. Give each relevant coordinate \(N-1\) occurrences in its original window. Arrange the shifted window to gain one occurrence. At fixed \(E\), the probability of censoring any such popular coordinate tends to zero as \(N\to\infty\).

The resulting observed Gaussian component approaches the experiment with parameter \(\sqrt{kE}/\sigma\), subject to the cache remaining eligible. A complete exact formula with arbitrary cache feedback is still open.

### Numerical verification

For \(\varepsilon=1,\delta_G=10^{-6},k=1\), I obtained \(\sigma=4.2246788893\).

| Epochs | Gaussian gains only | Full Gaussian count difference |
|---:|---:|---:|
| 1 | .000001 | .00021792 |
| 10 | .0495501 | .1479808 |
| 100 | .6295250 | .8494454 |

The figures in the note agree.

The general Gaussian sensitivity calculation is elementary. I found no earlier result giving this particular stream construction for DP-Prefix.

## B4. LoRA

The concrete counterexample in the second note is correct.

I checked [2409.17538v9, Lemma 7.2 and Appendix D.2](https://arxiv.org/html/2409.17538v9). The paper explicitly allows zero additional noise.

Take \(n=m=2,r=1,T=1,b=64,C=1\).

Use a linear loss with per-record gradient \(I/\sqrt2\). Replace one gradient by \(\operatorname{diag}(1,-1)/\sqrt2\).

The two batch gradients are

\[
G=I/\sqrt2,\qquad
G'=\operatorname{diag}(1,31/32)/\sqrt2.
\]

Both have the required positive minimum eigenvalue. With the note's learning-rate and smoothness choices,

\[
\Gamma=16(31/32)^2/2=7.5078125.
\]

The released change is proportional to \(GA^\top A\) or \(G'A^\top A\).

The first matrix is symmetric almost surely. The second is symmetric only if the product of the two Gaussian coordinates of \(A\) is zero. This has probability zero.

The event of symmetry separates the two output laws. All positive-order Rényi divergences above order one are infinite in the corresponding singular direction.

[2601.21719, Proposition 2 and Appendix C.1](https://arxiv.org/html/2601.21719) already identifies the matrix-projection problem and connects it to LoRA.

There is a qualification about that prior paper. Its general proof infers separation of output laws from almost-sure inequality under the same random matrix. That inference fails in general. For example, \(V=I\) and \(V'=2I\) give different outputs under a common Wishart draw, while their distributions overlap.

The explicit symmetry event above establishes the particular LoRA counterexample independently.

## Prior-art search coverage

I searched general web results and mathematical full-text literature results for hierarchical sampling, two-stage sampling, double amplification, independent client and record participation, cluster sampling, structured subsampling, ELS and ULS comparisons, group privacy limits, metric shuffling, dummy reports, symmetric Rényi bounds and count-defined stream windows.

I checked citation metadata from two services.

| Source | OpenAlex citing records returned | Semantic Scholar citing records returned |
|---|---:|---:|
| 2401.10294 | 4 | 4 |
| 2407.07737 | 69 | 54 |
| 2205.01556 | Not queried successfully here | 2 |

I screened the returned titles. The services overlap and differ in version coverage. These counts are not exhaustive citation totals.

Among the citing and closely related works, I examined the relevant sampling material in the following sources.

* [2406.14322](https://arxiv.org/pdf/2406.14322). User-wise sampling and clipping for language-model fine-tuning.
* [2403.04867](https://arxiv.org/pdf/2403.04867). Theorems 3.3, 3.4, 3.7, 3.8 and Appendix N.5 on group amplification.
* [NeurIPS 2025 relational learning](https://proceedings.neurips.cc/paper_files/paper/2025/file/7c174713e975e819461496157a293f3c-Paper-Conference.pdf). Coupled sampling and the cardinality-dependent construction.
* [2310.15526](https://arxiv.org/pdf/2310.15526). Sampling models and Gaussian mixtures for matrix mechanisms.
* [2611.37840](https://arxiv.org/pdf/2611.37840). Poisson root sampling and randomized graph expansion.
* [2612.19012](https://arxiv.org/html/2612.19012v1). Identity sampling, within-identity images and group clipping.
* [2503.03622](https://arxiv.org/pdf/2503.03622). Shared-owner adjacency and contribution bounding.
* [2507.23432](https://arxiv.org/pdf/2507.23432). Capacitated hypergraph contribution bounding.
* [2312.13389](https://arxiv.org/pdf/2312.13389). Two-stage sampling constructions and Theorem 4.
* [2408.07006](https://arxiv.org/pdf/2408.07006). The survey-sampling discussion of multi-stage amplification.

I found no direct collision with the exact hospital crossing or either federated-learning theorem counterexample.

## Reading and verification record

### Local material read

I read both research notes in full and Section 4 of `离散高斯、解码、抽样率与审计.md`.

I inspected the definitions and theorem declarations in all six `ElsUls*.lean` files and all ten files in `DPLean/Sampling/`. I examined the relevant multiplier, threshold and convex-order arguments in more detail.

I also inspected the relevant statements and documentation in `Result6Direction.lean`, `Result6Steps.lean`, `StrictCrossing.lean`, `Mixtures.lean` and the local cluster-sampling material.

I read the six Python calculation scripts in `twolevel6`. In `sweep6`, I read `cert.py`, `dpspd.py`, `misc.py`, `more_tests.py`, `lora_product.py` and `rd.py`.

I did not review every Lean proof line by line. I did not compile the library.

### Main external material read

* 2205.01556v1. Sampling model, threat model, Theorems 4.1 and 5.2, comparison sections and Appendices A.1 to A.3.
* 2007.12674v2. Cluster-sampling results, Theorems 5.1 to 5.3, multi-stage discussion and portions of the general lower-bound argument.
* 2401.10294v2. Dominating-pair machinery, Lemma 2.9, Theorems 3.1 and 3.3, tightness and numerical discussion.
* 2407.07737v1. ELS and ULS accountant statements, Conjecture 1 and Lemma 1.
* 2401.16251v3. The relevant client-sampling Rényi result and proof.
* 2408.09943. The Gaussian RGP analysis and Theorems 4.1 and 4.2.
* 2502.02410v3. Relevant bi-level sampling discussion and §4.5.
* 2509.25906v1 and v2. Neighbour definitions, local Gaussian calibration, sampling and aggregation rules, Theorems 1 and 2, and Appendices A and B.
* 1905.02383. GDP conversion, group privacy and central-limit statements.
* 1911.11607. Poisson sampling, the Gaussian limit and accounting comparison.
* 2611.25669v1. Submission history, metric definition, mechanism, suffix guarantee, complete-query guarantee and Appendices A to C.
* PoPETs 2025, *Enhancing Metric Privacy With a Shuffler*. The metric definitions, the direct-shuffling failure in §4.1, the alternative constructions, their theorem statements and portions of the appendices.
* 2304.05007v5. Metric randomizers in §4.3, the lower-bound construction in §5 and Theorem 5.1.
* 2012.12803v3. Clone decomposition in Lemma 3.3 and the count condition in Lemma A.1.
* 2612.33609v1. The mechanism, §V and relevant appendix proofs.
* 2610.19573v1. Corollary 5 and its endpoint extremal argument.
* 1502.06428 and 2210.09571. The relevant symmetric-divergence extremal results.
* 2612.23651v1. Query admission algorithm, epoch definition, Theorem 1 and Appendix A.
* 2409.17538v9 and 2601.21719v1. Lemma 7.2, its proof, Proposition 2 and Appendix C.1 respectively.

All papers were read through online text or HTML views. No paper was saved to disk.

### Not read

* eprint.iacr.org, OpenReview and Project Euclid. **Not read.**
* The full IEEE Data Engineering Bulletin article *Optimal Group Privacy for DP-SGD*. I saw bibliographic and abstract material. The issue page was inaccessible. I did not verify its Theorem 18 or Proposition 20 from the article.
* The IEEE journal text corresponding to 2509.25906. The counterexamples apply to the two checked arXiv versions.
* Full texts of every citing work. Citation screening used titles, followed by selected relevant sections.
* The unrelated papers listed in the second note's broad monthly survey.
* The two-level note's full FFT accounting tables as an independent certified computation.
* The high-dimensional DP-SPD Monte Carlo experiment and the empirical LLM experiments.

### Independent computations performed

I created and ran the following scripts inside the permitted scratch directory.

* `check.py` performs independent Gaussian quadrature, the high-precision Laplace calculation, the uniform angular bound and DP-Diffuse accounting.
* `certify.py` performs the rational Gaussian certificates, the 2022 theorem calculation, both model-splitting counterexamples, DP-Prefix calculations and bounded-range checks.
* `read_page.py` extracts text from in-memory HTML using Beautiful Soup.

All numerical assertions in the verification scripts passed. The original research notes and project sources were unchanged. I did not run `lake build`.

## Ranking for Lean formalization

The ranking weighs direct relevance to user-level or multi-unit training, distinctness from existing results, and estimated proof length. The length estimates concern additional Lean code and are approximate.

| Rank | Target | Training importance | Collision risk | Estimated additional Lean lines |
|---:|---|---|---|---:|
| 1 | Scalar counterexample to 2205.01556, Theorem 4.1 | High | Low | 200 to 450 |
| 2 | A2 exact patient supremum and finite-size strict comparison | High | Medium | 250 to 500 |
| 3 | A1 exact hospital crossing, TV and noise threshold | High | Low | 500 to 900 |
| 4 | Counterexample to 2509.25906v2, Theorem 2 | High | Low | 200 to 450 |
| 5 | A1 strict real-order Rényi and KL comparison | High | Medium | 150 to 350 |
| 6 | B1 DP-SPD counterexample and quantitative lower bound | Low for training, high for inference | Medium | 180 to 400 |
| 7 | A3 uniform angular counterexample | Medium | Low | 700 to 1500 |
| 8 | A4 group GDP limit and A2 small-rate limit | Medium to high | Medium to high | 800 to 1800 |
| 9 | B3 count-defined epoch sensitivity and sparse-release lower bound | Medium | Medium | 150 to 350 |
| 10 | B2 exact Bernoulli sensitivity and bounded-range substitution | Low for training | High | 200 to 450 |
| 11 | A5 integral selection and stability qualification | Medium | High | 200 to 500 |
| 12 | B4 explicit noise-free LoRA counterexample | High | High | 100 to 250 |

The first target has an unusually favorable combination of properties. It directly concerns client-first training. It contradicts an explicit upper bound in an earlier paper. Its proof uses a finite binomial sum and one scalar Gaussian threshold.

The second target establishes the correct replacement bound for arbitrary hospital sizes.

The third target supplies the strongest distinct positive comparison. Its general two-mixture crossing lemma has applications beyond the particular hospital sampler.

The fourth target has a short scalar counterexample using the newest arXiv version's own empty-round rule. It remains valid when the adversary sees only the aggregate.