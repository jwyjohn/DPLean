# codex review (convex check), 23 December 2026

> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review. The list of claims that the reviewer checked is `reviews/claims_scan3_convex.md`; its claim names differ from the theorem names of the final document.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

## Summary (final message of the reviewer)

English referee report · Numerical verification script

All eight claims passed the correctness review, subject to the qualifications in the report. All 1,360 numerical comparisons passed.

**C4 also yields a numerical counterexample to Charles et al.’s approximate-DP Conjecture 1** at positive ε. The report gives the parameters and calibrated noise values.

The prior-art review found short deductions for six claims and partial precedents for C4 and C5. The report records the search limits, including the unavailable second Charles version and unread restricted sources.

Both files are confined to the permitted scratch directory.

## Full report

| Claim | Prior-art verdict | Closest source with date | Correctness verdict | Collision risk |
|---|---|---|---|---|
| C1 | FOLLOWS EASILY FROM A NAMED SOURCE | [Birrell et al., July 2020, Thm. 3.1 and Cor. 3.2](https://arxiv.org/html/2007.03814#S3) | True, including strictness and KL | Medium. The optimizer gives a short proof. |
| C2 | FOLLOWS EASILY FROM A NAMED SOURCE | [Birrell et al., July 2020](https://arxiv.org/html/2007.03814#S3), [Räisä et al., 19 Sep 2024, §§5 and 6](https://arxiv.org/html/2402.03990v3#S6) | True. Strict for distinct rates and positive finite budget. | High. The exact scaling question is prominent. |
| C3 | FOLLOWS EASILY FROM A NAMED SOURCE | [Birrell et al., July 2020](https://arxiv.org/html/2007.03814#S3), [Rehn et al., 17 Apr 2026](https://arxiv.org/html/2510.20616v2) | True for positive integer multipliers. | Medium. The fixed-epoch comparison is less explicit in the literature. |
| C4 | PARTLY KNOWN | [Charles et al., 10 Jul 2024, Lemma 1 and App. C](https://arxiv.org/html/2407.07737v1#A3) | True for the forward pair and its products. | High. Exact integer case and motivation are public. |
| C5 | PARTLY KNOWN | [Fontana and Semeraro, May 2022, Prop. 5.2](https://arxiv.org/html/2205.12744#S5), [Charles et al., July 2024](https://arxiv.org/html/2407.07737v1) | True for counts of distinct records. | High. The count extremizers are classical. |
| C6 | FOLLOWS EASILY FROM A NAMED SOURCE | [Birrell et al., July 2020, Thm. 3.1](https://arxiv.org/html/2007.03814#S3) | True. Equality exactly for deterministic shifts. | High. A linear test suffices. |
| C7 | FOLLOWS EASILY FROM A NAMED SOURCE | [Continuable Intelligence, 5 Dec 2026, Lemma 11](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/99d5fe0f8f9ecbcbea3342c853abe22b1d46f9ee/problems/subsampled-gaussian-privacy) | True, including both endpoints and the strict location. | High. The generic crossing lemma is public. |
| C8 | FOLLOWS EASILY FROM A NAMED SOURCE | [Räisä et al., 6 Feb 2024, Eq. 44](https://arxiv.org/html/2402.03990v1#S6.E44), [v3, Eq. 45](https://arxiv.org/html/2402.03990v3#S6.E45) | True. Strict increase. | High. Set the threshold to one and differentiate. |

Review date 23 December 2026. The verdicts distinguish an explicit statement from a short deduction. I found no explicit general Gaussian C1, no statement of C2 at fixed $\sigma/q$ for all real orders, and no exact C3 or scalar C7 in the material read. C2 and C3 in the table use the same variational result as C1. The deductions below specify every extra step. Risk estimates include independent rediscovery.

## C1. Forward divergence under convex order

Whitening by $\Sigma^{-1/2}$ preserves convex order, equality of laws and both divergences. Work in whitened coordinates. Write $L_U=dP_U/dQ$. Completing the square gives

$$L_U(z)=E\exp(U^\top z-\|U\|^2/2).$$

If both norms are bounded by $M$, then

$$e^{-M\|z\|-M^2/2}\le L_U(z)\le e^{M\|z\|}.$$

All finite powers and all products used below are integrable. The logarithm grows at most linearly. A Gaussian integrates any exponential of a constant times its norm, even with a polynomial factor. The bounds also hold with $\|z\|$ replaced by $\|z\|+\|w\|$ at $z+w$. This justifies the signed integrals and the exchanges of expectation for bounded random shifts.

For $\alpha>1$, apply the tangent inequality for $x^\alpha$ at $L_V$ and integrate. The right side in the sketch has the correct sign and factor. For $h=L_V^{\alpha-1}$ the identity

$$E_Q[h(Z)e^{w^\top Z-\|w\|^2/2}]=E_Q h(Z+w)$$

uses the density of $N(w,I)$ relative to $Q$. The shift has a plus sign. Hölder applied to the exponential mixture gives convexity of $\log L_V$. Thus $h=\exp((\alpha-1)\log L_V)$ is convex even for $1<\alpha<2$. So is $w\mapsto E h(Z+w)$. Convex order proves the moment comparison. Taking logs and dividing by $\alpha-1$ preserves it.

For KL use $x\log x$ and $h=1+\log L_V$. The constant integrates to zero in the difference. Equivalently,

$$D(P_W\|Q)-D(P_V\|Q)=D(P_W\|P_V)+(E_{P_W}-E_{P_V})\log L_V.$$

The second term is nonnegative by $P_V\le_{\rm cx}P_W$. Adding common independent noise preserves convex order by averaging translates. For both orders the tangent inequality is strict if the likelihoods differ on a set of positive $Q$ measure. Equal output laws imply equal inputs since the Gaussian characteristic function never vanishes. Strict convexity of the averaged test function is unnecessary.

**Prior deduction.** In the normalization used here, the [Rényi variational formula](https://arxiv.org/html/2007.03814#S3) gives

$$D_\alpha(P\|Q)\ge \frac{\alpha}{\alpha-1}\log E_P e^{(\alpha-1)f}-\log E_Q e^{\alpha f}.$$

Birrell et al. use $D_\alpha/\alpha$. Equality holds for $f=\log(dP/dQ)$. Fix $f=\log L_V$ and change $P$ from $P_V$ to $P_W$. Only the first expectation changes. Its integrand is convex by the calculation above. Equality in Hölder for $P_W$ would force $L_W$ proportional to $L_V$, hence equal. At order one use the KL variational formula in the same paper with the same test. This deduction uses log-convexity of the Gaussian likelihood.

**Integer precedent.** For integer $n\ge2$ and independent copies $U_i$,

$$E_Q L_U^n=E\exp\left(\sum_{i<j}U_i^\top U_j\right).$$

This is the calculation in [Charles et al., App. C](https://arxiv.org/html/2407.07737v1#A3) for counts and [Che and Xu, Lemma 3.1](https://arxiv.org/html/2609.01944v1#S3) for participation vectors with a Gram matrix. Each argument separately enters an exponential of an affine function. Replace copies one at a time. This gives the non-strict integer comparison immediately. It also explains why the integer cases of C2 through C5 cost little.

**Three failures.** Take $Q=N(0,1)$, $V=1$, and $W$ uniform on $\{0,2\}$. Jensen gives $V\le_{\rm cx}W$. The likelihoods are $e^{z-1/2}$ and $(1+e^{2z-2})/2$.

| Quantity | $V$ | $W$ |
|---|---:|---:|
| $D_{1/2}(P_U\|Q)$ | 0.250000000 | 0.227287626 |
| $H_1(P_U\|Q)$ | 0.382924923 | 0.341344746 |
| $D_2(Q\|P_U)$ | 1.000000000 | 0.438513279 |

These are counterexamples to universal extensions. The first row uses $-2\log E_Q\sqrt{L_U}$. The last uses $\log E_Q(1/L_U)$. In particular $L_W\ge1/2$ already bounds the last entry by $\log 2$. C7 gives the strict second row analytically.

The same support gives a failure for each fixed $0<\alpha<1$ by decreasing $\sigma$. The mixture retains $L_W\ge1/2$, so $D_\alpha(P_W\|Q)\le\alpha\log(2)/(1-\alpha)$. The deterministic value $\alpha/(2\sigma^2)$ diverges. Likewise $dQ/dP_W\le2$ bounds all reversed divergences of order at least one by $\log 2$. The reversed deterministic value again diverges.

## C2. Fixed steps

Scale the output by $1/q$. The noise now has standard deviation $c$ and the shift is $U_q=B_q/q$. Draw $B_{q_2}$ and independently retain its success with probability $q_1/q_2$. The resulting bit has law $B_{q_1}$ and $E[U_{q_1}\mid B_{q_2}]=U_{q_2}$. Conditional Jensen and the C1 variational test give strict decrease. The proof works at $q_2=1$.

For independent repetitions the likelihoods multiply. The divergence is exactly $T D(q,cq)$, including for KL. For an adaptive procedure a uniform conditional bound adds as an upper bound. Equality for its released model does not follow. For the Bernoulli Gaussian pair [Mironov, Talwar and Zhang, Cor. 7](https://arxiv.org/html/1908.10530#S3.SS1) also gives forward dominance over reverse for orders above one. The KL limit follows by Gaussian domination.

Let the budget be $0<R<\infty$ and $T$ a positive integer. The sets $\{c>0:T D(q,cq)\le R\}$ expand with $q$. This alone orders their infima. Monotonicity in noise is unnecessary for that argument. It holds strictly. From $\sigma_1$ to $\sigma_2>\sigma_1$ add independent Gaussian noise of variance $\sigma_2^2-\sigma_1^2$. The new likelihood is the conditional mean of the old one under the reference law. The conditional Gaussian has full support and the old likelihood is nonconstant for $q>0$. Strict Jensen applies to both generators.

Continuity follows by whitening and the C1 bounds locally in $\sigma>0$. As $\sigma\to\infty$ the divergence tends to zero. As $\sigma\downarrow0$ it diverges by C6. Thus the minimum exists and is unique at equality. Its ratio strictly decreases with $q$. A zero budget has no finite solution.

**What Räisä, Jälkö and Honkela prove.** I compared [v1, 6 Feb](https://arxiv.org/html/2402.03990v1), [v2, 12 Jun](https://arxiv.org/html/2402.03990v2) and [v3, 19 Sep 2024](https://arxiv.org/html/2402.03990v3). Their oracle measures approximate DP. The following distinctions matter.

* Section 5 uses fixed rates and the binary unit-sensitivity experiment. Theorem 5.1 assumes the oracle stays at most $\delta<1$ for all $T$ at fixed privacy parameters. It yields $\sigma_T^2=\Omega(T)$ for nonzero sensitivity and rate. Theorem 5.2 compares independent products of $xB_q+N(0,\sigma_T^2)$ and $qx+N(0,\sigma_T^2)$ in total variation. Its proof uses this growth condition in Appendix A.3. The theorem display alone omits that condition. At fixed noise and $x=1$, $0<q<1$, empirical variances distinguish the products consistently.
* Theorem 5.3 states convergence to zero of the **difference** of the two oracle values at $\sigma$ and $\sigma q_2/q_1$. Its proof invokes Theorem 5.2. Corollary 5.4 uses the smallest calibrated noise. The v1 Eq. 42 limit is $|\sigma(q,T)-q\sigma(1,T)|\to0$. The v2 Eq. 45 and v3 Eq. 44 limit is $\sigma(q,T)/(q\sigma(1,T))\to1$. These are different statements. Neither gives finite-step ordering.
* Section 6 fixes $T=1$ and calibrates the least $\sigma(q)$ at fixed $(\varepsilon,\delta)$. Put $a=1/(2\sqrt2\,\sigma)$ and $b=(\sigma/\sqrt2)\log((e^\varepsilon-1+q)/q)$. Lemma 6.1 differentiates the calibration. Theorem 6.2 gives $(\sigma(q)/q)'<0$ **if $a<b$**. Conjecture 6.3 says $\varepsilon\ge4\delta$ and $q\ge4\delta$ suffice for $a-b<0$. [Kalinin, 6 Sep 2024, §2](https://arxiv.org/html/2409.04636v1#S2) proves it using $\min(e^\varepsilon-1,q)\ge4\delta$. The [v3 submission comment](https://arxiv.org/abs/2402.03990) credits that proof. This leaves C8 outside the condition for positive $\delta$.

## C3. Fixed epochs

Use $r\in\{1,2,\ldots\}$, $\sigma>0$, $0\le q\le1/r$. Zero or negative $r$ would make the statement undefined. For $J\sim{\rm Bin}(r,q)$ and any convex $f$, the extension of the secant through 0 and 1 satisfies

$$f(j)\ge f(0)+j(f(1)-f(0)),\qquad j=0,1,\ldots.$$

Taking expectations gives $B_{rq}\le_{\rm cx}J$. This also follows from Hoeffding's 1956 independent-trial result with probabilities $(rq,0,\ldots,0)$ versus $(q,\ldots,q)$. Apply the C1 test to the former at noise $\sqrt r\,\sigma$. Then sum $r$ independent outputs under both hypotheses. Their sums have shifts $J$ and zero and noise variance $r\sigma^2$. Data processing for the sum and product additivity give

$$D(rq,\sqrt r\,\sigma)\le D_\alpha(P_J\|Q_{r\sigma^2})\le rD(q,\sigma),$$

where the middle pair uses the displayed variance. The first inequality is strict for $r>1,q>0$, even at $rq=1$. Equality holds for $r=1$ or $q=0$. For a fixed epoch count this compares $rT$ small steps with $T$ large ones of equal expected participation. It covers integer regrouping. It does not establish an order for every pair of real rates at fixed epochs.

[Rehn et al., v2](https://arxiv.org/html/2510.20616v2) compute cumulative noise $\sigma\sqrt T$ with a PRV accountant under fixed epochs. [Gaponov et al., 17 Oct 2026, App. D.1](https://arxiv.org/html/2610.24736v1#A4.SS1) give numerical calibration and scaling regimes for noise on averaged gradients. I found no C3 inequality in either paper. The short deduction uses Birrell's test, the secant and data processing.

## C4. Example and user sampling

Let $J=\sum_{i=1}^K X_i$ for independent Bernoulli bits of mean $p$. For an independent uniform index $I$ on the $K$ records, $E[X_I\mid X_1,\ldots,X_K]=J/K$. Thus $J/K\le_{\rm cx}B_p$. Dividing both example-level outputs by $K$ gives this shift and noise $\sigma$. C1 gives strict inequality when $K>1$ and $0<p<1$. Otherwise the laws agree. The divergence of either product is $T$ times its single-step value. This compares the specified forward pairs. A conclusion about two-sided privacy profiles would need additional arguments.

[Charles et al.](https://arxiv.org/html/2407.07737v1) give precisely the integer $n>1$ inequality in Lemma 1. Appendix C expands the $n$th power, integrates the Gaussian, represents each count as a row of $K$ bits and uses Jensen with one uniform column per row. The columns are independent across rows. This gives the integer formula above. Repetition for independent products is immediate. The real-order extension and KL follow from C1. I found no such statement in the paper.

**Conjecture 1 in that preprint.** It asks about calibrated $(\varepsilon,\delta)$ noise for every parameter choice. A positive-$\varepsilon$ counterexample is $T=1$, $K=2$, $p=q=1/2$, $\varepsilon=0.01$ and $\delta=0.189$. I used both directions of their Eqs. 2 and 3 and their infimum definitions following Eq. 6.

| Pair | Noise before rescaling | Forward $H_{\exp(\varepsilon)}$ | Reverse $H_{\exp(\varepsilon)}$ |
|---|---:|---:|---:|
| Example sampling | 2 | 0.189463581 | 0.188509667 |
| User sampling | 1 | 0.188396814 | 0.186472938 |

The user pair meets the budget. The example pair exceeds it. Gaussian degradation and continuity imply $\sigma_{\rm ELS}>2\ge2\sigma_{\rm ULS}$. Direct calibration gives $2.00510837$ and $0.99661674$, respectively. For reproduction at unit noise, set $t=e^{0.01}$. The likelihoods are $(1+2e^{x/2-1/8}+e^{x-1/2})/4$ and $(1+e^{x-1/2})/2$. Solve $L(x)=t$ for the upper-tail test and $L(x)=1/t$ for the lower-tail test. Each integral is a weighted sum of normal tails. The counterexample concerns the approximate-DP conjecture only. I verified the conjecture's wording in the arXiv text.

## C5. Extremal counts

Assume $k\ge1$ and each record contributes a zero or one indicator. Their joint distribution can be arbitrary. The comparison uses only $J\in\{0,\ldots,k\}$ and $EJ=kp$. Write $a=\lfloor kp\rfloor$ and $\theta=kp-a$.

* For $0<\theta<1$, the line through $(a,f(a))$ and $(a+1,f(a+1))$ lies below a convex $f$ at every integer. Expectation yields the lower law $a+B_\theta$. For integer $kp$, Jensen gives the point mass at $kp$.
* The chord on $[0,k]$ lies above $f$. It gives the upper law $kB_p$.
* Every such count law is achievable with equal marginals. Conditional on $J=j$, choose a uniform subset of size $j$. Each record then has inclusion probability $EJ/k=p$.

C1 gives uniqueness of the extremizing **count laws**. The joint sampler realizing a count law can vary. The endpoints agree for $k=1$ or $p\in\{0,1\}$. Allowing multiplicities changes the constraint. For example, with one record duplicated twice with probability $p$, its inclusion probability is still $p$ but $EJ=2p$. The scalar claim also gives no guarantee for a sampler that reveals the selected count or changes the background distribution between neighbors.

[Fontana and Semeraro, §5, Props. 5.1 and 5.2](https://arxiv.org/html/2205.12744#S5) give the minimum in convex order via stop-loss expectations. The maximum is the common-bit coupling. [Hoeffding 1956 as restated by Tang and Tang, Thm. 2.1](https://arxiv.org/html/1908.10024#S2) maximizes the sum in convex order at equal probabilities among **independent** trials of fixed total mean. [Hoeffding 1963, Thm. 4, restated by Luh and Pippenger, Thm. 1.1](https://arxiv.org/html/1107.1533) compares draws without and with replacement from a finite population. Neither restriction is needed for C4 or C5.

[Dong and Özgür, 8 May 2026, §3](https://arxiv.org/html/2605.07072v1#S3) explicitly discuss adjacent-integer rounding for minimum participation variance. Their Propositions 3.2 and 3.3 concern low and high noise for a vector of participations across iterations. C5 releases one noisy count at finite noise. Projection can discard privacy loss, as in C3.

## C6. Deterministic mean

Put $\mu=EV$. Jensen gives $\mu\le_{\rm cx}V$. Completing the square for the single shift gives $\alpha\mu^\top\Sigma^{-1}\mu/2$. This proves C6 and the equality case for bounded shifts. A direct proof only needs a finite mean. In the Birrell bound take $f(x)=u^\top x$. Independence gives

$$D_\alpha(P_V\|Q)\ge
\frac{\alpha}{\alpha-1}\log E e^{(\alpha-1)u^\top V}
-\frac{\alpha}{2}u^\top\Sigma u
\ge \alpha u^\top\mu-\frac{\alpha}{2}u^\top\Sigma u.$$

Set $u=\Sigma^{-1}\mu$. For infinite divergence this is automatic. For finite divergence Hölder ensures the exponential test is integrable. KL follows from the linear KL test. Equality requires an exponential tilt of $Q$, hence a Gaussian shift. Deconvolution forces $V=\mu$ almost surely. The floor compares mechanisms with the same mean shift and covariance.

## C7. Exact crossing

Write $p_j=\Pr(J=j)$, $b=1-m$ and $Y=\exp((Z-1/2)/\sigma^2)$ under $Q$. Here $m>0$. The Bernoulli likelihood is $b+mY$. The count likelihood is $F(Y)$ with

$$F(y)=p_0+p_1y+\sum_{j\ge2}p_j e^{-j(j-1)/(2\sigma^2)}y^j.$$

The function $F$ is strictly increasing on $y>0$. The difference $R(y)=F(y)-b-my$ is strictly convex there. It has $R(0)=\sum_{j\ge2}(j-1)p_j>0$, $R(1)<0$ and $R(+\infty)=+\infty$. Hence there are exactly two positive roots $u<1<v$. This is the full sign-change argument. It needs no variation-diminishing assumption.

For $t\le b$ both calls equal $1-t$ since $p_0>b$. The usual domain of $H_t$ is $t\ge0$. The same calculation holds for negative $t$ under the positive-part definition. For $t>b$ put $y=(t-b)/m$. Then

$$d'(t)=\Pr(b+mY>t)-\Pr(F(Y)>t).$$

The sign is the opposite of $R(y)$. Indeed $Y$ has positive density on $(0,\infty)$ and both likelihoods increase in $Y$. When $t\le p_0$ the second probability is one. At either root the tails agree. Thus $d$ decreases, increases, then decreases, with turns at $b+mu$ and $b+mv$. Both calls vanish at infinity by dominated convergence. The final strictly decreasing part is therefore positive. The initial part starts at zero and is strictly negative. Continuity and strict increase between the turns give exactly one interior zero.

For its location, let $A(x)=2\Phi(x/(2\sigma))-1$ for $x\ge0$. This is the total variation for shift $x$. It is strictly concave with $A(0)=0$. By convexity of total variation in the mixture,

$$H_1(P_J\|Q)\le\sum_j p_jA(j)<\sum_j jp_j A(1)=mA(1)=H_1(P_B\|Q).$$

The strict step uses integer $j\ge2$ of positive mass. Hence $1<t_*<b+mv$. The proof includes $m=1$. If all mass is on zero and one the difference vanishes everywhere.

**Prior deduction.** [Continuable Intelligence, crossing lemma and proof](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/main/problems/subsampled-gaussian-privacy/lean/SubsampledGaussian/Crossing.lean) applies with $\Delta(s)=d(b+s)$ and $D(s)=\Pr(F(Y)>b+s)-\Pr(mY>s)$. The two roots above give its interval condition and positive tails at both ends. The call integral gives its difference identity. The total-variation argument locates the zero. Their [Theorem 1](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy) solves [Chua et al., Conjecture 4.3](https://arxiv.org/html/2403.17673v2#S4.SS2) for a product of Poisson steps versus a deterministic step. That experiment retains the vector. C7 uses a scalar count. [Che and Xu, §6, Thm. 6.2](https://arxiv.org/html/2609.01944v1#S6) prove eventual tail order for random allocation versus Poisson participation. Their location above one uses an extra sign condition at one. Their crossover bound does not give C7's uniqueness.

## C8. Zero epsilon

At $t=1$ both directions are total variation. Subtracting the Gaussian reference cancels the common component and leaves $q$ times the signed difference of the two normal laws. Their densities cross at $1/2$. Hence $\delta=q[2\Phi(1/(2cq))-1]$. Equivalently set $h(q)=q$ in Räisä v3 Eq. 45. Put $x=1/(2cq)$. Then

$$\delta'(q)=2\int_0^x[\phi(u)-\phi(x)]\,du>0.$$

At $c=1$, the values for $q=0.25,0.5,1$ are $0.238624934,0.341344746,0.382924923$. Continuity in the threshold preserves each strict reversal for sufficiently small positive $\varepsilon$.

## Numerical checks

I ran [verify.py](verify.py) with NumPy, SciPy and mpmath. It uses seed 20261223. Orders were $1,1.000001,1.05,1.49,1.5,2,2.7,4$. I integrated under each Gaussian component of the alternative. Near one I used expm1 and log1p. The 96 and 160 node Gauss quadratures per coordinate agreed within $4.04\cdot10^{-12}$ on the tested gaps. All 170 comparisons at each of eight orders were strictly positive in the predicted direction. The smallest gap was $5.29\cdot10^{-8}$. These are numerical checks, without certified error bounds.

* C1 and C6 used ten random three-atom laws in each dimension. Each atom $v$ split equally into $v-h,v+h$. The scalar variance was 1.2. The two-dimensional covariance had diagonal 1.2 and 0.8 and off-diagonal 0.4. The failure examples used separate 48-digit adaptive integration and normal CDFs.
* C2 used $c=1.5,3,7$ and $q=0.25,0.4,0.6,0.95,1$. I also tested increasing noise from 0.5 to 4 at four fixed rates. At order 1.000001, $D(0.25,0.5)=0.234347145$ and $D(0.5,1)=0.138578689$.
* C3 used $r=2,3,5,10$, $rq=0.1,0.55,1$ and $\sigma=0.6,1.2,3$. I checked both intermediate inequalities separately for the last two noise levels. At order 1.000001 with $(r,q,\sigma)=(3,0.2,1)$ the two sides were 0.061527491 and 0.078898132.
* C4 and C5 compared adjacent rounding, the binomial and the common bit at $k=2,4,7$, $p=0.2,0.5,0.8$ and noise $k$. The additional C4 calibration used both tails.
* C7 used standard deviations $0.5,1,2,5$. I solved for the likelihood thresholds and the crossing by Brent's method. I tested the boundary, a point between the two likelihood floors and grids on both sides of each root. Below one I used left tails to avoid subtracting the common $1-t$.

| C7 probabilities in order from zero | $m$ | $d(1)$ at $\sigma=1$ | $t_*$ at $\sigma=1$ |
|---|---:|---:|---:|
| $(0.5,0,0.5)$ | 1 | −0.04158018 | 1.31691339 |
| $(0.7,0.1,0,0.2)$ | 0.7 | −0.06761771 | 1.41726786 |
| $(0.85,0.125,0,0,0,0.025)$ | 0.25 | −0.02977966 | 1.43193500 |
| $(0.25,0.5,0.25)$ | 1 | −0.02964130 | 1.48413435 |

## Reading record and limits

I read the statements, equations and proof passages identified above in HTML. For Birrell et al. the date in the table is the [first preprint](https://arxiv.org/html/2007.03814v1). The numbering is from the July 2021 revision. I read Kalinin's proof and the relevant statements across all three Räisä versions. For the latter I checked the growth argument in v3 Appendix A.3. I did not audit every appendix or experiment. The following records distinguish section reading from screening.

**Charles versions.** The [arXiv submission history](https://arxiv.org/abs/2407.07737) lists v1 alone. The v2 abstract and HTML addresses returned 404. I read Eqs. 2 and 3, the calibration definitions, Conjecture 1, Lemma 1 and its complete Appendix C proof in v1. The [SaTML 2025 program](https://satml.org/2025/program/) lists the same authors under *Learning with User-Level Differential Privacy under Fixed Compute Budgets*. I read that abstract and checked the [publication record](https://doi.org/10.1109/SaTML64287.2025.00055). The conference proof and the OpenReview workshop version were not read. I cannot confirm whether the conjecture or lemma changed there.

**Batch and group papers.** I read [De et al., §5](https://arxiv.org/html/2204.13650#S5) on accuracy and epoch budgets and [Ponomareva et al., §5](https://arxiv.org/html/2303.00654#S5) on tuning the noise on averaged gradients. I checked Rehn's fixed-epoch section and Gaponov's Appendix D.1. Their scaling discussions do not establish C2. I read the group-accounting passages in [Chua et al., v3](https://arxiv.org/html/2406.14322v3), [Ganesh, v2, Thm. 3.1 and its proof](https://arxiv.org/html/2401.10294v2#S3) and [Schuchardt et al., Thms. 3.7 and 3.8](https://arxiv.org/html/2403.04867#S3). The latter paper's [record](https://arxiv.org/abs/2403.04867) gives NeurIPS 2024. These results justify count mixtures for specified samplers. In [Schuchardt et al., ICML 2025, v3, §§4.1, 4.2 and 4.5](https://arxiv.org/html/2502.02410v3#S4.SS5), Thm. 4.1 minimizes per-epoch leakage at one subsequence. Section 4.5 discusses the gap for multiple subsequences and asks about the growing range of privacy parameters favoring one under composition. The experiments change the participation design. C5 fixes a scalar mean.

**Accounting and participation.** I checked [Mironov et al., 2019, §§3.1 and 3.3](https://arxiv.org/html/1908.10530#S3), [Wang, Balle and Kasiviswanathan, Thm. 9](https://arxiv.org/html/1808.00087), and [Steinke, 2022, §§6.4 through 6.6](https://arxiv.org/html/2210.00597#S6.SS5). These cover orientation, moments, sampling without replacement and Poisson amplification. For [Zhu and Wang, 2019](https://proceedings.mlr.press/v97/zhu19c.html) I read the proceedings abstract and indexed excerpts on tight Gaussian accounting. The full proof was not read. I found no stated order in $q$ along $\sigma=cq$. Upper bounds or interpolation at integer orders alone cannot compare two exact fractional-order values.

I read [Che and Xu, §§3 through 6](https://arxiv.org/html/2609.01944v1#S3) selectively, including the moment identity, integer dominance and threshold statements. The low-order reversal involves participation vectors. Negative association does not imply the vector convex order required by C1. I checked [Feldman and Shenfeld, v4](https://arxiv.org/html/2502.08202v4) on allocation monotonicity and integer moments, and [Chua et al.](https://arxiv.org/html/2412.16802) on balls and bins. Increasing allocation count changes its mean. I also checked the crossing argument in [Chua et al., App. C](https://arxiv.org/html/2403.17673v2#A3).

**Probability.** I read the Hoeffding restatements cited in C5. The original papers were not read in full. For [Shaked and Shanthikumar, 2007](https://link.springer.com/book/10.1007/978-0-387-34675-5) I checked the contents and indexed excerpts only. I checked [Yu, §4](https://arxiv.org/html/1010.2043#S4) on relative log-concavity and [Jourdain and Pagès, §1](https://arxiv.org/html/2410.07958#S1) on convex comparison of Gaussian mixtures. Output convex order and Blackwell comparison of binary experiments are distinct. The latter would order all hockey-stick tests. C1's example rules that out.

**Search scope.** I used general web, arXiv literature and follow-up searches. Terms included Gaussian channel input convex order, Gaussian location mixture relative entropy, log-convex likelihood ratio, mean-preserving spread, comparison of Gaussian shift experiments, effective noise, noise-to-batch ratio, fixed epochs, ELS ULS conjecture, single crossing, proof, counterexample, resolved and Lean. I screened OpenAlex citing titles for the five numbered batch papers, Charles, Ganesh, both Schuchardt papers, Che and Xu, Feldman and Shenfeld, Chua 2406.14322 and 2403.17673, and Mironov et al. This returned 368 distinct records across the arXiv queries, capped at 200 for Mironov et al. I also checked the eight SaTML citing titles. Semantic Scholar and additional filtered OpenAlex queries for the older papers hit rate limits.

I screened HTML for [2601.05180](https://arxiv.org/html/2601.05180), [2511.13999](https://arxiv.org/html/2511.13999), [2602.17284](https://arxiv.org/html/2602.17284), [2605.06259](https://arxiv.org/html/2605.06259), [2610.09651](https://arxiv.org/html/2610.09651), [2610.12712](https://arxiv.org/html/2610.12712), [2610.17120](https://arxiv.org/html/2610.17120), [2610.33333](https://arxiv.org/html/2610.33333) and [2611.37840](https://arxiv.org/html/2611.37840) for the comparisons. This was a keyword and relevant-passage check. I did not read every citing paper.

**Recent public work.** All repository checks were in memory. File counts measure content searches. I did not audit every proof line by line.

* [Continuable Intelligence](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/e18ec6c6a430dd85026b8e6f919210b4a71fa3b7/problems) had 184 problem directories. I searched all 4,044 non-PDF files, including 3,126 Lean files and 368 Markdown files. Search terms covered DP, Gaussian mixtures and shifts, convex order, Rényi, hockey sticks, sampling, batch size and paper identifiers. I read the privacy problem's two READMEs in relevant part, the formal statements and the crossing lemma. The repository's 368 PDFs were not read.
* [mfine15](https://github.com/mfine15/dp-theory-verified/tree/601fabc29b5dcb9395125017018ac05c60b8b650) was searched across 32 paper TeX files, 51 Lean files and 46 Markdown files. I checked the Poisson noise-floor statements in the nonsmooth optimization ledger. [Google DeepMind](https://github.com/google-deepmind/formal-papers/tree/147a587fa6107c25dde3dc9ec88d9af9872530c8/PaperLib/InformationTheory/DifferentialPrivacy) was searched across all 48 files in the DP directory. I inspected the subsampled Gaussian theorem declarations. I searched [Drew Stone's index](https://drewstone.github.io/research/) and read the opening of the [clone result](https://drewstone.github.io/research/shuffling-stronger-clones/). I did not run any Lean build.
* Zenodo searches covered 23 Sep through 23 Dec 2026. I screened 222 distinct records by title, author or description. I read the descriptions for [Vats, 22 Dec](https://zenodo.org/records/25511848), [Shvets, 23 Dec](https://zenodo.org/records/25568877), [Shvets on input cardinality](https://zenodo.org/records/25552475) and [Pouly, 14 Dec](https://zenodo.org/records/25214785). They cover allocation versus Poisson, pure local shuffling and sampling laws without replacement. I also checked [Ercan](https://zenodo.org/records/25480308) on Gaussian convex order and [Jung](https://zenodo.org/records/24942148) on moment constraints. Zenodo attachments were not read.

**Not read.** OpenReview, eprint.iacr.org and Project Euclid were not read. No bot checks were bypassed. The search cannot exclude unpublished results, later revisions or unindexed proofs.
