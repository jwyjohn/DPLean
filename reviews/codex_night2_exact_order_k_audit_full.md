> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Claim or step in Sections 1 to 4 | Verdict | Decisive check |
|:--|:--|:--|
| Theorem A | Correct | The contradiction covers every sequence of parameters with unbounded lengths. The cutoff is existential. |
| Theorem B | Correct | Both ranges of posterior variance work for every even length. The certificate matches all 127 polynomials. |
| Definitions, (1), (2) | Correct | Replica cumulants and both polynomial signs check exactly, including the separate case \(n=2\). |
| Taylor integral, Beta identity, (3) | Correct | The Jensen bound is subtracted. Completing the square holds pointwise for arbitrary jointly defined \(U\). |
| Choice of \(s\), (4), (5), (6) | Correct | The two normalizers cancel. The conditional count variance bound gives the asserted logarithmic derivative. |
| Compactness, (7) | Correct | Every violation has \(1/8\le\alpha v<2/p\). The upper endpoint \(\rho_0=1\) is excluded. |
| Scalar limit and (8) | Correct | The difference of the two derivative bounds has a nonnegative remainder even at \(q=1/2\). |
| (9), local limit, both positive variance cases | Correct | The local error is uniform in the array and the integer. Both limiting contradictions are strict. |
| Expansion, (10), (11), (12) | Correct | Counting ordered edges and supports gives absolute bounds also for \(q\to0\). |
| (13), (14), (15) | Correct | The cubic term may be bounded from below uniformly up to the singular endpoint. |
| (16), both bounded time limits | Correct | The logistic expansion retains the factor \(s(1-s)\). The upper and lower coefficients have strictly separated limits. |
| Diverging time with \(\rho\to0\) | Correct | The skewness gain dominates the errors even when the standardized observations grow. |
| (17), (18), (19) | Correct | The tilted law is centered after translation. The negative exponent estimate yields the claimed time bound. |
| Large variance and (20) | Correct | The geometric tail, derivative comparison and continuation at \(\ell=4\) all hold. |
| (21), reduction to \(c\), (22) | Correct | The observation law stays fixed. The three orthogonal patterns give the stated mixed moments. |
| (23), (24), (25), certificate | Correct | Exact reconstruction from coordinate counts agrees coefficient by coefficient. All 8,459 transformed coefficients are nonnegative. |
| Independent numerical tests | Positive throughout the grid | Both orders, all ten pairs and sixteen signals per order have strictly positive lower bounds on the log gap. |

## Statement for quotation

> Let \(Z_1,\ldots,Z_T\) be independent standard normal variables, let \(\xi_i=\exp(aZ_i-a^2/2)\) with a common \(a>0\), and set \(q=k/T\), \(X=e_k(\xi_1,\ldots,\xi_T)/\binom Tk\) for the uniform law on \(k\)-subsets and \(Y=\prod_{i=1}^T(1-q+q\xi_i)\) for independent Bernoulli inclusion. There exists an absolute integer \(T_0\) such that for all integers \(T\ge T_0\) and \(1\le k\le T/2\), and also for all integers \(T=2k\ge2\) and for \(k=1,\ T\ge2\), the smallest order \(r\ge1\) for which \(\mathbb E X^p\le\mathbb E Y^p\) holds for every real \(p\ge r\) and every \(a>0\) is \(p_*(k,T)=1+(T-k)/(2k(T-1))\). For every fixed \(1<p<p_*(k,T)\) the inequality reverses strictly for all sufficiently small positive \(a\). The same threshold holds for the products over any positive finite number of independent epochs with the same \(k,T\) and common signal. The upper comparison also holds with different positive signals across independent epochs, each signal common within its epoch.

The proof uses the audited comparison at \(p\ge3/2\), including its uniform subset specialization, from Section 1 of `reviews/codex_night2_order_threshold_k_full.md`. For \(k=1\) the candidate is \(3/2\), so that comparison and the fourth degree coefficient already suffice. Independence multiplies moments and adds log gaps. Repeating an identical small signal gives the necessary bound for every positive finite epoch count. The proof gives no numerical \(T_0\) and leaves open the unrestricted finite case \(2\le k<T/2\). It assumes a common coordinate signal in each epoch.

## Section 1. Coefficients and signs

**Lines 9 to 25 and 38 to 51. Correct.** Work on \(1\le k<n\). Both likelihoods have mean one. The definitions give \(v=kd/n,\ c=d/[2k(n-1)]\). For integer \(p\), if \(M_i\) replicas select coordinate \(i\), integrating the Gaussian gives \(\exp(t\binom{M_i}2)\). Summing the exponents gives the stated sum of overlaps. At \(a=0\) the likelihood is one, so each differentiated power contributes falling factorials in \(p\). Coefficients of the log are polynomials in the moment coefficients. On each compact interval in \(a\), even the negative powers needed for derivatives are bounded using a single positive summand with its fixed weight. Polynomial factors in the normals times exponentials of their absolute values are integrable. Reflection of all normals gives evenness. Eight derivatives suffice for the \(O(a^8)\) remainder. Only finitely many coefficients are continued by polynomial identity.

For the uniform law let \(B_i\) be a centered inclusion vector of replica \(i\). Its coordinate sum vanishes, hence the centered overlap is \(B_i^\top B_j\). The covariance is \(v(I-\mathbf1\mathbf1^\top/n)/(n-1)\) by its trace and exchangeability. Conditioning eliminates each edge product having a vertex of degree one. With three edges the surviving ordered choices are \(R=\binom p2\) repeated edges and \(6\binom p3=2R(p-2)\) triangles. A triangle contributes the trace of the covariance cubed, \(v^3/(n-1)^2\). For a single overlap, counting ordered distinct common elements gives \(f_j=(k)_j^2/(n)_j\). Its variance is \(f_2+f_1-f_1^2=v^2/(n-1)\), and
\[
 f_3+3f_2+f_1-3f_1(f_2+f_1)+2f_1^3
 =\frac{k^2d^2(n-2k)^2}{n^3(n-2)(n-1)}.
\]
At \(n=2,k=1\) the overlap is Bernoulli with parameter \(1/2\), so its centered cube has expectation zero. This also follows by canceling along \(k=1\). Thus both terms in the fixed size third cumulant have the stated multiplicities.

For independent selection, the Newton coefficients of \(\binom M2,\binom M2^2,\binom M2^3\) in falling factorials, starting at degree two, are respectively \((1/2)\), \((1/2,1,1/4)\), \((1/2,4,19/4,3/2,1/8)\). Multiplication by \(u_j=(p)_j q^j\) yields all three displayed raw moments. The means agree, and the difference of the variances divided by two gives
\[
 [a^4]\Delta=\frac{R k^2d}{2n^3}\left(2k\alpha-\frac{d}{n-1}\right).
\]
This proves the strict small signal obstruction for \(0<\alpha<c\), while at \(\alpha=c\) the first possible difference is degree six. Exponentiation leaves that coefficient unchanged since both log moments vanish at zero.

**(1) and (2), lines 26 to 36. Correct.** I independently evaluated
\[
 \frac{n(m_3-3m_1m_2+2m_1^3)-R h-2R(p-2)v^3/(n-1)^2}{6}
\]
at \(p=1+c\). Removing the prefactor in (1) gives exactly the three displayed coefficients \(A'_n,-B'_n,C'_n\) of \(k^2,k,1\). At \(k=1\) this gives \(R(n-1)(2n-1)/(4n^5)\), including \(9/1024\) at \(n=2\) by separate evaluation. The sign checks reduce to
\[
 Q_n(1)=-3(n-2)(n-1)^2(2n-1),\qquad
 Q_n(n/2)=-n^2(n-2)(8n^2-13n+3)/4.
\]
The latter also yields the stated polynomial in \(k\) at \(n=2k\). Both are negative for \(n\ge3\), and \(A'_n=n^2(20n-45)+29n-6>0\). Thus the roots straddle 1, the nonpositive range among admissible integers is precisely (2), and the interior includes every \(1\le k\le n/2\). The lower root is \(O(1)\), and the root sum is \(B'_n/A'_n=0.7n+O(1)\). A zero of \(Q_n\) passes this necessary test only. Where \(Q_n>0\), continuity of both moments in \(p\) preserves the strict reversal at a fixed small signal. For fixed \(k\), the threshold formula tends to \(1+1/(2k)\).

## Section 2. Fractional comparison and count law

**Lines 55 to 80, (3). Correct.** Here \(n\ge4\), \(2\le k\le n/2\), \(0<c\le\alpha\le1/2\), \(p=1+\alpha\), \(\beta=1-\alpha,\ \theta=(2-\alpha)/3,\ A=n/[2(n-1)]\). Write \(d_y=y-1,\ D_y=1+\theta d_y\). Taylor with integral remainder gives
\[
 1+\alpha d_y-y^\alpha
 =\frac{\alpha\beta}{2}d_y^2\int_0^1 2(1-s)(1+sd_y)^{\alpha-2}\,ds .
\]
The coefficient of \((-d_y)^j\) in the integral is \((2-\alpha)^{\overline j}\,2/[j!(j+1)(j+2)]=(2-\alpha)^{\overline j}/3^{\overline j}\), with rising factorials. This is the \(j\)th moment of the specified Beta law, hence the series for \(E(1+Bd_y)^{-1}\). Each integral is real analytic locally on \(y>0\) by a locally uniform expansion with denominator bounded away from zero. The normalized integral at one has value one by continuity. The reciprocal is convex in \(B\) and \(EB=\theta\), giving the lower bound \(1/D_y\).

The identity in line 78 follows by multiplication. The lower bound enters with a negative sign when bounding \(y^p\) from above. For every real \(u\),
\[
 d_y^2/D_y-2d_yu+D_yu^2=(d_y-D_yu)^2/D_y\ge0 .
\]
Consequently
\[
 \frac{y^p-1-pd_y}{R}
 \le\frac{2}{p}d_y^2+\frac{\beta}{p}y(-2d_yu+D_yu^2).
\]
It holds also at zero since \(D_0>0\). Taking \(y=W,u=U\) pointwise and using \(2/p=1+\beta/p,\ E(W-1)^2=K-1\) gives exactly \(J_\alpha,L_\alpha\). No centering, independence or measurability with respect to \(W\) is required of \(U\) beyond joint definition and the stated finiteness. The sign of \(J_\alpha\) is unrestricted. Finally \(\log z\le z-1\).

**Lines 86 to 106, (4). Correct.** With \(\lambda=\log(s/(1-s))\), the two derivatives are \(\partial_\lambda r=r(1-r)\) and \(\partial_\lambda\log A_s=r-s\). Normalizing the tilt gives the covariance term \(p\operatorname{Var}_\nu r\). Dominated convergence gives both endpoints. The mean constraint and its complement yield the displayed odds ratio. Strict positive covariance of \(\xi,A_s^\alpha\) gives \(u>0\), hence \(s<q\). The identities \(\operatorname{Var}_\nu r=w\rho\) and \(E_\nu r(1-r)=w(1-\rho)>0\) give \(0<\rho<1\).

Independence of the observations makes the unconditional labels independent. The count mass \(P\) is binomial, \(EW=1\), and its numerator is \(s^k(1-s)^d e_k(\xi)/\prod A_s\). Put \(b_s=(s/q)^q((1-s)/\delta)^\delta\). Then
\[
 W=b_s^n X/\prod A_s,\qquad
 r e^{\delta u}+(1-r)e^{-qu}=b_s A_q/A_s .
\]
Taking log moments under the tilt cancels \(np\log b_s-n\log E A_s^p\) on subtraction, with sign \(-\Delta\) in (4). Jensen applies to the power inside the expectation. The claimed \(g''\) is \(w e^{-u}/(q+\delta e^{-u})^2\ge w e^{-u}\) for \(u\ge0\). Twice integrating with both initial values zero gives \(g\ge w\psi\).

**Lines 108 to 123, (5) and (6). Correct.** The label densities relative to \(\nu\) are \((1-r)/\delta\) and \(r/q\). Reweighting by \((1-r)^\alpha\) leaves a density proportional to \(A_s\) under the original law, with mean posterior \(s\). This gives the ratio in (5). The numerator is \(E_\nu(1-r)^p/\delta\ge\delta^\alpha\), and the denominator is at most \((E_1(1-r))^\alpha=(\delta(1-\rho))^\alpha\).

Under density \(W\), concavity of the power \(\alpha\) gives \(EW^p\le K^\alpha\). Also \(K\le1/P\). For two label vectors the conditional loss and gain probabilities are \(x=\delta(1-\rho)\), \(y=q(1-\rho)\). Given a fixed first vector the two counts are independent. Their product law depends only on its size, so the same holds given size \(k\). Joint probability of two counts equal to \(k\) is \(P^2K\). This gives the equality probability formula, and \(K(0)=1\).

The adjacent mass ratio in line 118 follows from both binomial factors. Summing gives \(\rho E J^2=\mu^2-\mu(x+y)m\), hence the displayed variance identity. The decreasing likelihood ratio is proportional to \((d-j)/(j+1)\) on the common support. Comparing the two means gives
\[
 (EJ^2-m)/m\le(km-EJ^2)/(k-m),\qquad
 \operatorname{Var}J\le m(1-m/k).
\]
Writing \(b=\mu-m\ge0\) yields \(b[\mu+\rho m(1-1/k)]\le\rho m(1-x)\), hence \(b\le\rho(1-x)\). For the first binomial, \(1-\rho\) times the log derivative of its mass is \((\mu-j)/(1-x)\), with \(y\) replacing \(x\) for the second. Averaging gives line 121. As \(x\ge y\), the bound is \(2\rho\). Its integral after division by \(1-\rho\) is \(2(\ell-\rho)=2\psi(\ell)\).

## Section 3. Uniformity in length, order and signal

**Lines 127 to 131, (7). Correct.** Failure of eventual simultaneous comparison supplies a sequence of arbitrarily large lengths and a strict violation at some \(k,p,a\) at each length. The order can vary freely. The audited upper comparison and Section 1 reduce it to \(k\ge2,\ c\le\alpha<1/2\). By (4) through (6),
\[
 pv\psi(\alpha\ell)\le pv\psi(u)\le C<\log EW^p
 \le\alpha\log K\le2\alpha\psi(\ell)\le2\alpha\ell .
\]
Since \(\psi(x)/x^2=\int_0^1(1-s)e^{-sx}\,ds\) decreases, \(\psi(\alpha\ell)\ge\alpha^2\psi(\ell)\). Here \(\psi(\ell)>0\). This excludes even equality in \(p\alpha v\ge2\). The lower bound follows from \(cv=A\delta^2\ge1/8\). In particular \(\alpha/c<16\).

Pass to \(q\to q_0\), a constant integer \(k\) or \(k\to\infty\), and \(\alpha\to\alpha_0\in[0,1/2]\). For growing \(k\), \(v=k\delta\to\infty\), \(\alpha\) is between \(1/(8v)\) and \(2/v\), and \(\alpha_0=0\). Dividing (7) by \(\alpha\ell\) gives \(\psi(\alpha\ell)/(\alpha\ell)<2/(pv)\). Strict increase and the expansion at zero give \(\alpha\ell=O(1/v)\), hence bounded \(\ell\). Also \(\psi(u)=O(\alpha/v)=O(\alpha^2)\), so \(u=O(\alpha)\). For fixed \(k\), \(q_0=0,\ \alpha_0\ge1/(2k)\) and \(P\to e^{-k}k^k/k!\) by the binomial formula. The \(P\) bound in (6) bounds \(\psi(u)\), hence \(u\), and (5) bounds \(\ell\). Thus a further subsequence has \(\rho\to\rho_0<1\). We may take \(t\) convergent in the extended half line. This permits oscillating original sequences.

| Limit of \(k\) | \(q_0\) | \(\rho_0\) | Time limits covered | Argument |
|:--|:--|:--|:--|:--|
| Infinite | Positive | Positive | Finite and positive | (8), (9), local limit |
| Infinite | Zero | Positive | Infinite | (5), (9), local limit, with no time restriction needed there |
| Fixed | Zero | Positive | Infinite | Label density and (6) |
| Infinite | Positive | Zero | Zero | (16) and positive proportion coefficient |
| Fixed or infinite | Zero | Zero | Zero or finite positive | (16) or lognormal limit |
| Fixed or infinite | Zero | Zero | Infinite | Density bound and the gain in \(\eta\) |

Fixed \(k\) forces \(q_0=0\). For \(q_0=0\) bounded times give \(E_1r\to0\) uniformly in the allowed orders, as \(r\le s\xi/(1-s)\) and the label one density is proportional to \(\xi A_s^\alpha\). For \(q_0>0\) the next argument bounds time, and the limiting posterior is nonconstant exactly at positive time. These implications account for all omitted combinations. A limit at either order endpoint, or at the sufficient condition boundary, is allowed whenever compatible with the inequalities.

### Section 3.1

**Lines 135 to 149. Correct.** For \(q_0>0\), \(u=O(\alpha)\to0\) implies \(s\to q_0\). In the numerator defining \(u\), tilting by \(\xi\) changes the mean of \(Z=\log\xi\) to \(t/2\). Log Jensen gives \(u\ge\alpha(t/2+\log s)\) since \(EA_s^\alpha\le1\). Thus \(t\) is bounded. For fixed current \(s,t\) expand each log expectation of \(\exp(\alpha\log A_s)\) at exponent zero. Its second derivative is a tilted variance uniformly bounded on the resulting compact sets, by Gaussian exponential moments and a positive lower bound on \(1-s\). This yields \(u/\alpha\to D(t)\) without differentiating the varying \(s\). The tilt converges to \(A_q\) of mean one, giving the indicated mixture and posterior, including their second moments.

Now \(q,t\) denote limits. The relation \(z=1-\rho=E_0r/q\) follows by the conditional label densities. Put \(\lambda=\log(q/\delta)\). For \(t>0\), adding the two normal densities gives a density in \(h=Z+\lambda\) proportional to \(e^{-(h-\lambda)^2/(2t)}\cosh(h/2)\). The odds of \(+y\) against \(-y\) given \(|h|=y\) are \(e^{2y\lambda/t}\). Since \(r=(1+\tanh(h/2))/2\), the conditional mean is precisely \((1+\tanh(y/2)\tanh(y\lambda/t))/2\). It is nonincreasing and at most \(1/2\). Weighting by the decreasing \(1/(4\cosh^2(y/2))\) increases its expectation weakly from \(q\). Under label one the added weight is proportional to \(1-r\), yielding \(m\le E_1r=q+\delta\rho\). The weak inequalities cover \(q=1/2\).

**(8), lines 151 to 162. Correct.** Denote the \(r(1-r)\) weighted law by \(Q_b\). It is also label zero weighted by \(r/(qz)\) or label one weighted by \((1-r)/(\delta z)\). Applying the drifted heat derivatives to \(F'=r,\ F''=r(1-r)\) yields
\[
 2D'=E_1(2r-r^2)+E_0r^2
 =1-\delta z(1-m)+qzm=1-z(\delta-m).
\]
For \(r'=r(1-r)\), \((r''-r')/2=-r^2(1-r)\). Thus
\[
 \ell'=-\partial_t\log E_0r=E_{Q_b}r(1-r)\le m(1-m).
\]
Subtracting \(m(m-q)\) from the expression for \(2\delta D'-2m(1-m)\) leaves \((\delta-m)(\delta\rho-m+q)\ge0\). Both functions are continuous at zero and vanish there. The density and differentiation argument is used on \(t>0\), followed by integration to the endpoint.

### Section 3.2

**(9), lines 166 to 170. Correct.** With \(e=-\log(1-\rho_0)>0\), (8) gives \(\liminf\delta u/\alpha\ge e\) for positive \(q_0\), and (5) does so when \(\delta\to1\). For growing \(k\), \(u\to0\), hence
\[
 C/\alpha\ge (1+o(1))\frac{p\alpha v}{2\delta^2}
             (\delta u/\alpha)^2,\qquad
 p\alpha v/(2\delta^2)\ge pA/2\to1/4.
\]

**Lines 172 to 186. Correct.** The sum of \(r_i-q\) has variance \(v\rho\) and bounded centered increments, satisfying Lindeberg as \(v\to\infty\). The sum \(V\) of the conditional variances has mean \(v(1-\rho)\) and variance at most \(v\) by independence and \(0\le r(1-r)\le1\). Thus \(V/v\to1-\rho_0>0\) in probability.

For deterministic Bernoulli rows of parameters \(b_i\), set \(v_i=b_i(1-b_i)\). Their absolute centered third moments are at most \(v_i\). At each fixed \(y\) the log of the product of the centered characteristic functions at \(y/\sqrt V\) is \(-y^2/2+O(|y|^3/\sqrt V+y^4/V)\) for large \(V=\sum v_i\). Each squared modulus is \(1-4v_i\sin^2(y/(2\sqrt V))\). The product modulus on the inversion interval is bounded by \(e^{-2y^2/\pi^2}\). Extending by zero outside gives convergence in \(L^1\) to \(e^{-y^2/2}\). The inversion phase has modulus one for every location. This proves the stated local limit uniformly in the integer, and uniformly over all rows with sufficiently large variance, since any contrary selection would itself be a diverging variance array. Thus the conditional error is \(o_{\Pr}(1)\), and \(\sqrt vP\to(2\pi)^{-1/2}\) by the unconditional version. Taking the ratio gives precisely the displayed \(W_\infty\).

The second moments are bounded by (6). The difference quotient is \(x\log x\int_0^1 x^{s\alpha}\,ds\) at positive \(x\), with value zero at zero. This yields local uniform convergence and the \(O(1+x^{3/2})\) bound for \(\alpha\le1/4\), hence uniform integrability. Since \(EW=1\), the same first order limit holds for the log. Weighting the standard Gaussian density by \(W_\infty\) gives \(N(0,1-\rho_0)\), of mass one and second moment \(1-\rho_0\). Thus the entropy limit is \((e-\rho_0)/2=\psi(e)/2<e^2/4\) by the strict integral bound for positive \(e\). This is a strict gap against (9).

**Fixed \(k\), line 188. Correct.** The bounded time argument forces \(t\to\infty\). The label one density in log odds is the translated normal stated there times \((1+e^h)^\alpha\), up to normalization. Bounding the tilt between half and all of \(1+e^{\alpha h}\) bounds its normalized density by twice a mixture of two densities of variance \(t\) with means separated by \(\alpha t\). This proves the uniform \(2/\sqrt{2\pi t}\) bound. Its mass on each fixed interior posterior interval vanishes. The mean \(E_1r\to\rho_0\) determines the two limiting endpoint masses. As \(\alpha_0>0\), the functions \((1-r)^\alpha\) converge uniformly there and on the full interval. Label zero has \(E_0r\to0\), so (5) gives \(u\to e\). The cost lower limit exceeds the upper bound on the log moment by at least \([k+(k-2)\alpha_0]\psi(e)>0\).

### Section 3.3

**Lines 192 to 214, (10). Correct.** The moments of \(z=(r-q)/\sqrt w\) follow by rescaling. Under weighting by \((r-q)^2/(w\rho)\), \(\eta,h\) are the mean and second moment of \(r-q\), hence \(\eta^2\le h\le1\). Here \(v\ge1,\ b_*=(1-1/n)v\ge3/4,\ (n-2)w\ge1/2\). These lower bounds matter when \(q\to0\).

For each prescribed indicator the ratio of posterior to prior probability is \(1+z_i(I_i-q)/\sqrt w\). Averaging the product over the uniform slice gives \(W=\sum c_j e_j(z)\). Products indexed by different subsets have zero inner product by a singleton coordinate. For \(L_i=(I_i-q)/\sqrt w\), \(L_i^2=1+(\delta-q)L_i/\sqrt w\). Expanding \(E[(\sum_i L_i)\prod_{i=1}^jL_i]=0\) proves the recurrence for \(1\le j<n\), including
\[
 c_0=1,\quad c_1=0,\quad c_2=-1/(n-1),\quad
 c_3=2(\delta-q)/((n-1)(n-2)\sqrt w).
\]
Thus \(EP_j^2=\binom nj c_j^2\rho^j\), \(EU^2=S=A\rho^2\), and \(EP_3^2/S=B\rho\) with the stated \(B\). The second moment count argument uses only the mean and variance of the posterior. Revealing an independent label with probability \(1/2\) produces the required \(\rho=1/2\), including allowed posterior endpoints in this auxiliary construction. Hence \(\sum_j\binom nj c_j^2 2^{-j}\le\exp(2\psi(\log2))\) uniformly. For \(j\ge4\) multiply by at most \((2\rho)^4\) at small \(\rho\), proving (10).

**Lines 216 to 224, first two parts of (11). Correct.** Write \(N_j=\binom nj\), \(m_i=Ez^i\). Ordered edge counts give
\[
 \begin{aligned}
 -(n-1)^3EU^3&=N_2m_3^2+6N_3\rho^3,\\
 (n-1)^4EU^4&=N_2m_4^2+18N_3m_4\rho^2+36N_3m_3^2\rho+90N_4\rho^4 .
 \end{aligned}
\]
On three vertices two doubled incident edges give \(3\cdot6\) choices. A triangle with one repeated edge gives \(3\cdot12\). On four vertices there are \(3\cdot6\) ordered doubled matchings and \(3\cdot24\) ordered four cycles. All remaining patterns have a singleton. Substituting \(m_3=\rho\eta/\sqrt w,\ m_4=\rho h/w\) and dividing by \(S\) gives the exact cube expression and \(h^2/b_*^2\) as fourth power leading term. The errors are \(O(\rho h/(nw)+\rho^2)=O(\rho h+\rho^2)\).

**Lines 226 to 235, last part of (11). Correct.** With \(s\) shared indices and \(b\) constants, the union loses \(b\) coordinates, giving \(m=j+2-s-b\). For each feasible support the exact number of ordered choices of the pair, the \(j\)-subset and the constants is
\[
 \binom{n-m}{b}\binom{m}{s-b}\binom{m-s+b}{2-s}.
\]
Choose the vanished indices outside, then the remaining squares, then the coordinates exclusive to the pair. The rest are determined. This is at most \(C(j+2)^4 n^b\). Different supports are orthogonal, while on one support the triangle inequality suffices, even if a centered square correlates with a singleton. Since \(\|z^2-\rho\|_2^2\le\rho h/w\), the norm before the common coefficient is bounded by \(\rho^b(\rho h/w)^{(s-b)/2}\rho^{(j+2-2s)/2}\).

For \(m\ge j\) the binomial ratio is at most \(n^{m-j}\). For \(m<j\) there are at most two factors each at most \(j/(n-j+1)\le j(j+1)/n\). Combining with the support count and \(1/(n-1)\) leaves the exponent \(b+(m-j)/2-1=-(s-b)/2\) of \(n\). The exponent of \(\rho\) after extracting \(\|P_j\|_2\) is \(1-(s-b)/2\). This gives line 232 also when \(c_j=0\), by direct multiplication. For \(s-b=0,1,2\) the residual factors are bounded by \(C(\rho+h)\) using \(nw\ge1\). The series of \((j+2)^6(2\rho)^{j/2}\) from \(j=3\) is \(O(\rho^{3/2})\), uniformly for \(\rho\le1/4\).

**Lines 237 to 249, (12). Correct.** Put \(D_0=W-1=U+H\). The linear terms in \(D_0U^2\) in (3) combine with \(-2D_0^2U\) to give \(-2HD_0U-(1-\theta)D_0U^2\). The rest is \(H^2+\theta D_0^2U^2\). Set \(b=\rho+h\). The norms of \(H,U^2,HU\) are respectively \(O(\rho^{3/2}),O(\rho b),O(\rho^{3/2}b)\). Dividing the bounds for \(EHD_0U,EHU^2\) by \(S\) gives \(O(\sqrt\rho b)\) each. The difference in squared norms of \(D_0U\) and \(U^2\) costs \(O(\sqrt\rho b^2)\) after division. The fourth moment errors \(O(\rho h+\rho^2)\) also fit. Finally \(K-1=S+EH^2,\ 1+\beta/p=2/p,\ (1-\theta)/p=1/3\). These yield all coefficients and signs of (12). There is no additional division by a vanishing order parameter in these errors.

**Lines 251 to 260, (13) and (14). Correct.** For \(D=(r-q)/\delta\), the four moments under the ordinary and squared deviation laws are as stated since \(E D^2=w\rho/\delta^2\). The conditional density difference is \(-D/q\). Using \(ED=0\),
\[
 -E[D(1-D)^\alpha]/q
 =\frac{\alpha}{q}E\left[D^2\int_0^1(1-yD)^{-\beta}\,dy\right].
\]
The label zero expectation is \(E(1-D)^p\). Dividing gives (13). Jensen gives a denominator at least one, and the tangent inequality for \(x^\alpha\) in line 78 gives its upper bound \(1+\alpha q\rho/\delta\). The integrand is convex in \(D<1\). Its integrated Taylor coefficients of degrees one through three are \(\beta/2,\ \beta(\beta+1)/6,\ \beta(\beta+1)(\beta+2)/24\). The fourth remainder is nonnegative even for \(D<0\), and the cubic coefficient is at most \(1/4\). This proves both lower bounds with \(C_7=1/4\), without a uniform upper bound on the fourth derivative near \(D=1\).

**Lines 261 to 268, (15). Correct.** From (7), \(\psi(u)=O(\alpha\rho^2/v)=O(\alpha^2\rho^2)\), so \(u=O(\alpha\rho)\) uniformly on violating sequences. Differentiating \(g''\) gives \(g'''(0)=w(1-2q)\ge0\). For small \(u\) the denominator \(q+\delta e^{-u}\) is bounded below uniformly, so \(g^{(4)}(u)/w\) is bounded. This gives \(g\ge w(u^2/2-O(u^4))\). Now \(cv=A\delta^2\) gives the first line of (15), and \(-\log(1-z)\ge z+z^2/2\) at \(z=1-e^{-u}\) gives the second.

### Section 3.4

**Lines 274 to 285, (16). Correct.** Put \(\epsilon=\sqrt t,\ b=s(1-s),\ L=((1-2s)G^2-1)/2\). For the log odds increment \(x=\epsilon G-\epsilon^2/2\), every positive logistic derivative is the first derivative times a bounded polynomial in the logistic value. The first is \(be^x/(1-s+se^x)^2\le b e^{|x|}\). The derivatives of the unnormalized power are bounded by constants times \(e^{2|x|}\), and \(EA_s^p\ge1\). Fixed order Gaussian moments bound the Taylor remainders in every required \(L^j\) uniformly in \(s,\alpha\) for small \(\epsilon\). Thus \(r=s+b(\epsilon G+\epsilon^2 L+O_{L^j}(\epsilon^3))\) and the density is \(1+ps\epsilon G+O_{L^j}(\epsilon^2)\).

In particular \(EL=-s\), so \(q=s+b(\alpha s\epsilon^2+O(\epsilon^3))\) and \(w/b=1+O(t)\). The third centered moment divided by \(b^3\epsilon^4\) is
\[
 3E[G^2(L-\alpha s)]+ps\,EG^4+O(\epsilon)
 =3(1-3s-\alpha s)+3ps+O(\epsilon)=3(1-2s)+O(\epsilon).
\]
Equivalently centering subtracts \(3(EL+ps)\), exactly canceling the tilt part. The variance and fourth centered moment divided by \(b^2\epsilon^2,b^4\epsilon^4\) tend uniformly to 1 and 3. The fifth absolute centered moment is \(O(b^5\epsilon^5)\). Thus \(E_*|D|^3=O(b^3\epsilon^3/\delta^3)=o(\rho)\), and the other three formulas in (16) follow by division. This works even if \(q\) shrinks arbitrarily fast.

**Lines 287 to 298. Correct.** For \(t\to t_0\in(0,\infty)\) and \(\rho\to0\) one must have \(q\to0\). Then \(s\le q\), and \(r/s=\xi/A_s\le2\xi\). On bounded time intervals all fixed moments including the tilt are dominated. Hence \(q/s\to1\), and \(r/q\) converges in moments as stated. For \(D_t=e^{t_0}-1>0\), the second and third centered lognormal moments are \(D_t,D_t^2(e^{t_0}+2)\). Thus \(\rho\sim qD_t,\ \eta/\rho\to e^{t_0}+2,\ h=O(q^2),\ E_*|D|^3=O(q^3)\). Constants here may depend on a compact positive time interval. The separate expansion (16) covers approach to zero.

For positive \(q_0\), the denominator error in (13) is \(o(\rho)\). The two numerator gains in (14) are \((3(1-2q_0)/(2\delta_0)+o(1))\rho\) and \((q_0/\delta_0+o(1))\rho\), with \(\delta_0=1-q_0\). Squaring and using \(\alpha/c\ge1\) gives the displayed coefficient \((3-4q_0)/(1-q_0)\ge2\). The upper coefficient is at most \(2/3+o(1)\). For zero \(q_0\), the denominator error is still \(o(\rho)\), \(\eta/\rho\ge3-o(1)\) and \(h=O(\rho)\). The logarithmic correction in (15) gives the additional \(\alpha\) after squaring. The lower coefficient \(3\beta+\alpha\ge2\) beats \(2\beta/3+8/(3kp)+o(1)\) since \(B=4/(3k)+o(1)\). Indeed for \(k\to\infty\) the upper limit is \(2/3\). For fixed \(k\ge3\) it is at most \(14/9\), and for \(k=2\) the limit \(\alpha_0\ge1/4\) makes it at most \(1/2+16/15<2\). The errors in (12) are \(o(\rho)\) throughout these cases.

**Lines 300 to 310. Correct.** At \(t\to\infty,\rho\to0\), necessarily \(q\to0\) and \(\mu=E_1r=q+\delta\rho\to0\). The log odds length of \([l\mu,L\mu]\) tends to \(\log(L/l)\) for fixed \(0<l<L\). The uniform density estimate of line 188 applies even as \(\alpha\to0\). Sending \(L\to\infty\) after using Markov above \(L\mu\) gives \(r/\mu\to0\) in probability under label one. The reciprocal diverges in probability, hence its mean \(\mu/q\) diverges by truncation. A bounded subsequence of \(E_1[(r/\mu)^2]\) would force uniform integrability despite \(E_1(r/\mu)=1\), a contradiction. Thus \(q=o(\mu)\), \(\rho\sim\mu\), and
\[
 \eta/\rho=(E_1r^2-3q\mu+2q^2)/(\delta\rho^2)\to+\infty .
\]
The bound \(x^2-x\le q+q^2\) on \([-q,1]\) gives \(h\le\eta+q+q^2\le(1+o(1))\eta\). Under squared deviation weighting \(\eta\le1\). Now (13) gives \(F\ge1+\beta\eta/2-o(\eta)\) since \(q\rho=o(\eta)\), so (15) gives \(1+\beta\eta-o(\eta)\) as a lower bound. In (12) the \(\rho\) terms and the remainder are \(o(\eta)\). Using \(\eta^2\le\eta,\ h^2\le(1+o(1))\eta,\ b_*/k\to1,\ \theta/p\le2/3\) bounds the upper gain by \(\beta\eta(1/(3k)+2/(3k^2))+o(\eta)\le\beta\eta/3+o(\eta)\). The separation after division by \(\eta\) is at least \(1/3-o(1)\), including when \(\eta\) has a nonzero limit. This exhausts the sequences needed for Theorem A.

## Section 4. Every balanced length

### Section 4.1

**Lines 314 to 330, (17). Correct.** For \(n=2k\ge4\), \(c=1/[2(n-1)]\le1/6,\ A=nc\). Set \(\sigma_i=2I_i-1\) and \(x_i=\log\xi_i/2\sim N(-b,b)\). Then \(2I_ix_i=x_i+\sigma_i x_i\) and \((1+\xi_i)/2=e^{x_i}\cosh x_i\), proving both factorizations. Tilting by the common exponential raises the mean by \(pb\) to \(\alpha b\). Removing that mean from the balanced linear form leaves it unchanged. Dividing \(e^{\sigma x}\) and \(\cosh(x+\alpha b)\) by \(\cosh x\) gives \(1+\sigma z\) and \(\cosh(\alpha b)+z\sinh(\alpha b)\). The common power of \(\cosh x\) goes into the centered tilted law. Thus the two normalizers cancel in (17), \(EW=1\) by symmetry and independence, and Jensen gives the bound on \(C\). Equivalently choose \(\log(s/(1-s))=-2\alpha b\) in Section 2. Then \(2r-1=\tanh(x_i-\alpha b)\) in the original coordinates. Under the tilt this has the centered symmetric law here, so \(E_\nu r=1/2\).

**Lines 332 to 337, variance part of (18). Correct.** \(\tau=\operatorname{Var}(z^2)\in[0,\rho(1-\rho)]\). For the potential \(V\) in the proof, \(V'/x=1/b-p\tanh(x)/x\) increases in \(|x|\) by concavity of \(\tanh\) on the positive axis. The covariance under weighting by \(x^2\) gives \(E[x^3V']E[x^2]\ge E[xV']E[x^4]\). The two integration by parts identities give \(Ex^4\le3(Ex^2)^2\), even when \(V\) is locally nonconvex. For \(y=x^2\), \(f(y)=\tanh^2\sqrt y\) is increasing and \(f(y)/y\) is decreasing for the same reason. The normalized difference changes sign at most once and has mean zero. Subtracting the sum's value at the crossing from the increasing normalized sum makes their product nonpositive. Integration proves \(Ez^4/\rho^2\le Ex^4/(Ex^2)^2\), giving \(\tau\le2\rho^2\).

**Lines 339 to 348, time part of (18). Correct.** For \(Z_j=E_{N(0,b)}\cosh^j x\), write \(\rho_j\) for the corresponding tilted mean of \(\tanh^2 x\). Since \((\cosh^j)''/\cosh^j=j+j(j-1)\tanh^2 x\), the heat equation gives \(2(\log Z_j)'=j+j(j-1)\rho_j\). Also \(1-\rho=Z_{-\beta}/Z_p\), so subtraction gives exactly line 341. Gaussian tails justify the differentiations and boundary terms.

Integration by parts with \(\tanh x\) gives \(Ex\tanh x=b(1+\alpha\rho)\ge\rho\) since \(x\tanh x\ge\tanh^2 x\) pointwise. Under the negative tilt \(E_-\tanh x V_-'=1-\rho_-\) and \(E_-(V_-')^2=E_-V_-''=1/b+\beta(1-\rho_-)\). Cauchy Schwarz gives lines 345 to 346. Rearranging,
\[
 1+(1+\beta)\rho_-^2\le(1/b+2+\beta)\rho_-,\qquad
 \rho_-\ge\frac{b}{1+(2+\beta)b}\ge\frac{\rho}{1+3\rho}\ge\frac{\rho}{4}.
\]
The middle step uses \(b\ge\rho/(1+\alpha\rho)\) and \(\alpha+\beta=1\). Hence \(\ell'\le1+\rho[p\alpha/2-\beta(1+\beta)/8]\le M\). At \(b=0\) the continuous extension has \(\ell=0\).

**Lines 350 to 354, (19). Correct.** The expression inside the maximum besides zero is \((3\alpha^2+7\alpha-2)/8\). It is negative through \(1/6\). There \(M=1\) and \(\alpha\ge c\) suffices. On \([1/6,1/2]\) the maximum is convex. Its value after adding 1 at the endpoints is \(1,41/32\). At the right endpoint \((41/32)^4<3\) and \(41/32<9/7\). The concave comparators in the proof dominate throughout and \(c\le1/6\) gives both claims.

### Section 4.2

**Lines 358 to 363. Correct.** Taking coefficients in \((1-y^2)^{n/2}\) gives the stated \(c_l\) for even degrees, with odd coefficients zero, and \(a_l=\binom{n/2}{l/2}^2/\binom nl\). This gives \(a_0=a_n=1,\ a_2=A\), symmetry and ratio \((l-1)(n-l+2)/(l(n-l+1))\). Its comparison to one is determined by \(2l-n-2\), proving the interior bound. Since \(A/(1-\rho^2)\ge(1/2)/(9/25)>1\) in this range, the infinite geometric tail from \(n\) covers the last term. Using instead \(a_l\le1\) gives \(\log K\le-\log(1-\rho^2)\le\ell\).

**Lines 365 to 376, (20). Correct.** For \(z\ge0\), \(\log(1+Az)/A\) decreases by concavity. Evaluating at \(A=1/2\) gives the first inequality. I checked the 12 term rational log sums with tail \(2x^{25}/[25(1-x^2)]\) at \(x=4/13\) and \(2/3\). They give \(\log(17/9)<0.64,\ 1.6<\log5<1.61\). Thus the second inequality holds strictly at \(4/5\). Its left derivative with respect to \(\ell\) is \(2\rho/[(1+\rho)(1-\rho^2/2)]\le2\rho\) because the denominator is at least one. The function \(\ell-2\rho\) is positive at \(4/5\) and increasing thereafter.

Let \(L(y)=\log\cosh y\). Convexity gives increasing \(L(y)/y\) on positive arguments. By (19), \(\alpha/M\ge c\) and \(p/M\ge1+c\). Therefore
\[
 C/\alpha\ge n(p/M)\ell\,\frac{L(\alpha\ell/M)}{\alpha\ell/M}
 \ge n(1+c)L(c\ell)/c .
\]
Since \(\tanh y\le y\), twice integrating \(L''\ge1-y^2\) gives the stated quartic lower bound. For \(\ell\le4\), \((1+c)(1-16c^2/6)\ge1\) follows from \((8/3)c(1+c)\le14/27\). Thus \(C/\alpha\ge A\ell^2/2\ge\log K\). The scalar lower bound \(n(1+c)L(c\ell)/c\) is at least \(8A\ge4\) at 4 and its ratio to \(\ell\) increases. This continues the comparison for \(\ell\ge4\) using \(\log K\le\ell\). Equation (6) applies.

### Section 4.3

**Lines 380 to 393, sufficiency of (21). Correct.** All expectations in this step use the actual tilted law. Only the coefficients of (3) change. Indeed
\[
 J_\alpha-J_c=\frac{\alpha-c}{3}(EWU^2-EW^2U^2)\le(\alpha-c)S/3 .
\]
By (22) \(EWU^2=SD_2\le S\). The factor \(\beta/p\) is decreasing and lies in \([0,1]\). For \(J_c\ge0\) the term involving \(J_c\) is bounded above by its value at \(c\), and for \(J_c<0\) by zero. This proves the bound with the maximum in (21).

The positive log series gives \(\ell\ge\rho P_{11}(\rho)\) and increasing \(\ell/\rho\). The preceding log bound gives \(\ell/\rho<2.1,\ \ell^2<3\). Use monotonicity of \(L\) to substitute \(b\ge\ell/M\) before using the quartic bound. This gives
\[
 C/R\ge A\ell^2\,\frac{h_0}{M^2}
 (1-\alpha^2\ell^2/(6M^2))
 \ge A\ell^2\sqrt{h_0}(1-\alpha^2\ell^2/6).
\]
Here \(1\le M\le h_0^{1/4}\). With \(d_\alpha=\alpha-c\), \(\sqrt{h_0}-1=d_\alpha/(\sqrt{\alpha c}+c)\ge2d_\alpha\). The remaining factor is at least \(7/8\), its decrease from replacing \(c\) by \(\alpha\) is at most \(d_\alpha/3\), and \(\ell^2/6\le3\rho^2/4\). Hence the gain is at least \((7/4-1/3)d_\alpha\ge d_\alpha/3\). Using \(\ell^2\ge\rho^2P_{11}^2\) on the first term and \(\ell^2\ge\rho^2\) on the gain pays exactly the required upper bound on \(L_\alpha\).

**Lines 397 to 420, (22). Correct.** In this subsection \(r=\rho,\ x=1/(n-1)\) and \(T_0=\min(2r^2,r(1-r))\) denotes the local variance bound. Symmetry makes \(1,z,z^2-r\) mutually orthogonal with squared norms \(1,r,\tau\). Write \(m=n-l\) for the complement size of a fixed set of \(l\) singletons. In \(WU\), the three possibilities have coefficients
\[
 \begin{aligned}
 d_0&=-x[\tbinom l2 c_{l-2}+lm r c_l+\tbinom m2 r^2 c_{l+2}],\\
 d_1&=-x[l c_l+(m-1)r c_{l+2}],\\
 d_2&=-x c_{l+2}.
 \end{aligned}
\]
For zero remaining squares the pair contributes two, one or zero singletons, the other coordinates of that pair becoming constants. For one specified square the other coordinate is among \(l\) singletons or the \(m-1\) unused coordinates. For two specified squares the pair is determined. Terms outside the feasible range vanish. The ratio \(c_{l+2}/c_l=-(l+1)/(m-1)\) when available and its reverse give \(d_0=c_lD_l,\ d_1=-xc_l[l-(l+1)r]\) with precisely the quadratic \(D_l\) in line 400. Summing squared norms for this singleton set gives
\[
 r^l(d_0^2+m\tau d_1^2+\tbinom m2\tau^2d_2^2)
 =r^l c_l^2(D_l^2+V_l(\tau)).
\]
This checks the denominator \(2(m-1)\) and \(V_n=0\). Taking inner products with \(W-1\) and \(U\) selects singleton patterns of degrees at least two and exactly two, respectively. This gives both first line identities of (22). Substitution gives \(D_2=1-(1-x)(2r-3r^2/2)\), between zero and one since \(0\le2r-3r^2/2\le2/3\).

**Lines 424 to 438, (23) and (24). Correct.** The excess at degree \(n\) in \((K-1)/S\) over the corresponding term with \(a_n=A\) is \((1/A-1)r^{n-2}\le r^2\). Extending the other bound geometrically yields \(1/(1-r^2)+r^2\). Applying \(3c^2/4\le1/48\) to the target and multiplying by \(1-r^2>0\) gives exactly (23).

The \(l=0\) term is \((D_0^2+V_0(T_0))/S=Ar^2+2xT_0+x^2(T_0/r)^2=M_0\). The ratio \(T_0/r\) is \(2r\) through \(1/3\) and \(1-r\) thereafter. All coefficients of \(\tau,\tau^2\) in the norm are nonnegative. With \(\gamma=1-c,\ f=(2-c)/3\), the degree two correction in \(J_c/S\) is \(1-2D_2+(1-f)D_2+fD_2^2+fV_2=(1-D_2)(1-fD_2)+fV_2\). Adding \(f M_0\) accounts for degree zero. For \(l\ge4\), combining the variance with its correction gives numerator \(2-2\gamma D_l+\gamma f(D_l^2+V_l)\) over \(1+c\). Thus (24) includes every contribution with exactly the stated normalization.

**Lines 440 to 459, (25). Correct.** Subscripts \(N,n\) distinguish the parameters at 128 and at the actual length. Direct expansion gives
\[
 2(n-1)(D_l-D)=-l(l-2)(1-r)^2+2lr-(2l-1)r^2 .
\]
The last two terms together are nonnegative on \([0,1]\), and at most \(2lr\). Thus \(D^-\le D_l\le D^+\) using \(x_N\), with \(D^-\ge0\) because \((l-2)x_N<1\) through degree 62. In particular \(D_2\ge D\) at degree two. Also \((n-l)x_n^2\le x_N\) and \((n-l)/(2(n-l-1))\le1\) for \(2\le l\le n-2\), so \(V_l\le V^+\). The formula for \(M_0\) decreases in \(n\) termwise.

At degree two, \(0\le D\le D_2\le1,\ f_n\ge f_N,\ \gamma_n/(1+c_n)\le1\). Hence \((1-D_2)(1-f_nD_2)\le(1-D)(1-f_N D)\), and the variance multiplier is bounded by \(2/3\). For \(4\le l\le62\) the numerator in (24) is
\[
 2-\gamma_n/f_n+\gamma_n f_n[(D_l-1/f_n)^2+V_l]>0
\]
since \(2-\gamma_n/f_n=(1+c_n)/(2-c_n)\). Dropping the denominator increases it. The negative term is at most \(-2\gamma_N D^-\) since \(\gamma_n\ge\gamma_N\). The positive quadratic and variance term is at most \((2/3)((D^+)^2+V^+)\). Finally \(y_2=1\), and each successive ratio contains the decreasing factor \(1+1/(n-l+1)\), so \(y_l(n)\le y_l(N)\).

For \(l\ge64\), the bracket in \(D_l\) can be written \(l(n-l)(1-r)^2+l+(n-l)r^2\), showing nonnegativity. Convexity bounds its maximum by \(l(n-l+1)\) or \(n\). Thus \(D_l\le l\). For \(l<n\), \(T_0\le1/4,\ |l-(l+1)r|\le l\) give \(V_l\le x_n l^2/4+x_n^2(l+1)^2/16\le l^2\), and \(V_n=0\). With \(y_l\le2\) this bounds each term by \((4+8l^2/3)r^{l-2}\le4l^2r^{l-2}\). The ratio is at most \((66/64)^2(4/5)^2<7/10\). Summation gives at most \((40/3)64^2r^{62}\le14\cdot64^2r^{62}\). The target evaluated at \(c_N\ge c_n\) is smaller. These inequalities justify the single majorant uniformly up to \(r=4/5\).

### Independent certificate and comparison

**Lines 461 to 467 and the supplied Python certificate. Correct.** I wrote and ran `exact.py` from the report before reading the certificate. For each finite length it constructs the three coefficients \(d_0,d_1,d_2\) above directly from the binomial values of \(c_l\), computes the unnormalized variance and all three inner products, forms (3), and divides exactly by \(S\). This bypasses the simplified expression (24) in the implementation. It uses the closed binomial \(a_l\) in (25). For the signs it uses a direct change to the Bernstein basis. If \(P=\sum p_i r^i\) has cleared positive common denominator and the interval is \([a/m,b/m]\), the two integer sums used were
\[
 t_j=(b-a)^j\sum_{i=j}^d p_i\binom ij a^{i-j}m^{d-i},\qquad
 B_i=\sum_{j=0}^i t_j\binom{d-j}{i-j}.
\]
Indeed the first sum represents the affine substitution on \([0,1]\) after scaling by \(m^d\). The second gives the coefficients of the transformed polynomial in line 466 by substituting \(y/(1+y)\) and multiplying by \((1+y)^d\). Equivalently the original Horner recurrence multiplies the prior list by \(a+by\) and adds \(p_j m^{d-j}(1+y)^{d-j}\). Both sign tests are exact.

| Test | Intervals counted with multiplicity | Entries | Zero entries | Negative entries |
|:--|--:|--:|--:|--:|
| (23) | 1 | 27 | 1 | 0 |
| (24), even lengths 4 through 126 | 124 | 8,302 | 62 | 0 |
| (25), all even lengths from 128 | 2 | 130 | 1 | 0 |
| Total | 127 | 8,459 | 64 | 0 |

All zeros occur at index zero for intervals beginning at zero. Every other coefficient is strictly positive. The right endpoints are covered by the leading coefficients. The certificate's loop includes \(128\) once per piece, choosing the uniform polynomial at that length. The two arguments are exactly \(T_0/r=2r,1-r\) with the split at \(1/3\), and (23) uses the whole interval. Its denominator product is positive, the two shifted lists implement precisely the two multiplications just described, and all assertions ran enabled. `compare.py` ran the supplied script, then compared the rational polynomial objects from the independent calculation with those from the supplied script at every length and piece. All 127 were identical. In particular the terminal case \(l=n\), the degree zero term and the power \(r^{62}\) were checked.

## Independent numerical tests of the fractional moments

I used \(p_0=1+c(k,T)\) and \(p_1=p_0+10^{-4}\) at each of
\[
 a\in\{0.02,0.05,0.10,0.20,0.35,0.50,0.75,1,1.25,1.5,2,2.5,3,4,5,6\}.
\]
All 320 intervals for \(\Delta=\log EY^p-\log EX^p\) lie strictly above zero. Each minimum lower endpoint occurs at \(a=0.02\). The first four data columns below are lower bounds rounded down. The last column bounds the absolute error of the midpoint of the saved gap interval over both orders and all signals for that pair.

| \((k,T)\) | Minimum at \(p_0\) | Minimum at \(p_1\) | \(p_0,\ a=1\) | \(p_0,\ a=6\) | Maximum midpoint error bound |
|:--|--:|--:|--:|--:|--:|
| (2,4) | 9.479e-14 | 4.840e-13 | 9.517e-4 | 4.183 | 3.501e-4 |
| (2,5) | 1.037e-13 | 4.460e-13 | 1.237e-3 | 7.159 | 4.071e-4 |
| (3,6) | 4.684e-14 | 3.772e-13 | 4.872e-4 | 2.441 | 4.016e-4 |
| (3,7) | 5.523e-14 | 3.665e-13 | 6.225e-4 | 3.667 | 4.624e-4 |
| (2,8) | 5.504e-14 | 2.503e-13 | 1.014e-3 | 15.62 | 4.645e-4 |
| (4,8) | 3.056e-14 | 3.371e-13 | 3.205e-4 | 1.672 | 6.892e-4 |
| (5,10) | 2.255e-14 | 3.163e-13 | 2.373e-4 | 1.255 | 6.667e-4 |
| (2,50) | 4.755e-16 | 7.974e-15 | 3.253e-5 | 74.58 | 6.131e-4 |
| (10,30) | 1.183e-14 | 2.239e-13 | 1.540e-4 | 1.283 | 1.416e-3 |
| (20,40) | 4.480e-15 | 2.662e-13 | 4.708e-5 | 0.2474 | 6.194e-4 |

The smallest enclosure by lower endpoint is for \((2,50),p_0,a=0.02\),
\[
 4.75579132904367\cdot10^{-16}\le\Delta\le4.75579132904370\cdot10^{-16}.
\]
For each interval \([L,U]\) the absolute midpoint error is at most \((U-L)/2\) and its relative error is at most \((U-L)/(2L)\). The largest relative bound was below \(1.972\%\), attained at \((20,40),p_0,a=3\). At \(a=0.02\) it was below \(3.38\cdot10^{-12}\) for every test. The largest absolute half width was below \(0.001416\) at \((10,30),p_1,a=4\). The saved \(\log EY^p\) intervals have widths at most \(3\cdot10^{-30}\). The \(\log EX^p\) widths are below \(0.002832\). The principal uncertainty for moderate signals is bounding a fractional moment from finitely many integer moments. The high precision used for arithmetic does not imply equal precision in those bounds. The grid is a finite test, including for asymmetric pairs.

### Exact reduction and bounds on the noninteger power

The numerical method uses neither the quadratic correction nor the asserted threshold comparison. For any \(0<s<1\) let \(Z_s=EA_s^p\) and \(H=\Pr(N=k\mid\text{observations})\) under the tilted product law, with no prior normalization of \(H\). Here \(H\) denotes a probability in \([0,1]\). Direct expansion gives
\[
 \log EY^p=n\log Z_q,\qquad
 \log EX^p=n\log Z_s-p\log\left[\binom nk s^k(1-s)^{n-k}\right]+\log E_{\nu^{\otimes n}} H^p .
\]
The helper \(s\) can be chosen arbitrarily. A floating point scalar solve selects a convenient decimal \(s\), subsequently enclosed as that decimal. This introduces no root accuracy assumption. For \((20,40)\) the exact symmetric choice in (17) is used.

For \(m=10\) at \(k=2,3\), \(m=8\) at \(k=4,5\), and \(m=6\) at \(k=10,20\), compute the one dimensional integrals
\[
 b_j=E[A_s^p r^j(1-r)^{m-j}],\quad
 Z_s=\sum_{j=0}^m\binom mj b_j .
\]
At degree \(d\le m\), the probability of a given binary vector with \(i\) ones across \(d\) conditional label replicas is \(w_i=\sum_{j=0}^{m-d}\binom{m-d}{j} b_{i+j}/Z_s\). Then
\[
 E H^d=[x_1^k\cdots x_d^k]\left(\sum_{B\subseteq\{1,\dots,d\}} w_{|B|}\prod_{i\in B}x_i\right)^n .
\]
The integer convolution groups states by sorting the column counts. For a run of \(h\) equal counts, decrementing \(j\) has multiplicity \(\binom hj\). Only states still able to reach \(k\) are retained. For a scale \(D=10^{68}\) when \(a\le0.35\), \(10^{36}\) otherwise, each stored weight divided by \(D\) is a lower bound within \(2/D\), checked directly. Each convolution result is rounded down within \(1/D\). Since the true weights over all binary choices sum to one and the entries are probabilities, the maximum error after \(n\) steps is at most \(n(2^{d+1}+1)/D\). This gives two endpoints for each moment.

Let \(m=2j\). At \(j\) distinct positive nodes take the Hermite polynomial of degree at most \(2j-1\) matching \(x^p\) and its derivative. Its error, function minus polynomial, has the sign of the \(2j\)th derivative since the product of squared distances is nonnegative. That sign is positive for \(1<p<2\). This gives a lower bound using moments through \(m-1\). Interpolating \(x^{p-1}\) in the same way gives a negative error. Multiply by \(x\) to obtain an upper bound using moments through \(m\). Both extend by continuity to zero. The nodes for each rule come from approximate Gaussian quadrature using the moment matrices of \(H\) and of its law weighted by \(H\), respectively. The bounds hold for every such node choice. Positivity and distinctness were checked, and the polynomials were evaluated using interval arithmetic including the node powers and derivatives. This step gives explicit errors without any assumption about convergence of a multivariate quadrature rule.

### Scalar integration error

The arithmetic uses 92 decimal digits in the mpmath interval context and 100 digits for node selection. Enclosures rely on the interval library's outward rounding of the elementary functions and on exact integer operations. All integrals include the standard Gaussian density \(\phi\). For a complex displacement of the Gaussian variable by \(iy\), use \(|y|\le d_0=\min(5,1.5/a)\). Then \(|ay|\le1.5<\pi/2\) and the real part of \(A_s\) is positive. Also \(A_s(x)/\sqrt2\le |A_s(x+iy)|\le A_s(x)\). Thus each integrand is analytic in this strip and its absolute integral along either boundary is bounded by
\[
 M=2^{m/2}e^{d_0^2/2}e^{p(p-1)a^2/2}.
\]
This follows from \(|r|,|1-r|\le\sqrt2\) in the strip and \(A_s(x)^p\le1-s+s\xi(x)^p\) on the real axis. The bound also covers \(Z_q\). For mesh \(h\), the infinite trapezoidal sum has error at most \(2M/(\exp(2\pi d_0/h)-1)\). Indeed contour translation bounds the Fourier transform at frequency \(\omega\) by \(Me^{-d_0|\omega|}\). Summing nonzero harmonics of the periodized integrand proves the bound. The Gaussian tails justify periodization and the contour shifts.

The mesh satisfies \(d_0/h\ge33\) for \(a\le0.35\), at least 21 otherwise. Endpoints include the interval \([-B,B+pa]\) with \(B=20,16\), respectively. On the real axis the integrands are bounded by \((1-s)\phi(x)+s e^{p(p-1)a^2/2}\phi(x-pa)\), or its version for \(q\). Monotonicity in either outer tail bounds the omitted sum by \(2e^{p(p-1)a^2/2}\phi(B)/B\). Since \(p<1.25,\ a\le6,\ m\le10\), the combined discretization and tail errors per integral are below \(10^{-74}\) and \(10^{-42}\) in the two ranges. These allowances were added before normalization.

### Fourier computation for \((20,40)\)

With \(z=2r-1\) symmetric, \(H\) is the constant Fourier coefficient of \(\prod_{j=1}^{40}(\cos\theta+i z_j\sin\theta)\), where \(i\) denotes the imaginary unit. Every frequency is even and of absolute value at most 40. Each angular average is therefore exactly the average at \(\theta=\pi j/41,\ -20\le j\le20\). For \(d\) replicas, integrating the last angle first gives
\[
 E H^d=2^{-40}\binom{40}{20}
 \operatorname{Avg}_{\theta_1,\ldots,\theta_{d-1}}
 \left|E_z\left[(1+z)\prod_{j=1}^{d-1}(\cos\theta_j+i z\sin\theta_j)\right]\right|^{40}.
\]
Indeed the two last angle coefficients are conjugates by symmetry, each divided by two. The script sums all frequency tuples with permutation and simultaneous sign multiplicities, verified to total \(41^{d-1}\). It uses this identity at degrees 5 and 6 and compares degree 4 with the count convolution. All 32 degree four intervals overlapped.

The trigonometric coefficients use scale \(D_0=2^{180}\), and the even moments and subsequent squared powers use \(D=2^{180}\) for small signals or \(2^{110}\) otherwise. Each input rounded down has error at most two units, verified by interval evaluation. For the polynomial in \(iz\) each multiplication on real \(|z|\le1\) has exact factor of modulus at most one, input factor error at most \(4/D_0\), and coefficient rounding error at most \(6/D_0\) in value. After at most five steps the value error is at most \(51/D_0\), by iterating \(e_{j+1}\le(1+4/D_0)e_j+10/D_0\). Weighting by \(1+z\) has total mass one. The computed coefficient absolute sum is checked to be at most 6 in real units. Substituting even moments, using exact vanishing of the odd moments, and rounding the two components adds less than \(16/D\). Thus the complex error is below \(70/D\). Its exact modulus is at most one, so rounding the squared modulus gives error below \(150/D\). Computing its twentieth power by squaring and multiplication with downward rounding keeps the error below \(10^6/D\). For example each of the five subsequent multiplications sends a maximum error \(e\) to at most \(2e+e^2+1/D\). The average and prefactor cannot enlarge this bound. The script includes this allowance.

### Local reproducibility

All audit files are in `scratch/codex_night2o/`. The Python invocation for each file was `uv run --no-project --with numpy --with scipy --with mpmath --with sympy python file.py` using an offline local cache. `exact.py` performs the symbolic and independent rational checks. `compare.py` executes and compares the supplied certificate. `numerics.py` produces `enclosures.csv`, with interval endpoints for both log moments and their difference at every point. `stats.py` verifies coverage, signs and error bounds. `spot.py` evaluates four selected points.
