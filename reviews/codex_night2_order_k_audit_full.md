> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

# Referee report on codex_night2_order_threshold_k_full.md

## Theorem 1, sections 2 and 3

**(1) and the strongly Rayleigh implication. Correct.** For each fixed positive field the normalization is strictly positive on the whole finite probability simplex. The covariance constraints are closed there. Arbitrary intersections preserve closedness, so the admissible class is compact. Fields compose by multiplication. Fields on a marginal lift by setting the omitted weights to one, and deleting nonpositive off-diagonal entries increases the retained row sums. To condition on a feasible pattern, use weights \(M\) for prescribed ones and \(1/M\) for prescribed zeros. Each mismatch costs a factor \(1/M\), which proves convergence even for laws with zeros in their support.

Stability survives positive scaling. With the other arguments in the upper half-plane, the affine slice is a nonzero constant or has its root outside that half-plane. Thus \(\operatorname{Im}(F_i/F)\le0\). The boundary evaluation is regular near \(\mathbf1\) since \(F(\mathbf1)=1\). The right derivative with respect to the imaginary displacement of coordinate \(j\ne i\) is \(F_{ij}(\mathbf1)-q_iq_j=C_{ij}\).

On the diagonal, nonnegative coefficients give \(\deg F_i(s\mathbf1)<\deg F(s\mathbf1)\) whenever the numerator is nonzero. Stability, conjugation and positivity put the poles on the nonpositive real axis. The sign of the imaginary part on every upper semicircle forces simple poles with positive residues. Each resulting term \(as/(s+\lambda)\) has derivative \(a\lambda/(s+\lambda)^2\ge0\), including \(\lambda=0\). Differentiating the inclusion probability at one gives \(\operatorname{Cov}(I_i,\sum_j I_j)\). The zero numerator gives a zero row. The derivative argument for \(e_k\) works because the logarithmic derivative of the polynomial in the auxiliary variable has strictly negative imaginary part throughout the closed upper half-plane at every nonconstant stage.

**Lemma 1, (7). Correct.** After marginalization and deletion of deterministic coordinates, sizes zero and one are immediate. In total covariance the within-group term is nonnegative by induction for the two restrictions of \(g\). For binary \(I_i\) the between-group term is exactly \(b_i\operatorname{Cov}(I_i,g)\), with \(b_i=\operatorname{Cov}(N_J,I_i)/\operatorname{Var}I_i\in[0,1]\). If \(D<0\), then \(D\ge b_i\operatorname{Cov}(I_i,g)\) forces every \(b_i>0\). Summing gives \(D\le |J|D<D\) for at least two remaining coordinates.

**Lemma 2, (8). Correct.** Weighting by \(V^S\) shifts the selected Gaussians by \(\sqrt{t_i}\). Adding an index multiplies the corresponding argument of \(F\) by \(e^{t_i}\), so \(g\) increases for \(p\ge1\) and ignores zero times. Direct summation gives \(\mathbb E_\pi g=\mathbb E L^p\) and \(\mathbb E_\pi I_i g=\mathbb E L^pU_i\). Equation (7) therefore gives a nonnegative sum of the deviations over the active set. Only one nonnegative deviation is needed.

**Lemma 3, (9). Correct.** For \(B=1-r+rV\), the derivative of order \(j\) is \((p)_{\underline j}\mathbb E[(V-1)^jB^{p-j}]\). The bound \(B\ge\min(1,V)\) and all real lognormal moments justify the derivatives up to both endpoints. Convexity and \(m'(0)=0\) give the signs.

For \(3/2\le p<2\) and \(a>0\), \(m''''>0\), so \(D'=-rm'''\) can only change from positive to negative in the interior. With \(\alpha=p-1,\ \beta=2-p\), the moment ratios to \(\mathbb E V^{p-1}\) at orders \(p,p-2\) are \(e^{\alpha a^2},e^{\beta a^2}\). Hence \(D(1)/(p\mathbb E V^{p-1})=\beta(e^{\alpha a^2}-1)-\alpha(e^{\beta a^2}-1)\ge0\). This and \(D(0)=0\) give strict positivity inside, even at \(p=3/2\). For \(p\ge2\), substitute \(r(V-1)=B-1\). The subtracted expectation is \(\operatorname{Cov}(V,B^{p-2})\ge0\), so \(rm''\le(p-1)m'\). Strictness in (9) follows from \(m'>0\) for \(r>0,\ a>0\). At \(a=0\), \(m=1\).

**Lemma 4, (11). Correct.** Write \(A,B\) for the unnormalized numerator and denominator, with \(A=WB\). The normalization of the law cancels. The dependence on the selected coordinate is through \(x+\sqrt{t_i}Z_i-t_i/2\). Gaussian integration by parts gives \(2B_{t_i}=B_{xx}-B_x\), and likewise for \(A\). Subtracting \(W\) times the first equation from the second gives
\[
 2W_{t_i}=W_{xx}+(2B_x/B-1)W_x,\qquad B_x/B=h_i .
\]
Posterior derivatives are covariances and their derivatives of bounded indicators under the posterior law. Locally the remaining factors are bounded by a polynomial times \(\exp(c\sum |Z_i|)\). For time differentiation one can restrict to a neighborhood of any positive \(t_i\). Continuity down to zero uses domination directly.

**(12). Correct.** Along the normalized field, with \(r=q_j\) at zero,
\[
 r(x)=\frac{r+(e^x-1)\mathbb E I_iI_j}{1+(e^x-1)q_i}.
\]
Thus \(r_x=C_{ij}\) and \(r_{xx}=(1-2q_i)C_{ij}\) at zero. Substitution gives (12). For the index in (8), \(h_i-q_i\ge(p-1)q_i\). Since \(0\le-C_{ij}\le q_i r\), the expression is at most \((-C_{ij})q_i[rm''/2-(p-1)m']\le0\). This argument divides by no covariance or marginal probability.

**(10) and the maximum argument. Correct.** The product of the compact law class and time box is compact. The quotient is continuous since \(L>0,\ \mathbb E L^p\ge(\mathbb E L)^p=1\), with the same domination. At all times zero the penalized difference is zero. A positive maximum has an active index from (8). Both signs of its field are feasible even on a support face, so \(W_x=(m(r))_x\) and \(W_{xx}\le(m(r))_{xx}\). Comparing with \(t_i-h\) for \(h>0\) gives \(W_{t_i}\ge\varepsilon\), including at the upper endpoint. Equations (11) and (12) give \(W_{t_i}\le0\).

For \(q_i=0,1\) the field curve is constant, both field derivatives of \(W\) vanish, and (11) gives \(W_{t_i}=0\). For \(C_{ij}=0\), (12) is zero and the same contradiction with \(\varepsilon>0\) holds. For \(q_j=0,1\), \(U_j=q_j\) identically. No derivative at time zero or limit of maximizing indices is needed. Letting \(\varepsilon\) tend to zero at each fixed point proves (10).

**Theorem 1, (2). Correct.** Adding coordinate \(j\) multiplies \(L\) by \(1-U_j+U_j\xi_j\). Independence gives exactly the numerator of (10) after taking the moment. Iteration yields \(\prod_j m_j(q_j)=\mathbb E Y^p\). Equality in (10) is a global maximum of the unpenalized difference. At the uniform law \(C_{ij}=-q(1-q)/(n-1)<0\). When adding a second positive signal, (9) makes (12) strictly negative, contradicting the nonnegative time derivative. With at most one positive signal \(X=Y\).

## Theorem 2, sections 4 to 6

**(13). Correct.** A positive likelihood term bounds the inverse likelihood by an exponential linear in \(\sum|Z_i|\) on compact signal intervals. Derivatives through order eight are integrable, and symmetry removes odd powers. At zero the order \(j\) coefficient is polynomial in \(p\) of degree at most \(j\). Integer replica calculations therefore determine the real order coefficients.

Gaussian integration gives the exponent \(t\sum_{i<j}|S_i\cap S_j|\). Each fixed-size overlap has mean \(k^2/n\) and second factorial moment \(k^2(k-1)^2/[n(n-1)]\), giving variance \(v^2/(n-1)\). Edges sharing a set have constant conditional means and are conditionally independent. For the product law I obtained \(m_1=u_2/2,\ m_2=m_1+u_3+u_4/4,\ m_3=m_1+4u_3+19u_4/4+3u_5/2+u_6/8\) by expanding the powers of \(\binom M2\). The means agree. The variance difference before division by two is
\[
 R\left[nq^2(1-q^2)+2n(p-2)q^3(1-q)-v^2/(n-1)\right]
 =\frac{Rk^2d}{n^3}\left[2k(p-1)-\frac{d}{n-1}\right].
\]

**(14) and strictness. Correct.** The centered edge is a centered collision of two omitted indices. A vertex of degree one gives zero conditional expectation. Repeated edges contribute \(R(n-1)(n-2)/n^3\). The six orderings per triangle give \(6\binom p3(n-1)/n^3\). Subtracting these from \(n(m_3-3m_1m_2+2m_1^3)\) and dividing by six at \(p=1+1/[2(n-1)^2]\) gives
\[
 -\frac{R}{12n^5(n-1)}(6n^4-30n^3+43n^2-20n+3).
\]
At \(n=3+x\) the polynomial is \(6x^4+42x^3+97x^2+76x+6\). A fixed sufficiently small positive signal therefore violates (2) at this order and, by continuity, at some strictly larger order. This last step proves strictness for the infimum.

**(15). Correct.** Differentiation in the log odds of \(s\) gives \(\mathbb E_\nu r(1-r)+p\operatorname{Var}_\nu r>0\), with endpoint means zero and one. The label odds give \(e^u=\mathbb E[\xi A_s^\alpha]/\mathbb E[A_s^\alpha]\). Strict monotonicity for \(a>0\) gives \(u>0\), and \(\mathbb E_\nu r(1-r)=q\delta(1-\rho)>0\) with \(\rho>0\).

The labels are unconditionally independent Bernoulli variables of mean \(q\). Put \(c=(s/q)^q((1-s)/\delta)^\delta\). Extracting exactly \(k\) successes gives \(W=c^n X/\prod_i A_s(\xi_i)\). Also \(r e^{\delta u}+(1-r)e^{-qu}=cA_q/A_s\). Hence
\[
 \mathbb E_Q W^p=c^{np}\mathbb E X^p/(\mathbb E A_s^p)^n,\qquad
 e^C=c^{np}\mathbb E Y^p/(\mathbb E A_s^p)^n .
\]
Their log difference is \(-\Delta\). The power in \(C\) is inside the expectation.

**(16). Correct.** Under \(WQ\), \(\mathbb E_Q W^p=\mathbb E_{WQ} W^\alpha\). Jensen for the exponential gives the lower bound and concavity of the power \(\alpha\) gives the upper bound since \(\mathbb E_{WQ} W=K\). Applying convexity of the power \(p\) across observations gives \(pn g(u)\) below \(C\). Applying it to the two label values for each observation gives \(ng(pu)\) above \(C\).

**(17). Correct.** Weighting by \((1-r)^\alpha\) leaves a density proportional to \(A_s\) relative to the original law, so the new mean is \(s\). The ratio of the two conditional expectations in the text is \((1-s)q/(s\delta)\). The numerator is at least \(\delta^\alpha\) by convexity and the denominator at most \([\delta(1-\rho)]^\alpha\) by concavity. This gives \(u\ge\alpha\ell\).

For \(B=((1-r)/\delta)^\alpha\), both sides of \(q\) satisfy \((r-q)(1-B)\ge(r-q)^2(\delta^{-\alpha}-1)/q\) by the concave secant inequality. Taking expectations and using \(\mathbb E_\nu B\le1\) gives \(q-s\ge\delta(\delta^{-\alpha}-1)\rho\). Thus \(\log((1-s)/\delta)\ge-\alpha\rho\log\delta\) by log concavity and \(\log(q/s)\ge(q-s)/q\ge-\alpha\rho\delta\log\delta/q\). The sum is \(\alpha h\rho\) or larger.

**(18) and the conditional variance identity. Correct.** Conditional on the first label vector, the losses and gains use disjoint independent coordinates. Their distributions depend only on its count, so conditioning solely on count \(k\) preserves independence. Their probabilities are \(\delta z,qz\) with \(z=1-\rho\). The joint probability of two counts equal to \(k\) is both \(P^2K\) and \(P\Pr(B_1=B_2)\).

For \(k\le d\) the ratio of consecutive conditional masses gives
\[
 (1-x)(1-y)\mathbb E J^2=xy(kd-nm+\mathbb E J^2).
\]
Since \(kdxy=\mu^2,\ nxy=\mu z,\ 1-x-y=\rho\), subtraction gives \(\rho\operatorname{Var}J=(\mu-m)(\mu+\rho m)\), including at \(\rho=0\). The ratio of the two biased mass functions is proportional to \((d-j)/(j+1)\), decreasing for \(0\le j<k\). Their means give \((\mathbb E J^2-m)/m\le(km-\mathbb E J^2)/(k-m)\), equivalent to \(\operatorname{Var}J\le m(1-m/k)\). Here \(0<m<k\) for \(\rho<1\).

It follows that \(0\le\mu-m\le\rho m(1-x)/[\mu+\rho m(1-1/k)]\le\rho(1-x)/[1+\rho(1-1/k)]\). Differentiating each binomial mass gives
\[
 z(\log K)'=(\mu-m)\big[(1-x)^{-1}+(1-y)^{-1}\big]\le2\rho
\]
because \(x\ge y\). At \(\rho=0\) the two label vectors are independent and \(K=1\). Integration gives \(2(\ell-\rho)=2\psi(\ell)\). Also \(W\le1/P\) and \(\mathbb E_QW=1\) give \(K\le1/P\). Finally \(g''(x)=q\delta e^{-x}/(q+\delta e^{-x})^2\ge q\delta e^{-x}\) for \(x\ge0\). Integrate twice from zero to obtain \(ng(x)\ge v\psi(x)\).

**Theorem 2, (3). Correct.** Equation (13) rules out every order strictly below the lower endpoint and above one. For \(0<\alpha\le1/2\), \(\psi(x)/x^2=\int_0^1(1-t)e^{-tx}\,dt\) decreases. Thus \(C\ge pv\alpha^2\psi(\ell)\) whereas \(\log\mathbb E_Q W^p\le2\alpha\psi(\ell)\). The sufficient condition \(\alpha(1+\alpha)v\ge2\) persists at larger orders within this interval. Theorem 1 covers the rest. The endpoints coincide for \(k=1\). For \(\delta\) bounded below, both bounds are of order \(1/k\).

**(19) and the count test. Correct.** For \(\rho\le1/2\), \(2(\ell-\rho)\le\rho^2/(1-\rho)\). Otherwise \(b\le4b\rho^2\). Equation (17) gives \(C\ge pv\rho^2\psi(\alpha h)\), proving (19), and \(\psi(\alpha h)/\alpha\) is increasing. Under \(WQ\) the two binomials for \(M\) follow by fixing the labels of count \(k\). Conditional Jensen for \(W\log W\) gives the stated divergence bound. Strict violation persists under a small increase of order.

## Dense asymptotic, section 7

**(20), (21). Correct.** The characteristic function bound and the modal mass estimate give \(b=\frac12\log v+O(1)\). The independent difference has variance \(v z(2-z)=v(1-\rho^2)\), giving the claimed upper bound on \(\log K\). The error bound implies \(\operatorname{Var}_Q M\sim v\) even for bounded \(d\), while \(\operatorname{Var}_{WQ} M\le ne\). Uniform smoothing adds variance \(1/12\), giving the entropy estimate and (21). For bounded \(d\), the error count has mean \(ne=o(1)\) under either law. The binary divergence for \(M=k\) then gives \(D\ge b-o(1)\), since \(P\) stays away from zero and one.

**(22), (23), (24). Correct.** Translation, the Lipschitz bound and Jensen give (22). For \(t=O(H)\), replacing the Gaussian by its mean in each log expectation costs \(O(\alpha\sqrt t)=o(\alpha H)\). The maximum of the two affine log terms gives \(c+\min(c,1)\). The label-zero tilt changes the mean of \(r\) by a factor between one and \((1+e^{\alpha t})/(1-s)^\alpha=O(1)\). The two truncated Gaussian terms have rate \(-(c-1)^2/(4c)\) for \(c>1\). The first term alone gives zero rate at \(c=1\). For \(c<1\) the unweighted mean tends to one, forcing \(\rho\to0\). For (24) the label-one tilt relative to \(e^{(1+\alpha)Z}\) decreases, and the label-zero tilt relative to the original law increases. The derivative bound for \(r\) then gives the stated upper bound, retaining the factor \(t\) even for arbitrarily small signals.

**(4), (25), (26). Correct.** For \(c>1\) the derivative of \(f(c)/(1+c)^2\) has sign \(1+4c-c^2\). The cap gives the stated smaller maximizer. Evaluating at \(c=2\) and bounding separately by each branch gives (25). Under a violation, \(v\psi(u)<\alpha b\) bounds \(u\). Applying (17) and \(\log K\le B_0\rho^2\) then gives \(\alpha=O(b/(vH^2))\). The two bounds \(u=O(\sqrt{\alpha b/v})\) and \(u=O(1/v)\) give \(u=O(\alpha H)\) for \(b\le H\) and \(b>H\), respectively, using the assumed lower bound on \(\alpha\). Hence (22) gives \(t=O(H)\). The formula for \(g''/(q\delta)\) converges uniformly to one near zero, so (16) gives \(C\sim vu^2/2\) and (26).

**(5), (6). Correct at the requested level of review.** For \(c=0\), (24) gives \(\rho=o(t/H)\), contradicting (26) since \(v\alpha H^2\) stays bounded below. For \(0<c<1\) use \(\rho\to0\). At \(c\ge1\) and \(b/H\to0\), the upper bound uses \(\log K\le b\) and \(1+c\ge2\). For positive or infinite limiting \(b/H\), division by \(H\) gives the contradiction with \(M_\lambda\), including \(c=1\).

For the reverse inequality, a maximizing \(c>1\) gives a strict gap of \(\varepsilon M_\lambda(1+c)^2\) in the limiting comparison when \(\lambda>0\). When \(\lambda=0\), take fixed \(c>1\) sufficiently close to one. Then \(\ell/b\to\infty\), and the bounded and divergent \(b\) estimates both give \(D/b\to1\) along the respective subsequences. This proves the lower bound for every sequence by subsequence contradiction. For fixed \(d\), \(A\sim b/(2vH^2)\), \(v\to d\) and the stated Poisson limit gives (6). I found no unverified step affecting these conclusions.

## Independent numerical checks

* In small.py I integrated \((X/Y)^p\) against the product law weighted by \(Y^p\) using two whole-line trapezoidal meshes with shifted tail coverage. The 750 cases at \(n=2,3\) covered principal-minor laws and positively reweighted fixed sizes, all six requested orders \(1.5,1.6,1.9,2,2.5,3.2\), and unequal signals from \(0.045\) to \(6\). Every moment gap and all 1,950 individual posterior log gaps were positive. The largest change between meshes was \(3.72\cdot10^{-12}\).
* In precision.py two meshes at 55 decimal digits gave the same smallest posterior log gap \(1.20822189811\cdot10^{-15}\) for \(p=1.5,\ k=1,\ a=(0.045,0.071,0.09)\) and marginal probabilities approximately \((0.000979345,0.038658875,0.960361780)\), adding the first coordinate last. At \(n=2,\ k=1,\ a=(0.0001,0.00025)\) one unequal weighting gave \(\Delta=1.69287\cdot10^{-25}\).
* In extended.py another 360 cases at \(n=4,5,6\) used shifted Gaussian mixtures, scrambled Sobol points, and direct overlap sums for \(p=2\). These included weighted spanning trees of the complete graph on four vertices and their marginals. For reduced incidence matrix \(B\), expansion by minors gives the tree polynomial up to normalization as \(\det(B\operatorname{diag}(w_i z_i)B^\mathsf T)\). Its matrix has positive definite imaginary part for positive weights and all \(\operatorname{Im}z_i>0\). All 360 estimates of \(1-\mathbb E X^p/\mathbb E Y^p\) were positive.
* In heat.py all 68,040 increasing event tests on four coordinates passed. In 444 tests including deterministic and independent coordinates, Gaussian density differentiation versus field differentiation in (11) gave maximum absolute residual divided by \(W\) of \(1.78\cdot10^{-15}\). The smallest individual \(h_i/p-q_i\) was \(-0.3657\), with minimum active sum \(-1.67\cdot10^{-16}\).
* In algebra.py I interpolated the exact cumulants using the partitions of up to six omitted indices and direct binomial probabilities. This reproduced (13), (14) and the falling factorial coefficients. In counts.py, retaining a random number of labels and redrawing the rest gave another representation of \(K\). Exact Bernstein coefficients of \(2\rho K-(1-\rho)K'\) were nonnegative for all 400 pairs \(2\le n\le40,\ k\le n/2\). The variance and derivative identities passed 2,800 exact rational checks.
* In channel.py adaptive integration at 105 parameter settings checked the cost bounds, (17) and the scalar part of (18). Separate recursions for conditional counts and elementary symmetric polynomials checked (15) pointwise on 13,440 input vectors. The largest absolute log residual was \(6.83\cdot10^{-13}\) or less.
* In finite.py I integrated out the common Gaussian mean. The residual likelihood is \(V=e^{-vt/2}e_k(\exp(a(Z_i-\bar Z)))/\binom nk\), with \(\mathbb E X^p=e^{Rk^2t/n}\mathbb E V^p\). I used elementary symmetric recursion, three exact moment controls for small signals and sampling under the residual likelihood at larger signals. Each estimate used 12 independent Sobol scrambles of 8,192 points. For 15 pairs up to \(n=40\), all 60 upper endpoint estimates at \(a=0.13,0.75,1.6,3\) were positive. All 15 tests at three quarters of the lower increment with \(a=0.13\) were negative, as were the four critical tests for \(k=n-1,\ n=3,4,20,40\).
* At \(n=40,k=20,a=0.75\) the upper endpoint gave \(\Delta=0.0129169\) with estimated standard error \(0.00000923\). At \(n=40,k=1,a=0.75\) simulation alone was inconclusive. In laplace.py I used the Laplace transform \(\phi\) of one lognormal and integrated \([\phi(t/n)^n-e^{-t}]t^{-p-1}/\Gamma(-p)\) to obtain \(\mathbb E X^p-1\). Two integration ranges gave \(\Delta=1.42855105\cdot10^{-6}\) at \(p=1.5\). All numerical sign tests are diagnostic.

## Exact hypotheses

* **Theorem 1.** Finite \(n\ge1\), a probability law on subsets of \(\{1,\ldots,n\}\), and (1) for every strictly positive finite external field. The original marginals \(q_i\) define \(Y\). The noises are independent standard normals with deterministic finite \(a_i\ge0\) and the centering \(-a_i^2/2\). The order is real and finite, \(p\ge3/2\). A strongly Rayleigh law suffices. Support zeros, deterministic coordinates and zero signals are allowed. For the uniform law on \(k\)-subsets with \(1\le k<n\), strictness holds exactly when at least two signals are positive.
* **Bound (3).** Integers \(n\ge2,\ 1\le k<n\), the uniform law on all \(k\)-subsets, the same Gaussian model, and one common finite signal \(a>0\). The threshold is the infimum over real \(r>1\) such that (2) holds for every real \(p\ge r\) and every \(a>0\). The bound uses \(v=k(n-k)/n\) and has no density or limiting assumption.
