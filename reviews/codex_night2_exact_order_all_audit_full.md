> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Location in the proof | Verdict | Decisive check |
|---|---|---|
| 1, definitions, replica calculation, real orders | Correct | The ordered covariance count and the factor \(1/2\) in the second cumulant give exactly \(\alpha-c\). |
| 1, choice of tilt, conditional count, (1) | Correct | The powers of both normalizing constants cancel. The two Jensen inequalities have the required directions. |
| 2.1, inversion, commutation, (3) | Correct | The derivative of \(r/B\) with respect to \(r\) is \(1/(wH^2)\). |
| 2.2, reflection, support and skewness identities | Correct | The reflection argument gives the upper bound. Differentiating the tilted variance supplies the sign for the lower bound. |
| 2.2, \(\Phi\), (4), differentiated equation | Correct | The term \(F_rDb/w\) is essential and included. |
| 2.2, boundary extensions and maximum principle | Correct | Smooth division first in \(\sqrt t\) and then in \(b\) covers the corners. The coefficient bound is only needed on a compact rectangle away from the singular sides. |
| 2.3, boundary at \(q=1/2\) | Correct | Both integrations by parts and the chord giving \(m\) hold at the stated endpoints. |
| 2.4, stationarity and (5) | Correct | At nonzero height the entire argument of the quadratic shifts by \(qHR_0\). |
| 2.4, (6), minimization and (2) | Correct | Independent exact interpolation gives 420 nonnegative tensor coefficients. The possible loss is at most \(r^2/25\). |
| 3, hyperbolic bounds and (7) | Correct | The normalization is \(nwc=A\delta^2\). Both branches are controlled through \(D=8/3\). |
| 3, series and (8) | Correct | The denominator loss is at most \(2r^2/75\). The retained logarithm ends at power 23 before division by \(r\). |
| 3, weighted law, Taylor estimate and (9) | Correct | The negative argument remainder is at least \(1/(1-z)\). The denominator after the hyperbolic substitution is positive and at most one. |
| 4.1, conditional count and (10) | Correct | The adjacent probability ratio gives the variance identity and a decreasing likelihood ratio gives its upper bound. |
| 4.2, tangent, (11), continuation | Correct | The displacement used for the integrated tangent is enlarged in the safe direction. The lower comparison function has derivative greater than one at 3. |
| 5.1, (12) | Correct | The beta integral and square completion give all four factors, including the outside \(p\). |
| 5.2, (13), (14) and norms | Correct | Counting by the positions of the pair gives the three coefficients. Exact enumeration agrees for 20 asymmetric laws. |
| 5.3, (15), endpoint reductions and (16) | Correct | Convexity in \(h\) applies to the loss. The constant term uses a separate monotonicity argument. |
| 6.1, retained degrees and (17) | Correct | The first possibly missing mixed term is 137. The first possibly missing count term is 139. The bound in (17) is below \(0.008468\). |
| 6.2, logarithm and lower quadratic | Correct | Projected upper endpoints majorize the count cost. The negative linear coefficient is tested at its lower endpoint. |
| 6.3, tensor products, signs and Horner bounds | Correct | The code checks the nonconstant part of \(pG-\mathcal L\) divided by \(r\), through power 140 before division. |
| 7.1, points, fixed \(k\), subdivision | Correct | The homogeneous polynomial recurrence and the sign dependent denominator choices enclose the normalized coefficients. |
| 7.2, rectangle and (18) | Correct | Elimination telescopes for arbitrary chosen point coefficients with \(f_2=0\). |
| 7.3, finite precision arithmetic | Correct | The operands at all division sites are in range. Explicit conversions and signed 128 bit operations admit separate bounds. |
| 7.3, commands in the distributed report | Gap in reproducibility | The short source names and auxiliary scripts in that command block are absent from the reviews directory. The commands below use the supplied files and independent checks. |

## Theorem

> Let \(T\ge2\) and \(1\le k\le\lfloor T/2\rfloor\) be integers, let \(G_1,\ldots,G_T\) be independent standard real normal variables, and for a common real \(a>0\) set \(\xi_i=\exp(aG_i-a^2/2)\), \(X=e_k(\xi_1,\ldots,\xi_T)/\binom Tk\), where \(e_k\) is the elementary symmetric polynomial, and \(Y=\prod_{i=1}^T(1-k/T+(k/T)\xi_i)\). The smallest real \(r\ge1\) such that \(\mathbb E X^p\le\mathbb E Y^p\) for every real \(p\ge r\) and every \(a>0\) is \(1+(T-k)/(2k(T-1))\). The comparison holds at this order. For each fixed \(p\) strictly between 1 and this order the reverse inequality is strict for all sufficiently small positive \(a\). At \(p=1\) both expectations are one.

I audited sections 1 through 7 of codex_night2_exact_order_all_full.md and the two companion sources in reviews. The only upper order input for the interior pairs is the supplied comparison for \(p\ge3/2\), applied to uniform subsets and equal signals. For \(k=1\) it meets the obstruction exactly. For \(T=2k\) I use the known balanced result in codex_night2_exact_order_k_full.md as requested. The theorem concerns the common signal. It makes no assertion about the proposed local interpolation inequality.

## 1. Reduction

I use \(n=T\) and the report's notation, with \(r\) denoting posterior variance divided by \(w\) in the proof. For integer \(p\), each coordinate selected \(d\) times contributes \(\exp(t\binom d2)\). This proves the replica representation. There are \(R=\binom p2\) edges with expected overlap \(nq^2\) each. Disjoint edges are independent. At fixed size, conditioning on the common subset makes the two conditional means constant. The overlap is hypergeometric with variance \(kq\delta(n-k)/(n-1)=n^2w^2/(n-1)\). Under independent selection the variance is \(nq^2(1-q^2)\) and the covariance per shared pair is \(n(q^3-q^4)\). Each edge has \(2(p-2)\) ordered neighbors. Half the difference of variances is
\[
\frac{Rnq^2}{2}\left(1-q^2-\frac{n\delta^2}{n-1}+2(p-2)q\delta\right)
=Rnq^3\delta(\alpha-c).
\]
The constant and linear terms cancel. At \(a=0\) each likelihood equals 1, so differentiation of the powers and then of the logarithm gives polynomials in \(p\) through degree four in \(a\). The identities on positive integers determine these polynomials. On compact \(a\) intervals a single positive summand bounds inverse powers, and the derivatives through order six are dominated by a polynomial times \(\exp(C\sum |G_i|)\). Evenness gives the stated \(O(t^3)\) remainder. Every proposed threshold below \(1+c\) admits a violating \(p>1\). For the interior family \(c<1/(2k)\le1/4\) and \(c/\delta=n/(2k(n-1))\le5/16\).

In input log odds the posterior derivative is \(P(1-P)\) and the tilted score is \(p(P-q)\). The derivative of the output mean is positive, with endpoint means 0 and 1 by dominated convergence. Dividing the two tilted means gives the claimed logarithm \(u\). Its positivity follows by strict positive covariance of \(\xi\) and \(F_s^\alpha\). The posterior is nonconstant and strictly between 0 and 1, so \(0<r<1\).

Conditional count expansion gives the stated factor multiplying \(X/\prod F_s\). Put \(d_s=(s/q)^q((1-s)/\delta)^\delta\). Then \(W=d_s^nX/\prod F_s\) and \(Pe^{\delta u}+(1-P)e^{-qu}=d_sF_q/F_s\). Taking powers under the product tilt cancels \(d_s^{np}/(E F_s^p)^n\) in the ratio. This proves (1) with the indicated sign. Convexity gives \(C\ge pn g(u)\). The label construction gives \(EW=1\), so concavity under density \(W\) gives \(EW^p\le K^\alpha\).

## 2. Differential inequalities

### Independent variables and skewness

The Gaussian generator on the unnormalized integral is \((\partial_{xx}-\partial_x)/2\). Its logarithm gives \(L_t=(B+p q^2-q)/2=\alpha(q^2+wr)/2\) at fixed \(x\), since \(B=w-wr+pwr\). After inversion \(x_q=1/B\) and \(x_t=-L_{xt}/B=-\partial_q[\alpha(q^2+wr)/2]\). Thus \(u=\log(q/\delta)-x\) gives both derivatives in 2.1. Commuting them gives
\[
\frac{r_t}{wH^2}=1+\tfrac12(wr)_{qq}
=1-r+b r_q+\tfrac12 w r_{qq}.
\]
This is the reported \(r_t\) and the first equation of (3). For the second, \(U_{qq}=\delta[-br/(w^2H)+r_q/(wH^2)]-2r/B\). The \(r_q\) terms cancel in \(\mathcal D U\), leaving \(w+\delta br(1+\alpha r/2)+Br\). All interior differentiations have Gaussian exponential majorants. Inversion is smooth because \(B>0\).

Completing the square in the log odds density gives center \(x+\alpha t/2\). Reflection interchanges \(P,1-P\), and varying the center increases the mean by a positive covariance. Thus the center is nonpositive. At fixed absolute log odds \(y\), the two reflected weights give exactly the product of hyperbolic tangents in 2.2. The conditional mean and \(P(1-P)\) are both nonincreasing in \(y\). Their covariance is nonnegative. Expanding \(P(1-P)=w+b(P-q)-(P-q)^2\) yields \(wr(b-\eta)\ge0\) and, after multiplying by \((P-q)^2\), \(0\le h\le w+b\eta\).

Differentiating the centered square contributes \(2wr(b-\eta)\), and the score adds \(pwr\eta\). Therefore \(r_q=r(2b-\beta\eta-bH)/B\). Since \(Z_r=1/D\) at fixed \(q\), this gives both displayed expressions for \(v,r_q\). For the chain rule I obtain
\[
\mathcal DZ=\mathcal Dr/D+\tfrac12B^2\big((\log w)''+D'(r)r_q^2/D^2\big).
\]
Substitution yields \(\Phi\) as printed. At \(v=0\) it reduces to \(wH^2(1-\beta r)/r+b^2(1-\beta r-\alpha\beta r^2/2)\). Differentiating this expression in the direction \(\partial_q+(Db/w)\partial_r\) gives
\[
-\beta b\big[r(1-r)/w+4(1-r)^2+\alpha r(5-4r)+\alpha^2r^2\big].
\]
Each bracketed term is nonnegative. The differentiated operator adds \(BB_q v_q\) with total \(B_q=bH+w\alpha r_q\). The remaining differentiated right side is \(\Phi_vv_q+\Phi_q+\Phi_rD(v+b/w)\). The last two terms minus (4) are a polynomial in \(v\) with zero constant coefficient at each fixed \(q,r\). This also explains why their quotient by \(v\) stays bounded at its zeros. I checked these identities by exact symbolic differentiation in algebra.py.

### Boundary regularity and the sign argument

Write \(\epsilon=\sqrt t\). The bound on \(F_s^{-1}\) controls arbitrary fixed derivatives of the tilted moments of \(J\) on each compact interval in \(\epsilon\), including \(s=0\). The output mean map has derivative 1 there, since \(E\xi=1\), and is strictly increasing with positive derivative at all other relevant inputs. Inverting up to the boundary gives smooth one sided derivatives and \(s/q\to1\) uniformly on the compact time interval. The ratio in the proof follows from \(P=s+s(1-s)J\).

For \(J=\epsilon G+\epsilon^2 A_2+O_{L^j}(\epsilon^3)\), \(A_2=((1-2s)G^2-1)/2\), the tilt is \(1+ps\epsilon G+O_{L^j}(\epsilon^2)\). The mean coefficient at degree two is \(-s+ps\). The centered cube coefficient at degree four is \(3E(G^2 A_2)+3ps-3(-s+ps)=3(1-2s)\). The variance starts with \(\epsilon^2\). The lower coefficients vanish identically in \(s\), giving smooth quotients by \(\epsilon^4,\epsilon^2\) via the integral remainder. The divided variance stays positive. After substituting \(s(q,\epsilon)\) the divided cube vanishes on \(q=1/2\) for every \(\epsilon\), by symmetry and continuity. A spatial integral of its derivative divides it smoothly by \(b\), also at \(\epsilon=0\). At \(t=0\), \(s=q\), giving ratio 3. At \(q=0\), \(J=\xi-1\), giving \(e^t+2\) from the lognormal moments. Both corners at time zero have value 3.

On any finite time interval compactness gives a common neighborhood of the two sides \(t=0,q=0\) where the ratio exceeds 1. There \(v\le0\), and at \(q=1/2\) it vanishes. On the remaining closed rectangle \(w,r,1-r\) have positive minima, and \(v,r_q\) are bounded. Choose \(C_1\) above the upper bound of the polynomial quotient. At a positive maximum of \(e^{-C_1t}v\) the spatial gradient vanishes, curvature is nonpositive and the time derivative is nonnegative, including from the left at the top. The equation gives \(\mathcal Dv<C_1v\) while these signs give the reverse. Thus \(\eta\ge br\).

### Cost at the symmetric boundary

The center is zero, so \(x=-\alpha t/2,\ U=t/4=d_0\), and \(r=E\tanh^2Y_0\). For exponent \(s\) the logarithmic variance derivative of the normal integral of \(\cosh^s\) is \([s+s(s-1)E_s\tanh^2]/2\). Taking the difference for \(p,-\beta\) proves the formula for \(\ell'\). The pointwise bound \(\tanh^2y\le y\tanh y\) and integration by parts give \(r\le d_0(1+\alpha r)\). Under the other density \(E_-(V')^2=E_-V''\) and \(E_-\tanh y\,V'=1-r_-\). The boundary terms vanish by Gaussian decay. Cauchy Schwarz gives \(1\le(1/d_0+2+\beta)r_--(1+\beta)r_-^2\). Using \(d_0\ge r/(1+\alpha r)\) gives \(r_-\ge r/(1+3r)\ge r/4\).

Consequently \(\ell'\le1+\max(0,(3\alpha^2+7\alpha-2)/8)\). The polynomial is increasing, convex, negative at \(1/4\), and \(9/32\) at \(1/2\). The chord bound gives exactly the two pieces of \(m\). Integration starts at \(\ell(0)=0\). The parameter \(\alpha\) stays fixed throughout both differential arguments, so no derivative across its kink is needed.

### Interior cost and barrier certificate

At any spatial stationary point,
\[
0=-mU/\delta+m\delta r/B+2g_0r^2-F_0r_q/(1-r).
\]
Substitute \(mU=f+R_0\) and \(b-2\delta=-1\). This gives \(Br_q=(1-r)(m\delta r-y-qHR_0)/F_0\). The chain rule is
\[
\mathcal DR_0=m\mathcal DU-f_r\mathcal Dr+
\tfrac12B^2(f_{rr}r_q^2+2f_{qr}r_q),
\]
since the explicit \(f_{qq}\) vanishes. Here \(f_r=F_0/(1-r),\ f_{rr}=R_1/(1-r)^2,\ f_{qr}=-4g_0r\). Substitution gives exactly \(\mathcal P(y+qHR_0)\) in (5), including the linear \(bH\) term and the negative mixed derivative term. The logarithm gives \(\ell-g_0r^2\ge r-r^2/5\).

The supplied barrier program uses \(F_0^2\mathcal P'=bHF_0^2-R_1J+D_1F_0\) and the correct cleared first expression. Each change of basis uses \(\binom ij/\binom dj\), with positive common factors, rotating the processed index to the end. Its output for the derivative and value is respectively \(0,112000\) on the lower branch and \(0,7168000\) on the upper branch. These are minima over stored entries after scaling. Missing entries are zero. I recovered the full tensors separately by evaluating at equally spaced rational nodes and inverting the three Bernstein evaluation matrices. For value and derivative the degrees are \((5,8,2),(3,5,1)\). Of 162 and 48 entries, respectively 21 and 2 vanish on the lower branch, 11 and 2 on the upper. All others are positive.

Since \(1\le F_0\le27/20,\ R_1\ge1\), the constant second derivative exceeds \(1/2\). A negative initial slope of magnitude at most \(r/5\) costs at most \((r/5)^2/(2\cdot1/2)=r^2/25\). Thus \(\mathcal P(y)\ge3r^2/50\). At \(q=0\), \(s/q\to1\) gives \(u\to0\) and \(r=s^2(1-s)^2\operatorname{Var}J/w\to0\). At \(t=0\) both vanish, with joint continuity by the same formulas. On a finite closed strip \(\sup r<1\), so both arguments of \(\mathcal P\) and its derivative between them stay bounded. The shift costs at most \(C_0|R_0|\). At a negative minimum of \(e^{-(C_0+1)t}R_0\) the boundary data force an interior spatial point at positive time, giving \(\mathcal DR_0\le(C_0+1)R_0<C_0R_0\). This contradicts the shifted bound. This proves (2).

## 3. Cost conversion

For \(u\ge0\), \(q+\delta e^{-u}\le(1+e^{-u})/2\). The formula for \(g''\) follows by two differentiations. Integrating its lower bound twice gives \(4w\log\cosh(u/2)\). The derivative of the first hyperbolic comparison after clearing denominators is \(x(x\cosh x-\sinh x)/3\ge0\). The derivative of the second lower bound is \(x/(1+x^2/6)^2\le x/(1+x^2/3)\). The derivative of \(2\log\cosh x-\tanh^2x\) is \(2\tanh^3x\). All start at equality.

Inserting \(u\ge\alpha F/(m\delta)\) gives
\[
\frac C{RA}\ge\frac{nw\alpha F^2}{A\delta^2(m^2+\alpha^2 D)},\qquad
D=\frac{F^2}{24\delta^2},\qquad nwc=A\delta^2.
\]
Thus the first inequality in (7) has the correct scale. For \(D\le8/3\) the derivative \(D-1/\alpha^2\) is negative up to \(1/4\). Above it, \(m=23/32+9\alpha/8\), so \(m^2/\alpha+\alpha D\) is convex. The endpoint difference, right minus left, is \(2(41/32)^2-4+D/4<0\). The maximum on the full interval is \(1/c+cD\), proving (7).

For (8) the nonnegative series makes \(\ell/r\) increasing, giving \(f/r\le(4/3)\log4+21/40<12/5\) and \(f/\delta<18/5<8\). Five terms of the stated series for \(\log4\) give the lower bound and the remaining sum is at most \(4(9/8)/(11\cdot3^{11})\). Now \((cf/\delta)^2/24\le2r^2/75<r^2/30\). Apply \(1/(1+x)\ge1-x\) and keep powers 0 through 22 of \(\ell/r\), all nonnegative. Squaring preserves the bound.

For (9), the two conditional weights are \(1-D_0\) and \(1+\delta D_0/q\). Multiplying by \((1-D_0)^\alpha\) in the tilted law gives conditional means in ratio \(q(1-s)/(\delta s)\), using \(E\xi=1\). Their difference is \(-E[D_0(1-D_0)^\alpha]/q\). Subtract 1 inside the second factor and integrate the derivative to obtain the displayed \(1-e^{-u}\) with \(ED_0^2=qr/\delta\). The starred moments follow by weighting by \(D_0^2\).

The normalized Taylor remainder is \(\int_0^1 2(1-y)(1-yz)^{-2-\beta}dy\). It is at least 1 for nonnegative arguments. For \(z\le0\), \(2+\beta\le3\) gives the lower bound with exponent \(-3\), whose integral is \(1/(1-z)\ge1/(1+Q)=\delta\). Integration at \(z=yD_0\) supplies factors \(1/2,1/3\), hence the claimed bound on \(N_0\). Write \(A_0=E(1-D_0)^p\). The tangent inequality multiplied by \(1-D_0\) gives \(A_0\le1+\alpha qr/\delta\). In the exact expression for \(2\tanh(u/2)\) the denominator after clearing \(A_0\) is \(A_0-\alpha r N_0/(2\delta)\). It is positive by the identity for \(1-e^{-u}\), and at most one since \(N_0\ge1\ge2q\).

Using \(C\ge2pnw\tanh^2(u/2)\) now gives \(\alpha N_0^2/c\) after division by \(RS\). Squaring the lower bound and dropping its nonnegative quadratic excess gives the three factors \(\alpha,\alpha(1-\alpha),\alpha(1-\alpha)(2-\alpha)\), divided by \(c\). The first two increase, and the last is concave with value \(3/8\) at \(1/2\) above \(21/64\) at \(1/4\), increasing up to \(1/4\). All are bounded below by their values at \(c\). This proves (9) and validates the convex combination \(G\).

## 4. Large posterior variance

Conditional on the first vector with count \(k\), losses and gains are independent binomials with the stated probabilities by the joint success probability \(EP^2=q^2+wr\). Their law depends only on the count. Dividing the matching probability by the unconditional count probability gives \(K\). Taking adjacent ratios gives the printed recurrence. Summing it gives \(rEJ^2=\mu^2-(1-r)\mu M\), hence \(r\operatorname{Var}J=(\mu-M)(\mu+rM)\). For \(0<r<1\), \(0<M<k\) and \(z=\mu-M\ge0\).

On \(0,\ldots,k-1\) the ratio of the two size weighted laws is proportional to \((n-k-j)/(j+1)\), decreasing. Their means are \(M-1+\operatorname{Var}J/M\) and \(M-\operatorname{Var}J/(k-M)\). The resulting upper bound \(M(1-M/k)\) on the variance gives \(z(1+r+z/M)\le r(1-X_0+z/k)\). Dropping \(z^2/M\) yields the claimed denominator \(1+r-r/k>0\).

Each binomial log derivative in \(\ell\) is \((\mu-j)/(1-X_0)\) or its \(Y_0\) counterpart. Since \(X_0\ge Y_0\), averaging and using the last bound gives \(2r/(1+r-r/k)\). The slack in \(\sigma(1+r)\le1+r-r/k\) is \((1-r)/(2k)\). Integrating the unscaled bound \(2r\) from independence yields \(2(\ell-r)\). This proves both parts of (10) on the whole variance range. Revealing an independent Bernoulli label with probability \(r\) and otherwise reporting its prior indeed produces variance \(wr\).

For \(2r/(1+r)\) the first two derivatives in \(\ell\) are \(2(1-r)/(1+r)^2\) and \(-2(1-r)(3-r)/(1+r)^3\). The tangent at \(\log4\) thus has value \(6/7\) and slope \(8/49\). Integrating uses displacement \(\ell-\log4\), which is nonnegative and at most \(z=\ell-693/500\). Both integrated coefficients are positive. On \(\ell\le3\), \(z\le807/500\) and \(F=f_0+z=\ell+63b/160\le f\) because \(r^2\ge9/16\). Also \(F/\delta\le2(3+63/160)<8\). Multiplying (7) by \(\sigma pA/2\) and using \(2A=1+x\) gives precisely (11) as a sufficient condition for \(C\ge\alpha\log K\).

Above 3 the displayed \(L\) follows from the hyperbolic lower bound and (2). At 3 the derivation of (7) bounds this very function from below, giving \(L(3)\ge\sigma\log K\) there. Convexity follows by differentiating \(\log\cosh\) twice. For the derivative, first use monotonicity of \(\tanh\) to remove \(63b/160\), then use its rational bound. This gives the printed expression \(3\sigma pA\alpha/[cm^2(1+3\alpha^2/(4m^2\delta^2))]\). By (7) at \(D=0\), \(\alpha/m^2\ge c\). The function \(m^2-3\alpha\) decreases on both branches and ends at \(145/1024>0\). Thus \(3\alpha^2/(4m^2\delta^2)\le\alpha\). The derivative is at least \(3\sigma A>1\), whereas (10) bounds the other derivative by 1. This proves the continuation and the large variance comparison by (1).

## 5. Small posterior variance

### Fractional moment

The normalized Taylor remainder for \(y^\alpha\) has the stated integral by the second derivative. Expanding near 1 and integrating \(2(1-s)s^j\) gives \(2(2-\alpha)_j/(j+2)!=(2-\alpha)_j/(3)_j\), with rising factorials. These are the moments of the indicated beta law. The two integrals extend real analytically on \(y>0\) by local uniform convergence, with the quotient at 1 taken by continuity. Jensen for the reciprocal gives the lower bound with mean \(\theta\). The algebraic identity after multiplication by \(y\) is exact. With \(D=1-\theta+\theta y>0\), square completion has remainder \((y-1-DV)^2/D\). Thus
\[
EW^p-1\le\alpha(K-1)-\alpha\beta E[W(W-1)V]
 +\tfrac12\alpha\beta E[W(1-\theta+\theta W)V^2].
\]
The count ratio is bounded at fixed \(n,k\), so square integrability suffices. Apply \(\log z\le z-1\) and \(p/R=2/\alpha\). Since \(1-\theta=p/3\), (12) follows with its stated signs.

### Expansion and direct check

For \(I_i=1,0\) the likelihood factors are \(P_i/q,(1-P_i)/\delta\), both equal to the displayed affine factor. Average their product over a uniform subset to get \(W\). Distinct singleton supports are orthogonal by independence and centering. This proves the expansions for \(K,H_0\), since \(c_0=1,c_1=0\). Put \(U_i=(I_i-q)/\sqrt w\). In \(E[(\sum U_i)\prod_{i\le j}U_i]=0\), each repeated index contributes \(c_{j-1}+bc_j/\sqrt w\) by \(U_i^2=1+bU_i/\sqrt w\). Thus \(c_2=-x\). Normalization by \(\sqrt{\binom nj/A}\) gives \(v_2=-1\) and (13), because \(z_j^2=j(n-j+1)x\). This also proves \(V\) is the second degree part of \(W\).

I used \(a_0=\eta/\sqrt w,\ B_i=\zeta_i^2-r-a_0\zeta_i\). The second through fourth raw moments of \(\zeta_i\) are \(r,ra_0,rh/w\). Hence \(EB_i=E\zeta_iB_i=0\) and \(EB_i^2=r(h/w-r-a_0^2)=rT/x\). This yields all three norms even when the last is zero.

Fix a final set of \(j\) singletons. Each member of the pair from \(V\) that ends as a singleton was either absent in \(W\) or shared and reduced with multiplier \(a_0\). A disappeared member was shared and contributes \(r\). Each specified \(B_i\) forces a shared member with multiplier one. With no quadratic factors, choosing two, one or zero singleton positions in the pair gives the first line below. With one specified quadratic factor there are \(j\) singleton and \(n-j-1\) disappearing choices for the other member. With two, the pair is forced. Removing the common factor \(-x\), I obtain
\[
\begin{aligned}
L_{j0}&=\binom j2(c_{j-2}+2a_0c_{j-1}+a_0^2c_j)
 +j(n-j)r(c_j+a_0c_{j+1})+\binom{n-j}2r^2c_{j+2},\\
L_{j1}&=j(c_j+a_0c_{j+1})+(n-j-1)r c_{j+2},\\
L_{j2}&=c_{j+2}.
\end{aligned}
\]
Only feasible patterns enter. Write \(d_j=\sqrt{\binom nj/A}\). The three normalized coefficients are \(-xd_jL_{j0}=C_j\), \(-\sqrt{x(n-j)}d_jL_{j1}=-F_j\), and \(-\sqrt{\binom{n-j}2}d_jL_{j2}=-\sqrt{\binom{j+2}2}v_{j+2}\), with the \(T\) factors kept in the norms. For example \(d_j/d_{j+1}=\sqrt{(j+1)/(n-j)}\) gives the middle term \(j\sqrt{j+1}E_0v_{j+1}\) of \(F_j\), while \(m_j=x(n-j)\) on the feasible range. The same ratios in the first line give, in order, the multipliers
\[
-z_jz_{j-1}/2,\quad -(j-1)E_0z_j,\quad
-\binom j2E_0^2,\quad -jm_jr,\quad -jrE_0z_{j+1},\quad
-r^2z_{j+1}z_{j+2}/2
\]
on \(v_{j-2},v_{j-1},v_j,v_j,v_{j+1},v_{j+2}\). Summing the squared raw coefficients with multiplicities \(\binom nj\binom{n-j}l\) and norms \(r^j(rT/x)^l/S\) proves \(Z_2\). Inner products of \(WV\) with \(W-1,V\) give \(M,N_2\). This proves (14). The only potentially negative powers cancel because \(C_0=O(r^2), C_1=O(r), F_0=O(r)\).

I checked discrete.py against this derivation and ran it. It enumerates ordered samples and extracts the count probability from \(\prod_i(1-P_i+P_i z)\), computing \(V\) by the centered sum of pair products. On the formula side it uses direct hypergeometric coefficients. For \((n,k)=(5,2),(6,2),(7,2),(7,3),(8,3),(9,4)\) it uses the laws on \((0,q,1)\) with weights \(((1-q)/2,1/2,q/2)\) and on \((q/2,5q/4)\) with weights \((1/3,2/3)\). Through \(n=7\) it adds supports \(q(1/3,4/5,39/25)\) and \(q(1/4,19/16)\) with weights \((1/4,1/3,5/12)\) and \((1/5,4/5)\). All have mean \(q\) and nonzero third moment. All 80 comparisons were exact, including both signs of skewness and both zero and positive residual norm. For example the first law at \((5,2)\) gives \(H_0,M,N_2,Z_2=(188/135,85/108,13/24,353/432)\).

### Polynomial reduction

At fixed \(r,\eta\), \(T\) is affine in \(h\). The coefficient of \(T^2\) is nonnegative and its multiplier in (12) is positive. The cost \(G\) is affine in \(h\), so the difference in (15) is concave and its endpoint checks suffice. The extension is polynomial even for infeasible moments. With \(d=r+(1-r)s\), substitution gives \(e=(1-Q)d,\ h_1=\lambda[Q+(1-Q)e],\ E_0=B_0d,\ D_0=\lambda(x+B_0E_0)\). Thus \(C_j,T\) are at most quadratic in \(s\), \(F_j\) is affine, and the final degrees in \(s,\alpha\) are at most 4 and 2.

At \(r=0\) the contributions to \(Z_2\) for \(j=0,1,2\) are \(T^2,2E_0^2T,(1-E_0^2)^2\). With \(T=D_0-E_0^2\) their sum is \(1-2E_0^2+D_0^2\). Also \(H_0=1,\ M=N_2=1-E_0^2\). Hence
\[
[\mathcal L/p]_0=1+\beta E_0^2/3+\beta(2-\alpha)D_0^2/(3p).
\]
Both excess coefficients decrease with \(\alpha\). The constant cost is \(1+c(1-c)(e+(2-c)\delta h_1/3)\). At \(\alpha=c\), \(E_0^2=2ce^2,\ D_0=2ch_1\). Cancelling \(c(1-c)>0\) gives (16). At the lower endpoint \(e-2e^2/3\ge0\). At the upper endpoint the expression is concave in \(e\), so it suffices to check \(0,1-Q\). At 0 the factor removed is \((2-c)Q/3\). The extra test of the remaining factor also at \(Q=0\) is sufficient. No positivity of the individual tensor coefficients of this constant is required.

## 6. Finite arithmetic proof

### Tails

At \(R_*=49/50\), (10) gives \(K\le2500e^{-49/25}<400\), the strict inequality already following from the terms of the exponential through degree four. Thus \(\sum v_j^2R_*^j\le800\). The omitted count sum starts at 139, so at \(3/4\) its bound is \(400(75/98)^{139}<2.853\cdot10^{-14}\). No regularity of the coefficients between integer pairs is needed for these tails.

For fixed \(r\), Bernstein multiplication takes weighted averages with weights \(\binom ai\binom d{j-i}/\binom{a+d}j\) by multiplication of the basis functions. The weights sum to 1 by the binomial identity. This proves both product and elevation bounds. Since \(x=2cQ,\ B_0^2=2c(1-Q)^2\), \(B_0^2+x\le2c\le1/2\). The two quantities \(D_0,E_0^2+xr\) separately have coefficients in \([0,1]\), which suffices for \(|T|\) in coefficient norm. With \(U_j=\max_{|i-j|\le2}|v_i|\), the six terms of \(C_j\) give the multiplier \(j+2+2j\sqrt{j+2}+j^2/2+j\), at most \(j^2\) for \(j\ge137\) by division by \(j^2\) and monotonicity. The three terms of \(F_j\) give \(2j+2+j\sqrt{j+1}\le2j^{3/2}\) in the same way.

In degrees two in \(\alpha\) the factors for \(H_0,M,Z_2\) have absolute bounds \(2,2,1\). There is no \(N_2\) tail. After removing the constant and dividing by \(r\), a common majorant per omitted index is
\[
r^{j-3}U_j^2\left(2+2j^2+j^4+4j^3+\binom{j+2}2\right)
\le20(3/4)^{j-3}j^4 U_j^2 .
\]
This includes \(H_0\) even at 137 and 138 where it is retained. Each \(v_i^2R_*^i\) enters at most five windows at cost at most \(R_*^{-2}\) each. The ratio of successive \(j^4(75/98)^j\) is at most \((138/137)^4(75/98)<1\). These facts give exactly (17), evaluated with rational arithmetic as \(0.008467535553730535\) to the shown precision. Each discarded term vanishes at the origin before division. The bound is for Bernstein coefficients in \(s,\alpha\) at fixed \(r\), which is the needed quantity.

### Count comparison in the source

Line numbers refer to codex_night2_exact_order_all_certificate.cpp. Lines 214 to 245 sum from last through 2, giving \(\sum_{j=2}^{\mathrm{last}}\overline{v_j^2}(3/4)^{j-2}\) with outward rounding. The factor \((1+x)(9/16)/2\), the separate constant 1 and the added \(10^{-8}\) give an upper cap. The cap is tested against 3 before the logarithm. For the upper argument \(t_0\le1/2\), the omitted atanh series is bounded by \(t_0^{33}/(33(1-t_0^2))\le t_0^{33}\). The loop includes power 31 and leaves power 33. If upward rounding puts the argument above \(1/2\), 10 still exceeds \(\log 3\). Upper projections in this calculation need only preserve domination, including when subsequently multiplied by positive \(\sigma\).

Write \(l=\sigma\) times the logarithm bound, \(W_0=(1+x)\sigma(1+c)/4,\ U=c^2/(24\delta^2),\ h=1+Uf_0^2,\ i=2Uf_0,\ s=6/7,\ t=4/49\). Direct subtraction in (11) gives
\[
(W_0 f_0^2-lh,\ 2W_0 f_0-li-sh,\ W_0-lU-si-th,\ -sU-ti,\ -tU).
\]
The last two are nonpositive. With \(E=807/500\), replacing the quadratic coefficient by \(g=a_2+Ea_3+E^2a_4\) and dropping powers 3 and 4 lowers the polynomial. Lines 236 to 240 check positive lower endpoints for \(a_0,g\). If the lower endpoint of \(a_1\) is negative, the square of that endpoint controls every possible negative linear term. The strict discriminant test suffices. Lines 251 to 258 implement both endpoint checks of (16).

### Mixed comparison in the source

The program sets \(\mathrm{last}=\min(n,138)\) for finite inputs and 138 on boxes. The arrays have indices 0 through 140. The point calculation stops before a vanishing denominator, and unfilled entries of \(v,z\) are zero. The count loop needs no \(v_0\). Line 266 sets \(v_0=\sqrt{2/(1+x)}\) before the mixed calculation. Lines 165 to 175 use \(j=0,\ldots,\min(\mathrm{last},136)\), reading through \(j+2\). The positive parts give \(m_j,m_{j+1}\), including \(j=n\). At \(j=0\), the conditional expressions avoid negative array indices. At \(j=n-1,n\), missing higher factors vanish. For \(n=137,138\), the missing mixed terms are covered by (17).

Lines 157 to 161 encode the three degree two controls of \(E_0\) as constant and linear parts, and those of \(E_0^2\) as \(B_0^2(r^2,r,1)\). They subtract \(xr\) and add the selected \(D_0\) in \(T\). Lines 178 to 183 implement the six terms in \(C_j\) and the two endpoint squares and cross product for \(F_j^2\). The extra summand in \(V_j\) is \(rT\binom{j+2}2v_{j+2}^2\). The two nested indices implement the product rule with numerator weights \((1,2,1)\) and denominator \((1,4,6,4,1)\). For \(M,N_2\) the second factor is 1. For \(Z_2\) the starting exponents are \(j-2\) and \(j-1\), giving maxima \(j+2\) and \(j+4\). Negative exponents have exactly zero true coefficients. Division by the denominator weights starts at power 1 because the constant is proved separately. The stored power zero entries of these arrays are unnormalized and never used.

For a quadratic in \(\alpha\) the three controls are obtained by symmetric affine interpolation in each of two arguments \(u,v\), with \(\alpha\mapsto(u+v)/2,\ \alpha^2\mapsto uv\). Taking \((c,c),(c,1/2),(1/2,1/2)\) gives \(2,-(2-u-v),(1-uv)/3,(2-3(u+v)/2+uv)/3\) in (12). These are sufficient coefficient tests throughout the interval. The substitution is made in the expanded polynomial with moments treated as fixed parameters, which is valid because their entire allowed range is checked.

Lines 333 to 337 square the degree 22 series and include the factor \(1-r^2/30\). Lines 260 to 265 add the cross terms of \(7br/10\) and its square exactly once, with the same loss factor. The sole positive power from \(cG_2\) is linear, with degree four control \(c(1-c)(1-Q)(1-i/4)(1+\lambda b(2-c)/3)\), as in line 271. Lines 273 to 282 form \(pG-\mathcal L\), adding the \(M\) term and subtracting \(N_2,Z_2,2H_0\). The \(H_0\) term at power \(j\) uses \(v_{j+2}^2\). The two superfluous reads at 139 and 140 are of zero padding, so powers above 136 receive no retained \(H_0\). Power 0 was already handled in (16).

Horner starts at 140 and ends at 1, evaluating the quotient after constant subtraction. If the previous partial value is at least \(h\), multiplication by \(r\in[l,u]\) gives a lower bound \(\min(lh,uh)\), since \(l\ge0\). Line 283 takes 0 or the floor of \(3h/4\). Line 289 takes the floor of \(h(i+1)/64\) for negative \(h\) and \(hi/64\) otherwise. The 48 closed intervals cover through \(48/64\). The cap \(100S_0\) on their minimum can only decrease it. Requiring an integer strictly greater than \(\lfloor3S_0/100\rfloor\) suffices. This proves positivity after (17), including the continuous quotient at zero. Adding the constant gives (15). In particular \(p\log EW^p/(RS)\le\mathcal L\le pG\le pC/(RS)\), as required in (1).

## 7. Parameter coverage and arithmetic

### Fixed size and boxes

With \(t_1=1/k,\ qt_1=1/n\), the inputs in Data give \(x=1/(n-1), c=\delta x/(2q), B_0^2=b^2x/w,\ Q=q/\delta,\ \sigma=1-t_1/2\), using the nonnegative square root. For \(z=k/(n-k)\) one has \(x=z/[k+(k-1)z]\) and \(B_0=(1-z)/\sqrt{k+(k-1)z}\). Thus \(z_i^2=i[k+(k-i+1)z]/[k+(k-1)z]\). Clearing the product square root in (13) gives the printed \(P_j\) recurrence. At \(j=2\) the preceding term is zero. The finite branch uses \(m=n-k,\ A=B=k\) in the local integer notation. The cleared affine factor at index \(i\) is \(k(n-i+1)>0\) through \(i=\mathrm{last}\).

For the interval branch write \(z=(A+B y)/(m(1+y))\). Raising the homogeneous degree from \(j-2\) to \(j-1\) supplies the factor \(-j[(m-A)+(m-B)y]\). Raising from \(j-3\) supplies \(-jm(1+y)(p+t y)\), with \(p=km+(k-j+1)A,\ t=km+(k-j+1)B\). These are lines 90 to 96, including the middle coefficient \(p+t\). The recycled arrays begin at zero, and their active degrees increase, so entries beyond the current degree have never been populated. Dividing by the binomial numbers gives the Bernstein coefficients for \(y/(1+y)\) including the limiting endpoint. Lines 97 to 103 compare by exact cross products. For a lower negative numerator use the smaller denominator, for a lower nonnegative numerator use the larger one, and reverse for the upper bound. The squared binomial belongs in this denominator. The endpoint products enclose the positive affine factors, which stay positive through 138 because the smallest represented length is 192. The sentinel on a failed squared bound forces a split before verification. It cannot enter an accepted computation.

The finite loops start at \(n=5,k=2\), use \(2k<n\) and stop at \(n=191\). For \(2\le k<72,\ n\ge192\), the endpoints \(ki/[u(192-k)],k(i+1)/[u(192-k)]\) at subdivision count \(u\) map monotonically to \(q=z/(1+z)\). The two children cover the entire closed parent. The four residue classes partition these \(k\)'s. The upper depth test permits a final trial at 4096 parts. For \(k\ge72\), \(y=\sqrt{72/k}\) lies in \([0,1]\), \(q\le1/2\) and \(t_1=y^2/72\). Hence \(x\le1/143\), with positive \(z_i^2\) through 138. The square of the nonnegative \(y\) interval is monotone in its endpoints. Lines 316 to 327 split the less subdivided coordinate, \(q\) first on ties, through product \(2^{25}\). Both children are called unless the whole parent passes. The extra overlap below 192 is harmless. Any unsolved terminal box aborts.

### Elimination

Let \(a_l,b_l\) be the true multipliers and \(T_l=f_{l+1}a_l+f_{l+2}b_{l+1}\). Reindexing gives
\[
\sum_{l=2}^j T_l v_l
=\sum_{l=2}^j f_{l+1}(a_l v_l+b_l v_{l-1})
- f_3 b_2v_1+f_{j+2}b_{j+1}v_j
=\sum_{l=2}^j f_{l+1}v_{l+1}.
\]
The terminal term is structurally zero, so the unused multiplier at \(j+1\) may be assigned zero. Subtract \(\sum f_l v_l\), use \(f_2=0,f_{j+1}=1\), and obtain (18), including \(j=2\). The midpoint rounding toward zero merely chooses a common point coefficient for the identity. Every exact \(T_l\) belongs to its computed interval. Repeated use of a parameter can widen the enclosure, with validity preserved by induction. The largest index of \(f\) is 139.

### Integer safety

I audited the actual call sites, with \(S_0=2^{32}\). The following bounds also cover trials discarded during subdivision.

* Addition and negation use signed 64 bit endpoints. The runs use trapping signed arithmetic and enabled assertions. An integer constructor multiplies an int by \(S_0\) within the signed 64 bit range. Ordinary integer index products are small. In the fixed branch \(m\le4096\cdot190,\ A,B\le4096\cdot71\). Each \(km+(k-j+1)A\) or corresponding endpoint has magnitude below \(10^8\), their sum below \(2\cdot10^8\), and \(j(m-A)\) has magnitude below \(1.1\cdot10^8\). The larger multiplications already have a Boost integer operand. In the rectangle \(u\le8192,\ v\le4096\) and \(uv\le2^{25}\). The midpoint sum uses signed 64 bit addition, covered by the trap, and division by 2 is safe.
* Any signed 64 bit pair has product of magnitude at most \(2^{126}\), including the most negative endpoint. Its negation fits signed 128 bits. C++20 signed right shift rounds down. The four product minimum, and the negative floor of the negative maximum, therefore round outwards. The shifted results have a checked strict \(2^{62}\) bound before narrowing. A square may intersect the nonnegative half line, and pos also encloses the positive part where used for \(m_j\).
* Division asserts a strictly positive lower denominator. A numerator straddling zero is valid through the four products. No denominator straddling zero is divided by. Besides positive integers the denominators are \(1-qt_1,\ 2(1-qt_1),\ \delta,\ \delta(1-qt_1),\ 1+x,\ 1+c,\ 3(1+c),\ K_0+1\) and the large recurrence roots. Here \(q,t_1\le1/2\) on the represented domains, with at most a few grid units of excess. The first four lower bounds exceed \(1/3\) after rounding. The other nonroot lower bounds exceed \(1/2\). For the rectangle, even \(x\le1/143+10/S_0\) suffices and follows from \(q\le1/2,\ t_1\le1/72+1/S_0\), rounding \(qt_1\), the reciprocal and product upwards by at most one grid unit each. For \(3\le i\le138\) the concave quadratic \(i(1-(i-2)x)\) at this upper \(x\) exceeds 2 at both endpoints. Thus all reciprocal conversions fit, even using \(4S_0\) as a bound. The numerator \(S_0^2+y.a-1\) is below \(2^{65}\), and the lower and upper reciprocal quotients use reversed endpoints and floor and ceiling respectively.
* rat uses truncating quotients. Its lower formula would be unsafe for general negative nonintegral inputs. All its calls have \(a\ge0,\ b>0\), including \(4-s\), the subdivision endpoints and the logarithm constants. The largest denominator is \(10^8\), and \(a<10^6\) throughout. Both \(S_0a\) and \(S_0a+b-1\) fit. Signed recurrence numerators use ratio_sqrt instead.
* For root, \(0\le uS_0<2^{95}\) after clamping a possibly negative lower endpoint to zero for a known nonnegative radicand. The double square root seed is finite and below \(2^{48}\). Corrections and both neighboring squares fit signed 128 bits, and the two integer comparisons certify the floor. Adding 1 for the upper endpoint is safe also at exact squares. For ratio_sqrt the denominator is strictly positive, and the arbitrary precision integer quotient is asserted below \((10000S_0)^2\). Its integer square root fits before conversion, and both inequalities are checked. For \(a<0\), the interval \([-u-1,-u]/S_0\) is the correct reflection.
* Horner uses at most \(48\) times a signed 64 bit value in signed 128 bits. After shifting by 6 or multiplying by 3 and shifting by 2 the result fits signed 64 bits before conversion. The succeeding addition is checked by the trapping build. The comparisons with \(20S_0,100S_0\) and the integer threshold fit. No conclusion about 128 bit overflow or narrowing depends on the trap flag.
* span joins ordered endpoints. lower and upper are point projections, used in the directed comparisons explained in section 6. Debug conversion to double has no role in proof decisions.

## 8. Reproduction and independent arithmetic tests

The audited files have the following SHA256 digests.

~~~text
1050eb0d0598f781d4bd8277433479676b1e694588d8115eb7578003759127d1  codex_night2_exact_order_all_full.md
b5d0343a3808eb36f53d189a5789f803080fc2e721e0d732a8253221d8d6bd07  codex_night2_exact_order_all_barrier.py
785931ce6deeccac4eb2b03a0fc458ba2fef2cd9d51da113dcb092e8f1995fd6  codex_night2_exact_order_all_certificate.cpp
~~~

I compiled the distributed source with Apple Clang 16.0.0 on arm64, C++20, optimization level 3, signed overflow trapping and assertions enabled. Separate invocations gave the following results. The last column includes passing components of parents that later required subdivision, as stated in the proof.

| Invocation | Accepted inputs | Least integer bound |
|---|---:|---:|
| finite | 8836 | 128888655 |
| small 0 | 1848 | 129119349 |
| small 1 | 1878 | 129022661 |
| small 2 | 2059 | 128893070 |
| small 3 | 2005 | 129152658 |
| large | 12118 | 128887361 |

The threshold floor is 128849018. The smallest recorded bound exceeds the unrounded threshold by \(38342.12\) grid units. The fixed size runs total 7790 intervals. In the combined invocation the counters and minima are cumulative.

I also rebuilt with undefined behavior, implicit signed integer truncation and floating cast overflow sanitizers, stopping on any finding. The full invocation exited successfully without a sanitizer diagnostic. Its cumulative counts were 8836, 16626, 28744 and its running minima were 128888655, 128888655, 128887361.

### Independent implementation

I inspected rational.py and the observer before running all four partitions afresh. The observer includes the supplied translation unit, renaming its unused entry point. The compiler warns that this renamed function can reach its end without returning. Only the observer's own main executes. It initializes the same binomial and series arrays, checks verify on the same inputs and follows the same subdivisions for the sampled points. It exports the actual recurrence and mixed moment arrays, rebuilds the final interval expressions in the same order as lines 259 to 282, and reports the minimum returned through least. The observer supplies comparison data only.

The independent side uses Python integers and Fraction. Here is the derivation of its scaling. Set \(H\) to a common denominator of \(x,B_0^2\), \(X=Hx,\ B=HB_0^2,\ Z_j=H z_j^2\), and write
\[
d_j=\frac{B_0^{j\bmod 2}}{\sqrt A H^j\prod_{i=1}^jz_i},\qquad v_j=d_jY_j .
\]
Then \(Y_0=1,\ Y_1=0,\ Y_2=-H(H+X)\) and (13) becomes \(Y_{j+1}=-j(B\text{ if }j\text{ odd, else }H)Y_j-HZ_jY_{j-1}\). Thus \(d_j^2\) is rational. The sign of \(Y_j\) and exact squared comparisons test both endpoints without rounding a radical. Entries above last are zero.

At each \(s=l/4\), let \(L_s=l+(4-l)r\). The code stores \(16H C_j/d_j,\ 16H\sqrt{m_j}F_j/d_j,\ 16H T\) as short integer polynomials. For instance the first previous pair contributes \(-8HZ_jZ_{j-1}Y_{j-2}\) and the last pair contributes \(-8Y_{j+2}r^2/H\) in the first polynomial. The middle polynomial is \(16j(H-(j-1)X)Y_j+4j\,\mathrm{fac}\,(Y_{j+1}/H)L_s+16rY_{j+2}/H\), with \(\mathrm{fac}=H\) for odd \(j\) and \(B\) otherwise. These follow by cancellation of adjacent square roots. If \(m_j=0\), the polynomial vanishes and no division by zero occurs. In the third polynomial the terms are \(16\lambda X-16Xr+4\lambda BL_s-BL_s^2\). Combining their products with \(d_j^2\) reconstructs (14), including the \(T^2\) term independently of the grouped product in C++.

The five evaluations are interpolated by inverting the Bernstein matrix, with the constant terms checked using the degree four controls of \(s^2\). For \(\alpha\) the independent code evaluates endpoints and midpoint, recovering the middle control as twice the midpoint value minus half the endpoint sum. It forms \(G_1\) by ordinary convolution. For (11) it uses the exact retained count plus \(10^{-8}\) and an atanh bound through power 39 with remainder \(2t^{41}/(41(1-t^2))\). It checks both corners of (16), every positive power of (15) for each of 30 controls, and a rational Horner lower bound. A second integer Horner pass over the exported lower endpoints must reproduce the C++ minimum exactly.

The seed is 20261223. The sample includes all 784 pairs with \(5\le T<60\) and 300 distinct pairs drawn uniformly without replacement from \(60\le T<192\). For each of 48 small trials it samples \(k\) uniformly from 2 through 71 and an odd numerator over \(2^{20}\) for the fraction of the \(z\) range. For each of 48 large trials it samples two such fractions for \(2q,y\). This samples boxes in proportion to their parameter lengths or areas within the chosen domain. Strict inequalities against the returned dyadic endpoints check that each point is interior. The analytic tails are used for integer pairs. At other parameter points the test concerns the retained algebraic expressions.

I also implemented counts_cross.py and counts_cross.cpp. An entirely separate expansion uses
\[
h_j=[z^j](1+\delta z)^k(1-qz)^{n-k},\qquad
v_j^2=\frac{h_j^2}{A\binom nj w^j},\qquad
\operatorname{sign}v_j=\operatorname{sign}h_j .
\]
This follows by averaging the centered indicator product over all choices of \(j\) positions. With noninteger box parameters the same finite coefficients obey (13) by logarithmic differentiation of the generating function. The code expands by falling factorials with a common integer denominator. It tests the normalized coefficients and count cap, and compares the five coefficients in (11), their lower quadratic coefficient and both corner tests of (16) with the corresponding interval expressions. For the count comparison it uses the projected upper grid argument of the log series, because that is the surrogate actually used by the program. The separate rational check of (11) uses its own count and logarithm bound.

The direct binomial expansion and count checks passed on all 1180 inputs.

### Results of the exact comparisons

All four rational partitions exited successfully. check_rows.py matched every row to its assigned sample, including the original order. The 96 interior points occupied 48 distinct small intervals and 46 distinct large rectangles. Each sampled \(v_j\) through index 138, including padding, passed the signed squared enclosure check. All 3,327,600 positive power entries of \(M,Z_2,N_2\) and all 4,956,000 positive power entries of \(pG-\mathcal L\) lay inside the corresponding intervals. These totals count the evaluated controls, including repeated and zero entries. The 35,400 rational Horner tests all exceeded \(3/100\). The integer minima reconstructed from the observed lower endpoints agreed on every input.

| Sample | Inputs | Smallest rational Horner bound, rounded down | Smallest C++ integer bound |
|---|---:|---:|---:|
| \(5\le T<60\) | 784 | 0.0300477986 | 129054065 |
| \(60\le T<192\) | 300 | 0.0307090589 | 131894058 |
| Interior of small intervals | 48 | 0.0370600181 | 137246207 |
| Interior of large rectangles | 48 | 0.0367406329 | 135871843 |

The two minima in a row can refer to different points. The whole interval test and the test on 48 subintervals can also return different lower bounds for the same polynomial. Each implementation uses the subdivision only when its whole interval bound fails the cutoff. The tightest sampled rational result was for \((T,k)=(47,13)\). The full integer run over closed boxes supplies the proof beyond these samples.

## 9. Independent tests of the final inequality

I checked signals.py and reran all four partitions. These tests bound the final log moment gap without the scalar inequalities, the \(p\ge3/2\) comparison or the certificate. The numerical scheme uses mpmath intervals at 78 decimal digits. The float root solver selects a convenient positive odds value \(\tau\le1\). The identities below hold for any such choice, so the solver's residual has no role in the sign test.

### Moment bounds

Put \(u=\tau\xi,\ Z=E(1+u)^p\), tilt each coordinate by \((1+u)^p/Z\), and write \(D\) for the conditional probability of count \(k\) with success probabilities \(u_i/(1+u_i)\). Then
\[
EX^p=Z^n\big(\tbinom nk\tau^k\big)^{-p}E_{\rm tilt}D^p,\qquad
\log EY^p=n\log E(\delta+q\xi)^p.
\]
For \(j=1,\dots,4\) a single coordinate in \(j\) conditional replicas has probability \(a_h=E[u^h(1+u)^{p-j}]/Z\) for each specified pattern with \(h\) successes. Adjacent addition of the five raw integrals at \(j=4\) gives the lower dimensional marginals and \(Z\). With \(A(\mathbf z)=\sum_{S\subseteq[j]}a_{|S|}\mathbf z^S\), the diagonal coefficient at \((k,\ldots,k)\) of \(A^n\) is \(E_{\rm tilt}D^j\). In the program, for \(B=(A/a_0)^n\) the identity \(A\mathcal EB=nB\mathcal EA\) with \(\mathcal E=\sum z_i\partial_{z_i}\) gives
\[
B_\gamma=\frac{\sum_{\varnothing\ne S,\ \mathbf1_S\le\gamma}
((n+1)|S|-|\gamma|)a_{|S|}B_{\gamma-\mathbf1_S}}{|\gamma|a_0}.
\]
The script groups permutations of equal coefficient indices and restores \(a_0^n\) at the end. Each marginal has its own \(a_0\). This verifies the mask multiplicities, dimensions, normalization and recurrence.

For four consecutive moments \(a,b,c,d\), the monic quadratic orthogonal to 1 and the variable has coefficients \(1,-(ad-bc)/(ac-b^2),(bd-c^2)/(ac-b^2)\). The code uses its two ordered positive roots and the positive weights matching \(a,b\). Division by this quadratic proves exactness through degree three. The cubic matching values and derivatives at both positive roots gives a pointwise error with sign of the fourth derivative, by the squared node factors in the Hermite remainder. The claim extends to zero by continuity. For \(x^p\) the sign is positive on \(x>0\), giving a lower bound on \(ED^p\). With measure weighted by \(D\) and function \(x^{p-1}\) it is negative, giving an upper bound. Subtracting the logarithms reverses their roles for \(\Delta\). This explains the two four moment windows and why a positive lower endpoint tests the desired inequality.

### Scalar integration error

The grid has step \(1/M,\ M=\max(7,\lceil18a\rceil)\) on \([-18,27]\). I checked the error added to each of the six raw integrals. Let \(d=\min(4,1.5/a)\). On \(|\operatorname{Im}z|\le d\), the exponential has positive real part, so the principal powers are analytic, and \(|1+u|\ge\max(1,|u|)\). For \(0\le h\le4\), \(|u^h(1+u)^{p-4}|\le1+|\xi|^p\), and \(|(\delta+q\xi)^p|\le2(1+|\xi|^p)\). Including the normal density, the integral of the modulus on either shifted line is at most \(B e^{d^2/2}\), where \(B=2(1+e^{p(p-1)a^2/2})\).

For the infinite trapezoidal rule, periodizing the integrand with period \(1/M\) gives Fourier coefficients at integer multiples of \(2\pi M\). The Gaussian decay permits termwise integration and shifting the contour by \(d\) in the decaying direction. The nonzero modes therefore sum in absolute value, after scaling by the step, to at most \(2Be^{d^2/2}/(e^{2\pi Md}-1)\). On the real line the two dominating Gaussian terms have means \(0,pa\) with \(pa\le8.7\). Both omitted tails start at least 18 standard deviations from their respective means. Monotonicity bounds the omitted outer grid sums by tail integrals, together at most \(2B e^{-162}\). For this grid \(Md\ge27\). signal_checks.py evaluated the sum of the two bounds at \(p=1.45\) for every signal, with maximum below \(2.23\cdot10^{-65}\), inside the \(10^{-55}\) allowance per integral. The interval results are numerical diagnostics. The proof for the continuum of parameters uses only the analytic argument and the integer certificates.

### Grid and outcomes

| \(k\) | Tested \(T\) |
|---|---|
| 2 | 5, 6, 7, 9, 12, 20, 100, 1000 |
| 3 | 8, 11, 17, 23, 41, 97, 193, 997 |
| 4 | 9, 11, 13, 22, 37, 67, 191, 211 |
| 5 | 11, 12, 16, 26, 47, 103, 239 |
| 6 | 13, 15, 19, 29, 59, 137 |
| 7 | 15, 17, 24, 39, 89 |
| 8 through 13 | \(2k+1\) for each \(k\) |

There are 48 pairs, 11 with \(T=2k+1\). The requested \((k,T)=(2,5),(2,6)\) overlap the original report's direct tensor tests. The other 46 pairs are outside that list. For every pair I used all four orders and signals \(0.02,0.05,0.1,0.2,0.5,0.75,1,1.5,2,3,4,5,6\). The four CSV files contain exactly 2496 distinct cases, with finite positive lower endpoints strictly below their upper endpoints. Each order attained its smallest lower endpoint at \((k,T,a)=(2,1000,0.02)\). The following intervals at that input are rounded outwards.

| Order | Lower bound on \(\Delta\) | Upper bound on \(\Delta\) |
|---|---:|---:|
| \(1+c\) | \(6.63449639\cdot10^{-20}\) | \(6.63453761\cdot10^{-20}\) |
| \(1+c+10^{-4}\) | \(2.00199206\cdot10^{-17}\) | \(2.00199211\cdot10^{-17}\) |
| \(1.25\) | \(5.00362528\cdot10^{-17}\) | \(5.00362533\cdot10^{-17}\) |
| \(1.45\) | \(8.34906246\cdot10^{-14}\) | \(8.34906248\cdot10^{-14}\) |

At \(p=1+c,\ a=6\), the smallest lower endpoint was at \((13,27)\), with \(\Delta\in[0.44587087,0.44736954]\). The two moment bounds have a largest relative separation of about 16.33 percent over the full grid. Their separation reflects the information in the first four moments and limits the precision with which these diagnostics estimate the gap itself. The CSV columns are \(k,T\), order index 0 through 3 in the table's order, signal, lower endpoint and upper endpoint.

## 10. Reproduction commands

These commands use scratch/codex_night2q as the working directory and its local uv cache. The two supplied source files are read by their distributed names. The exact checks for (3) through (6), the numerical constants and (17) are in algebra.py. The independent count, mixed and signal checks below use the local scripts. The original section 8 experiments are outside the certificate.

~~~sh
export TMPDIR="$PWD"
export UV_OFFLINE=1 UV_CACHE_DIR="$PWD/.uv" UV_PYTHON=3.12 PYTHONDONTWRITEBYTECODE=1
source_file=../../reviews/codex_night2_exact_order_all_certificate.cpp
clang++ -std=c++20 -O3 -ftrapv -I/opt/homebrew/include -fmodules-cache-path=.modules "$source_file" -o reference
./reference finite
./reference small 0
./reference small 1
./reference small 2
./reference small 3
./reference large
clang++ -std=c++20 -O3 -ftrapv -I/opt/homebrew/include -fmodules-cache-path=.modules -fsanitize=undefined,implicit-signed-integer-truncation,float-cast-overflow -fno-sanitize-recover=all "$source_file" -o checked
./checked
clang++ -std=c++20 -O3 -ftrapv -I/opt/homebrew/include -fmodules-cache-path=.modules observe.cpp -o observe
clang++ -std=c++20 -O3 -ftrapv -I/opt/homebrew/include -fmodules-cache-path=.modules counts_cross.cpp -o counts_cross
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python ../../reviews/codex_night2_exact_order_all_barrier.py
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python algebra.py
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python discrete.py
for i in 0 1 2 3
do
    uv run --no-project --with numpy --with scipy --with mpmath --with sympy python rational.py "$i" 4
    uv run --no-project --with numpy --with scipy --with mpmath --with sympy python signals.py "$i" 4
done
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python check_rows.py
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python counts_cross.py
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python signal_checks.py
~~~
