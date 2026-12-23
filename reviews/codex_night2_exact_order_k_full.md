> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

PARTIAL. **For every sufficiently large \(T\), simultaneously for every \(1\le k\le T/2\),**
\[
 \boxed{\displaystyle p_*(k,T)=1+\frac{T-k}{2k(T-1)}.}
\]
**The same equality holds for every \(T=2k\), without any size restriction.** The first theorem is nonconstructive. It gives eventual exact equality even for each fixed \(k\), in particular \(\lim_{T\to\infty}p_*(k,T)=1+1/(2k)\). The second theorem uses a finite integer certificate. The remaining gap is the possible existence of exceptional pairs with \(2\le k<T/2\). I have no example of one and no explicit cutoff in the first theorem.

# 1. The exact sixth order obstruction

Let \(\xi_i=\exp(aZ_i-a^2/2)\) for independent standard normals \(Z_i\), and write \(e_k\) for the elementary symmetric polynomial. The threshold is the smallest \(r\ge1\) such that \(E X^p\le E Y^p\) at every real \(p\ge r\) and every \(a>0\), where
\[
 X=e_k(\xi_1,\ldots,\xi_T)/\binom Tk,\qquad
 Y=\prod_{i=1}^T(1-q+q\xi_i),\qquad q=k/T .
\]

Use \(n=T,\ d=n-k,\ q=k/n,\ \delta=1-q,\ w=q\delta,\ v=nw,\ t=a^2,\ \alpha=p-1,\ R=p\alpha/2\). Write \(c=\delta/(2q(n-1))\) and \(\Delta=\log E Y^p-\log E X^p\).

For \(n\ge3\) define
\[
 \begin{aligned}
 A_n'&=20n^3-45n^2+29n-6,\\
 B_n'&=14n^4-21n^3+n^2+2n,\\
 C_n'&=8n^4-14n^3+4n^2,\\
 Q_n(k)&=A_n' k^2-B_n' k+C_n'.
 \end{aligned}
\]
At \(p=1+c\) the coefficient of \(a^6\) in either \(\Delta\) or \(E Y^p-E X^p\) is
\[
 -\frac{R k^2 d^2 Q_n(k)}{12 n^5(n-2)(n-1)^3}.                 \tag{1}
\]
The exact range passing the sixth order necessary test is \(n=2,k=1\) and
\[
 n\ge3,\qquad
 1\le k\le\left\lfloor
 \frac{B_n'+\sqrt{(B_n')^2-4 A_n'C_n'}}{2A_n'}\right\rfloor.       \tag{2}
\]
The upper root is \(0.7n+O(1)\). Indeed \(A_n'>0\) for \(n\ge3\), and substitution of \(k=1\) gives the positive coefficient \(R(n-1)(2n-1)/(4n^5)\), also valid at \(n=2\). At \(n=2k,\ k\ge2\), \(-Q_{2k}(k)=k^2(64k^3-116k^2+58k-6)>0\). Convexity in \(k\) proves strict positivity of (1) throughout the conjectured range. Outside (2) the strict reversal at a fixed small positive \(a\) persists for some orders above \(1+c\) by continuity.

Here is the computation. At positive integer \(p\) the moment equals the moment generating function at \(t\) of \(\sum_{i<j}|S_i\cap S_j|\) for independent replicas of the sampler. Gaussian integration gives this identity. The derivatives of the log moment at zero through degree six in \(a\) are polynomials in \(p\), since the likelihood equals one there. These differentiations through order eight on compact \(a\) intervals are dominated by a polynomial in the absolute normals times an exponential linear in them, using one positive summand as a lower bound. Symmetry gives an even expansion. Polynomial identity therefore extends the coefficients to real orders.

For fixed size, center the inclusion vectors by subtracting \(q\mathbf1\). A centered overlap is the inner product of two such vectors. In the third centered moment, a replica appearing just once gives zero. For three copies of one edge, the overlap has factorial moments \((k)_j^2/(n)_j\) for falling factorials, giving third centered moment
\[
 h=\frac{k^2 d^2(n-2k)^2}{n^3(n-2)(n-1)} .
\]
For a triangle the expectation is the trace of the cube of the covariance matrix. Its nonzero eigenvalue is \(v/(n-1)\) with multiplicity \(n-1\). Thus the third cumulant for \(X\) is \(Rh+2R(p-2)v^3/(n-1)^2\). At \(n=2\) take \(h=0\), also the continuous value along \(k=1\).

For independent selection the sum is a sum of \(n\) independent copies of \(\binom M2\) with \(M\sim{\rm Bin}(p,q)\). Writing \(u_j=(p)_j q^j\), the first three raw moments by multiplication are
\[
 m_1=u_2/2,\quad m_2=m_1+u_3+u_4/4,\quad
 m_3=m_1+4u_3+19u_4/4+3u_5/2+u_6/8.
\]
Subtract the fixed size cumulant from \(n(m_3-3m_2m_1+2m_1^3)\), divide by six and substitute \(p=1+c\). This gives (1), also checked by `series.py`. The first two coefficients of the log moments agree at this order by the given fourth order calculation, so the ordinary difference has the same sixth order coefficient.

# 2. Two estimates used in the proofs

I use the audited \(p\ge3/2\) theorem, the \(k=1\) theorem and the small signal lower bound in the question. It suffices to consider \(k\ge2,\ c\le\alpha\le1/2\). Put
\[
 \beta=1-\alpha,\qquad \theta=(2-\alpha)/3,\qquad A=n/(2(n-1)).
\]

## 2.1. A quadratic correction for the fractional moment

For any \(W\ge0\) with \(E W=1\), let \(K=E W^2\). For any real random variable \(U\) with the displayed expectations finite,
\[
 \frac{\log E W^p}{R}\le \frac{E W^p-1}{R}
 \le L_\alpha:=K-1+\frac{\beta}{p}J_\alpha ,
 \quad
 J_\alpha=E[(W-1)^2-2W(W-1)U+W(1-\theta+\theta W)U^2].              \tag{3}
\]
Indeed, for \(y>0\),
\[
 1+\alpha(y-1)-y^\alpha
 \ \ge\ \frac{\alpha\beta}{2}\frac{(y-1)^2}{1+\theta(y-1)} .
\]
Taylor's integral divided by \(\alpha\beta(y-1)^2/2\) is
\(\int_0^1 2(1-s)(1+s(y-1))^{-(2-\alpha)}ds\).
It equals \(E[1/(1+B(y-1))]\) for \(B\sim{\rm Beta}(2-\alpha,1+\alpha)\). To see this, expand both expressions for \(|y-1|<1\). The coefficient of \((1-y)^j\) on both sides is \(\prod_{i=0}^{j-1}(2-\alpha+i)/(3+i)\). Real analyticity on \(y>0\) extends the equality. Jensen and \(EB=\theta\) prove the bound. Multiply by \(y\) and use
\[
 \alpha(y-1)^2-(y^p-1-p(y-1))=y(1+\alpha(y-1)-y^\alpha).
\]
The inequality \((y-1)^2/D\ge 2(y-1)U-DU^2\), \(D=1+\theta(y-1)\), gives (3) including zero by continuity.

## 2.2. The conditional count representation

Here and below \(E\) refers to the specified law of its arguments. I use the count representation of sections 5 and 6 of the supplied general proof. The details and the bounds needed here follow.

Set \(A_s=1-s+s\xi,\ r=s\xi/A_s\), and give a single observation law \(\nu\) with density \(A_s^p/E A_s^p\) relative to the original law. Choose \(s\) so \(E_\nu r=q\). The derivative of this mean in the log odds of \(s\) is \(E_\nu r(1-r)+p\,{\rm Var}_\nu r>0\), and the endpoints give zero and one. Write
\[
 u=\log\frac{q(1-s)}{\delta s}
   =\log\frac{E \xi A_s^\alpha}{E A_s^\alpha},\qquad
 \rho=\frac{{\rm Var}_\nu r}{w},\quad
 \ell=-\log(1-\rho),\quad \psi(y)=e^{-y}-1+y.
\]
Thus \(s<q\) by strict positive covariance, and \(0<\rho<1\). On the product observation space draw independent labels conditionally with probabilities \(r_i\). Unconditionally the labels are independent Bernoulli variables of mean \(q\). For their total \(N\), set
\[
 P=\binom nk q^k\delta^d,\qquad
 W=\Pr(N=k\mid\text{observations})/P,\qquad
 g(u)=\log(q e^{\delta u}+\delta e^{-qu}).
\]
Expectations involving this \(W\) are under \(\nu^{\otimes n}\). Expansion gives
\(W=(s/q)^k((1-s)/\delta)^d X/\prod A_s(\xi_i)\), so
\[
 -\Delta=\log E W^p-C,\qquad
 C=n\log E_\nu[(r e^{\delta u}+(1-r)e^{-qu})^p]
 \ \ge\ pn g(u)\ \ge\ p v\psi(u).                               \tag{4}
\]
For the identity, the expression in parentheses equals \((s/q)^q((1-s)/\delta)^\delta A_q/A_s\). The first inequality is Jensen's inequality. The second follows from \(g(0)=g'(0)=0\) and \(g''(u)=w e^{-u}/(q+\delta e^{-u})^2\).

For a single label write \(E_i\) for conditioning on its value \(i\). Then
\[
 e^u=\frac{E_0(1-r)^\alpha}{E_1(1-r)^\alpha},\qquad u\ge\alpha\ell. \tag{5}
\]
Indeed the numerator is at least \(\delta^\alpha\) by convexity of \(x^{1+\alpha}\). The denominator is at most \((\delta(1-\rho))^\alpha\) by concavity. Also
\[
 \log E W^p\le\alpha\log K,\qquad
 \log K\le\min\{-\log P,2\psi(\ell)\}.                             \tag{6}
\]
The first bound is Jensen under the probability with density \(W\), and \(W\le1/P\). For the other bound, take two conditionally independent label vectors. Given \(k\) successes in the first, losses and gains are independent binomials of sizes \(k,d\) and parameters \(x=\delta(1-\rho),\,y=q(1-\rho)\). Hence \(K\) equals their equality probability divided by \(P\). If \(J\) is their common count given equality, \(m=EJ,\ \mu=kx=dy\), its masses satisfy
\((j+1)^2 w_{j+1}=xy(k-j)(d-j)w_j/((1-x)(1-y))\).
Sum to get \(\rho\,{\rm Var}J=(\mu-m)(\mu+\rho m)\). The ratio of the laws with masses \((j+1)w_{j+1}/m\) and \((k-j)w_j/(k-m)\) decreases in \(j\), so the first has smaller mean, giving \({\rm Var}J\le m(1-m/k)\). Substituting \(1-m/k=1-x+(\mu-m)/k\) gives \(0\le\mu-m\le\rho(1-x)\). Differentiating the equality probability in the finite sum gives
\[
 (1-\rho)(\log K)'=(\mu-m)\left(\frac1{1-x}+\frac1{1-y}\right)\le2\rho
\]
since \(q\le1/2\). Integration from zero proves (6).

# 3. Exact equality for all sufficiently large lengths

Suppose there is a sequence of strict violations with \(n\to\infty\). Pass to subsequences whenever needed so \(q\to q_0\in[0,1/2]\), \(k\) is fixed or tends to infinity, and \(\alpha\) has a limit. The given sufficient condition implies \(p\alpha v<2\). We always have \(\alpha v\ge cv=A\delta^2\ge1/8\). Equations (4) through (6) give
\[
 pv\psi(\alpha\ell)\le pv\psi(u)<2\alpha\psi(\ell)\le2\alpha\ell.      \tag{7}
\]
When \(k\to\infty\), \(\alpha\to0\) and \(v\to\infty\). Since \(\psi(x)/x\) increases from zero and is asymptotic to \(x/2\) at zero, (7) implies \(\alpha\ell=O(1/v)\), whence \(\ell=O(1)\) and \(u=O(\alpha)\). For fixed \(k\), \(P\to e^{-k}k^k/k!>0\) and \(\alpha\) is bounded below. Equations (4) through (6) again bound \(u,\ell\). Take \(\rho\to\rho_0<1\).

## 3.1. A scalar limit for positive sampling proportions

If \(q_0>0\), \(s\to q_0\) and \(t\) stays bounded. In fact tilting by \(\xi\) translates \(\log\xi\) from mean \(-t/2\) to \(t/2\), so Jensen, \(A_s\ge s\xi\) and \(E A_s^\alpha\le1\) give \(u/\alpha\ge t/2+\log s\). Pass to a limit of \(t\). In this paragraph use \(q,\delta,t\) for the limiting parameters. By dominated convergence and first differentiation in the exponent at zero,
\[
 \lim u/\alpha=D(t)=E_1 F-E_0 F,\qquad F=\log(\delta+q e^Z),
\]
where \(Z\sim N(\pm t/2,t)\) with the plus sign under label one. The limiting observation law mixes these normals with weights \(q,\delta\), and \(r=q e^Z/(\delta+q e^Z)\) is its posterior. All differentiations here have integrable dominating functions on compact parameter ranges by Gaussian exponential moments.

I claim
\[
                        \delta D(t)\ge \ell(t).                    \tag{8}
\]
Let \(z=1-\rho=E_0 r/q\), and put a probability law on the observations proportional to \(r(1-r)\) times the mixture. Write \(m\) for its mean of \(r\). Then \(q\le m\le1/2\). Indeed in the variable \(h=Z+\log(q/\delta)\) the mixture density is proportional to
\(\exp(-(h-\log(q/\delta))^2/(2t))\cosh(h/2)\).
Conditional on \(|h|=y\), the mean of \(r\) is
\((1+\tanh(y/2)\tanh(y\log(q/\delta)/t))/2\).
It is at most \(1/2\) and decreases in \(y\). Multiplication by \(r(1-r)=1/(4\cosh^2(y/2))\) increases this mean by the covariance inequality. Also \(m\le E_1r=q+\delta\rho\), since under label one the extra weight is proportional to \(1-r\).

For either shifted normal the time derivative on smooth functions is the expectation of \((\partial_Z^2\pm\partial_Z)/2\), by integration by parts. This gives
\[
 D'=\tfrac12[1-z(\delta-m)],\qquad
 \ell'=\frac{E_0[r^2(1-r)]}{E_0r}\le m(1-m).
\]
For the first identity use \(E_1(1-r)^2=\delta z(1-m)\) and \(E_0r^2=qzm\). The second uses the weighted law above and concavity. Since \(\delta-m\ge0\),
\[
 2\delta D'-2m(1-m)
 =\delta(q+m)+\delta\rho(\delta-m)-2m(1-m)
 \ge m(m-q)\ge0 .
\]
Both functions in (8) vanish at zero, proving the claim.

## 3.2. Positive limiting posterior variance

Suppose \(\rho_0>0\) and \(k\to\infty\). Write \(e=-\log(1-\rho_0)>0\). By (8) or (5) when \(q_0=0\), \(\liminf \delta u/\alpha\ge e\). Thus (4) gives
\[
 \liminf C/\alpha\ge e^2/4                                      \tag{9}
\]
using \(u=O(\alpha)\), \(v\alpha\ge A\delta^2\) and \(A\to1/2\).

Under the product observation law,
\[
 W\ \Longrightarrow\
 W_\infty=(1-\rho_0)^{-1/2}
 \exp\left(-\frac{\rho_0 G^2}{2(1-\rho_0)}\right),\quad G\sim N(0,1).
\]
To justify this, the sum of \(r_i-q\) divided by \(\sqrt v\) converges to \(N(0,\rho_0)\) by the bounded summand central limit theorem. The conditional variance \(V=\sum r_i(1-r_i)\) has \(V/v\to1-\rho_0\) in probability since its variance is at most \(v\). For independent Bernoulli variables of total variance \(V\to\infty\) and mean sum \(M\), the mass at integer \(j\), multiplied by \(\sqrt V\), equals
\((2\pi)^{-1/2}\exp(-(j-M)^2/(2V))+o(1)\) uniformly. Indeed at frequency \(y/\sqrt V\) the centered characteristic function tends to \(e^{-y^2/2}\) by Taylor expansion, with total absolute third moment bounded by \(V\). Its modulus on \(|y|\le\pi\sqrt V\) is bounded by \(e^{-2y^2/\pi^2}\) by multiplying the Bernoulli bounds. Fourier inversion and dominated convergence give a uniform error independent of \(j\) and valid along every array. Apply this conditionally and also to \(P\) to obtain the limit.

By (6) the second moments stay bounded. The quotients \((x^{1+\alpha}-x)/\alpha\) converge locally uniformly to \(x\log x\) on \([0,\infty)\) and are bounded by \(C_1(1+x^{3/2})\) for \(\alpha\le1/4\). Hence
\[
 \lim\frac{\log E W^p}{\alpha}=E W_\infty\log W_\infty
   =\frac{e-\rho_0}{2}=\frac{\psi(e)}2<\frac{e^2}4.
\]
The Gaussian integral uses \(E W_\infty G^2=1-\rho_0\). This contradicts (9).

For fixed \(k\) and \(\rho_0>0\), necessarily \(t\to\infty\), since \(s\le q\to0\) and bounded \(t\) would give \(E_1 r\to0\) by Gaussian moment bounds. Under label one the density of \(h=\log(r/(1-r))\) is a normal of variance \(t\) and mean \(\log(s/(1-s))+t/2\), tilted by \((1+e^h)^\alpha\). Its supremum is at most \(2/\sqrt{2\pi t}\). Indeed the tilt lies between \((1+e^{\alpha h})/2\) and \(1+e^{\alpha h}\), the latter giving a mixture of two normals after normalization. Thus the probability of every closed subinterval of \((0,1)\) for \(r\) vanishes. Since \(E_1r\to\rho_0\) and \(\alpha\to\alpha_0>0\), \(E_1(1-r)^\alpha\to1-\rho_0\). Also \(E_0r=q(1-\rho)\to0\). By (5), \(u\to e\). The lower bound in (4) tends at least to \((1+\alpha_0)k\psi(e)>2\alpha_0\psi(e)\), contradicting (6).

## 3.3. Uniform estimates when \(\rho\to0\)

Set
\[
 z_i=(r_i-q)/\sqrt w,\quad
 \eta=\frac{E_\nu(r-q)^3}{w\rho},\quad h=\frac{E_\nu(r-q)^4}{w\rho},
 \quad b_*=(n-1)w.
\]
Thus \(E z_i^2=\rho,\ E z_i^3=\rho\eta/\sqrt w,\ E z_i^4=\rho h/w\), \(0\le h\le1,\ \eta^2\le h\), and \(b_*\) is bounded away from zero. The following estimates use absolute constants as \(\rho\downarrow0\).

For a uniform \(k\)-subset with indicators \(I_i\), put
\(c_j=E\prod_{i=1}^j \big((I_i-q)/\sqrt w\big)\). The likelihood of the conditional count has the expansion
\[
 W=\sum_{j=0}^n P_j,\qquad P_j=c_j e_j(z_1,\ldots,z_n).
\]
Indeed each factor for a given indicator is \(1+z_i(I_i-q)/\sqrt w\). Different subset monomials are orthogonal. We have \(c_0=1,\ c_1=0,\ c_2=-1/(n-1)\), and
\[
 (n-j)c_{j+1}=-j(c_{j-1}+(\delta-q)c_j/\sqrt w)
\]
by multiplying the centered sum, identically zero, by the product of \(j\) standardized indicators. Write \(U=P_2,\ H=W-1-U,\ S=A\rho^2\). Then
\[
 E U^2=S,\quad
 \frac{E H^2}{S}=B\rho+O(\rho^2),\qquad B=\frac{4(\delta-q)^2}{3(n-2)w}.    \tag{10}
\]
In fact \(E P_j^2=\binom nj c_j^2\rho^j\). Substitution gives the \(j=3\) term. The sum with \(\rho=1/2\) is uniformly bounded by (6), since the binomial equality representation depends only on \(\rho\). One can realize \(1/2\) by revealing a Bernoulli label with probability \(1/2\) and otherwise using its prior probability. This proves the uniform tail estimate.

The following three estimates control the effect of large standardized observations.
\[
 \begin{aligned}
 -E U^3/S&=2(n-2)\rho/(n-1)+\eta^2/b_*,\\
 E U^4/S&= h^2/b_*^2+O(\rho h+\rho^2),\\
 \|UH\|_2&=O(\rho^{3/2}(\rho+h)).
 \end{aligned}                                                       \tag{11}
\]
For the cube, the only nonzero terms are one repeated edge and a triangle, with counts \(\binom n2\) and \(6\binom n3\). For the fourth power, a repeated edge contributes the displayed main term. With three vertices the degree lists are \((4,2,2)\) or \((3,3,2)\), each giving at most \(\rho^3 h/w\) per term. With four vertices all degrees are two. There are \(O(n^j)\) terms on \(j\) vertices and the denominator is \((n-1)^4\), giving the stated error.

Here are details of the product bound. For \(j\ge3\), group the products in \(U P_j\) by the number \(s\in\{0,1,2\}\) of common indices. Replace every shared square by \(\rho+(z_i^2-\rho)\), taking the constant in \(b\) positions. Each result has support size \(m=j+2-s-b\), with \(s-b\) centered squares and \(j+2-2s\) singletons. Different supports are orthogonal by centering. On each support there are at most \(C_2(j+2)^4 n^b\) terms, by choosing the vanished indices, the remaining shared indices and the indices exclusive to the pair. Each term apart from \(c_j/(n-1)\) has norm at most
\(\rho^b(\rho h/w)^{(s-b)/2}\rho^{(j+2-2s)/2}\).
For feasible supports,
\(\binom nm/\binom nj\le C_3(j+2)^4 n^{m-j}\).
For \(m\ge j\) this follows directly, and for \(m<j\) use \(n/(n-j+1)\le j+1\) in the successive ratios. Multiplying by the square root of the support count and comparing with \(\|P_j\|_2\) bounds this group by
\[
 C_4(j+2)^6\|P_j\|_2\,\rho^{1-(s-b)/2}(h/(nw))^{(s-b)/2}
 \le C_5(j+2)^6\|P_j\|_2(\rho+h).
\]
The bound at \(1/2\) gives \(\|P_j\|_2\le C_6(2\rho)^{j/2}\). Summation proves (11).

With \(U\) as above, (3) has
\[
 J_\alpha=E H^2-2E[H(W-1)U]-(1-\theta)E[(W-1)U^2]
                     +\theta E[(W-1)^2U^2].
\]
By (10), (11) and Cauchy Schwarz, after division by \(S\) one may replace \(H(W-1)U\) by zero and \((W-1)U^2\) by \(U^3\) inside expectations at cost \(O(\sqrt\rho(\rho+h))\). Indeed \(\|H\|_2=O(\rho^{3/2})\), \(\|U^2\|_2=O(\rho(\rho+h))\), and \((W-1)U=U^2+HU\). Replacing \((W-1)^2 U^2\) by \(U^4\) costs \(O(\sqrt\rho(\rho+h)^2)\) after normalization. Consequently
\[
 \frac{\log E W^p}{R S}\le
 1+\frac{2B}{p}\rho+
 \frac{\beta}{3}\left(\frac{2(n-2)}{n-1}\rho+\frac{\eta^2}{b_*}\right)
 +\frac{\beta\theta}{p}\frac{h^2}{b_*^2}
 +O(\sqrt\rho(\rho+h)).                                          \tag{12}
\]

For the cost, put \(D=(r-q)/\delta\), and let \(E_*\) mean reweighting by \(D^2/E D^2\) under \(\nu\). Then \(ED=0,\ ED^2=q\rho/\delta,\ E_*D=\eta/\delta,\ E_*D^2=h/\delta^2\). From (5), subtracting the two conditional expectations yields
\[
 1-e^{-u}=\frac{\alpha\rho}{\delta} F,\qquad
 F=\frac{E_*\int_0^1(1-yD)^{-\beta}\,dy}{E(1-D)^p}.              \tag{13}
\]
Indeed \(E_0(1-D)^\alpha=E(1-D)^p\), and the difference from \(E_1(1-D)^\alpha\) equals \(-E[D(1-D)^\alpha]/q\). The denominator is at most \(1+\alpha q\rho/\delta\), by \(x^p-1-p(x-1)\le\alpha(x-1)^2\) for \(x\ge0\). Convexity gives the numerator at least \(1+\beta\eta/(2\delta)\). Taylor expansion through degree three with nonnegative fourth remainder also gives the lower bound
\[
 1+\frac{\beta\eta}{2\delta}+\frac{\beta(\beta+1)h}{6\delta^2}
   -C_7 E_*|D|^3.                                                \tag{14}
\]
Finally \(g(u)\ge w(u^2/2-O(u^4))\) uniformly for small positive \(u\). Its third derivative at zero is \(w(1-2q)\ge0\), and the fourth derivative divided by \(w\) is uniformly bounded near zero by differentiating (4). By (7), \(u=O(\rho)\) since \(v\alpha\ge1/8\). Thus
\[
 \frac{C}{R S}\ge \frac{\alpha}{c}
          \left(\frac{\delta u}{\alpha\rho}\right)^2 (1-O(\rho^2)),
 \qquad
 \frac{\delta u}{\alpha\rho}\ge F+\frac{\alpha\rho}{2\delta}F^2.    \tag{15}
\]
The second inequality follows by expanding \(-\log(1-x)\) in (13).

## 3.4. Excluding all the small variance sequences

Pass to a subsequence along which \(t\) has a limit in \([0,\infty]\).

**Bounded \(t\).** If \(q_0>0\), necessarily \(t\to0\), as the limiting posterior at positive time is nonconstant. For \(t\to0\) the following estimates are uniform even for \(q\to0\).
\[
 \rho\sim wt,\qquad
 \eta=(3(1-2q)+o(1))\rho,\qquad h=(3w+o(1))\rho,\qquad
 E_*|D|^3=o(\rho).                                               \tag{16}
\]
To check this, write \(b=s(1-s)\), \(\epsilon=\sqrt t\), and \(G\) standard normal under the original law. Then
\[
 r=s+b\{\epsilon G+\epsilon^2((1-2s)G^2-1)/2+O_{L^j}(\epsilon^3)\},
 \quad \frac{A_s^p}{E A_s^p}=1+ps\epsilon G+O_{L^j}(\epsilon^2)
\]
for every fixed finite \(j\). The logistic derivatives of positive order are bounded by a constant times \(b e^{|x|}\) for log odds increment \(x\), and the derivatives of the weight by a constant times \(e^{2|x|}\), giving these remainders. Thus \(q=s+O(bt),\, b/w\to1\). After centering, the variance is \(b^2 t(1+o(1))\), the third moment is \(b^3t^2(3(1-2s)+o(1))\), and the fourth is \(b^4 t^2(3+o(1))\). In the cube the linear tilt contributes \(3ps\) and the mean correction cancels it. The fifth absolute moment is \(O(b^5 t^{5/2})\). This proves (16).

If \(t\to t_0\in(0,\infty)\), then \(q\to0,\ s/q\to1\), and \(r/q\) under \(\nu\) converges in moments of every fixed order to the mean one lognormal of time \(t_0\). Indeed \(r/s=\xi/A_s\), \(A_s\ge1-s\), and \(E_\nu r/s=q/s\to1\) by dominated convergence. Therefore
\[
 \rho\sim q(e^{t_0}-1),\quad \eta/\rho\to e^{t_0}+2,\quad
 h=O(\rho^2),\qquad E_*|D|^3=o(\rho).
\]
The skewness ratio uses \(e^{3t_0}-3e^{t_0}+2=(e^{t_0}-1)^2(e^{t_0}+2)\).

For \(q_0>0\) insert (16) in (13) through (15), using \(\alpha\to0\). The lower bound on \(C/(RS)\) is
\[
 1+\left(\frac{3(1-2q_0)+2q_0}{1-q_0}+o(1)\right)\rho .
\]
The coefficient is at least \(2\), whereas (12) gives at most \(2/3+o(1)\) since \(B\to0\). For \(q_0=0\), either bounded time case has \(\eta/\rho\ge3-o(1)\). Equations (13) through (15) give a coefficient at least \(3\beta+\alpha-o(1)\ge2-o(1)\). The upper coefficient from (12) is at most \(2\beta/3+8/(3kp)+o(1)\) because \(B=4/(3k)+o(1)\). It is at most \(2+o(1)\), with a strict limiting gap. Indeed if \(k\to\infty\) the second term tends to zero, and for fixed \(k\ge2\), \(\lim\alpha\ge1/(2k)>0\). All these cases contradict violation.

**Unbounded \(t\).** Now \(q\to0\) by the time bound in section 3.1. Let \(\mu=E_1 r=q+\delta\rho\to0\). Under label one, \(r/\mu\to0\) in probability. In fact for any fixed \(0<l<L\), the interval \([l\mu,L\mu]\) has bounded log odds length, so its probability tends to zero by the density bound of section 3.2. The probability above \(L\mu\) is at most \(1/L\). Since \(E_1(\mu/r)=\mu/q\), it follows that \(\mu/q\to\infty\). Also \(E_1(r/\mu)^2\to\infty\), since bounded second moments along a subsequence would imply uniform integrability and contradict mean one. Thus \(\rho\sim\mu\) and
\[
 \eta=\frac{E_1 r^2-3q\mu+2q^2}{\delta\rho}\gg\rho,\qquad
 h\le\eta+q+q^2.
\]
Here \(\gg\) means that the ratio tends to positive infinity. For the last inequality, under squared deviation weighting the variable \(r-q\) lies in \([-q,1]\) and \(x^2\le x+q+q^2\) there. Hence \(h\le(1+o(1))\eta\), \(0<\eta\le1\) eventually. The linear bound in (13) and (15) give \(C/(RS)\ge1+\beta\eta-o(\eta)\). In (12) the upper bound is at most
\[
 1+\beta\eta\left(\frac1{3k}+\frac{2}{3k^2}\right)+o(\eta)
 \le 1+\frac{\beta\eta}{3}+o(\eta),
\]
using \(b_*/k\to1\). This is impossible since \(\beta\ge1/2\). Every sequence of violations with \(n\to\infty\) has now been excluded, proving the first theorem.

# 4. The explicit family \(n=2k\)

Here \(c=1/(2(n-1))\), \(A=nc\), and \(n\ge4\) since \(k=1\) is known. This proof is independent of the limiting argument.

## 4.1. Symmetry and scalar bounds

Let \(b=a^2/4\). Under the original law \(x_i=\log(\xi_i)/2\) are normal with mean \(-b\) and variance \(b\). Let \(\sigma\) be a uniform sign vector with sum zero. Then
\[
 X=e^{\sum x_i}E_\sigma e^{\sum\sigma_i x_i},\qquad
 Y=e^{\sum x_i}\prod\cosh x_i.
\]
Tilting by \(e^{p\sum x_i}\) shifts all means to \(\alpha b\). The balanced sum is invariant under common translations. On recentering, use independent coordinates with law proportional to \(\cosh^p x\,dN(0,b)(x)\), and set \(z=\tanh x,\ \rho=Ez^2,\ \tau=Ez^4-\rho^2,\ \ell=-\log(1-\rho)\). Symmetry gives
\[
 W=E_\sigma\prod_i(1+\sigma_i z_i),\qquad
 -\Delta=\log E W^p-C,\qquad
 C=n\log E(\cosh(\alpha b)+z\sinh(\alpha b))^p
 \ge pn\log\cosh(\alpha b).                                      \tag{17}
\]
Here \(E W=1\) by independence. The model agrees with the standardized coordinates in section 3.3.

We need the two scalar bounds
\[
 0\le\tau\le\min(2\rho^2,\rho(1-\rho)),\qquad
 \ell\le M b,\quad M=1+\max\{0,p\alpha/2-\beta(1+\beta)/8\}.        \tag{18}
\]
The second upper bound on \(\tau\) follows from \(|z|\le1\). For the first, write \(V=x^2/(2b)-p\log\cosh x\). Under the density proportional to \(e^{-V}\), integration by parts gives \(ExV'=1,\ Ex^3V'=3Ex^2\). Since \(V'/x\) increases in \(|x|\), taking covariance with \(x^2\) under the law weighted by \(x^2\) gives \(Ex^4\le3(Ex^2)^2\). Also \(f(y)=\tanh^2\sqrt y\) is increasing and \(f(y)/y\) decreases. Hence \(f(x^2)/Ef(x^2)-x^2/Ex^2\) has mean zero and changes sign from positive to negative at most once as \(x^2\) increases. Multiplying by the increasing sum of these two normalized quantities and integrating gives \(Ez^4/\rho^2\le Ex^4/(Ex^2)^2\).

For the time bound, denote by \(\rho_-\) the mean of \(\tanh^2 x\) under the law with \(\cosh^{-\beta}\) in place of \(\cosh^p\). Differentiating the ratio \(1-\rho=E_{N(0,b)}\cosh^{-\beta}x/E_{N(0,b)}\cosh^p x\) by the Gaussian heat equation gives
\[
 \ell'=1+\tfrac12 p\alpha\rho-\tfrac12\beta(1+\beta)\rho_-.
\]
All integrations and differentiations are justified by Gaussian tails against exponentials of linear growth. Integration by parts gives \(Ex\tanh x=b(1+\alpha\rho)\ge\rho\). Under the negative exponent write \(V_-=x^2/(2b)+\beta\log\cosh x\). Cauchy Schwarz and integration by parts yield
\[
 (1-\rho_-)^2=(E_- \tanh x\,V_-')^2
 \le\rho_- E_- V_-''=\rho_-(1/b+\beta(1-\rho_-)).
\]
Therefore \(\rho_-\ge b/(1+(2+\beta)b)\ge\rho/(1+3\rho)\ge\rho/4\). Integrate \(\ell'\le M\) from zero to obtain (18).

Write \(h_0=\alpha/c\). Two useful consequences of the formula for \(M\) are
\[
 M\le h_0^{1/4},\qquad (1+c)M\le p.                              \tag{19}
\]
For \(\alpha\le1/6\), \(M=1\). On \([1/6,1/2]\), \(M\) is convex, while \((6\alpha)^{1/4}\) and \(6p/7\) are concave. Both dominate \(M\) at the endpoints, where \(M=1,41/32\), proving (19).

## 4.2. The range \(\rho\ge4/5\)

Expand \(W\) as in section 3.3. Only even degrees occur. For even \(l\) the coefficient is
\[
 c_l=(-1)^{l/2}\binom{n/2}{l/2}/\binom nl,\qquad
 a_l=\binom nl c_l^2,\quad a_0=a_n=1,\ a_2=A.
\]
This follows by evaluating \(\prod(1+\sigma_i y)=(1-y^2)^{n/2}\). The ratios \(a_l/a_{l-2}=(l-1)(n-l+2)/(l(n-l+1))\) and symmetry show \(a_l\le A\) for \(2\le l\le n-2\). Thus \(K=\sum a_l\rho^l\le 1+A\rho^2/(1-\rho^2)\) when \(\rho\ge4/5\), because the geometric tail starting at \(n\) covers \(\rho^n\). Also \(\log K\le-\log(1-\rho^2)\le\ell\).

For these \(\rho\),
\[
 \frac{\log K}{A}\le 2\log\left(1+\frac{\rho^2}{2(1-\rho^2)}\right)
 \le \ell^2/2 .                                                  \tag{20}
\]
The first bound uses \(A\ge1/2\) and concavity of log. At \(\rho=4/5\) the second follows from \(\log(17/9)<0.64,\ \log5>1.6\), obtained for example from the positive series \(2\sum_{j\ge0}x^{2j+1}/(2j+1)\) at \(x=(y-1)/(y+1)\) for \(\log y\), with the tail after 12 terms bounded by \(2x^{25}/(25(1-x^2))\). Its left side has derivative in \(\ell\) equal to \(2\rho/((1+\rho)(1-\rho^2/2))\le2\rho\le\ell\). The last inequality holds at \(4/5\) and persists by differentiation.

By (17) through (19) and monotonicity of \(\log\cosh y/y\) for \(y>0\),
\[
 C/\alpha\ge n(1+c)\log\cosh(c\ell)/c.
\]
Use \(\log\cosh y\ge y^2/2-y^4/12\), obtained by integrating \((\tanh y)'=1-\tanh^2 y\ge1-y^2\) twice. Through \(\ell=4\) this gives \(C/\alpha\ge A\ell^2/2\) because \((1+c)(1-16c^2/6)\ge1\) for \(c\le1/6\). At \(4\) the latter bound is at least \(4\), so monotonicity of the same ratio gives \(C/\alpha\ge\ell\) thereafter. Now (6) and (20) suffice.

## 4.3. The range \(0<\rho\le4/5\)

Put \(S=A\rho^2,\ U=-e_2(z)/(n-1)\). Let \(L_c\) denote the expression (3) with the parameters replaced by \(\alpha=c\) while keeping the actual observation law. We will establish the two polynomial bounds
\[
 \max(K-1,L_c)\le S\,P_{11}(\rho)^2(1-3c^2\rho^2/4),
 \qquad P_{11}(r)=\sum_{j=0}^{11}\frac{r^j}{j+1}.                 \tag{21}
\]
First see why these suffice. The mixed moment \(E W U^2=S D_2\) computed below satisfies \(0\le D_2\le1\). Thus \(J_\alpha\le J_c+(\alpha-c)S/3\) by (3), since \(EW^2U^2\ge0\). As \(\beta/p\) decreases, separating the signs of \(J_c\) gives
\(L_\alpha\le\max(K-1,L_c)+(\alpha-c)S/3\).

On this interval \(\ell\ge\rho P_{11}(\rho)\), \(\ell/\rho\le(5/4)\log 5<2.1\), and \(\ell^2<3\) (the same log series suffices). Substituting \(b\ge\ell/M\) into (17), and using the fourth degree lower bound for \(\log\cosh\), gives
\[
 \frac{C}{R}\ge A\ell^2\sqrt{h_0}\,(1-\alpha^2\ell^2/6)
 \ge A\ell^2(1-3c^2\rho^2/4+(\alpha-c)/3).
\]
Indeed \(\sqrt{h_0}\ge1+2(\alpha-c)\) since \(\sqrt{\alpha c}+c\le1/2\). Also \(1-\alpha^2\ell^2/6\ge7/8\) and \((\alpha^2-c^2)\ell^2/6\le(\alpha-c)/3\). This proves the second inequality. Consequently (3) and (21) imply the desired comparison.

### Computing the mixed moments

Use \(r=\rho,\ x=1/(n-1),\ T_0=\min(2r^2,r(1-r))\) for the rest of this section. For even \(0\le l\le n\) define
\[
 \begin{aligned}
 D_l&=\tfrac x2[l(n-l+1)-2l(n-l)r+(n-l)(l+1)r^2],\\
 V_l(\tau)&=(n-l)x^2\left[\tau(l-(l+1)r)^2+
                   \frac{\tau^2(l+1)^2}{2(n-l-1)}\right].
 \end{aligned}
\]
At \(l=n\) the latter is zero. In particular \(D_2=1-(1-x)(2r-3r^2/2)\in[0,1]\). Orthogonality gives
\[
 \begin{aligned}
 E W(W-1)U&=\sum_{l\ge2}a_l r^l D_l,\qquad EW U^2=S D_2,\\
 EW^2U^2&=\sum_{l\ge0}a_l r^l(D_l^2+V_l(\tau)).
 \end{aligned}                                                   \tag{22}
\]
All such sums are over even degrees. To verify, expand \(WU\) using the mutually orthogonal variables \(1,z,z^2-r\) in each coordinate, of squared norms \(1,r,\tau\). For a fixed set of \(l\) singletons and zero, one, or two additional centered squares the coefficients are respectively
\[
 \begin{aligned}
 &-x[\tbinom l2 c_{l-2}+l(n-l)r c_l+\tbinom{n-l}2 r^2c_{l+2}]=c_l D_l,\\
 &-x[l c_l+(n-l-1)r c_{l+2}]=-xc_l[l-(l+1)r],\\
 &-xc_{l+2}.
 \end{aligned}
\]
Only feasible patterns are included. These count how the pair in \(U\) intersects the original monomial. Use \(c_{l+2}/c_l=-(l+1)/(n-l-1)\) when available. Squaring and counting choices of the additional coordinates gives the last line of (22), and inner products with \(W-1,U\) give the first line.

### Exact certificate for (21)

For the variance, \( (K-1)/S\le 1/(1-r^2)+r^2\), by \(a_l\le A\) except at \(0,n\) and \((1/A-1)r^{n-2}\le r^2\). Thus the first polynomial to check on \([0,4/5]\) is
\[
 (1-r^2)P_{11}^2(1-r^2/48)-1-r^2(1-r^2).                        \tag{23}
\]
For \(L_c/S\) set \(\gamma=1-c,\ f=(2-c)/3,\ y_l=a_l/A,\ V_l=V_l(T_0)\), and put
\[
 M_0=A r^2+2xT_0+x^2(T_0/r)^2.
\]
The apparent division is polynomial on each interval. This is the degree zero contribution to \(EW^2U^2/S\) with \(\tau=T_0\). By (18), (22) and (3) an upper bound is
\[
 F_n=1+\frac{\gamma}{1+c}[(1-D_2)(1-fD_2)+f(V_2+M_0)]
 +\sum_{l=4,6,\ldots,n} y_l r^{l-2}
 \frac{2-2\gamma D_l+\gamma f(D_l^2+V_l)}{1+c}.                   \tag{24}
\]
For each even \(4\le n<128\) check \(P_{11}^2(1-3c^2r^2/4)-F_n\) on \([0,1/3]\) and \([1/3,4/5]\).

Here is the single uniform computation for even \(n\ge N=128\). In the following majorant use \(x,c,A,\gamma,f,M_0,y_l\) evaluated at \(N\). For \(2\le l<64\) set
\[
 D=\tfrac12[l(1-r)^2+r^2],\quad
 D^-=D-xl(l-2)(1-r)^2/2,\quad D^+=D+xlr,\quad
 V^+=xT_0(l-(l+1)r)^2+x^2T_0^2(l+1)^2 .
\]
Use in place of \(F_n\)
\[
 F_\infty=1+(1-D)(1-fD)+\tfrac23(V^++M_0)
 +\sum_{l=4,6,\ldots,62} y_l r^{l-2}
 [2-2\gamma D^-+\tfrac23((D^+)^2+V^+)]
 +14\cdot64^2 r^{62},                                           \tag{25}
\]
where the terms before the sum use \(l=2\).

To justify this majorant, the exact \(D_l\) is \(D\) plus
\[
 \frac{-l(l-2)(1-r)^2+2lr-(2l-1)r^2}{2(n-1)}.
\]
Thus \(0\le D^-\le D_l\le D^+\) in the indicated degrees, and \(D_2\ge D\). Also \(V_l\le V^+\) since \((n-l)/(n-l-1)\le2\) for \(l\le n-2\), and \(M_0\) decreases in \(n\). The factor \(y_l\) decreases in \(n\) by its successive ratios. For \(l\ge4\) the numerator in (24) is positive by completing the square, since \(2-\gamma/f>0\). These facts justify the replacements through degree 62. For all \(l\ge64\) use \(y_l\le2,\ 0\le D_l\le l,\ V_l\le l^2\). The bound on \(D_l\) follows by convexity and the endpoint values at \(r=0,1\), where the bracket is respectively \(l(n-l+1)\) and \(n\). The variance bound follows from \(T_0\le1/4\) and the bound by \(V^+\) with \(x=1/(n-1)\) when \(l<n\). Thus each term is at most \(4l^2 r^{l-2}\), and the successive ratio of this geometric majorant with its polynomial factor is at most \((66/64)^2(4/5)^2<0.7\). This gives the last term of (25). Use \(c\) at \(N\) on the right of (21), which only decreases that bound.

For reproducibility, the following finite arithmetic specification is also implemented in `certificate.py`. All 127 polynomials with their intervals use rational coefficients. For each polynomial \(P=\sum_{j=0}^d p_j r^j\) above clear denominators by a positive integer. Write the interval as \([a/m,b/m]\) with integers \(m>0,\ a<b\). Starting with the list \([p_d]\), for \(j=d-1,\ldots,0\) replace the list \(h\) by the list indexed \(0\le i\le d-j\) with entries
\[
 p_j m^{d-j}\binom{d-j}i+a h_i+b h_{i-1},
\]
using zero for missing indices. This is Horner evaluation of
\(m^d(1+y)^d P((a+by)/(m(1+y)))\).
The final counts are 27 entries for (23), 8,302 entries for (24) and 130 entries for (25), 8,459 in total. All are nonnegative, the entries at index one and the last index are positive in every list, and the constant is positive whenever \(a>0\). These integer checks prove (21) by \(0\le y<\infty\) and continuity. This finishes the balanced theorem.

# 5. Approaches that did not close the full conjecture

1. **A uniform pair bound under external fields.** At the uniform law, \(-{\rm Cov}(I_i,I_j)/(q_iq_j)=2c\) for distinct coordinates. Give \(k-1\) other coordinates weights tending to infinity. The limiting residual sampler chooses one index, so this ratio tends to one. In the coordinate addition argument from the supplied general proof, at zero prior noise the derivative has sign determined by comparing this ratio times \(r m''(r)/m'(r)\) to \(2\alpha\), with \(m(r)=E(1-r+r\xi)^p\). For small positive added noise \(r m''/m'\to1\) at fixed interior \(r\) by Taylor expansion. Thus the required sign fails for these reweightings at \(\alpha=c<1/2\).
2. **Using only the conditional second moment.** For fixed \(n,k\), as \(a\to0\) at \(p=1+c\), (10) gives \(\log K\sim A\rho^2\), while \(C\sim R A\rho^2\). Indeed \(u\sim\alpha q t,\ \rho\sim wt\) by the expansions in section 3.4 and (13), and in (4) the second derivative in the bracket parameter at zero contributes \(p w(1+\alpha\rho)\) to the log expectation. The bound \(\alpha\log K\) therefore exceeds the required leading term by the factor \(2/p\). The quadratic correction in (3) removes this loss.
3. **Treating the posterior as uniformly close to its prior in relative terms.** For \(q\to0,\ t\to\infty,\ \rho\to0\), section 3.4 gives \(\eta/\rho\to\infty\). Even the standardized third moment estimate used for bounded time cannot be uniform here. The fourth moment term in (12) and the first order skewness gain in (13) address this regime.
4. **A monotone interpolation of the size law.** One path takes \(N\) to have independent Bernoulli summands with parameters \(q+\lambda(1_{\{i\le k\}}-q)\) and draws a uniform set given \(N\), \(0\le\lambda\le1\). The pair deficit from \(q^2\) is \(\lambda^2 w/(n-1)\), so the fourth order calculation for this sampler gives the candidate \(\alpha=\lambda^2 c\). More explicitly, for a pair deficit \(D\), the difference at degree four per pair is \(R D(2\alpha q^2-D)\). This follows by centering each \(\xi_i\) at one and collecting the terms with both centered variables squared. Testing the candidate order along the path checks the comparison against independent sampling. It gives no derivative sign along the path. The size law version and the unrestricted finite asymmetric case remain open here.

# 6. Numerical checks

The integer calculation in section 4.3 is part of the balanced proof. All floating point results below are diagnostics. The computations use only local files.

* **Direct moments.** In `checks.py` the tensor product Gauss Hermite rule groups permutations of identical node multisets with their exact multiplicities. At \(p=1+c\) it gave the following log gaps \(\Delta\) at \(a=0.1,1,1.5\), respectively.
  * \((n,k)=(4,2)\), 28 nodes, gave \(1.47209\cdot10^{-9},\ 0.000952323388,\ 0.00806413671\).
  * \((5,2)\), 22 nodes, gave \(1.61670\cdot10^{-9},\ 0.00123824384,\ 0.0112809951\).
  * \((6,2)\), 17 nodes, gave \(1.37411\cdot10^{-9},\ 0.00123974471,\ 0.0123256695\).
  * \((6,3)\), 17 nodes, gave \(7.28048\cdot10^{-10},\ 0.000487553462,\ 0.00406069810\).

  Across these cases and \(a=0.3,0.75\), decreasing the node count by three changed the log gap by at most \(6.65\cdot10^{-8}\), attained at \(a=1.5\). At \(a=0.1\) the maximum change was below \(1.2\cdot10^{-15}\).
* **Mixed moments.** With the same four pairs, \(a=0.15,0.8,1.6,3\) and \(\alpha=c,0.25,0.5\), 48 checks of the quadratic correction passed. The maximum absolute errors in \(EU^2\) and \(EU^3\) were below \(8\cdot10^{-16}\). For the balanced pairs at \(\alpha=c,0.35,0.5\), computing \(W\) directly by the elementary symmetric polynomial and comparing all three mixed moments in (22) with the sums in `bound.py` gave maximum absolute error \(1.34\cdot10^{-15}\) or less.
* **Scalar estimates.** Composite Gauss Legendre quadrature on \([-18,18]\), with intervals of length \(1/4\) and 12 or 16 nodes per interval, checked 135 combinations through \(n=10^6,\ a=5\), including \(\alpha=c\). The least \(u/(\alpha\ell)\) was \(1.0000016582\), and the largest change in \(u,\ell\) between the rules was \(3.02\cdot10^{-13}\) or less. Across 81 checks of section 3.1 the smallest \(\delta D-\ell\) was \(6.26\cdot10^{-12}\) to three significant digits. The bounds on \(m\) and \(\delta D'-m(1-m)\) held within \(1.2\cdot10^{-16}\).
* **Sparse growing signals.** At \(k=2,\ t=\log(n/2),\ \alpha=c\), the triples \((\rho,\eta,h)\) were approximately \((0.132288,0.575653,0.428684)\) at \(n=10^4\), \((0.069841,0.591606,0.455976)\) at \(10^6\), \((0.019642,0.609348,0.485221)\) at \(10^{10}\) and \((0.005616,0.619433,0.501368)\) at \(10^{14}\). In the last case \(\delta u/(\alpha\rho)\) was \(1.74813\).
* **Size law.** For the four direct moment pairs, the path in section 5 at \(\lambda=0.1,0.25,0.5,0.75,0.9\), \(a=0.3,0.75,1,1.5\) and \(\alpha=\lambda^2 c\) gave 80 positive numerical log gaps, ranging from \(6.51\cdot10^{-13}\) to \(0.006864\). These signs are uncertified.

The scripts run from this directory with `uv run --no-project --with numpy --with scipy --with mpmath --with sympy python file.py`. The exact checks use `series.py` and `certificate.py`. The quadrature tests use `checks.py`, which imports `bound.py`. The additional diagnostic grids in `balance.py` and `simple.py` compare the second moment and corrected bounds at the balanced threshold.




