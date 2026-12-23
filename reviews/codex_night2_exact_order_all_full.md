> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

PROVED for all. For every integer \(n=T\) and \(2\le k<n/2\),
\[
                         p_*(k,n)=1+\frac{n-k}{2k(n-1)}.
\]
I use the \(p\ge3/2\) theorem taken as given in Section 2 of the supplied report. With the two known boundary families the result covers \(1\le k\le n/2\).

# 1. Reduction

Write
\[
 q=k/n,\quad \delta=1-q,\quad w=q\delta,\quad b=1-2q,\quad
 c=\frac{\delta}{2q(n-1)},\quad A=\frac{n}{2(n-1)}.
\]
Let \(t=a^2>0,\ \xi_i=\exp(\sqrt t\,G_i-t/2)\) for independent standard normals. Put
\[
 X=e_k(\xi_1,\ldots,\xi_n)/\binom nk,\qquad
 Y=\prod_i(\delta+q\xi_i),\qquad \Delta=\log E Y^p-\log E X^p.
\]
We seek the least order above which \(\Delta\ge0\) for every signal and every order. Set \(\alpha=p-1,\ R=p\alpha/2,\ \beta=1-\alpha,\ \theta=(2-\alpha)/3\).

At positive integer orders the log moment is the cumulant generating function at \(t\) of the sum of pairwise subset overlaps among \(p\) independent replicas, by Gaussian integration. Both means are \(Rnq^2\). For fixed size, different pairs have covariance zero by conditioning on a shared replica. Each variance is \(n^2w^2/(n-1)\) by sampling without replacement. For independent selection each variance is \(nq^2(1-q^2)\) and each shared covariance is \(nq^3\delta\). There are \(2R(p-2)\) ordered pairs of distinct edges sharing a vertex. Thus
\[
 \Delta=R n q^3\delta(\alpha-c)t^2+O(t^3).
\]
The derivatives through degree four in \(a\) are polynomials in \(p\) since both likelihoods are one at zero. This extends the coefficient identity to real orders. Differentiation through degree six is justified on compact signal intervals by Gaussian exponential moments, bounding negative powers using any single positive summand. Odd coefficients vanish by symmetry. Every \(1<p<1+c\) fails at small signal. By the given theorem it remains to treat \(c\le\alpha\le1/2\). Here \(c\le1/4,\ c/\delta\le1/3\).

Define
\[
 F_s=1-s+s\xi,\quad P=s\xi/F_s,\quad
 d\nu=F_s^p\,d\mathbb P/E F_s^p,\quad E_\nu P=q.
\]
The derivative of the mean in input log odds is \(E_\nu P(1-P)+p\operatorname{Var}_\nu P>0\), and its endpoints are zero and one, so \(s\) exists uniquely. Write
\[
 u=\log\frac{q(1-s)}{\delta s}=\log\frac{E[\xi F_s^\alpha]}{E F_s^\alpha},\quad
 r=\rho=\frac{\operatorname{Var}_\nu P}{w},\quad \ell=-\log(1-r),\quad
 \eta=\frac{E_\nu(P-q)^3}{wr},\quad h=\frac{E_\nu(P-q)^4}{wr}.
\]
The second identity for \(u\) follows by dividing the means for \(P,1-P\). Positive covariance gives \(u>0\), and \(0<r<1\).

Under the product of the \(\nu\) laws, draw independent Bernoulli labels conditionally with probabilities \(P_i\). Their unconditional law is independent with parameter \(q\). For their sum \(N\) put
\[
 W=\frac{\Pr(N=k\mid P_1,\ldots,P_n)}{\binom nk q^k\delta^{n-k}},
 \quad K=E W^2,\quad S=A r^2.
\]
Expectations of functions of the \(P_i\) are now under this product law. Expansion gives \(E W=1\) and
\(W=(s/q)^k((1-s)/\delta)^{n-k}X/\prod_i F_s(\xi_i)\).
Consequently
\[
 -\Delta=\log E W^p-C,\quad C=n\log E(Pe^{\delta u}+(1-P)e^{-qu})^p
 \ge pn g(u),\quad g(u)=\log(qe^{\delta u}+\delta e^{-qu}).        \tag{1}
\]
Indeed the random base in \(C\) equals \((s/q)^q((1-s)/\delta)^\delta F_q/F_s\). The bound is Jensen. Jensen under density \(W\) also gives \(\log E W^p\le\alpha\log K\).

The small signal obstruction forces a comparison sharp through the leading term of \(\log E W^p\). For small \(r\) we use a quadratic correction to the second moment estimate. The term \(br^2\) in the next bound supplies extra cost when the sampling fraction is small. Higher moments of \(P\) enter both sides of the comparison. For large \(r\) a logarithmic derivative bound on \(K\) suffices.

# 2. Scalar bounds at fixed output mean

For all \(0<q\le1/2,\ 0<\alpha\le1/2,\ t>0\), we will prove
\[
 br\le\eta\le b,\qquad 0\le h\le w+b\eta,\qquad
 \boxed{m\,\frac{\delta u}{\alpha}\ge \ell+\frac7{10}b r^2,\qquad
 m=1+\frac98(\alpha-1/4)_+.}                                      \tag{2}
\]

## 2.1. Differential identities

Let \(x\) be input log odds and let
\(L(t,x)=p^{-1}\log E(1+\exp(x+\sqrt t G-t/2))^p\).
Then \(L_x=q,\ L_{xx}=B=wH,\ H=1+\alpha r\) by the derivative of the tilted mean. The heat equation with drift gives \(L_t=(L_{xx}+pL_x^2-L_x)/2=\alpha(q^2+wr)/2\).
Use \(q,t\) as independent variables from now on. Inverting \(L_x=q\) gives
\[
 (u/\alpha)_t=q+(br+wr_q)/2,\qquad (u/\alpha)_q=r/B.
\]
Commuting derivatives yields \(r_t=B^2(2+(wr)_{qq})/(2w)\). For
\(\mathcal D=\partial_t-\tfrac12 B^2\partial_{qq}\) and \(U=\delta u/\alpha\), this gives
\[
 \mathcal D r=wH^2(1-r+b r_q),\qquad
 \mathcal D U=w+\delta b r(1+\alpha r/2)+Br.                       \tag{3}
\]
Differentiation of the normal integrals on compact sets uses a polynomial times an exponential linear in \(|G|\) as majorant.

## 2.2. Skewness

In the log odds \(z\) of \(P\), the tilted density is proportional to
\[
 \exp(-(z-x-\alpha t/2)^2/(2t))\cosh^p(z/2).
\]
The Gaussian center is nonpositive by reflection and monotonicity in the center. Conditional on \(|z|=y\) the mean of \(P\) is
\((1+\tanh(y/2)\tanh(y(x+\alpha t/2)/t))/2\), decreasing in \(y\).
Weighting by the decreasing function \(P(1-P)\) increases the mean. As \(E[(P-q)P(1-P)]=wr(b-\eta)\), this proves \(\eta\le b\). Multiplying \( (P-q)^2\le w+b(P-q)\) by \((P-q)^2\) proves the bound for \(h\).

Differentiating \(wr\) in \(x\) gives \(wr(2b-\beta\eta)\), by differentiating both the centered square and the tilt. For
\[
 Z=\log r-p\log(1-r)-\log w,\qquad D=r(1-r)/H,\qquad v=Z_q,
\]
we obtain
\[
 v=\frac{\beta(br-\eta)}{w(1-r)},\qquad r_q=D(v+b/w).
\]
We prove \(v\le0\). By (3) and the chain rule,
\[
 \mathcal D Z=\Phi(q,r,v)
 =\frac{wH^3}{r}\left(1+\frac{br}{H}(v+b/w)\right)
 +\frac{B^2}{2}\left((\log w)''+D'(r)(v+b/w)^2\right).
\]
In particular
\[
 F=\Phi(q,r,0)=wH^2(1-\beta r)/r+b^2(1-\beta r-\alpha\beta r^2/2),
\]
\[
 F_q+F_r D b/w=-\beta b\left[
 \frac{r(1-r)}w+4(1-r)^2+\alpha r(5-4r)+\alpha^2r^2\right]\le0.    \tag{4}
\]
Here \(F_q\) keeps \(r\) fixed. Differentiating the equation for \(Z\) gives
\[
 \mathcal D v=(BB_q+\Phi_v)v_q+\Phi_q+\Phi_r D(v+b/w).
\]
In \(B_q\) the derivative is total. On a closed interior strip of positive times the last two terms together equal the left side of (4) plus a bounded multiple of \(v\), by polynomial division in \(v\).

On each finite time interval, \(\eta/(br)\) extends continuously to \(q=0,\ q=1/2,\ t=0\). At \(t=0\) the value is 3, and at \(q=0\) it is \(e^t+2\). To verify this write \(\epsilon=\sqrt t\) and \(P=s+s(1-s)J,\ J=(\xi-1)/F_s\).
The centered moments of \(J\) under the tilt are smooth in \(s,\epsilon\) up to the endpoints since \(F_s^{-1}\le1+\xi^{-1}\). The equation determining \(s\) has a positive derivative in \(s\) also at zero, where it equals one. Thus \(s\) is smooth up to \(q=0\), with \(s/q\to1\). The ratio in question is
\[
 \frac{w}{s(1-s)}
 \frac{E(J-EJ)^3}{b\,(\operatorname{Var}J)^2}.
\]
The variance divided by \(\epsilon^2\) extends smoothly and positively, and the centered cube divided by \(\epsilon^4\) extends smoothly. Indeed \(J=\epsilon G+\epsilon^2((1-2s)G^2-1)/2+O_{L^j}(\epsilon^3)\) for every fixed \(j\), and the normalized tilt is \(1+ps\epsilon G+O_{L^j}(\epsilon^2)\). The leading variance coefficient is one and the cube coefficient is \(3(1-2s)\), since the linear tilt contribution \(3ps\) cancels the centering contribution. Smooth division follows from Taylor's integral formula. At \(q=1/2\) the cube vanishes by reflection, so its smooth quotient also has the factor \(b\). At \(s=0\) use the variance \(e^t-1\) and cube \((e^t-1)^2(e^t+2)\) of \(\xi\). This proves the extensions including the corners.

Consequently on \(0<t\le t_*\), for arbitrary finite \(t_*\), there exist \(\epsilon_0,q_0>0\) such that \(v\le0\) whenever \(t\le\epsilon_0\) or \(q\le q_0\), and \(v=0\) at \(q=1/2\). On the remaining closed rectangle take \(C_1\) larger than the bounded coefficient above. At any positive maximum of \(e^{-C_1t}v\), the spatial first derivative vanishes, the spatial second derivative is nonpositive and the time derivative is nonnegative, including a left derivative at \(t_*\). Thus \(\mathcal Dv\ge C_1v\), contradicting the equation and (4). This proves the lower skewness bound.

## 2.3. Boundary at \(q=1/2\) for the cost estimate

The input log odds are \(-\alpha t/2\) by symmetry. Then \(U=t/4\). Put \(d_0=t/4\) and let \(Y_0\) have law proportional to \(\cosh^p y\,dN(0,d_0)(y)\). We have \(r=E\tanh^2Y_0\). Write \(r_-\) for the corresponding mean with exponent \(-\beta\). Differentiating the normal integral ratio
\(1-r=E_{N(0,d_0)}\cosh^{-\beta}y/E_{N(0,d_0)}\cosh^p y\)
gives
\[
 \frac{d\ell}{dd_0}=1+p\alpha r/2-\beta(1+\beta)r_-/2.
\]
Integration by parts gives \(r\le E Y_0\tanh Y_0=d_0(1+\alpha r)\). Under the negative exponent set \(V=y^2/(2d_0)+\beta\log\cosh y\). By integration by parts and Cauchy Schwarz,
\[
 (1-r_-)^2=(E_-\tanh y\,V')^2
 \le r_-E_- V''=r_-(1/d_0+\beta(1-r_-)).
\]
Thus \(r_-\ge d_0/(1+(2+\beta)d_0)\ge r/(1+3r)\ge r/4\).
It follows that \(d\ell/dd_0\le1+\max(0,p\alpha/2-\beta(1+\beta)/8)\le m\).
The quadratic inside the maximum is increasing and convex, nonpositive at \(1/4\), and equals \(9/32\) at \(1/2\). Integration proves the required boundary value.

## 2.4. Interior comparison for the cost

Set \(g_0=7/10,\ f=\ell+g_0 b r^2,\ R_0=mU-f\).
At a spatial stationary point with \(R_0=0\), define
\[
 F_0=1+2g_0 b r(1-r),\quad R_1=1+2g_0 b(1-r)^2,\quad
 D_1=4g_0wHr(1-r),\quad y=qH(\ell-g_0r^2),\quad J=m\delta r-y.
\]
The stationary equation is \(B r_q=(1-r)J/F_0\). By (3),
\[
 \mathcal D R_0=
 w[m(1+rH)-H^2 F_0]+bHy-m\delta b\alpha r^2/2
 +\frac{R_1 J^2}{2F_0^2}-\frac{D_1J}{F_0}=:\mathcal P(y).         \tag{5}
\]
Indeed \(f_r=F_0/(1-r),\ f_{rr}=R_1/(1-r)^2,\ f_{qr}=-4g_0r\). The simplification uses \(b-2\delta=-1\).

We have \(y\ge y_0=qH(r-r^2/5)\) by the logarithm series. Two polynomial inequalities are
\[
 F_0^2(\mathcal P(y_0)-r^2/10)\ge0,\qquad
 F_0^2(\mathcal P'(y_0)+r/5)\ge0 .                                 \tag{6}
\]
Their certificate is in barrier_certificate.py. For each branch substitute \(q=Q/2,\ \alpha=(i+a)/4,\ i=0,1\) and keep \(r\) unchanged. In variables \(Q,r,a\) the degrees are respectively \((5,8,2)\) and \((3,5,1)\) in each branch. All tensor Bernstein coefficients on the unit cube are nonnegative. For each variable of degree \(d\), the conversion sends \(x^j\) to the list \(\binom ij/\binom dj\) for \(0\le i\le d\), zero for \(i<j\). The identity follows by factoring \(x^j\) out of the binomial expansion. The script clears denominators positively in each dimension. Since \(R_1/F_0^2\ge1/(1+7/20)^2>1/2\), minimizing the quadratic over \(y\ge y_0\) loses at most \(r^2/25\) from its value at \(y_0\). This proves positivity in (5).

At any spatial stationary point with \(R_0\ne0\), the same formula holds with \(y\) replaced everywhere by \(y+qH R_0\), from \(mU=f+R_0\). On a fixed finite time interval the resulting change is bounded in absolute value by \(C_0|R_0|\), uniformly up to \(q=0\), since \(r\) stays uniformly below one by continuity and \(F_0\ge1\). Both \(U,r\) extend by zero at \(q=0\) as seen above, and at time zero they vanish. Section 2.3 gives the other boundary. A negative minimum of \(e^{-(C_0+1)t}R_0\) would be interior in space at positive time, where \(\mathcal D R_0\le(C_0+1)R_0\), contradicting \(\mathcal D R_0\ge-C_0|R_0|\). This proves (2).

# 3. Converting the scalar bounds to cost

Since \(g(0)=g'(0)=0\) and \(g''(u)=w e^{-u}/(q+\delta e^{-u})^2\ge w/\cosh^2(u/2)\) for \(u\ge0\), we have \(g(u)\ge4w\log\cosh(u/2)\). For \(x\ge0\),
\[
 \tanh x\ge\frac{x}{1+x^2/3},\qquad
 \log\cosh x\ge\frac{x^2}{2(1+x^2/6)},\qquad
 2\log\cosh x\ge\tanh^2x .
\]
For the first bound differentiate \((1+x^2/3)\sinh x-x\cosh x\) to get \(x(x\cosh x-\sinh x)/3\ge0\). For the second compare derivatives using \((1+x^2/6)^2\ge1+x^2/3\). The third follows by differentiation.

For any \(0\le F\le f,\ F/\delta\le8\), equations (1) and (2) imply
\[
 \frac{C}{RA}\ge\frac{F^2}{c(m^2/\alpha+\alpha D)}
 \ge\frac{F^2}{1+(c F/\delta)^2/24},\qquad D=(F/\delta)^2/24.        \tag{7}
\]
Here \(nw c=A\delta^2\). To check the second inequality, \(1/\alpha+\alpha D\) decreases through \(1/4\). On \([1/4,1/2]\) the function \(m^2/\alpha+\alpha D\) is convex since \(m\) is affine. Its value at \(1/2\) is at most its value at \(1/4\) since \(2(41/32)^2+D/2\le4+D/4\) for \(D\le8/3\).

For \(0<r\le3/4\), take \(F=f\). Then \(f/r\le(4/3)\log4+21/40<12/5\). Using \(c/\delta\le1/3\) and the logarithm series gives
\[
 \frac C{RS}\ge G_1=\left(\sum_{i=0}^{22}\frac{r^i}{i+1}+\frac7{10}br\right)^2
                     (1-r^2/30).                                  \tag{8}
\]
The elementary logarithm bounds used here and below, \(693/500<\log4<139/100\), follow from \(4\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)\), retaining five terms and bounding the tail geometrically.

We also need a bound involving the higher moments. Put \(e=\eta/\delta,\ h_1=h/\delta^2,\ Q=q/\delta\), and \(D_0=(P-q)/\delta\). Under weighting by \(D_0^2/E D_0^2\) denote expectation by \(E_*\), so \(E_*D_0=e,\ E_*D_0^2=h_1\). We have
\[
 1-e^{-u}=\frac{\alpha r}{\delta}\frac{N_0}{E(1-D_0)^p},\qquad
 N_0=E_*\int_0^1(1-yD_0)^{-\beta}dy .
\]
Indeed the conditional means of \((1-D_0)^\alpha\) under labels zero and one have ratio \(e^u\), by canceling \(F_s^\alpha\) in their densities. The first is \(E(1-D_0)^p\) and their difference is \(-E[D_0(1-D_0)^\alpha]/q\). Use \(ED_0=0,\ ED_0^2=qr/\delta\).

For \(-Q\le z<1\), Taylor's integral gives
\[
 (1-z)^{-\beta}\ge1+\beta z+\tfrac12\beta(1+\beta)\delta z^2.
\]
For \(z\ge0\) the normalized remainder is at least one. For \(z\le0\) it is at least \(\int_0^1 2(1-y)(1-yz)^{-3}dy=1/(1-z)\ge\delta\). Hence
\(N_0\ge1+\beta e/2+\beta(1+\beta)\delta h_1/6\ge1\).
Also \(E(1-D_0)^p\le1+\alpha qr/\delta\) by \(x^\alpha\le1+\alpha(x-1)\) multiplied by \(x\ge0\).
In \(2\tanh(u/2)=(1-e^{-u})/(1-(1-e^{-u})/2)\) this gives \(2\tanh(u/2)\ge\alpha r N_0/\delta\), since \(q\le1/2\).
The third hyperbolic inequality now gives
\[
 \frac C{RS}\ge\frac{\alpha}{c}N_0^2
 \ge G_2=1+(1-c)\left(e+\frac{(2-c)\delta h_1}{3}\right).           \tag{9}
\]
Indeed \(\alpha(1-\alpha)\) is increasing, and \(\alpha(1-\alpha)(2-\alpha)\) is concave on this interval, with value at \(1/2\) above its value at \(1/4\). We will use the polynomial \(G=(1-c)G_1+cG_2\).

# 4. The range \(r\ge3/4\)

## 4.1. Count estimate

Here \(K\) depends only on \(n,k,r\). To see this, draw two independent conditional label vectors. Given the first has count \(k\), the numbers of losses and gains in the second are independent binomials of sizes \(k,n-k\) with parameters \(X_0=\delta(1-r),\ Y_0=q(1-r)\), since the common one-coordinate joint success probability is \(q^2+wr\). Their equality probability divided by \(\Pr(N=k)\) is \(K\).

Write \(J\) for the common count given equality, \(M=EJ,\ \mu=kX_0=(n-k)Y_0\), and \(p_j=\Pr(J=j)\). Then
\[
 (j+1)^2p_{j+1}=\frac{X_0Y_0(k-j)(n-k-j)}{(1-X_0)(1-Y_0)}p_j .
\]
Summing and using \(1-X_0-Y_0=r\) yields
\(r\operatorname{Var}J=(\mu-M)(\mu+r M)\).
The ratio of the laws \((j+1)p_{j+1}/M\) and \((k-j)p_j/(k-M)\) decreases, so the former has smaller mean by the covariance inequality. This says \(M-1+\operatorname{Var}J/M\le M-\operatorname{Var}J/(k-M)\), giving \(\operatorname{Var}J\le M(1-M/k)\). With \(z=\mu-M\ge0\) we obtain
\[
 z(1+r+z/M)\le r(1-X_0+z/k),\qquad
 z\le\frac{r(1-X_0)}{1+r-r/k}.
\]
Differentiating the finite equality probability in \(\ell\) gives
\[
 \frac{d\log K}{d\ell}=z\left(\frac1{1-X_0}+\frac1{1-Y_0}\right)
 \le\frac{2r}{1+r-r/k}.
\]
In particular, with \(\sigma=1-1/(2k)\),
\[
 \sigma\frac{d\log K}{d\ell}\le\frac{2r}{1+r}\le1,\qquad
 \log K\le 2(\ell-r).                                               \tag{10}
\]
The first inequality uses \(\sigma(1+r)\le1+r-r/k\). The latter bound integrates \(2r\) from zero, where the two counts are independent across replicas and \(K=1\). Both bounds apply to the count polynomial at any \(0<r<1\). For instance a channel realizing any such \(r\) reveals the label with probability \(r\) and otherwise uses the prior \(q\) as posterior. Its posterior variance is \(wr\).

## 4.2. Comparison above the split

Set \(r_0=3/4,\ z_0=693/500,\ z=\ell-z_0,\ f_0=z_0+63b/160\).
The function \(2r/(1+r)\) of \(\ell\) is concave, with value \(6/7\) and slope \(8/49\) at \(\log4\). Thus
\[
 \sigma\log K(r)\le \sigma\log K(r_0)+6z/7+4z^2/49 .
\]
For \(\ell\le3\), take \(F=f_0+z\le f\) in (7), since \(F/\delta\le2(3+63/160)<8\). The required comparison follows from the certificate in Section 6 for
\[
 \frac{(1+x)\sigma(1+c)}4(f_0+z)^2
 \ge\left[\sigma\log K(r_0)+6z/7+4z^2/49\right]
       \left[1+\frac{c^2}{24\delta^2}(f_0+z)^2\right],
 \qquad 0\le z\le807/500,\quad x=1/(n-1).                          \tag{11}
\]
Indeed \(C/\alpha=(p/2)C/R,\ p\ge1+c,\ 2A=1+x\).

For \(\ell\ge3\) use the convex lower bound
\[
 \frac{\sigma C}{\alpha}\ge
 L(\ell)=\frac{4\sigma pn w}{\alpha}
       \log\cosh\left(\frac{\alpha(\ell+63b/160)}{2m\delta}\right).
\]
At 3 the same estimates proving (7) and (11) apply to \(L\) itself. Its derivative at 3, by the bound on \(\tanh\) at \(3\alpha/(2m\delta)\), is at least
\[
 \frac{3\sigma p A\alpha}{cm^2}\left(1+\frac{3\alpha^2}{4m^2\delta^2}\right)^{-1}
 \ge 3\sigma A>1 .
\]
Here \(\alpha/m^2\ge c\) follows from (7)'s denominator comparison at \(D=0\), and \(m^2\ge3\alpha\) by checking the two branches (the difference decreases and stays positive). Now (10) gives \(\sigma C/\alpha\ge\sigma\log K\) throughout this range. This proves \(\Delta\ge0\) for \(r\ge3/4\).

# 5. The range \(0<r\le3/4\)

## 5.1. Fractional moment correction

For any square integrable test function \(V\) here put
\[
 H_0=(K-1)/S,\quad M=E[W(W-1)V]/S,\quad N_2=E[WV^2]/S,\quad Z_2=E[W^2V^2]/S.
\]
The fractional moment estimate of Section 2.1 of the supplied proof gives
\[
 \frac{p\log E W^p}{RS}\le
 \mathcal L=2H_0-2(1-\alpha)M+\frac{1-\alpha^2}{3}N_2
                      +\frac{(1-\alpha)(2-\alpha)}3 Z_2.           \tag{12}
\]
For a derivation, the Taylor remainder
\((1+\alpha(y-1)-y^\alpha)/(\alpha\beta(y-1)^2/2)\)
is \(\int_0^1 2(1-s)(1+s(y-1))^{-(2-\alpha)}ds\). This equals \(E[1/(1+B(y-1))]\) for a beta variable of parameters \(2-\alpha,1+\alpha\). Indeed both series at one have coefficients of \((1-y)^j\) equal to \(\prod_{i=0}^{j-1}(2-\alpha+i)/(3+i)\), and both are real analytic on \(y>0\). Jensen bounds this below by \(1/(1+\theta(y-1))\). Multiply by \(y\), use
\[
 y(1+\alpha(y-1)-y^\alpha)=\alpha(y-1)^2-(y^p-1-p(y-1)),
\]
and replace \((y-1)^2/D\) by its lower bound \(2(y-1)V-DV^2\) with \(D=1+\theta(y-1)\). Integrating at \(y=W\) and using \(\log z\le z-1\) gives (12).

## 5.2. Orthogonal expansion

Let \(\zeta_i=(P_i-q)/\sqrt w\) and \(I_i\) be the inclusion indicators of a uniform \(k\)-subset. Put
\[
 c_j=E\prod_{i=1}^j \left((I_i-q)/\sqrt w\right),\qquad
 v_j=\sqrt{\binom nj/A}\,c_j,\qquad z_j=\sqrt{j(1-(j-2)x)} .
\]
Use zero for out of range indices, including \(z_{n+1}=0\). Expanding the conditional label probabilities gives
\[
 W=\sum_{j=0}^n c_j e_j(\zeta),\qquad V=-x e_2(\zeta),\qquad
 K=A\sum_{j=0}^n v_j^2 r^j,\qquad H_0=\sum_{j=2}^n v_j^2 r^{j-2}.
\]
In fact for each indicator the likelihood factor is \(1+\zeta_i(I_i-q)/\sqrt w\), and unequal supports are orthogonal. Multiplying the zero sum of standardized indicators by the product of \(j\) of them gives
\((n-j)c_{j+1}=-j(c_{j-1}+bc_j/\sqrt w)\), using the standardized indicator square \(1+b(I_i-q)/w\). Thus, with \(B_0=b\sqrt{x/w}\),
\[
 v_0=1/\sqrt A,\quad v_1=0,\quad v_2=-1,\qquad
 z_{j+1}v_{j+1}=-jB_0v_j-z_jv_{j-1}\quad(2\le j<n).              \tag{13}
\]

Set
\[
 E_0=\sqrt{x/w}\,\eta,\quad D_0=xh/w,\quad T=D_0-E_0^2-xr,\quad
 m_j=(1-(j-1)x)_+.
\]
The one-coordinate orthogonal variables \(1,\zeta,\zeta^2-r-\eta\zeta/\sqrt w\) have squared norms \(1,r,rT/x\).
Define
\[
\begin{aligned}
 C_j={}&-\tfrac12 z_jz_{j-1}v_{j-2}-(j-1)E_0 z_jv_{j-1}
 -\binom j2 E_0^2 v_j-jm_j r v_j\\
 &\hspace{10mm}-jr E_0 z_{j+1}v_{j+1}-\tfrac12 r^2 z_{j+1}z_{j+2}v_{j+2},\\
 F_j={}&j\sqrt{m_j}\,v_j+j\sqrt{j+1}\,E_0v_{j+1}
       +r\sqrt{(j+1)(j+2)m_{j+1}}\,v_{j+2}.
\end{aligned}
\]
Then the exact expressions are
\[
\begin{aligned}
 M&=\sum_{j=2}^n r^{j-2}v_j C_j,\qquad N_2=v_2 C_2,\\
 Z_2&=\sum_{j=0}^n r^{j-2}
 \left[C_j^2+rT F_j^2+r^2 T^2\binom{j+2}2 v_{j+2}^2\right].
\end{aligned}                                                     \tag{14}
\]
To check them expand \(WV\), replacing each shared square by the three terms of the orthogonal decomposition. For fixed \(j\) singletons, and respectively zero, one or two specified additional orthogonal quadratic factors, the coefficients before normalization are, writing \(a_0=\eta/\sqrt w\),
\[
\begin{aligned}
 &-x\left[\binom j2(c_{j-2}+2a_0c_{j-1}+a_0^2c_j)
       +j(n-j)r(c_j+a_0c_{j+1})+\binom{n-j}2r^2 c_{j+2}\right],\\
 &-x[j(c_j+a_0 c_{j+1})+(n-j-1)r c_{j+2}],\qquad -xc_{j+2}.
\end{aligned}
\]
For example the three groups in the first line count the pair of \(V\) having two, one or zero positions in the final singleton set. Each extra quadratic factor uses one position of the pair. Only feasible patterns are counted. Multiply the first coefficient by \(\sqrt{\binom nj/A}\) to obtain \(C_j\). Squaring each coefficient, multiplying by \(\binom nj\binom{n-j}{l}\,r^j(rT/x)^l/S\) for \(l=0,1,2\), gives the last formula. Inner products with \(W-1,V\) give \(M,N_2\). The apparent negative powers cancel since \(C_0=O(r^2),\ C_1=O(r),\ F_0=O(r)\) for bounded parameters.

## 5.3. Polynomial reduction

We verify
\[
                             pG-\mathcal L\ge0 .                     \tag{15}
\]
For fixed \(r,\eta\), the dependence of \(\mathcal L\) on \(h\) is convex. The coefficient of \(T^2\) in (14) is nonnegative and all other terms are affine in \(h\). Thus it suffices to verify (15) at \(h=0,w+b\eta\). These are evaluations of polynomials, so neither endpoint needs to be realizable as a moment sequence.

Use the parameters
\[
 \eta=b[r+(1-r)s],\quad h=\lambda(w+b\eta),\quad 0\le s\le1,\quad
 \lambda=0,1 .
\]
The use of \(s\) here is local to the polynomial calculation. By (2) this covers the required skewness interval. Now
\[
 e=(1-Q)[r+(1-r)s],\quad h_1=\lambda[Q+(1-Q)e],\quad
 E_0=B_0[r+(1-r)s],\quad D_0=\lambda(x+B_0 E_0).
\]
The difference in (15) is a polynomial in \(r\), of degree at most four in \(s\) and two in \(\alpha\). This follows directly from (14), where \(C_j,T\) have degree at most two in \(s\) and \(F_j\) has degree at most one.

For the constant term in \(r\), write \(E_0,D_0,e,h_1\) at zero. We get \(H_0=1,\ M=N_2=1-E_0^2,\ Z_2=1-2E_0^2+D_0^2\). For the last identity the contributions at \(j=0,1,2\) are \(T^2,2E_0^2 T,(1-E_0^2)^2\). Thus the constant term of \(\mathcal L/p\) is
\[
 1+\frac{1-\alpha}{3}E_0^2+\frac{(1-\alpha)(2-\alpha)}{3(1+\alpha)}D_0^2.
\]
It decreases in \(\alpha\), so take \(\alpha=c\). Since \(E_0^2=2ce^2,\ D_0=2c h_1\), the constant term comparison reduces to
\[
 e+(2-c)\delta h_1/3-2e^2/3-
       \frac{4c(2-c)}{3(1+c)}h_1^2\ge0.                            \tag{16}
\]
At \(h_1=0\) this follows from \(0\le e\le1\). At \(h_1=Q+(1-Q)e\) it is concave in \(e\) and the certificate checks \(e=0,1-Q\). At zero we check \(\delta-4cQ/(1+c)\ge0\) after removing nonnegative factors.

The rest of the calculation verifies that the polynomial after subtraction of its constant coefficient, divided by \(r\), is positive on \(0\le r\le3/4\). Sections 6 and 7 give the full arithmetic specification.

# 6. Finite degrees and error bounds

All computations of (11), (15) and (16) use certificate.cpp. The degree cutoff is \(L=136\). Retain \(v_j\) through \(L+2\), with zeros after \(n\). Retain \(H_0\) and \(K\) through \(j=L+2\), and (14) through \(j=L\). The following estimates bound the discarded quantities uniformly.

## 6.1. Tails

At \(R_*=49/50\), (10) gives \(K(R_*)\le2500\exp(-49/25)<400\) by the exponential series. Thus \(\sum v_j^2 R_*^j\le800\). The discarded part of \(K(3/4)\) is at most \(400(75/98)^{139}<10^{-8}\).

For the other tails, bound the absolute values of the Bernstein coefficients in \(s\) of each polynomial, evaluated at fixed \(r\). Such a bound is preserved by raising the degree, and bounds multiply under products. Indeed the product coefficient of index \(i\) from degrees \(a,d\) is the sum of products at indices \(j,i-j\) with weights \(\binom aj\binom d{i-j}/\binom{a+d}i\), nonnegative and summing to one.

Let \(U_j=\max_{|i-j|\le2}|v_i|\). For \(j\ge137\) all active \(z_i\) in (14) are at most \(\sqrt{j+2}\), and \(m_j\le1\).
We have \(B_0^2=2c(1-Q)^2,\ x=2cQ\), so \(B_0^2+x\le2c\le1/2\). Therefore \(E_0,D_0\) have Bernstein coefficients in \([0,1]\), and \(T=D_0-(E_0^2+xr)\) has them in \([-1,1]\). It follows that coefficients of \(C_j,F_j\) are bounded in absolute value by \(j^2 U_j,2j^{3/2}U_j\) respectively. For \(C_j\) the multiplier is at most
\(j+2+2j\sqrt{j+2}+j^2/2+j\le j^2\), and for \(F_j\) it is at most \(j+j\sqrt{j+1}+j+2\).
In (12) the coefficient bounds in \(\alpha\) of the factors of \(H_0,M,Z_2\) are at most \(2,2,1\). Consequently the total omitted part of any coefficient in \(s,\alpha\) after division by \(r\) is bounded in absolute value by
\[
 20\sum_{j\ge137} j^4(3/4)^{j-3} U_j^2
 \le 20\cdot5\cdot800\,(50/49)^2\,137^4(3/4)^{134}(50/49)^{137}
 <3/100.                                                         \tag{17}
\]
Indeed \(j^4(75/98)^j\) decreases there, and summing \(U_j^2 R_*^j\) costs at most \(5R_*^{-2}\) times the original weighted sum. The omitted terms have no constant coefficient. Padding \(H_0\) with two more terms than the other sums only reduces the absolute majorant.

## 6.2. Checking (11)

At \(r_0\) add \(10^{-8}\) to the upper bound from the retained sum. Denote the resulting upper endpoint by \(K_0\). The code needs \(K_0\le3\). For \(t_0=(K_0-1)/(K_0+1)\le1/2\) an upper bound for \(\log K_0\) is
\(2(\sum_{i=0}^{15}t_0^{2i+1}/(2i+1)+t_0^{33})\) by the geometric series. An upper endpoint larger than \(1/2\) in the interval calculation may instead use the bound 10.

Subtract the right side of (11) from the left with this logarithm bound. Write the resulting coefficients in increasing powers of \(z\) as \(a_0,\ldots,a_4\). The last two are nonpositive. Put \(g=a_2+(807/500)(a_3+(807/500)a_4)\). The code checks \(g>0,\ a_0>0\) and either \(a_1\ge0\) or \(4a_0g>a_1^2\) when \(a_1\) is negative. Thus the lower quadratic \(a_0+a_1 z+gz^2\) is positive throughout the required interval.

## 6.3. Checking (15)

For each \(\lambda\) compute (14) as power polynomials in \(r\) and Bernstein polynomials on \(s\in[0,1]\). The degree two coefficients of \(E_0\) are \(B_0r,B_0(1+r)/2,B_0\), and those of \(E_0^2\) are \(B_0^2(r^2,r,1)\). In \(F_j^2\) use the square of the first endpoint, the product of endpoints, and the square of the second. Form the degree two coefficients of \(C_j,T\) and
\[
 V_j=F_j^2+rT\binom{j+2}2 v_{j+2}^2.
\]
The degree four product rule from Section 6.1 evaluates \(C_j^2+rT V_j\), and raises \(M,N_2\) to degree four by multiplying by one. All these operations are on polynomials in \(r\). The maximum retained power is \(L+4\).

Use degree two Bernstein coefficients in \(\alpha\in[c,1/2]\). For each of the three pairs \((u,v)=(c,c),(c,1/2),(1/2,1/2)\), substitute \((u+v)/2\) for \(\alpha\) and \(uv\) for \(\alpha^2\) after expansion. Thus the coefficients in (12) are
\[
 2,\quad -(2-u-v),\quad (1-uv)/3,\quad (2-3(u+v)/2+uv)/3 .
\]
At index \(i\) in degree four the linear coefficient in \(r\) of \(cG_2\) is
\(c(1-c)(1-Q)(1-i/4)(1+\lambda b(2-c)/3)\).
Its higher powers are zero. The coefficients of \(G_1\) follow from the square in (8).

For each resulting coefficient polynomial in \(r\) of \(pG-\mathcal L\), discard the constant term. Let \(a_j\) be the lower endpoint for power \(j\) of what remains. Starting with \(h=0\), process powers from \(L+4\) down to 1 with the update
\[
                       h\gets a_j+\min(lh,uh)
\]
on an interval \([l,u]\). By induction this bounds the polynomial divided by \(r\) from below. Check \(h>3/100\) on \([0,3/4]\), or on all 48 intervals \([i/64,(i+1)/64]\) for \(0\le i<48\). By (17) all coefficients of the full difference after constant subtraction and division by \(r\) are positive in the tensor Bernstein basis at every such \(r\). This proves (15) together with (16). Therefore (1), (8), (9), (12) give the desired inequality for \(0<r\le3/4\).

# 7. Covering every integer pair

The certificate works with closed parameter intervals. Put \(t_1=1/k,\ z=k/(n-k)\). Its input formulas are
\[
 x=\frac{qt_1}{1-qt_1},\quad c=\frac{\delta t_1}{2(1-qt_1)},\quad
 B_0=b\sqrt{\frac{t_1}{\delta(1-qt_1)}},\quad Q=q/\delta,\quad
 \sigma=1-t_1/2 .
\]

## 7.1. Points and fixed \(k\)

For \(5\le n<192\) the certificate enumerates \(2\le k<n/2\). For \(n\ge192,\ 2\le k<72\), it covers the whole interval \(0\le z\le k/(192-k)\), including the limiting endpoint, with \(q=z/(1+z)\). Only the values corresponding to integer pairs are needed. A bisection always checks both closed halves.

To enclose (13), put \(d_i(z)=k+(k-i+1)z\). Then \(z_i^2=i d_i(z)/(k+(k-1)z)\) and \(B_0=(1-z)/\sqrt{k+(k-1)z}\). Hence
\[
 v_j=\frac{P_j(z)}{\sqrt{\prod_{i=3}^j i d_i(z)}},\quad
 P_1=0,\quad P_2=-1,\quad
 P_{j+1}=-j(1-z)P_j-jd_j(z)P_{j-1},\qquad j\ge2.
\]
The formula for \(v_j\) starts at \(j=2\). For a point \(z=a/m\) multiply the numerator by \(m^{j-2}\), and each denominator factor under the square root by \(m^2\). All arithmetic before square root division is integral.

On \([a/m,b'/m]\), use the power coefficients of
\[
 [m(1+y)]^{j-2} P_j\left(\frac{a+b'y}{m(1+y)}\right).
\]
In the recurrence the multiplier of the previous polynomial is
\(-j[(m-a)+(m-b')y]\), and the multiplier of its predecessor is
\[
 -jm(1+y)[km+(k-j+1)a+(km+(k-j+1)b')y].
\]
Divide the coefficients by \(\binom{j-2}i\) at index \(i\). Their minimum and maximum enclose \(m^{j-2}P_j(z)\) by the binomial theorem. Enclose the squared scaled denominator by multiplying the endpoint minima and maxima of the positive affine factors \(im[km+(k-i+1)(a+b'y)/(1+y)]\). For a negative numerator endpoint reverse the denominator choice. This gives the intervals for \(v_j\). The recursion splits a nontrivial interval whenever this enclosure extends outside \([-20,20]\), or another certificate test is inconclusive. A forced split before square root division uses the test that a squared endpoint would exceed 400. Failure to certify at the stated depth limit aborts the program.

## 7.2. Large \(k\)

For all \(k\ge72\) cover the rectangle
\[
                     0\le q\le1/2,\qquad t_1=y^2/72,\quad 0\le y\le1 .
\]
This includes some extra pairs below 192. In this rectangle \(x\le1/143\), so all the required \(z_j\) through \(j=138\) are positive. Write (13) as \(v_{j+1}=a_jv_j+b_jv_{j-1}\), with the two multipliers from (13) enclosed directly.

To control the widths of the intervals, use the following exact elimination for each new \(j\). Set \(f_{j+1}=1,\ f_{j+2}=0\). For \(l=j,j-1,\ldots,2\), form the interval
\(T_l=f_{l+1}a_l+f_{l+2}b_{l+1}\), choosing \(f_l\) to be its midpoint rounded to the arithmetic grid, except \(f_2=0\). The choice of these point coefficients can be arbitrary. Then
\[
                  v_{j+1}=\sum_{l=2}^j (T_l-f_l)v_l                \tag{18}
\]
with the true multipliers inserted. This is telescoping by (13) and \(v_1=0\). Interval evaluation of the right side therefore encloses the new value. An enclosure leaving \([-20,20]\) or an inconclusive test causes a split. Bisect the coordinate with fewer subdivisions, taking \(q\) first in a tie. The recursion aborts if the subdivision limit is reached without verification.

## 7.3. Arithmetic and reproducibility

The integer grids use scale \(S_0=2^{32}\). Addition and negation act on exact endpoints. For multiplication take the minimum and maximum of all four integer products in signed 128 bit arithmetic, then divide by \(S_0\) rounding outwards. Signed right shift in C++20 rounds down. Positive reciprocals use the two integer quotients of \(S_0^2\) by the reversed endpoints, rounding down and up. Squaring may intersect with the nonnegative half line. For a square root the integer \(v\) is checked by \(v^2\le u S_0<(v+1)^2\) at an endpoint \(u\). A floating square root supplies a starting guess only. Both endpoints used in the proof are certified by integer comparisons. The arbitrary precision quotients in Section 7.1 use the integer square root of \(\lfloor a^2 S_0^2/d\rfloor\) with both integer inequalities checked, for \(a/\sqrt d\). Overflow checking and assertions are enabled. The coefficient bounds need only additions, products, these divisions and square roots, and comparisons.

The following commands run from this directory. The C++ certificate uses the Boost multiprecision headers. The include directory shown is the installed location on this machine.

~~~sh
TMPDIR=$PWD clang++ -std=c++20 -O3 -ftrapv -I/opt/homebrew/include -fmodules-cache-path=.modules certificate.cpp -o quartic
./quartic finite
./quartic small 0
./quartic small 1
./quartic small 2
./quartic small 3
./quartic large
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python barrier_certificate.py
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python constants.py
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python skew.py
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python scalars.py
uv run --no-project --with numpy --with scipy --with mpmath --with sympy python checks.py
~~~

The small runs partition \(k\) by residue modulo four. Running the executable with no arguments also checks all three ranges. The separate runs returned the following counts and lower bounds. The last number on each line is the minimum retained integer lower bound in Section 6.3, including any successful component tests on intervals later subdivided.

~~~text
finite 8836 128888655
small 0 1848 129119349
small 1 1878 129022661
small 2 2059 128893070
small 3 2005 129152658
large 12118 128887361
~~~

All exceed \(3S_0/100\). The 8836 points, 7790 intervals and 12118 rectangles certify (11), (15), (16). The bound in (17) is less than \(0.008468\), as checked with rational arithmetic in constants.py. The two branches of (6) passed the integer Bernstein calculation, and skew.py verifies the rational identity (4) symbolically. These checks do not use quadrature. Equations (1) through (18) prove the upper bound on the entire missing order interval. Together with the small signal obstruction and the given upper order theorem this yields the stated exact threshold.

# 8. Numerical checks and approaches that did not supply the proof

The numerical experiments below are diagnostics only.

* Scalar quadrature in scalars.py and checks.py uses 12 and 16 Gauss Legendre nodes per interval of length \(1/2\) on \([-28,28]\) for the standard normal. The tilted mean is solved in log odds. The 600 cases use \(k=2,3,10,72,300\), \(n=2k+1,3k,7k,20k,100k\), \(\alpha=c,1/4,2/5,1/2\) and \(t=0.1,1,4,10,20,40\). The largest absolute change of \(r,\eta,h,u,\ell\) was below \(6.4\cdot10^{-15}\). Minimum slacks were \(8.49\cdot10^{-9}\) for \(\eta-br\), \(7.14\cdot10^{-9}\) for \(b-\eta\), \(1.04\cdot10^{-7}\) for \(mU-f\), \(1.14\cdot10^{-6}\) for the lower bound on \(2\delta\tanh(u/2)/(\alpha r)\) from Section 3, and \(1.36\cdot10^{-6}\) for \(w+b\eta-h\), rounded down.
* Direct tensor Gauss Hermite integration groups node multisets by their exact permutation multiplicities. The pairs \((n,k)=(5,2),(6,2),(7,3),(8,2)\) used 25, 19, 15, 13 nodes respectively, at \(t=0.04,0.25,1,2.25,4\) and \(\alpha=c,(c+1/2)/2,1/2\). At \(t=1,\alpha=c\) the four log gaps were \(0.00123824384,0.00123974472,0.000622746933,0.00101456781\). All 60 gaps were positive. The same rule separately selects the tilt to have exactly the target mean up to numerical precision and computes its discrete moments. With this common discrete law, direct integration of \(H_0,M,N_2,Z_2\) agrees with (14) evaluated by mixed.py to below \(8\cdot10^{-15}\) in absolute error.
* For the local interpolation in the question we computed \(\pi_i=\xi_i e_{k-1}(\xi_{\ne i})/e_k(\xi)\) and \(P_q=q\xi/F_q\). The local difference \(nE_{F_q^p}P_q^2-E_{X^p}\sum_i\pi_i^2\) was positive in all 60 tests, with smallest value about \(3.23\cdot10^{-5}\). Reducing each quadrature order by three changed the log gap by at most \(7.81\cdot10^{-4}\) and the local difference by at most \(9.41\cdot10^{-4}\) over the full grid. These differences only measure sensitivity to the quadrature order. The local statement remains unproved. Differentiating the fixed size likelihood introduces a negative power \(X^{p-2}\) after expanding the squared posterior, which the finite polynomial estimates above do not control.
* The unscaled claim \(\delta u/\alpha\ge\ell\) on the whole order interval fails numerically. At \(q=1/2,\alpha=1/2,t=3\) the left side is \(0.75\), while \(r\) is about \(0.542\) and \(\ell\) about \(0.781\). The scale \(m\) in (2) is absorbed in (7).
* Using only \(\alpha\log K\) at small \(r\) loses a factor \(2/p\) at \(\alpha=c\). Indeed \(r\sim wt,\ u\sim\alpha qt\) from Section 2 and (13) gives \(K-1\sim Ar^2\). The log expectation defining \(C/n\) has zero first derivative in its argument at zero and second derivative \(pw(1+\alpha r)\). Thus \(C\sim RAr^2\). The correction (12) is needed to match this leading coefficient.
* A numerical search for bounds on \(h/(wr+\eta^2)\) found strong growth at small \(q\). For instance at \(q=10^{-7},\alpha=0.001,t=3\) this ratio is about \(18.7\). The support bound and the second cost estimate (9) allow the higher moments to vary at fixed \(r\).
* A single crossing argument in \(p\) would require a sign comparison across different tilted laws. The certificate uses the same scalar constraints for each order and verifies the full order interval by the degree two Bernstein calculation. No single crossing or monotonicity in \(n\) is assumed or proved.
