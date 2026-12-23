> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

PROVED (a), (b) for strongly Rayleigh samplers, and (c) for two-sided bounds and a sharp asymptotic as \(k/T\to1\).

# 1. Statements

Let \(I_i=1_{\{i\in S\}}\) for a random subset \(S\) with law \(\pi\) on \(n=T\) coordinates. Write \(q_i=\mathbb E_\pi I_i\). Let \(Z_i\) be independent standard normals, \(a_i\ge0\), and set
\[
 \xi_i=e^{a_iZ_i-a_i^2/2},\qquad
 X=\sum_S\pi(S)\prod_{i\in S}\xi_i,\qquad
 Y=\prod_i(1-q_i+q_i\xi_i).
\]

**Theorem 1.** Suppose that under every reweighting of \(\pi\) proportional to \(\prod_i w_i^{I_i}\), \(w_i>0\), the covariance matrix \(C\) of \(I\) satisfies
\[
 C_{ij}\le0\quad(i\ne j),\qquad
 \sum_j C_{ij}\ge0\quad(\text{every }i).
 \tag{1}
\]
Then for every real \(p\ge3/2\),
\[
 \boxed{\mathbb E X^p\le\mathbb E Y^p.} \tag{2}
\]

Every strongly Rayleigh law satisfies (1). For the uniform law on \(k\)-subsets with \(1\le k<n\) the inequality is strict if at least two \(a_i\) are positive.

The proof also establishes the posterior inequality in the question. The extension to arbitrary negatively associated laws remains open here.

**Theorem 2.** For the uniform law and \(a_i=a\), let \(p_*(k,n)\) be the infimum of orders \(r>1\) for which (2) holds for every \(p\ge r\) and \(a>0\). Write
\[
 q=k/n,\quad \delta=1-q,\quad d=n-k,\quad v=nq\delta,
\]
\[
 P=\binom nk q^k\delta^d,\qquad b=-\log P .
\]
Then
\[
 \boxed{
 \frac{d}{2k(n-1)}
 \le p_*(k,n)-1
 \le \min\left\{\frac12,\frac{\sqrt{1+8/v}-1}{2}\right\}.
 }
 \tag{3}
\]

The lower bound is exact for \(k=1\) and strict for \(k=n-1,\ n\ge3\). Section 6 gives additional finite bounds. For \(q\) bounded away from one, (3) gives the order \(1/k\).

For **every sequence \(q\to1\)**, put \(H=\log(k/d)\) and define
\[
 f(c)=\frac{(c-1)^2}{4c}\quad(c\ge1),
\]
\[
 A=\frac{2}{vH^2}\max_{c\ge1}
       \frac{\min\{b,Hf(c)/2\}}{(1+c)^2}.
 \tag{4}
\]
Then
\[
 \boxed{p_*(k,n)-1\sim A.} \tag{5}
\]

The maximum is attained at the smaller of \(2+\sqrt5\) and the root \(c>1\) of \(f(c)=2b/H\).

In particular for fixed \(d\ge1\),
\[
 \boxed{
 p_*(n-d,n)-1\sim
 \frac{-\log(e^{-d}d^d/d!)}{2d\log^2(n/d)}.
 }
 \tag{6}
\]

For \(d=1\) this gives
\[
 \boxed{p_*(n-1,n)-1\sim\frac1{2\log^2 n}.}
\]

The exact finite threshold for general \(k>1\) is undetermined.

# 2. Dependence and choice of a coordinate

Condition (1) passes to further positive reweightings and to conditioning coordinates to fixed values of positive probability. For conditioning, take limits of weights tending to zero or infinity.

It passes to marginals since deleting off-diagonal terms increases row sums. It also passes to limits of laws by continuity for each fixed positive weight vector.

## 2.1. Strongly Rayleigh laws satisfy (1)

Let
\[
 F(z)=\mathbb E_\pi\prod_i z_i^{I_i}.
\]
By definition \(F\) has no zero when all imaginary parts are positive. This remains true after positive reweighting.

At such points
\[
 \operatorname{Im}\frac{F_i(z)}{F(z)}\le0,\qquad
 F_i=\partial_i F .
\]
Indeed the ratio is zero or \(1/(z_i-\zeta)\) with \(\operatorname{Im}\zeta\le0\), by affinity in \(z_i\).

Take \(z_j=1+it\) and let all other arguments approach one. Differentiating the imaginary part at \(t=0+\) gives
\[
 F_{ij}(\mathbf1)-F_i(\mathbf1)F_j(\mathbf1)
 =C_{ij}\le0
\]
for \(j\ne i\).

The rational function
\[
 \frac{F_i(s\mathbf1)}{F(s\mathbf1)}
\]
has only real nonpositive poles by stability, conjugation and positivity. It vanishes at infinity.

Its imaginary part is nonpositive in the upper half-plane, so all poles are simple with positive residues. Indeed near a pole the leading term is \(a r^{-m}e^{-im\theta}\) with real \(a\ne0\), which forces \(m=1,\ a>0\) by varying \(0<\theta<\pi\).

Thus the function is a sum of terms \(a/(s+\lambda)\), with \(a>0,\lambda\ge0\). Multiplying by \(s\) gives a nondecreasing function for \(s>0\), equal to the inclusion probability under common weight \(s\).

Its derivative at one is the row sum
\[
 \operatorname{Cov}_\pi\left(I_i,\sum_j I_j\right)
 =\sum_j C_{ij}\ge0.
\]

This proves (1).

For the uniform law, \(e_k(z)\) is the derivative of order \(n-k\) at zero of
\[
 \prod_{j=1}^n(u+z_j),
\]
divided by \((n-k)!\).

All roots in \(u\) lie strictly below the real axis, and so do the roots of each derivative, since the logarithmic derivative has strictly negative imaginary part on the closed upper half-plane. This proves stability of the uniform law.

## 2.2. A count covariance lemma

**Lemma 1.** Under (1), for any coordinate set \(J\) and increasing function \(g\) of \(I_J\),
\[
 \operatorname{Cov}(N_J,g)\ge0,\qquad
 N_J=\sum_{i\in J} I_i .
 \tag{7}
\]

**Proof.** Take the marginal on \(J\) and induct on its size. The assertion for one coordinate is immediate. Discard deterministic coordinates.

For each remaining \(i\), conditioning on \(I_i\) and using induction gives
\[
\begin{aligned}
 D&:=\operatorname{Cov}(N_J,g)\\
 &=\mathbb E\operatorname{Cov}(N_J,g\mid I_i)
   +\operatorname{Cov}(\mathbb E[N_J\mid I_i],
                         \mathbb E[g\mid I_i])\\
 &\ge
 \frac{\operatorname{Cov}(N_J,I_i)}{\operatorname{Var}I_i}
 \operatorname{Cov}(I_i,g).
\end{aligned}
\]
The fraction lies in \([0,1]\) by (1).

If \(D<0\), every \(\operatorname{Cov}(I_i,g)\le D\). Summing gives
\[
 D=\sum_{i\in J}\operatorname{Cov}(I_i,g)
 \le |J|D,
\]
a contradiction when \(|J|\ge2\). \(\square\)

## 2.3. Choosing one coordinate

For \(t_i\ge0\), let
\[
 V_i=\exp(\sqrt{t_i}Z_i-t_i/2),\qquad
 V^S=\prod_{i\in S}V_i,
\]
\[
 J=\{i:t_i>0\},\qquad L=F(V),
\]
and define the posterior probabilities
\[
 U_i=\frac{\sum_S I_i(S)\pi(S)V^S}{L}.
\]
Put
\[
 h_i=p\,\frac{\mathbb E L^p U_i}{\mathbb E L^p}.
\]

**Lemma 2.** If \(J\ne\varnothing\), some \(i\in J\) satisfies
\[
                         h_i\ge p q_i. \tag{8}
\]

**Proof.** The function
\[
 g(S)=\mathbb E[V^S L^{p-1}]
\]
is increasing and depends only on \(S\cap J\).

Indeed multiplying the normal density by \(V^S\) translates each selected \(Z_i\) by \(\sqrt{t_i}\), and \(L^{p-1}\) is increasing in all Gaussian coordinates.

Now
\[
 \mathbb E_\pi g(S)=\mathbb E L^p
\]
and
\[
 \mathbb E_\pi I_i g(S)=\mathbb E L^p U_i.
\]
Therefore
\[
 \sum_{i\in J}(h_i/p-q_i)
 =\frac{\operatorname{Cov}_\pi(N_J,g)}{\mathbb E L^p}
 \ge0
\]
by Lemma 1. At least one summand is nonnegative. \(\square\)

The existence of a single such coordinate will suffice in the maximum argument.

# 3. The posterior inequality

## 3.1. Scalar curvature

**Lemma 3.** For a mean-one lognormal \(V\) of parameter \(a\), let
\[
 m(r)=\mathbb E(1-r+rV)^p.
\]
For \(p\ge3/2\) and \(0\le r\le1\),
\[
 m'(r),m''(r)\ge0,\qquad
 \boxed{r m''(r)\le 2(p-1)m'(r).}
 \tag{9}
\]
The last inequality is strict for \(a>0,\ 0<r<1\).

**Proof.** All differentiations are justified by the finite positive and negative moments, since \(1-r+rV\ge\min(1,V)\).

Convexity and \(m'(0)=0\) give the signs.

For \(3/2\le p<2\), put
\[
 D(r)=m'(r)-rm''(r).
\]
Then
\[
 D'(r)=-rm'''(r)
\]
and
\[
 m''''(r)=p(p-1)(p-2)(p-3)
 \mathbb E[(V-1)^4(1-r+rV)^{p-4}]>0
\]
for \(a>0\).

Consequently \(m'''\) is strictly increasing. The function \(D\) can increase and then decrease, and its minimum is at an endpoint. Its interior values are strictly larger than the smaller endpoint value.

We have \(D(0)=0\). Writing \(\alpha=p-1,\ \beta=2-p\), the lognormal moment formula gives
\[
 \frac{D(1)}{p\mathbb E V^{p-1}}
 =\beta(e^{\alpha a^2}-1)-\alpha(e^{\beta a^2}-1)\ge0
\]
since \(\alpha\ge\beta\) and \((e^{ta^2}-1)/t\) is increasing.

Thus \(rm''(r)\le m'(r)\), which implies (9) since \(2(p-1)\ge1\).

For \(p\ge2\), with \(B=1-r+rV\), we have
\[
\begin{aligned}
 r m''(r)
 &=(p-1)m'(r)
 -p(p-1)\mathbb E[(V-1)B^{p-2}]\\
 &\le(p-1)m'(r)
\end{aligned}
\]
by monotonicity of \(B^{p-2}\) as a function of \(V\).

The case \(a=0\) is constant. \(\square\)

## 3.2. Maximum argument

Fix the coordinate \(j\) to be added and take \(t_j=0\).

**Lemma 4.** For every law satisfying (1),
\[
 \boxed{
 W(\pi,t):=\frac{\mathbb E L^p m(U_j)}{\mathbb E L^p}
                       \le m(q_j).
 }
 \tag{10}
\]
Here \(m\) uses the independent noise for coordinate \(j\).

**Proof.** For \(i\in J\), vary the law by multiplying its weights by \(e^{xI_i}\) and normalizing. Write \(\partial_x\) for differentiation at zero along this curve.

When computing the numerator and denominator of \(W\), leave the weights unnormalized, since the common factor cancels.

Each of these two unnormalized integrals \(B\) satisfies
\[
 \partial_{t_i} B=\tfrac12(B_{xx}-B_x).
\]
Indeed its dependence on this coordinate is through
\[
 x+\sqrt{t_i}Z_i-t_i/2,
\]
so the identity follows by normal integration by parts.

The logarithmic derivative in \(x\) of the denominator is \(h_i\). The quotient rule gives
\[
 \boxed{
 \partial_{t_i}W=\tfrac12 W_{xx}+(h_i-\tfrac12)W_x.
 }
 \tag{11}
\]

The derivatives are legitimate since the posterior probabilities have bounded first and second derivatives under log weights, \(m\) has bounded derivatives on \([0,1]\), and \(L^p\) is bounded on compact parameter ranges by an integrable exponential of a constant times \(\sum|Z_i|\).

Put \(r=q_j,\ C=C_{ij}\) along the normalized curve. Explicitly,
\[
 r(x)=
 \frac{\mathbb P(I_i=0,I_j=1)+e^x\mathbb P(I_i=1,I_j=1)}
 {1-q_i+e^xq_i}.
\]
Differentiation at zero gives
\[
 r_x=C,\qquad r_{xx}=(1-2q_i)C.
\]
Thus
\[
\begin{aligned}
 &\tfrac12(m(r))_{xx}+(h_i-\tfrac12)(m(r))_x\\
 &\qquad=\tfrac12 C^2 m''(r)+(h_i-q_i)C m'(r).
\end{aligned}
\tag{12}
\]

Choose \(i\) by Lemma 2. Since
\[
 0\le-C\le q_i r,\qquad
 h_i-q_i\ge(p-1)q_i,
\]
the right side of (12) is at most
\[
 (-C)q_i\big(rm''(r)/2-(p-1)m'(r)\big)\le0
\]
by Lemma 3.

Now fix \(\varepsilon>0\). Maximize
\[
 W(\pi,t)-m(q_j)-\varepsilon\sum_i t_i
\]
over all laws satisfying (1) and all
\[
 0\le t_i\le a_i^2,\qquad t_j=0.
\]

This is a compact set. Indeed the space of probability vectors is compact, and the laws satisfying (1) form a closed subset by Section 2. Continuity follows by the same domination and \(\mathbb E L^p\ge1\).

At \(t=0\) the value is zero.

Suppose the maximum is positive. Then \(J\ne\varnothing\). Choose \(i\) as above.

Both signs of \(x\) are allowed because condition (1) is preserved by positive reweighting. Hence at the maximum
\[
 W_x=(m(r))_x,\qquad
 W_{xx}\le(m(r))_{xx}.
\]

Decreasing \(t_i>0\) is allowed, so the one-sided derivative condition gives
\[
 \partial_{t_i}W\ge\varepsilon.
\]

Equations (11) and (12) now give
\[
\begin{aligned}
 \partial_{t_i}W
 &=\tfrac12 W_{xx}+(h_i-\tfrac12)W_x\\
 &\le\tfrac12(m(r))_{xx}+(h_i-\tfrac12)(m(r))_x\\
 &\le0.
\end{aligned}
\]
This contradicts \(\varepsilon>0\).

Letting \(\varepsilon\downarrow0\) proves (10). \(\square\)

## 3.3. Proof of Theorem 1

Replacing \(V_j=1\) by the independent noise \(\xi_j\) changes \(L\) to
\[
 L(1-U_j+U_j\xi_j).
\]
Integrating its power gives exactly the numerator of (10).

Consequently
\[
 \mathbb E[L^p(1-U_j+U_j\xi_j)^p]
 \le \mathbb E L^p\,\mathbb E(1-q_j+q_j\xi_j)^p .
\]
Applying (10) successively with all unused variances zero proves
\[
 \mathbb E X^p
 \le\prod_j\mathbb E(1-q_j+q_j\xi_j)^p
 =\mathbb E Y^p.
\]

For uniform fixed size,
\[
 C_{ij}=-\frac{q\delta}{n-1}<0
\]
at the original law.

If the added coordinate and some active coordinate have positive noise, equality in (10) would give a maximum with \(\varepsilon=0\), whereas (12) is strictly negative by Lemma 3.

This proves strictness. \(\square\)

# 4. Lower bounds at small signal

Use
\[
 t=a^2,\qquad R=p(p-1)/2,\qquad
 \Delta=\log\mathbb E Y^p-\log\mathbb E X^p.
\]
Then
\[
 \Delta=\frac{R k^2d}{2n^3}
 \left(2k(p-1)-\frac d{n-1}\right)t^2+O(t^3).
 \tag{13}
\]

At
\[
 k=n-1,\qquad p=1+\frac1{2(n-1)^2},\qquad n\ge3,
\]
the next term is
\[
 \boxed{
 \Delta=-\frac{R(6n^4-30n^3+43n^2-20n+3)}
 {12n^5(n-1)}t^3+O(t^4).
 }
 \tag{14}
\]

The polynomial at \(n=x+3\) is
\[
 6x^4+42x^3+97x^2+76x+6,
\]
positive for \(x\ge0\).

Equation (13) gives the necessary bound in (3). Equation (14) gives strictness of that bound by continuity in \(p\) at a fixed small positive \(t\).

In particular,
\[
 \boxed{p_*(n-1,n)>1+\frac1{2(n-1)^2}\quad(n\ge3).}
\]

## 4.1. Derivation of the expansions

Each coefficient through degree six in \(a\) of a log moment is polynomial in \(p\), by differentiation at \(a=0\), where both likelihoods equal one.

Derivatives through order eight on a compact \(a\) interval are dominated by a polynomial in \(\sum |Z_i|\) times an exponential linear in that sum, since the likelihoods are bounded below by any one positively weighted term.

Symmetry gives evenness. Thus one can compute at integer \(p\) and use polynomial identity.

At integer \(p\), take independent sets \(S_1,\dots,S_p\) of the corresponding law. Gaussian integration gives the moment as
\[
 \mathbb E\exp\left(t\sum_{i<j}|S_i\cap S_j|\right).
\]
The first three derivatives of its logarithm at zero are the mean, variance and centered third moment of the sum.

For \(X\) each overlap has mean \(k^2/n\) and variance \(v^2/(n-1)\), from its second factorial moment
\[
 \frac{k^2(k-1)^2}{n(n-1)}.
\]
Different edges are uncorrelated by conditioning on a shared set.

For \(Y\) the sum is a sum of \(n\) independent copies of
\[
 B=\binom M2,\qquad M\sim\operatorname{Bin}(p,q).
\]
Put
\[
 u_j=p(p-1)\cdots(p-j+1)q^j.
\]
Expanding in falling factorials gives
\[
 \begin{aligned}
 m_1&=\mathbb E B=u_2/2,\\
 m_2&=\mathbb E B^2=m_1+u_3+u_4/4,\\
 m_3&=\mathbb E B^3=m_1+4u_3+19u_4/4+3u_5/2+u_6/8 .
 \end{aligned}
\]

The means agree. Subtracting \(R v^2/(n-1)\) from \(n(m_2-m_1^2)\) and dividing by two gives (13).

For \(k=n-1\), a centered edge is the indicator of equal omitted indices minus \(1/n\).

In a triple product an index occurring only once gives zero by conditioning. Three identical edges contribute \((n-1)(n-2)/n^3\) each. A triangle contributes \((n-1)/n^3\) by expanding the product of the three centered indicators.

Thus six times the cubic coefficient is
\[
\begin{aligned}
 &n(m_3-3m_2m_1+2m_1^3)\\
 &\quad-R\frac{(n-1)(n-2)}{n^3}
 -p(p-1)(p-2)\frac{n-1}{n^3}.
\end{aligned}
\]
Substitution gives (14).

# 5. A binomial representation of the gap

Let
\[
 p=1+\alpha,\quad 0<\alpha\le1/2,\qquad
 A_s=1-s+s\xi,
\]
and let \(\nu_s\) have density \(A_s^p/\mathbb E A_s^p\) relative to one draw of \(\xi\).

Choose \(s\in(0,1)\) so that
\[
 r=s\xi/A_s,\qquad \mathbb E_{\nu_s}r=q .
\]

This mean varies continuously from zero to one. Its derivative in the log odds of \(s\) is
\[
 \mathbb E_{\nu_s}r(1-r)+p\operatorname{Var}_{\nu_s}r>0.
\]
Thus \(s\) exists and is unique.

Define
\[
 u=\log\frac{q(1-s)}{\delta s}
   =\log\frac{\mathbb E \xi A_s^\alpha}{\mathbb E A_s^\alpha},
\]
\[
 \rho=\frac{\operatorname{Var}_{\nu_s} r}{q\delta},
 \qquad \ell=-\log(1-\rho).
\]
For \(a>0\) we have \(u>0,\ 0<\rho<1\), by monotonicity and \(0<r<1\).

Under \(Q=\nu_s^{\otimes n}\), draw conditionally independent labels with success probabilities \(r_i\). Their sum \(N\) is unconditionally \(\operatorname{Bin}(n,q)\).

Write
\[
 W=\frac{\mathbb P(N=k\mid \xi_1,\ldots,\xi_n)}{P},
 \qquad D=\mathbb E_Q W\log W,\qquad K=\mathbb E_Q W^2.
\]

Thus \(\mathbb E_Q W=1\) and \(WQ\) is the observation law given \(N=k\).

Direct expansion gives
\[
 W=(s/q)^k((1-s)/\delta)^d
       \frac{X}{\prod_i A_s(\xi_i)}.
\]
Consequently
\[
 \boxed{
 -\Delta=\log\mathbb E_Q W^p-C,
 }
 \tag{15}
\]
where
\[
 C=n\log\mathbb E_{\nu_s}
 \left[\big(r e^{\delta u}+(1-r)e^{-qu}\big)^p\right].
\]
Indeed the bracket before taking the power is \(A_q/A_s\) times \((s/q)^q((1-s)/\delta)^\delta\).

With
\[
 g(x)=\log(q e^{\delta x}+\delta e^{-qx})
\]
we have
\[
 \boxed{
 \begin{aligned}
 \alpha D&\le\log\mathbb E_Q W^p\le\alpha\log K,\\
 pn g(u)&\le C\le n g(pu).
 \end{aligned}
 }
 \tag{16}
\]
The first pair follows by Jensen under \(WQ\) applied to the exponential and the concave power \(\alpha\). For the second apply convexity of the power \(p\) first across observations, then across the two terms inside the bracket.

## 5.1. Two estimates for the change in odds

Two useful lower bounds are
\[
 \boxed{
 u\ge\alpha\ell,\qquad
 u\ge\alpha h\rho,\qquad h=-\log(\delta)/q .
 }
 \tag{17}
\]

Write \(\mathbb E_i\) for expectation given one label \(i=0,1\).

Since reweighting \(\nu_s\) by \((1-r)^\alpha\) makes the mean of \(r\) equal to \(s\),
\[
 e^u=\frac{\mathbb E_0(1-r)^\alpha}{\mathbb E_1(1-r)^\alpha}.
\]

The numerator is
\[
 \frac{\mathbb E_{\nu_s}(1-r)^{1+\alpha}}{\delta}
 \ge\delta^\alpha.
\]
The denominator is at most
\[
 (\mathbb E_1(1-r))^\alpha
 =(\delta(1-\rho))^\alpha.
\]
This proves the first inequality.

For the second put
\[
 B=((1-r)/\delta)^\alpha.
\]
Its mean is at most one. Concavity makes the secant slope from \(q\) to \(r\) at most the slope from zero to \(q\). Hence
\[
 (r-q)(1-B)
 \ge\frac{\delta^{-\alpha}-1}{q}(r-q)^2.
\]
Consequently
\[
\begin{aligned}
 q-s
 &=\frac{\mathbb E_{\nu_s}(r-q)(1-B)}
 {\mathbb E_{\nu_s} B}\\
 &\ge\delta(\delta^{-\alpha}-1)\rho.
\end{aligned}
\]

Now
\[
 \log((1-s)/\delta)\ge-\alpha\rho\log\delta
\]
by concavity of log, and
\[
 \log(q/s)\ge(q-s)/q
 \ge-\alpha\rho\delta\log\delta/q.
\]
Adding proves (17).

# 6. Finite bounds

Put
\[
 \psi(x)=e^{-x}-1+x.
\]
We will use
\[
 \boxed{
 \log K\le\min\{b,2\psi(\ell)\},\qquad
 ng(x)\ge v\psi(x)\quad(x\ge0).
 }
 \tag{18}
\]

The bound by \(b\) follows from \(W\le1/P\). For \(g\), use \(g(0)=g'(0)=0\) and
\[
 g''(x)=\frac{q\delta e^{-x}}{(q+\delta e^{-x})^2}
 \ge q\delta e^{-x}.
\]

## 6.1. Proof of the second-moment estimate

To bound \(K\), draw two label vectors independently given the same observations.

Conditional on the first vector having \(k\) successes, the numbers of lost and gained successes are independent
\[
 B_1\sim\operatorname{Bin}(k,x),\qquad
 B_2\sim\operatorname{Bin}(d,y),
\]
where
\[
 x=\delta z,\qquad y=qz,\qquad z=1-\rho.
\]
Indeed
\[
 \mathbb E_{\nu_s}r(1-r)=q\delta z.
\]

Hence
\[
 K=\frac{\mathbb P(B_1=B_2)}{P}.
\]
Regard this as a function of \(\rho\), with \(K(0)=1\).

Interchanging successes and failures if necessary, take \(k\le d\). Let \(J\) be the common value given equality,
\[
 m=\mathbb E J,\qquad \mu=kx=dy.
\]

Its masses \(w_j\) satisfy
\[
 (j+1)^2 w_{j+1}
 =\frac{xy}{(1-x)(1-y)}(k-j)(d-j)w_j .
\]
Summing and using \(x+y=z\) gives
\[
 \rho\operatorname{Var}J=(\mu-m)(\mu+\rho m).
\]

Also
\[
 \operatorname{Var}J\le m(1-m/k).
\]
Indeed the law with weights \((j+1)w_{j+1}/m\) has decreasing likelihood ratio against the law with weights \((k-j)w_j/(k-m)\), since the ratio is proportional to \((d-j)/(j+1)\).

Its mean is therefore smaller or equal, by taking covariance with \(j\). Comparing the two means gives
\[
 \frac{\mathbb E J^2-m}{m}
 \le\frac{km-\mathbb E J^2}{k-m},
\]
which is exactly the variance bound.

Substitute
\[
 1-m/k=1-x+(\mu-m)/k.
\]
Rearrangement yields
\[
\begin{aligned}
 0\le\mu-m
 &\le\frac{\rho m(1-x)}{\mu+\rho m(1-1/k)}\\
 &\le\frac{\rho(1-x)}{1+\rho(1-1/k)}.
\end{aligned}
\]

Differentiating the finite sum for the equality probability gives
\[
\begin{aligned}
 z\,\frac{d\log K}{d\rho}
 &=(\mu-m)\left(\frac1{1-x}+\frac1{1-y}\right)\\
 &\le2\rho,
\end{aligned}
\]
using \(1-y\ge(1+\rho)/2\).

Integration gives
\[
 \log K
 \le2(-\log(1-\rho)-\rho)
 =2\psi(\ell),
\]
proving (18).

## 6.2. Proof of the finite upper bound

Since
\[
 \frac{\psi(x)}{x^2}
 =\int_0^1(1-t)e^{-tx}\,dt
\]
decreases, (16) to (18) give
\[
\begin{aligned}
 C&\ge p v\psi(\alpha\ell)\\
  &\ge p v\alpha^2\psi(\ell).
\end{aligned}
\]
On the other hand,
\[
 \log\mathbb E_Q W^p
 \le2\alpha\psi(\ell).
\]

Thus
\[
 \boxed{p(p-1)v\ge2}
\]
suffices.

Together with Theorem 1 and the small-signal lower bound from Section 4, this proves (3).

## 6.3. Further finite tests

With
\[
 B_0=\max(2,4b),
\]
equation (18) gives
\[
 \log K\le B_0\rho^2,
\]
using the power series of \(-\log(1-\rho)\) for \(\rho\le1/2\).

Hence
\[
 \boxed{p v\psi(\alpha h)\ge\alpha B_0}
 \tag{19}
\]
suffices by (17) and the same decreasing ratio. Once true it persists at larger \(\alpha\le1/2\) by convexity of \(\psi\).

For a lower bound let
\[
 M=\sum_i1_{\{r_i>1/2\}},
\]
and denote its laws under \(WQ,Q\) by \(U,V\).

Under \(Q\), \(M\) is binomial. Under \(WQ\) it is the sum of independent binomials of sizes \(k,d\) with success probabilities
\[
 \mathbb P_1(r>1/2),\qquad \mathbb P_0(r>1/2).
\]
This follows by fixing the label vector, since the count law depends only on its size.

Jensen conditional on \(M\) gives
\[
 D\ge D(U\Vert V)=\sum_j U_j\log(U_j/V_j).
\]
Thus any \(a,\alpha\) for which
\[
 \boxed{\alpha D(U\Vert V)>ng(pu)}
\]
gives \(p_*>1+\alpha\) by (15), (16) and continuity.

This test uses only one-dimensional integrals and finite sums.

# 7. Proof of the sharp dense asymptotic

All limits in this section have \(q\to1\), so
\[
 H\to\infty,\qquad v=qd\sim d.
\]
We use \(O(1)\) for uniform bounded errors and \(\asymp\) for two-sided bounds by positive constant factors.

## 7.1. Information estimates

A sum of independent Bernoulli variables of variance \(\sigma^2>0\) has every atom at most \(1/\sigma\).

Indeed integrating its characteristic function against \(e^{-ijt}\) on \([-\pi,\pi]\) and dividing by \(2\pi\) extracts the mass at \(j\). The modulus is at most
\[
 \exp(-2\sigma^2\sin^2(t/2)),
\]
and \(\sin(|t|/2)\ge |t|/\pi\) gives the bound by a Gaussian integral. This works for signed sums too.

The binomial mass \(P\) is a mode by the ratio of adjacent masses, so Chebyshev on the interval of radius \(2\sqrt v\) gives
\[
 P\ge\frac{3/4}{4\sqrt v+1}.
\]
Therefore
\[
 \boxed{
 b=\tfrac12\log v+O(1),\qquad
 \log K\le\min(b,\ell/2+O(1)).
 }
 \tag{20}
\]
The second bound uses
\[
 \operatorname{Var}(B_1-B_2)=v(1-\rho^2).
\]

For bounded \(d\), along each fixed \(d\),
\[
 P\longrightarrow e^{-d}d^d/d!
\]
by its formula. In particular \(b\) is bounded below by a positive constant and \(b/v=O(1)\).

When \(\ell\to\infty\), the error probability of the label estimate \(1_{\{r>1/2\}}\) is
\[
 e=\mathbb E_{\nu_s}\min(r,1-r)
 \le2q\delta e^{-\ell}.
\]
Thus \(M\) under \(Q\) has success probability within \(e\) of \(q\), so its variance is asymptotic to \(v\).

Under \(WQ\), its variance is at most \(ne\) by the two binomials in Section 6.

An integer variable of variance \(s^2\) has entropy at most
\[
 \tfrac12\log(2\pi e_{\rm nat}(s^2+1/12)),
 \qquad e_{\rm nat}=\exp(1).
\]
Indeed adding independent uniform noise on \([-1/2,1/2]\) turns its entropy into differential entropy. Comparing to the normal of equal mean and variance gives the bound by nonnegativity of relative entropy, itself Jensen for \(x\log x\).

Using
\[
 D\ge-\log\max_j V_j-\operatorname{Entropy}(U)
\]
now gives
\[
\begin{aligned}
 D&\ge\tfrac12\log v
       -\tfrac12\log(1+v e^{-\ell})-O(1)\\
  &\ge\min(b,\ell/2)-O(1).
\end{aligned}
\tag{21}
\]

If \(d\) stays bounded and \(\ell\to\infty\), then \(ne=o(1)\). Under \(WQ\) the expected number of errors is also \(ne\), since the label proportions are unchanged.

Thus \(U_k=1-o(1)\) and \(V_k=P+o(1)\). Applying Jensen just to the event \(M=k\) and its complement yields
\[
 D\ge b-o(1).
\]
Since \(D\le\log K\le b\), we have \(D=b+o(1)\) in this case.

## 7.2. Signal estimates

Write
\[
 t=a^2,\qquad Z=\log\xi\sim N(-t/2,t),\qquad
 F(x)=\log(1-s+s e^x).
\]
Translation of the normal gives
\[
 u=\log\mathbb E e^{\alpha F(Z+t)}
       -\log\mathbb E e^{\alpha F(Z)}
\]
and
\[
 \boxed{\alpha(t/2+\log s)\le u\le\alpha t.}
 \tag{22}
\]

The upper bound uses \(0\le F'\le1\). For the lower bound use Jensen in the first term, \(F(x)\ge x+\log s\), and \(\mathbb E A_s^\alpha\le1\).

Suppose
\[
 \alpha H\to0,\qquad t/(2H)\to c<\infty.
\]
Then \(u=o(1)\) and
\[
 \log(s/(1-s))=H-u.
\]
We claim
\[
 \boxed{
 \begin{aligned}
 \frac{u}{\alpha H}&\longrightarrow c+\min(c,1),\\
 \frac{\ell}{H}&\longrightarrow
 \begin{cases}
 0&c\le1,\\
 f(c)&c>1.
 \end{cases}
 \end{aligned}
 }
 \tag{23}
\]

Indeed replacing \(Z\) by its mean in either log expectation of (22) costs \(O(\alpha\sqrt t)\) by the Lipschitz bound and
\[
 \log\mathbb E\exp(\pm x|G|)=O(x)
\]
near zero for standard normal \(G\).

Also \(F(x)\) differs from
\[
 \max(\log(1-s),x+\log s)
\]
by at most \(\log2\).

This proves the first limit.

Write \(r(x)=F'(x)\). Since
\[
 q e^{-\ell}=\mathbb E_0 r(Z),
\]
we need the mean under the original normal tilted by \(A_s^\alpha\).

It is at least the unweighted mean by monotonicity, and at most a bounded multiple of it.

For the upper bound, the normalizing constant is at least
\[
 (1-s)^\alpha=1-o(1).
\]
Use \(A_s^\alpha\le1+e^{\alpha Z}\), translation by \(\alpha t\), \(\mathbb E e^{\alpha Z}\le1\) and
\[
 r(x+\alpha t)\le e^{\alpha t}r(x).
\]

With \(h_s=H-u\), we have
\[
 \frac12\min(1,e^{Z+h_s})
 \le r(Z)\le\min(1,e^{Z+h_s}).
\]
The upper expression has mean
\[
 \Phi((h_s-t/2)/\sqrt t)
 +e^{h_s}\Phi((-h_s-t/2)/\sqrt t).
\]

For \(c>1\) both terms have logarithm
\[
 -Hf(c)+o(H).
\]
This uses
\[
 \log\Phi(-x)=-x^2/2+O(\log(2+x))
\]
for \(x\ge0\), obtained by the exponential tail bound and integration over \([x,x+1/(1+x)]\).

For \(c=1\) the first term has logarithm \(o(H)\). For \(c<1\), \(r(Z)\to1\) in probability and hence \(\rho\to0\). This proves (23).

When \(t=o(H)\) we also need
\[
 \boxed{
 u\ge(1-o(1))\alpha t,\qquad
 \rho\le(1+\alpha)t\,e^{t-h_s}.
 }
 \tag{24}
\]

For the first, differentiate
\[
 \log\mathbb E e^{\alpha F(Z+y)}
\]
for \(0\le y\le t\). Its derivative is at least \(\alpha\mathbb E r(Z)\) by monotonicity.

For the second,
\[
 \rho=\mathbb E_1 r-\mathbb E_0 r.
\]
The first law tilts the original normal by \(e^Z A_s^\alpha\), the second by \(A_s^\alpha\). The ratio of the first weight to \(e^{(1+\alpha)Z}\) decreases.

Thus
\[
\begin{aligned}
 \rho
 &\le\mathbb E[r(Z+(1+\alpha)t)-r(Z)]\\
 &\le (1+\alpha)t\,\mathbb E e^{-Z-h_s}
\end{aligned}
\]
by \(r'(x)\le e^{-x-h_s}\).

Since \(\mathbb E e^{-Z}=e^t\), this proves (24).

## 7.3. Optimization

Differentiation of \(f(c)/(1+c)^2\) gives its maximum at \(2+\sqrt5\) on \(c\ge1\). Since \(f\) increases there from zero to infinity, truncating the numerator gives the maximizer in (4).

Taking \(c=2\) for a lower bound and using boundedness of \(f(c)/(1+c)^2\) gives
\[
 A\asymp \frac{\min(b,H)}{vH^2}.
 \tag{25}
\]

### Upper bound

Fix \(0<\varepsilon<1\).

Suppose along some sequence there are violations with
\[
 (1+\varepsilon)A\le\alpha\le1/2.
\]
Equations (16) and (18) imply
\[
 v\psi(u)<\alpha\min(b,2\psi(\ell),B_0\rho^2).
\]

First \(u=O(1)\) since \(b/v=O(1)\), so \(\psi(u)\) is bounded below by a positive constant times \(u^2\).

By (17), \(u\ge\alpha H\rho\), and \(B_0=O(b)\). Cancelling \(\rho^2\) gives
\[
 \alpha=O(b/(vH^2)),
\]
hence \(\alpha H\to0\).

Moreover
\[
 u=O(\sqrt{\alpha b/v}),\qquad u=O(1/v),
\]
where the second uses
\[
 \alpha\psi(\ell)\le\alpha\ell\le u.
\]

For \(b\le H\) the first bound and (25) give \(u=O(\alpha H)\), and for \(b>H\) the second gives the same conclusion.

Thus \(u=o(1)\), \(s\to1\) and (22) implies \(t=O(H)\).

Pass to a subsequence with
\[
 t/(2H)\to c,\qquad b/H\to\lambda\in[0,\infty].
\]
Uniformly as \(u\to0\),
\[
 ng(u)\sim vu^2/2
\]
by the formula for \(g''\). Hence (16) gives \(C\sim vu^2/2\).

Violation requires
\[
 (1-o(1))\frac{v\alpha}{2}(u/\alpha)^2\le\log K.
 \tag{26}
\]

If \(c=0\), (24) gives \(\rho=o(t/H)\) and \(u/\alpha\ge(1-o(1))t\). This contradicts (26) because \(\log K=O(\rho^2)\) by (18) and \(v\alpha H^2\) is bounded below by (25).

If \(0<c<1\), (23) and \(\rho\to0\) give the same contradiction.

For \(\lambda=0\) the maximizing \(c\) in (4) tends to one, so
\[
 A\sim b/(2vH^2).
\]
For all remaining \(c\ge1\), (23), (26) and \(\log K\le b\) imply
\[
 \alpha\le(1+o(1))b/(2vH^2),
\]
impossible.

For \(\lambda>0\), put
\[
 M_\lambda=\max_{x\ge1}
 \frac{\min(\lambda,f(x)/2)}{(1+x)^2}.
\]
The explicit maximizer gives
\[
 vHA\to2M_\lambda>0,
\]
also for \(\lambda=\infty\).

Divide (26) by \(H\) and use (20), (23). The result is
\[
 (1+\varepsilon)M_\lambda(1+c)^2
 \le\min(\lambda,f(c)/2),
\]
contrary to the definition of \(M_\lambda\).

This proves the upper asymptotic bound.

### Lower bound

Set
\[
 \alpha=(1-\varepsilon)A,
\]
so \(\alpha H\to0\).

Along any subsequence pass further to a limit \(\lambda\) as above.

If \(\lambda>0\), take \(t=2cH\) with \(c>1\) attaining \(M_\lambda\). Then (21), (23) and (16) give
\[
 \liminf D/H\ge\min(\lambda,f(c)/2)
\]
and
\[
 \frac{C}{\alpha H}\longrightarrow
 (1-\varepsilon)M_\lambda(1+c)^2.
\]
Thus \(\alpha D>C\), a violation.

If \(\lambda=0\), fix \(c>1\) close enough to one that
\[
 (1-\varepsilon)(1+c)^2/4<1,
\]
and take \(t=2cH\).

Now \(\ell\sim H f(c)\) dominates \(b\).

For \(b\to\infty\), (21) gives \(D/b\to1\). For bounded \(b\) the bounded \(d\) estimate gives the same limit. These cases suffice by subsequences.

But
\[
 \frac{C}{\alpha b}
 \longrightarrow(1-\varepsilon)(1+c)^2/4<1,
\]
so again there is a violation.

This proves
\[
 p_*(k,n)-1\sim A
\]
and hence (6). \(\square\)

# 8. Numerical checks

All computations are diagnostic. The proofs use no numerical sign decisions.

The report and seven scripts are saved in `scratch/codex_night2h/`.

## 8.1. Dependence

In `operator_test.py`, 360 derivative polynomials for the uniform law had all roots below the real axis.

For 36 laws on 3 to 5 coordinates with weights proportional to principal minors of \(BB^\mathsf T\) times positive external weights, 636 subset checks gave nonnegative row sums and count covariances.

The minimum count covariance was \(0.00893\). The diagonal rational functions had negative real poles and positive residues.

## 8.2. Coordinate selection and curvature

In `diagnostics.py`, 210 randomly reweighted fixed-size laws on 2 to 7 coordinates used 14-point normal quadrature on up to three active coordinates.

The minimum sum of \(h_i/p-q_i\) was
\[
 0.00125495.
\]
The smallest individual value was
\[
 -0.165944.
\]
The squared posterior version of (10) held in all 210 cases.

For \(a=0.1,0.6,1.5,3\) and 51 values of \(r\) from 0.001 to 1, the largest \(rm''/m'\) at \(p=1.5,1.7,1.99\) was \(1+4.5\cdot10^{-15}\) to floating point accuracy.

For \(p=2,2.6,4\) the largest ratio after division by \(p-1\) was within \(2\cdot10^{-12}\) of one.

## 8.3. Maximum argument

For the 36 principal-minor laws, `operator_test.py` used two active variances \(0.11,0.22\), 18 nodes each, 38 nodes for the added coordinate and centered differences of step \(0.0003\).

The maximum residual in (11) was \(1.22\cdot10^{-8}\).

The largest value of (12) was approximately \(-4.83\cdot10^{-6}\), and the smallest gap in (10) was \(1.74\cdot10^{-6}\).

## 8.4. Direct moments

In `direct.py`, 55-digit Gauss Hermite quadrature at \(a=10^{-4}\) gave the following values of \(\Delta/a^6\) at the orders of (14).

| \(n\) | \(k\) | Numerical value | Predicted coefficient |
|---:|---:|---:|---:|
| 3 | 2 | \(-0.00007233795934\) | \(-0.00007233796296\) |
| 4 | 3 | \(-0.0001805518701\) | \(-0.0001805518717\) |

The largest discrepancy in (13) after division by \(a^4\) was below \(3.2\cdot10^{-10}\) in 15 checks. The symbolic identities are checked in `series.py`.

The following direct moment comparisons used 20 nodes per coordinate.

| \(n\) | \(k\) | \(a\) | \(p\) | \(\Delta\) |
|---:|---:|---:|---:|---:|
| 4 | 3 | 1 | 1.06 | \(-0.0000394524602\) |
| 4 | 3 | 1 | 1.5 | \(0.0616435291\) |
| 5 | 2 | 0.5 | 1.5 | \(0.00156997508\) |
| 3 | 2 | 1.5 | 1.5 | \(0.1894718339\) |

The corresponding 14-node results for the first three rows differed by less than \(5\cdot10^{-11}\).

## 8.5. Change of measure

In `change_measure.py`, 54 tensor quadratures used 16 nodes, \(2\le n\le4\), every \(k\), \(a=0.5,1.3,2.5\) and \(\alpha=0.05,0.25,0.5\).

The maximum discrepancy in (15) was \(8.05\cdot10^{-15}\).

The bounds in (16), the count entropy and variance estimates and the conditional binomial convolution all passed.

In `channel.py`, 80 scalar cases checked (17) and the cost bounds.

Among 972 binomial cases through \(n=100\), the maximum residual in the conditional variance identity was \(1.69\cdot10^{-13}\), and the largest value of
\[
 \frac{z(\log K)'}{\rho}
\]
was \(1.997998\), consistent with the bound of two.

## 8.6. Dense limit

In `dense.py`, 48 cases used
\[
 H=j\log2,\qquad j=12,48,192,768,
\]
two choices of \(d\) and six of \(c\).

Normal integration on \([-45,45]\) used Gauss Legendre rules with 14 and 24 nodes per interval of length \(1/4\). The largest discrepancy in the two ratios in (23) was \(1.39\cdot10^{-7}\).

For \(d=1,\ c=2+\sqrt5\), the computed values were

| \(j\) | \(u/(\alpha H)\) | \(\ell/H\) |
|---:|---:|---:|
| 12 | 5.233572 | 0.851642 |
| 48 | 5.235806 | 0.695078 |
| 192 | 5.236046 | 0.642298 |
| 768 | 5.236066 | 0.625386 |
| Predicted limit | 5.236068 | 0.618034 |

# 9. Failed approaches

* Requiring (8) for every active coordinate fails even for reweighted fixed-size laws, as the negative individual value in Section 8 shows.
* Requiring \(m''\) to decrease everywhere fails at \(p=3/2\), since \(m'-rm''\) vanishes at both endpoints and is positive inside.
* Using the quadratic coefficient in \(t\) alone to locate the threshold misses the strict obstruction in (14).