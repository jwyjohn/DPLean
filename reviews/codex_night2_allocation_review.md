> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

## I. Random allocation versus Poisson sampling at the same rate

**Verdict. Correct, including additions (a), (b), and (c).** The comparison extends to arbitrary samplers ordered in the supermodular order. The stated class of test functions admits a genuine enlargement. The exponent \(2\) in the positive-part comparison is sharp, even for independent Gaussian noise.

**Paper value. Solid.** The proof is short, the generality is useful, and the result answers part of an explicitly stated open problem.

### 1. Proof of Theorem A

Let \(Q=\bigotimes_{i=1}^T Q_i\), let \(\xi_i\geq0\) be independent with \(\mathbb E_Q\xi_i=1\), and put
\[
 \xi_S=\prod_{i\in S}\xi_i,\qquad
 L_\pi=\sum_S\pi(S)\xi_S.
\]

The more general statement is
\[
 \boxed{\quad
 \pi\leq_{\rm sm}\rho
 \implies
 \mathbb E\phi(L_\pi)\leq\mathbb E\phi(L_\rho)
 \quad}
\]
for every finite convex \(\phi\) on \([0,\infty)\) with convex derivative.

Here \(\leq_{\rm sm}\) denotes comparison against every supermodular set function.

Write \(L=L_\pi\), \(L'=L_\rho\), and \(\psi=\phi'\). Convexity gives
\[
 \mathbb E[\phi(L')-\phi(L)]
 \geq \mathbb E[\psi(L)(L'-L)].
\]
Define
\[
 F(S)=\mathbb E[\xi_S\psi(L)].
\]
It suffices to prove that \(F\) is supermodular.

For \(i,j\notin S\), its mixed difference is
\[
 \Delta_i\Delta_jF(S)
 =\mathbb E[\xi_S(\xi_i-1)(\xi_j-1)\psi(L)].
\]
Condition on every coordinate except \(i,j\). Then
\[
 L=A+Bx+Cy+Dxy,\qquad A,B,C,D\geq0.
\]
The function \(g(x,y)=\psi(A+Bx+Cy+Dxy)\) is supermodular because \(\psi\) is convex and nondecreasing.

For completeness, let \(X',Y'\) be independent copies of \(X=\xi_i,Y=\xi_j\). Then
\[
\begin{aligned}
&\mathbb E[(X-1)(Y-1)g(X,Y)]\\
&=\frac14\mathbb E\big[(X-X')(Y-Y')\\
&\qquad\cdot
 (g(X,Y)-g(X',Y)-g(X,Y')+g(X',Y'))\big]\geq0.
\end{aligned}
\]
This proves the required supermodularity and hence the comparison.

There is also a convenient interpolation proof. Put
\[
 L_t=(1-t)L_\pi+tL_\rho.
\]
The same argument gives
\[
 \frac{d}{dt}\mathbb E\phi(L_t)\geq0.
\]
Thus every intermediate mixture of the sampling laws is ordered along this interpolation.

**Integrability.** The direct tangent argument requires the relevant mixed expectations to exist. The theorem itself holds in extended expectation under the stated first-moment assumptions. Approximate each \(\xi_i\) by conditional expectations on increasing finite partitions, preserving independence and mean one. Apply the finite theorem, subtract an affine lower bound from \(\phi\), and use conditional Jensen and martingale convergence. This also handles an infinite right-hand side.

Continuity at zero matters when likelihood ratios can vanish. A function allowed to have an upward jump at zero, with the derivative condition imposed only on the open half-line, would invalidate the statement. For example, \(\phi(x)=\mathbf1_{\{x=0\}}\) would fail for likelihood ratios with atoms at zero.

### 2. Sampling laws and correlated Gaussian noise

All three additions are valid.

**Uniform \(k\)-subsets.** Let
\[
 f(j)=\binom Tj^{-1}\sum_{|S|=j} F(S).
\]
For a uniform \(j\)-subset \(S\) and two uniformly selected distinct elements \(i,l\notin S\),
\[
 f(j+2)-2f(j+1)+f(j)
 =\mathbb E[\Delta_i\Delta_l F(S)]\geq0.
\]
Consequently, for *any* exchangeable sampler whose count \(N\) has mean \(k\),
\[
 f(k)\leq\mathbb E f(N).
\]
The binomial distribution is one special case. This proves a stronger result than the comparison with Poisson alone.

**Negative association.** In the binary case the relevant known result has a particularly short proof. Write
\[
 F(X)=F(0,X_{-1})+X_1\Delta_1F(X_{-1}).
\]
The second factor in the product is increasing in \(X_{-1}\). Negative association therefore allows \(X_1\) to be replaced by an independent copy with the same marginal, increasing the expectation. Repeat coordinate by coordinate.

**Correlated Gaussian noise.** After whitening, suppose
\[
 e_S(z)=\exp(\langle a_S,z\rangle-\|a_S\|^2/2),
 \qquad a_S=\sum_{i\in S}a_i.
\]
Gaussian change of measure gives
\[
 F(S)=
 \mathbb E\psi\left(
 \sum_R\pi(R)e_R(Z)\exp\langle a_R,a_S\rangle
 \right).
\]
For each \(R\), the exponential factor is a product of factors at least one when \(\langle a_i,a_j\rangle\geq0\). Hence the argument of \(\psi\) is increasing and supermodular. Composition preserves both properties.

The integrability issue here can be handled by replacing \(\psi\) beyond an increasing sequence of cutoffs by affine supporting extensions. The resulting primitives have at most quadratic growth, and Gaussian mixtures have every finite moment.

The nonnegative Gram condition is substantive. For example, take \(T=2\), \(a_1=-a_2\), and one allocation. Then
\[
 L_{\rm Pois}=\frac{1+L_{\rm RA}}2.
\]
Every strictly convex test gives the opposite order.

**Independent epochs.** Replace the sampling law in one block at a time, conditioning on the remaining blocks. Sections of a supermodular function are supermodular. This proves the product closure even when the Gaussian noise is correlated across epochs, provided the full whitened Gram matrix satisfies the nonnegativity condition.

The statements concern the specified likelihood-ratio pairs. An adaptive training mechanism requires a separate reduction to those pairs. The correlated-noise proof alone does not establish that reduction for arbitrary adaptive gradients.

### 3. Consequences for privacy accounting

For \(\alpha\geq2\), take \(\phi(x)=x^\alpha\). This proves the real-order remove-direction RDP comparison.

For the Gaussian setting, the reverse-direction RDP consequence also follows from Wei-Kuo Chen's [Theorem 1](https://arxiv.org/abs/2311.08351). Apply his convexity theorem to \(F=\log L_\pi\), which is convex, and use \(\mathbb E L_\pi=1\). The secant-slope inequality at \(1-\alpha,0,1,\alpha\) gives
\[
 \mathbb E L_\pi^{1-\alpha}
 \leq \mathbb E L_\pi^\alpha.
\]
Thus the matched Poisson remove-direction RDP accountant controls both directions for every real \(\alpha\geq2\).

Write \(H_\pi(t)=\mathbb E(L_\pi-t)_+\). Then
\[
 \mathbb E(L_\pi-c)_+^2
 =2\int_c^\infty H_\pi(t)\,dt.
\]
Theorem A therefore gives the claimed integrated comparison for every \(c\geq0\).

For \(\gamma=e^\varepsilon\),
\[
 4h(x-\gamma)_+\leq(x-\gamma+h)_+^2,
\]
so
\[
 \boxed{
 H_{\rm RA}(\gamma)
 \leq\inf_{0<h\leq\gamma}
 \frac1{2h}\int_{\gamma-h}^\infty H_{\rm Pois}(t)\,dt.
 }
\]

The restriction \(h\leq\gamma\) is required for the displayed integral in terms of \(\delta(\log t)\). The squared-positive-part inequality itself holds for every \(h>0\). A negative lower limit can be handled separately using \(H(t)=1-t\) for \(t<0\).

For non-Gaussian noise this gives the remove direction. For Gaussian mixtures your Ehrhard result supplies the two-sided conclusion.

One numerical qualification matters. The numerical integration in the notes discards a positive tail below the library's numerical floor. Those numbers are estimates. A certified DP bound requires a rigorous upper bound on that omitted integral.

### 4. Is the test-function class optimal?

**The exponent \(2\) is sharp among the proposed shifted powers.**

Take \(T=2\), \(k=1\), independent Gaussian likelihood ratios
\[
 \xi_i=\exp(aZ_i-a^2/2),\qquad a=1/\sigma,
\]
and let \(U=\xi_1-1,V=\xi_2-1\). Then
\[
 X=L_{\rm RA}=1+\frac{U+V}{2},\qquad
 Y=L_{\rm Pois}=X+\frac{UV}{4}.
\]
For a smooth test near \(1\), with \(v=e^{a^2}-1\),
\[
 \mathbb E[\phi(Y)-\phi(X)]
 =\frac{v^2}{32}\big(\phi''(1)+2\phi'''(1)\big)+o(v^2).
\]
Indeed, the linear Taylor term contributes \(\phi'''(1)v^2/16\), and the quadratic term contributes \(\phi''(1)v^2/32\). All remaining terms are \(o(v^2)\). For a fixed strike below one, the nonsmooth region contributes an exponentially small error.

Take \(\phi(x)=(x-c)_+^{1+\eta}\) with \(0<\eta<1\). The sign of the leading coefficient is the sign of
\[
 1-\frac{2(1-\eta)}{1-c}.
\]
Choosing \(c=\eta\) makes this strictly negative.

Therefore, **for every \(0<\eta<1\), the proposed inequality fails for some Gaussian mechanism and some positive strike**. The case \(\eta=0\) follows from (II).

This argument uses \(c<1\). For arbitrary independent likelihood ratios, failure is possible even at \(c=1\). Let \(\xi_i=1+sW_i\), with \(W_i\) taking values \(b\) and \(-1\), mean zero, where \(b>1\). The leading sign of the difference is the sign of
\[
 (2b)^\eta-2(b-1)^\eta,
\]
which is negative for sufficiently large \(b\).

**The full function class is not maximal.** I found the following enlargement:
\[
 \boxed{
 \mathbb E(L_\pi-c)^4\leq\mathbb E(L_\rho-c)^4
 \quad\text{for }0\leq c\leq\tfrac14.
 }
\]
This holds in both settings of Theorem A. For \(c>0\), the derivative of this test is nonconvex near zero.

Here is a proof for independent likelihood ratios. Work initially with bounded variables. For a nonconstant mean-one \(X\), define its zero-bias integration measure by
\[
 \int f\,d\nu_X=
 \frac{\mathbb E[(X-1)\int_1^X f(u)\,du]}
      {\operatorname{Var}(X)}.
\]
It is a probability measure with mean
\[
 \frac{\mathbb E[(X-1)^2(X+1)]}{2\operatorname{Var}(X)}
 \geq\frac12.
\]
Applying the identity in both coordinates reduces the mixed-difference calculation to integrating
\[
 6(L-c)L_xL_y+3(L-c)^2L_{xy}
\]
under the product of these two measures and the original measures in the remaining coordinates, with the additional factor \(\xi_S\).

The second summand is nonnegative. Under this product measure, \(L\) and \(\xi_S L_xL_y\) are increasing. Positive association and \(\mathbb E L\geq1/4\) prove nonnegativity of the first summand. The latter mean bound follows by expanding \(L\) into its monomials. Each monomial contains at most two coordinates whose means have decreased, each to at least \(1/2\).

For the correlated Gaussian case, interpolate continuously in the two set indicators inside the shifted Gaussian formula. The identical mixed-derivative calculation applies. The Gaussian exponential factors are positively associated by the nonnegative Gram condition, and the shifted likelihood ratio has mean at least one. This even permits \(c\leq1\) in that setting.

Thus there is a genuine distinction between sharpness of the shifted-power exponent and maximality of the whole test-function class.

### 5. Best multiplicative factor

The answer depends on the allowed change in \(\varepsilon\) and the number of epochs.

For one uniform \(k\)-subset, let
\[
 N\sim\operatorname{Bin}(T,k/T),\qquad
 b_k=\Pr(N\geq k).
\]
Then
\[
 \boxed{
 \delta_{\rm RA}(\varepsilon)
 \leq b_k^{-1}
 \delta_{\rm Pois}\bigl(\log(1+b_k(e^\varepsilon-1))\bigr).
 }
\]
Here the statement is for the remove direction, with the usual two-sided Gaussian consequence.

To prove it, take the optimal allocation event \(A=\{L_{\rm RA}>\gamma\}\). It is coordinatewise increasing in the likelihood ratios. Size-biasing a coordinate makes it stochastically larger. Consequently
\[
 P_j(A)\geq P_k(A)\quad(j\geq k),\qquad P_j(A)\geq Q(A)
\]
for every \(j\). Averaging over \(N\) proves the formula. The same argument works for nonnegative Gaussian shift Grams.

**The displayed factor is sharp.** Fix \(T,k\) and send \(\sigma\downarrow0\), taking
\[
 \varepsilon=\frac{k-1/2}{2\sigma^2}.
\]
Under any component with \(j\) shifts, the Poisson log likelihood is
\[
 \frac{j}{2\sigma^2}+O_{\mathbb P}(\sigma^{-1})+O(1).
\]
The allocation hockey-stick divergence tends to one, while the Poisson divergence at the displayed transformed threshold tends to \(b_k\).

For \(k=1\),
\[
 K_T=\frac1{1-(1-1/T)^T},\qquad
 \sup_T K_T=\frac e{e-1}\approx1.582.
\]
This is optimal even if an arbitrary nonnegative \(\varepsilon'\) is permitted, by taking \(\varepsilon=0\) and \(\sigma\downarrow0\).

For general \(k\), \(b_k\geq1/2\) by the binomial median property. The universal factor \(2\) for the displayed transformation is sharp as \(k,T-k\to\infty\).

The upper bounds are routine consequences of Feldman and Shenfeld's decomposition argument. The sharpness calculation is an additional observation.

For **an unrestricted number of epochs at the same \(\varepsilon\)**, no finite universal factor exists. For one epoch of Gaussian balls-in-bins,
\[
 D(P_{\rm RA}\Vert Q)>D(P_{\rm Pois}\Vert Q)
\]
because the two laws have identical coordinate marginals and the Poisson law is their product. Choose a number \(d\) strictly between these KL divergences. For \(E\) independent epochs take \(\varepsilon=Ed\). The law of large numbers for privacy loss gives
\[
 \delta_{\rm RA}^{(E)}(Ed)\longrightarrow1,\qquad
 \delta_{\rm Pois}^{(E)}(Ed)\longrightarrow0.
\]
This also rules out every fixed additive change in \(\varepsilon\).

The \(e/2\) factor suggested by the numerical experiments has a different origin. If \(H_{\rm Pois}(t)\) is log-concave in the strike, comparison to its tangent exponential gives the factor \(e/2\) when the optimizing interval is admissible. Gaussian likelihood-ratio call profiles need not satisfy that global log-concavity. There is no universal \(e/2\) theorem here.

### 6. Prior art

I checked all seven requested papers.

| Source | Relevant result | Relation to (I) and (II) |
|---|---|---|
| [Chua et al., 2412.16802](https://arxiv.org/abs/2412.16802) | Theorems 3.1, 3.4, D.1 | Exact balls-in-bins pair, eventual large-threshold advantage, KL separation. The last paragraph of Appendix D explicitly leaves the nonnegative-\(\varepsilon\) reversal open. |
| [Feldman and Shenfeld, 2502.08202v4](https://arxiv.org/abs/2502.08202) | Theorems 3.1, 4.1, 4.6, 4.8, 4.9, Lemma D.1 | Reduction, inflated-rate comparison, decomposition bound, direct integer moment accounting. The decomposition result is Theorem 4.3 in the [NeurIPS proceedings version](https://papers.nips.cc/paper_files/paper/2025/file/8a724af64e891da5c84078af2c308a72-Paper-Conference.pdf). |
| [Feldman and Shenfeld, 2602.17284](https://arxiv.org/abs/2602.17284) | Theorems 4.4 and 4.6 | Numerical privacy-loss distribution construction and error guarantees. |
| [Feldman and Shenfeld, 2610.42117](https://arxiv.org/abs/2610.42117) | Theorem 4.1, Lemma 4.3, Corollary 4.5 | Convex order for conservative discretization and multiscale FFT accounting. |
| [Feldman and Shenfeld, 2611.37850](https://arxiv.org/abs/2611.37850) | Theorems 3.1 and 4.1 | Reduction of shuffling to random allocation and Gaussian shuffling guarantees. |
| [Che and Xu, 2609.01944](https://arxiv.org/abs/2609.01944) | Theorems 3.2, 4.3, 6.2, Propositions 5.1–5.3, Remark 5.5, Proposition 7.1 | Closest mathematical predecessor. Integer-order NA dominance, including nonnegative Gram matrices, fractional-order obstruction below \(3/2\), small-noise reversal, asymptotic reverse-direction RDP. |
| [Chua et al., 2411.04205](https://arxiv.org/abs/2411.04205) | Theorems 3.3, 3.5, 3.7 | Truncated Poisson accounting and lower bounds for shuffling. |

The probabilistic ingredients are established. Christofides and Vaggelatou proved the [supermodular comparison for negatively associated variables](https://www.sciencedirect.com/science/article/pii/S0047259X03000642) in 2004. Pinelis's [Proposition 1.1 and Theorem 1.3](https://arxiv.org/abs/math/0512301) provide the classical generalized-moment framework underlying comparisons by shifted powers.

I found no prior statement of Theorem A. The genuinely interesting step is that the directional derivative of the likelihood-ratio functional is itself supermodular in the sampling set.

Theorem A answers Che and Xu's O4 for independent likelihood factors and O5 for real orders at least two. The interval \([3/2,2)\) remains unresolved by this argument.

---

## II. Strict total variation separation

**Verdict. Correct. I also obtain the extension to every \(1\leq k<T\), every \(\sigma>0\), and every threshold \(0<\gamma\leq1\).**

**Paper value. Solid for the original statement. Deep for the general extension below.**

### 1. The original proof

Write \(P_j\) for the uniform mixture of Gaussian shifts with exactly \(j\) occupied coordinates. Let
\[
 A=\{L_{\rm Pois}>1\},\qquad K=A^c.
\]
The set \(K\) is convex and permutation invariant because its defining function is a sum of log-sum-exp functions.

For a fixed \(S\) and \(i\in S,l\notin S\), the means \(e_S+e_i\) and \(e_S+e_l\) have respective coordinate pairs \((2,0)\) and \((1,1)\). After rotating the two coordinates, their sums agree, while their differences have respective means \(\sqrt2\) and zero. Every section of \(K\) along the difference coordinate is a centered interval. Gaussian mass of such an interval is maximized at zero mean.

This proves the claimed ordering of the increments. Averaging yields
\[
 P_{j+1}(A)-P_j(A)
 \leq \operatorname{TV}(P_1,Q).
\]
Therefore
\[
 \operatorname{TV}(P_{\rm Pois,q},Q)
 \leq qT\operatorname{TV}(P_1,Q).
\]
This holds for every \(q\in[0,1]\).

At \(q=1/T\), strictness follows already from the first increment. Arithmetic-geometric mean gives
\[
 \prod_i(1-q+q\xi_i)>1
 \implies \sum_i\xi_i>T.
\]
The reverse inclusion fails on an open set of positive Gaussian measure. Hence the Poisson optimal event is strictly suboptimal for \(P_1\).

This settles the exact question left by Chua et al.

### 2. Extension to arbitrary \(k\)

The following stronger result follows from a boundary integral and an elementary symmetric-polynomial inequality.

**Theorem.** For \(1\leq k<T\), \(q=k/T\), and independent Gaussian noise of any positive variance,
\[
 \boxed{
 H_{\rm RA,k}(\gamma)>H_{\rm Pois,q}(\gamma)
 \qquad(0<\gamma\leq1).
 }
\]

In particular,
\[
 \operatorname{TV}(P_k,Q)>
 \operatorname{TV}(P_{\rm Pois,q},Q).
\]
Moreover, using
\[
 H_{P,Q}(\gamma)=1-\gamma+
 \gamma H_{Q,P}(1/\gamma),
\]
the allocation **add-direction** profile is strictly larger at every finite \(\varepsilon\geq0\).

Here is my proof.

Put \(a=1/\sigma\), \(b=1-q\), and work in standardized Gaussian coordinates. Define
\[
 \xi_i=e^{aZ_i-a^2/2},\quad
 x_i=\frac qb\xi_i,\quad
 y_i=\log(1+x_i),\quad
 m_i=\frac{x_i}{1+x_i}.
\]
The Poisson optimal rejection event is
\[
 A=\left\{\sum_i y_i>c\right\},
 \qquad c=\log\gamma-T\log b.
\]
If \(c\leq0\), the Poisson likelihood ratio is everywhere at least \(\gamma\), whereas the allocation likelihood ratio has positive probability below \(\gamma\). This proves strictness in that region.

Suppose \(c>0\). Write
\[
 r_j=P_j(A),\qquad d_j=r_{j+1}-r_j.
\]

**Boundary formula.** Let \(f\) denote the density of one \(y_i\) under \(Q\). On the boundary \(\sum y_i=c\), write \(z_i\) for the corresponding Gaussian coordinate. For a shift of coordinate \(i\), the conditional change in rejection probability is
\[
 v(z_i)=\Phi(z_i)-\Phi(z_i-a).
\]
Changing variables on the remaining coordinates shows that, with a common positive integration measure on the boundary, \(d_j\) is the integral of
\[
 \frac1T\sum_i w_i
 \frac{e_j(\xi_{-i})}{\binom{T-1}j},
 \qquad
 w_i=\frac{v(z_i)}{f(y_i)}.
\]
Here \(e_j\) denotes the elementary symmetric polynomial, with \(e_0=1\). The common measure is \(\prod_i f(y_i)\) times the coordinate measure obtained by eliminating one boundary coordinate.

The weights satisfy
\[
 w_i=a^2m_iJ(\xi_i),\qquad
 J(u)=\int_0^1u^s e^{a^2s(1-s)/2}\,ds.
\]
In particular \(J\) is increasing.

**The key algebraic inequality.** Let \(x_i>0\) satisfy
\[
 \prod_i(1+x_i)\leq(1-q)^{-T},
 \qquad q=k/T.
\]
Set \(M=\sum_i m_i\). Then
\[
 \boxed{
 \frac{\sum_i m_i e_k(x_{-i})}{M}
 \leq \binom{T-1}k\left(\frac q{1-q}\right)^k.
 }
\]
The inequality is strict unless all \(x_i=q/(1-q)\).

To prove this, denote the left side by \(B\). Jensen's inequality in the variables \(y_i=\log(1+x_i)\) gives \(M\leq k\).

Select a largest coordinate \(u\) and a smallest coordinate \(v\), and denote the remaining vector by \(R\). Put
\[
 A_0=e_k(R),\qquad B_0=e_{k-1}(R),\qquad
 G=(1+u)(1+v).
\]
Differentiate with respect to \(y_u-y_v\), keeping \(y_u+y_v\) fixed. With the convention that the differentiation direction increases \(y_u\) by one and decreases \(y_v\) by one, direct calculation gives
\[
 \partial B=
 \frac{u-v}{GM}
 \left[
 B-A_0-
 \bigl(1+u+v+G(k-M)\bigr)B_0
 \right].
\]

For verification, the identity used in this differentiation is
\[
 \sum_{i\in R}m_i
 \bigl(e_{k-1}(R_{-i})-e_{k-2}(R_{-i})\bigr)
 =\left(\sum_{i\in R}m_i-k+1\right)e_{k-1}(R).
\]
It follows by expanding monomials and using \(m_i(1+x_i)=x_i\).

Since deletion of the smallest coordinate maximizes the remaining elementary symmetric polynomial,
\[
 B\leq A_0+uB_0.
\]
The bracket in the derivative is strictly negative whenever \(u>v\). Averaging the extreme logarithmic coordinates therefore increases \(B\). Repetition converges to equal coordinates. Their common value is at most \(q/(1-q)\), proving the inequality.

**From the algebraic inequality to the privacy comparison.** The boundary satisfies
\[
 \prod_i(1+x_i)=\gamma b^{-T}\leq b^{-T}.
\]
Since \(e_k(x_{-i})\) decreases with \(x_i\), multiplying the weights \(m_i\) by the increasing factors \(J(\xi_i)\) can only decrease their weighted average. Rescaling \(x_i\) back to \(\xi_i\) consequently gives
\[
 D_k<D_0,\qquad
 D_j=\frac{\sum_iw_i e_j(\xi_{-i})}{\binom{T-1}j}
\]
almost everywhere on the boundary.

The polynomial
\[
 \sum_iw_i\prod_{\ell\ne i}(1+\xi_\ell t)
\]
has only negative real roots. This follows from interlacing, or by dividing by \(\prod_i(1+\xi_i t)\) and examining the poles of the resulting sum of positive simple fractions.

Newton's inequalities now imply that \(D_j\) is log-concave in \(j\). Since \(D_k<D_0\),
\[
 D_j>D_k\quad(j<k),\qquad
 D_j\leq D_k\quad(j\geq k).
\]
Integrating gives the corresponding comparison of the \(d_j\)'s. Hence
\[
 r_j\leq r_k+(j-k)d_k
\]
for every \(j\), strictly for \(j<k\).

Finally, \(N\sim\operatorname{Bin}(T,k/T)\) has mean \(k\) and positive probability below \(k\). Thus
\[
 P_{\rm Pois}(A)=\mathbb E r_N<r_k=P_k(A).
\]
Subtracting \(\gamma Q(A)\) proves the theorem.

I independently tested the symmetric-polynomial inequality and its derivative identity on randomly generated boundary points for all \(2\leq T\leq12\) and \(1\leq k<T\).

### 3. Is \(r_j\) concave in \(j\)?

**For the original rate \(q=1/T\), yes.** The preceding proof with \(k=1\) gives \(D_1<D_0\). Log-concavity then makes the entire sequence \(D_j\) decreasing, so the integrated increments decrease.

**For general matched rates \(q=k/T\), no.**

Here is an asymptotic counterexample. For the event \(A=\{L_{\rm Pois}>1\}\), put \(a=1/\sigma\). For fixed \(T,q\), expansion around \(a=0\) gives
\[
 r_{j+1}-2r_j+r_{j-1}
 =
 \frac{\varphi(0)a^3}{T^{3/2}}
 \left(\frac{qT-1+q}{2}-j\right)+o(a^3),
\]
where \(\varphi\) is the standard Gaussian density.

To derive this, decompose the standard Gaussian vector into its normalized sum and the independent Gaussian residual \(W\) on the orthogonal complement. The rejection boundary in the normalized sum coordinate has the expansion
\[
 \beta_a(W)=
 \frac{a}{2\sqrt T}
 \big(T-(1-q)\|W\|^2\big)
 +a^2 B_2(W)+a^3B_3(W)+O(a^4).
\]
For a \(j\)-subset the sum coordinate is displaced by \(aj/\sqrt T\), and the residual by \(av_S\), with
\[
 \|v_S\|^2=j-j^2/T.
\]
Expand \(\mathbb E\Phi(aj/\sqrt T-\beta_a(W+av_S))\) to third order. Permutation symmetry eliminates the expected first derivative of \(B_2\) in a residual direction. Taking the second difference yields the displayed formula. Gaussian tail truncation justifies the expansion under expectation.

For \(T=4,q=3/4,j=1\), the coefficient in parentheses is \(3/8>0\). Thus \(r_2-2r_1+r_0>0\) for all sufficiently large \(\sigma\).

The supporting-line inequality in the preceding proof survives this failure of global concavity.

The literal all-rate extension
\[
 \operatorname{TV}(P_{\rm Pois,q},Q)
 \leq\frac{qT}{k}\operatorname{TV}(P_k,Q)
\]
also fails in general. As \(q\downarrow0\), the left side divided by \(qT\) tends to \(\operatorname{TV}(P_1,Q)\). For small \(\sigma\), the proposed right side divided by \(qT\) approaches \(1/k\), which is insufficient for \(k>1\).

### 4. Novelty

The closest sources are [Chua et al., Theorem D.1](https://arxiv.org/abs/2412.16802) and [Che and Xu, Proposition 5.3, Remark 5.5 and Theorem 6.2](https://arxiv.org/abs/2609.01944).

Che and Xu prove the reversal for sufficiently small noise and report numerical support more broadly. Their Proposition 5.1 establishes the exact leftmost failure window using the positive lower bound on the Poisson likelihood ratio.

The theorem above extends the failure window to the entire interval \((0,1]\), for every Gaussian noise level and every nontrivial uniform allocation count. I found no earlier proof.

It also shows that the add-direction privacy comparison has a uniform strict ordering. The remaining crossover question concerns the remove direction above threshold one.

---

## III. Conjecture 6.2 of Dong and Ganesh

**Verdict. The conjecture is false. Your stronger claim is correct under its literal per-user quantifier. The violation actually holds for every sufficiently large \(\varepsilon\).**

**Paper value. Solid.** The universal counterexample is mathematically clean and directly relevant to multi-attribution user-level DP. Its numerical significance depends strongly on sampling rate and user contribution count.

### 1. Reading of the original paper

I checked [Dong and Ganesh, 2602.09338v2](https://arxiv.org/pdf/2602.09338v2), particularly Sections 6.1–6.3, pages 13–17, and Appendix C.

The relevant details are as follows.

* The adjacency is fixed-graph zero-out adjacency. The attribution graph remains unchanged when the designated user's gradients are zeroed.
* The neighborhood includes the example itself.
* Algorithm 4, line 4, constructs exclusions from the preceding realized batches \(B_j\).
* Algorithm 3 constructs them from the preliminary sampled sets \(S_j\).
* Theorem 6.1 analyzes the single-user renewal process in your question.
* Conjecture 6.2 asserts validity of that accountant for Algorithm 4.
* Their definition of a \(b\)-banded matrix permits \(C=I\) for \(b=2\).
* Appendix C discusses optional neighborhood-size restrictions. The conjecture imposes no such bound.

There is one important quantifier distinction. Theorem 6.1 describes a common upper bound on the number of examples per user. Conjecture 6.2 fixes a particular user with at most \(k_u\) examples.

Your construction satisfies both interpretations for \(k\geq2\). For \(k=1\) it satisfies the literal conjecture. Under an additional global restriction that every user has at most one example, cross-example blocking is impossible. That globally restricted \(k=1\) statement remains true.

### 2. Exact likelihood ratios

Your complete-neighborhood construction is valid. Assign every pair of examples its own shared user, and give the designated user \(u\) its \(k\) examples. Use unit scalar gradients for those examples and zero gradients for the others. The two neighboring outputs are exactly the Gaussian mixture and the pure Gaussian law.

Let
\[
 q=(1-p)^k,\qquad s=(1-p)^M,\qquad r=qs,
\]
and abbreviate \(g_i=g(Z_i)\), using your binomial Gaussian likelihood ratio.

A useful common formula for the two mechanisms is
\[
 L(r)=(g_1-r)g_3+r[(g_2-r)+rg_3].
\]
To see this, condition on whether the entire first preliminary batch is empty. A nonempty first batch blocks step two and leaves step three available. An empty first batch permits step two, whose emptiness determines availability at step three.

The claimed likelihood ratio is \(L(q)\), and the true one is \(L(qs)\). Subtraction gives exactly
\[
 L_T-L_C=
 q(1-s)[\kappa g_3-g_2+1-\kappa],
 \qquad \kappa=1-q(1+s).
\]

All coefficients and both mixture laws in your question are correct.

There is a useful simplification of the graph. For \(k\geq2\), the pairwise-user construction ensures a global contribution bound of \(k\). Its potentially large number of attributed users per example is permitted by the paper.

For the triangle example I independently enumerated all 512 sampling outcomes and recovered
\[
 \mathbb E L_T^2=\frac{541231}{65536},\qquad
 \mathbb E L_C^2=\frac{33143}{4096}.
\]

### 3. Verification of your high-moment proof

The tangent inequality is correct. The only step requiring additional justification is the relative asymptotic estimate for the upper moment.

The claimed mixture has a unique maximum-norm shift
\[
 v=(k,0,k)
\]
of mass \(w=p^{2k}\), in the unwhitened coordinates. Every other support vector \(u\) satisfies
\[
 \langle v,u\rangle\leq 2k^2-k.
\]
In fact the inner product of any two support vectors is at most \(2k^2-k\) whenever at least one differs from \(v\).

Expanding \(L_C^j\) into \(j\) independent mixture labels gives
\[
 \mathbb E L_C^j g_3
 \geq p^{2kj+k}e^{k^2j^2/\sigma^2}
\]
by retaining the all-\(v\) term and the \(k\)-shift component of \(g_3\).

For the other direction, suppose \(d\) of the \(j\) labels differ from \(v\). Relative to the all-\(v\) term, the pairwise exponent loses at least
\[
 \frac{k}{\sigma^2}\frac{d(j-1)}2.
\]
The extra shift from \(g_2\) recovers at most \(k^2d/\sigma^2\). Summing over the positions and values of those \(d\) labels bounds the relative contribution by
\[
 \sum_{d=1}^j\binom jd
 \left[
 \frac{1-w}{w}
 \exp\left(
 \frac{k^2-k(j-1)/2}{\sigma^2}
 \right)
 \right]^d=o(1).
\]
Therefore
\[
 \mathbb E L_C^j g_2
 \leq(1+o(1))p^{2kj}
 e^{k^2j(j-1)/\sigma^2}.
\]
This proves your moment estimate for every fixed \(p,\sigma,k,M\).

Once \(\kappa>0\), the resulting lower bound on the moment difference tends to infinity. The part of the call-price representation below one changes by at most \(j\), since
\[
 1-t\leq H(t)\leq1\qquad(0<t<1).
\]
Hence some threshold strictly above one violates the asserted comparison.

### 4. Stronger direct proof for every sufficiently large threshold

The maximum-norm mixture component gives a shorter proof and a stronger quantifier.

Whiten the shifts, writing
\[
 v=(k,0,k)/\sigma,\qquad d=\|v\|.
\]
Let \(A_t=\{L_C>t\}\). The tangent inequality for the positive part gives
\[
 H_T(t)-H_C(t)
 \geq q(1-s)
 \left[
 \kappa\mathbb E(g_3\mathbf1_{A_t})
 -\mathbb E(g_2\mathbf1_{A_t})
 +(1-\kappa)Q(A_t)
 \right].
\]

Let
\[
 u_t=\frac{\log(t/w)+d^2/2}{d}.
\]
The maximum-norm component alone gives
\[
 \mathbb E(g_3\mathbf1_{A_t})
 \geq p^k\overline\Phi\left(
 u_t-\frac{k^2}{\sigma^2d}
 \right).
\]

Choose a fixed \(0<\eta<1\) satisfying
\[
 -\log(1-\eta)<k^2/\sigma^2.
\]
If \(L_C>t\), either its maximum-norm term exceeds \((1-\eta)t\), or one of its finitely many other terms exceeds a fixed positive multiple of \(t\).

Under every component of the \(g_2\) tilt, the maximum-norm term has exactly its original Gaussian distribution because its shift is orthogonal to \(v\). Thus
\[
 \mathbb E(g_2\mathbf1_{A_t})
 \leq
 \overline\Phi\left(u_t+\frac{\log(1-\eta)}d\right)
 +o\left(
 \overline\Phi\left(u_t-\frac{k^2}{\sigma^2d}\right)
 \right).
\]
The error estimate follows because all remaining Gaussian shifts have strictly smaller norm. Their lognormal tails have a strictly larger quadratic decay coefficient in \(\log t\).

The ratio of the two displayed Gaussian tails tends to zero. Consequently,
\[
 \boxed{
 H_T(t)>H_C(t)\quad\text{for all sufficiently large }t.
 }
\]

This proves the two-sided failure directly as well. Both mixtures put positive mass on the zero shift, so the two reverse-direction hockey-stick divergences eventually vanish identically. The remove direction then determines the two-sided guarantee.

This argument is independent of the Ehrhard result.

### 5. Relevance at small \(p\)

The universal quantifier needs a quantitative qualification.

The condition \(\kappa>0\) is equivalent to
\[
 (1-p)^M<\frac{1-q}{q}.
\]
For fixed \(k\) and small \(p\), the required number of external examples is of order
\[
 \frac{\log(1/(kp))}{p}.
\]

I independently evaluated the \(k=1\) profiles using two Gaussian quadrature constructions with different integrated directions. Both use analytic Gaussian tails after conditioning. The following are numerical estimates.

| \(p\) | \(\sigma\) | \(M\) | \(\varepsilon\) | Claimed \(\delta\) | True \(\delta\) | Ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 0.9 | 1 | 1 | 1 | 0.223904 | 0.234462 | 1.0472 |
| 0.1 | 1 | 100 | 1 | \(6.02\,10^{-4}\) | \(5.14\,10^{-4}\) | 0.855 |
| 0.1 | 1 | 100 | 3 | \(6.61\,10^{-8}\) | \(6.81\,10^{-8}\) | 1.031 |
| 0.1 | 1 | 100 | 5 | \(3.01\,10^{-12}\) | \(3.18\,10^{-12}\) | 1.058 |
| 0.01 | 1 | 2000 | 10 | \(3.52734\,10^{-43}\) | \(3.53032\,10^{-43}\) | 1.00085 |
| 0.01 | 0.5 | 2000 | 18 | \(2.88144\,10^{-21}\) | \(2.88147\,10^{-21}\) | 1.00001 |

At \(p=0.01,\sigma=1\), the last few decimal places of the ratio at \(\varepsilon=10\) were stable across both quadrature constructions. The values near the crossover are more sensitive to quadrature resolution.

There is also a simple analytical explanation for the weak effect at small \(p\). At large noise,
\[
 \operatorname{TV}(P,Q)
 =\frac{\|\mathbb E X\|}{\sigma\sqrt{2\pi}}
 +O(\sigma^{-2}),
\]
where \(X\) is the unwhitened random shift. For these two mixtures the mean vectors are
\[
 kp(1,q,1-q+q^2),\qquad
 kp(1,qs,1-qs+q^2s^2).
\]
As \(s\to0\), the true mean has larger norm precisely when
\[
 q^3-2q^2+4q-2<0.
\]
The root in \((0,1)\) is approximately \(0.639\).

Thus a small per-example sampling rate can still yield a sizeable violation when \(kp\) is large enough. This is especially relevant to users with many examples. For fixed small \(k\) and very small \(p\), the three-step construction establishes a mathematical failure whose visible numerical effect can occur entirely outside useful privacy budgets.

A further exact consequence is the synchronization limit. For a fixed number of steps, the probability that any eligible preliminary batch is empty is at most \(n(1-p)^{k+M}\). The participation process therefore converges in total variation to participation opportunities on steps \(1,1+b,1+2b,\ldots\), with independent binomial counts on those opportunities. This describes a concrete worst-case loss of amplification from participation-based blocking.

### 6. Prior art

The closest result is the original [Theorem 6.1 and Conjecture 6.2](https://arxiv.org/pdf/2602.09338v2). The authors already identify the failure of coordinatewise coupling in the discussion preceding the conjecture. They leave the actual privacy-profile question open.

I found no published counterexample to the conjecture and no previous universal-in-\(p,\sigma,k\) result.

The distinction between Algorithm 3 and Algorithm 4 remains essential. This counterexample concerns Algorithm 4 and leaves the proven Algorithm 3 privacy bound intact.

---

## IV. Exact vector-versus-scalar sensitivity constants

**Verdict. Both formulas are correct. There is important prior art that substantially changes the novelty assessment.**

**Paper value. Solid as an elementary proof and DP application. Easy consequence of an existing theorem if presented solely as a numerical constant.**

### 1. Definitions and lower bound

For real matrices let
\[
 K_m(k)=
 \sup_{C\ne0}
 \frac{\displaystyle\max_{\|g_i\|\leq1}\|CG\|_F^2}
 {\displaystyle\max_{u\in\{\pm1\}^k}\|Cu\|_2^2}.
\]
Equivalently, with \(X=C^\top C\),
\[
 K_m(k)=
 \sup_{X\succeq0,\ X\ne0}
 \frac{\displaystyle\max_{\substack{Y\succeq0\\
 \operatorname{diag}Y=1\\\operatorname{rank}Y\leq m}}
 \langle X,Y\rangle}
 {\displaystyle\max_{u\in\{\pm1\}^k}u^\top Xu}.
\]
The replacement of row norms at most one by unit row norms follows from separate convexity.

For \(k\geq2\), take the rows of \(G\) to be
\[
 g_j=(\cos(\pi j/k),\sin(\pi j/k)),
 \qquad j=0,\ldots,k-1,
\]
and take \(C=G^\top\). Then
\[
 G^\top G=(k/2)I_2,\qquad
 \|CG\|_F^2=k^2/2.
\]
The maximizing sign pattern is obtained by projection onto a line and folding the vectors into one semicircle. The resulting geometric sum has length
\[
 \csc\left(\frac{\pi}{2k}\right).
\]
This proves the lower bound.

For \(k=1\), the constant is separately \(1\). The formula begins at \(k=2\).

### 2. Independent verification of the elementary upper bound

The proof in the notes is correct. The trigonometric lemma deserves a fuller proof.

After sorting and sign changes, let the angles be
\[
 0\leq\theta_1\leq\cdots\leq\theta_k<\pi,\qquad
 \theta_{k+1}=\theta_1+\pi,
\]
and put
\[
 x_j=(\theta_{j+1}-\theta_j)/2,\qquad
 e_j=g_{j+1}-g_j.
\]
Thus \(\sum_jx_j=\pi/2\), \(g_{k+1}=-g_1\).

Take the cut signs \(u_j\) positive on the first \(j\) coordinates and negative thereafter. Telescoping gives
\[
 G^\top a=-\tfrac12\sum_j\langle u_j,a\rangle e_j.
\]

Let \(t_j=\tan x_j\) and \(T_0=\sum_jt_j\). The matrix identity underlying the weighted Cauchy-Schwarz step is
\[
 \sum_j\frac{e_je_j^\top}{t_j}
 =
 2\left(\sum_j\sin x_j\cos x_j\right)I_2.
\]
The trace is immediate. The traceless entries telescope using the differences of \(\sin(2\theta_j)\) and \(\cos(2\theta_j)\).

It follows that
\[
 \|G^\top a\|^2
 \leq
 \frac12
 \left(\sum_j\tan x_j\right)
 \left(\sum_j\sin x_j\cos x_j\right)
 \sum_j\frac{t_j}{T_0}\langle u_j,a\rangle^2.
\]

We need the sharp inequality
\[
 \left(\sum_j\tan x_j\right)
 \left(\sum_j\sin x_j\cos x_j\right)
 \leq k^2\sin^2\left(\frac{\pi}{2k}\right).
\]

Fix two angles \(x,y\), put \(s=x+y\), \(v=\cos(x-y)\), and let \(A,B\) denote the two sums over the other angles. The objective becomes
\[
 \left(A+\frac{2\sin s}{\cos s+v}\right)
 (B+\sin s\,v).
\]
After expansion, its variable part is
\[
 A\sin s\,v+
 \frac{2\sin s(B-\sin s\cos s)}{\cos s+v}.
\]
Since the remaining angles sum to \(\pi/2-s\),
\[
 B\geq\sin s\cos s.
\]
This follows by repeated use of
\[
 \sin u\cos u+\sin v\cos v
 \geq\sin(u+v)\cos(u+v)
\]
on the relevant interval.

The objective is convex in \(v\). Its maximum occurs at an endpoint, corresponding to equalizing the selected pair or setting one angle to zero.

Choose a maximizer with the fewest positive angles. Any unequal positive pair could then be moved to an endpoint, contradicting maximality or the choice of support. Hence all positive angles are equal.

If there are \(l\geq2\) positive angles, the value is
\[
 l^2\sin^2(\pi/(2l)),
\]
increasing in \(l\). At the degenerate corner the limiting value is \(2\). Zero gaps are handled by deleting repeated directions or by continuity.

Applying the inequality to every row of \(C\) proves
\[
 \boxed{K_2(k)=\frac{k^2}{2}\sin^2\frac{\pi}{2k}.}
\]

### 3. Arbitrary model dimension for \(k\leq5\)

The unrestricted SDP maximum is attained at an extreme correlation matrix.

Suppose \(Y=GG^\top\) is extreme of rank \(r\), with rows \(g_i\) spanning \(\mathbb R^r\). If
\[
 r(r+1)/2>k,
\]
there exists a nonzero symmetric \(r\times r\) matrix \(D\) satisfying
\[
 g_i^\top Dg_i=0\qquad\text{for every }i.
\]
For sufficiently small \(\eta>0\),
\[
 G(I+\eta D)G^\top,\qquad
 G(I-\eta D)G^\top
\]
are distinct correlation matrices with midpoint \(Y\), contradicting extremality.

Thus \(r\leq2\) for \(k\leq5\). This proves
\[
 \boxed{K_m(k)=K_2(k)\qquad(m\geq2,\ 2\leq k\leq5).}
\]

The resulting exact squared constants are
\[
 K(3)=9/8,\qquad
 K(4)=4-2\sqrt2,\qquad
 K(5)=\frac{25(3-\sqrt5)}{16}.
\]
The corresponding noise multipliers are approximately \(1.06066\), \(1.08239\), and \(1.09333\).

If the strategy must be square, invertible, and lower triangular, the same supremum follows by approximating the extremal Gram matrix \(X\) with \(X+\eta I\) and taking a reverse Cholesky factor. Attainment by the original rank-two construction then requires separate consideration.

### 4. The decisive prior-art finding

I found an exact geometric result from September 2026.

Vladimir Božin and Petar Melentijević, [*Reverse Heinz type inequality, Mather beta function and coefficient estimates*, Theorem 1](https://arxiv.org/pdf/2609.07864), prove that for cyclically ordered unit complex numbers \(\xi_j\) and arbitrary unit complex numbers \(\zeta_j\), with \(n\geq4\),
\[
 \left|\sum_j(\xi_{j+1}-\xi_j)\zeta_j\right|^2+
 \left|\sum_j(\xi_{j+1}-\xi_j)\overline{\zeta_j}\right|^2
 \leq4n^2\sin^2(\pi/n).
\]

This theorem directly implies your planar upper bound. The reduction is short.

Normalize \(C\) so that \(\max_u\|Cu\|=1\). Using the earlier cut signs, set \(h_j=Cu_j\). Then
\[
 CG=-\frac12\sum_{j=1}^k h_je_j^\top,
 \qquad \|h_j\|\leq1.
\]
Project the \(h_j\)'s onto the column space of \(CG\), which has dimension at most two. This preserves the displayed sum and does not increase any norm.

Identify that plane with \(\mathbb C\). Double the sequence by setting
\[
 g_{j+k}=-g_j,\qquad h_{j+k}=-h_j.
\]
The \(2k\) points \(g_j\) are cyclically ordered. The theorem extends from unit \(\zeta_j\) to the closed unit disk by separate convexity.

For planar vectors represented as complex numbers,
\[
 \left|\sum_j e_jh_j\right|^2+
 \left|\sum_j e_j\overline{h_j}\right|^2
 =2\left\|\sum_j h_je_j^\top\right\|_F^2.
\]
After doubling, the left side of their theorem is consequently \(32\|CG\|_F^2\). Their right side is
\[
 16k^2\sin^2(\pi/(2k)).
\]
Division gives your exact upper bound.

I also verified the factor \(32\) numerically on random planar instances and the regular extremizers for \(2\leq k\leq10\).

**This is a direct prior result for the essential inequality.** The earlier paper uses elliptic billiards and the Mather beta function. Your weighted Cauchy-Schwarz and smoothing argument supplies an elementary proof of the centrally symmetric case needed here.

### 5. Other prior art

There are several distinct constants in this literature.

* [Gupta, Mal, Misra and Ray, 2607.08441v2, Theorem 2.24](https://arxiv.org/pdf/2607.08441) establish the exact real positive Grothendieck constant in dimension three, \(9/8\). Their December 18 revision explicitly describes the cases \(n\geq4\) as apparently open. Their Corollary 2.13 gives the relevant rank restriction.
* [Laurent and Poljak, 1995, Proposition 4.2](https://pure.uvt.nl/ws/files/1216891/Positive.pdf) and [Galli and Letchford, 2010, Table 2](https://www.lancaster.ac.uk/people/letchfoa/articles/2010-bipartite-subgraph.pdf) contain the earlier three-vertex result in the weighted Max-Cut setting. Galli and Letchford's values for larger graphs concern a restricted cone of objective matrices.
* [Li and Tam, 1994](https://doi.org/10.1137/S0895479892240683) give the classical extreme-correlation-matrix characterization used by the rank argument.
* [Briët, de Oliveira Filho and Vallentin, Theorem 2](https://arxiv.org/abs/0910.5765), and the explicit rank-sensitive rounding statement in [Frostig and Wang, Lemma 3.1](https://arxiv.org/abs/1408.2270), yield the rank-dependent upper bounds \(\pi^2/8\) and \(4/3\) for ranks two and three.
* [Friedland and Lim, Theorem 5.1 and Proposition 5.6](https://arxiv.org/abs/2003.07345) cover the positive semidefinite Grothendieck inequalities and their rank-dependent limits.
* The planar problem is equivalently the squared complexification constant of a real operator \(\ell_\infty^k\to\ell_2\). [Sabourova, Corollary 4 and Theorem 17](https://ltu.diva-portal.org/smash/get/diva2%3A999179/FULLTEXT01.pdf) give related real-versus-complex operator norm results, including the limiting constant \(\pi/(2\sqrt2)\) before squaring.
* [Gupta et al., 2305.13270v3, Theorem 6.7](https://arxiv.org/abs/2305.13270) gives the complex four-dimensional lower bound \(1.1658\). Its scalar field differs from the DP sensitivity problem.

The unrestricted \(K_m(k)\) once \(m\) is sufficiently large also has the exact Banach-space interpretation
\[
 K_\infty(k)=
 \sup_{C:\ell_\infty^k\to H}
 \frac{\pi_2(C)^2}{\|C\|^2},
\]
where \(\pi_2\) is the absolutely 2-summing norm. Restricting the number of vectors in its definition to \(m\) gives \(K_m(k)\).

I found no previous explicit identification of
\[
 K_G^{+,\mathbb R}(4)=4-2\sqrt2,\qquad
 K_G^{+,\mathbb R}(5)=25(3-\sqrt5)/16.
\]
Their derivation from Božin and Melentijević and the classical rank bound is now straightforward. The connection between these two literatures appears to have been missed even in the recent positive Grothendieck constant paper.

### 6. DP relevance and novelty

[Choquette-Choo et al., 2211.06530, Section 2 footnote 2, Theorem H.1 and Appendix H.2](https://arxiv.org/abs/2211.06530) explicitly raise the quantitative question and exhibit the squared ratio \(1.1\) for three participations.

The [correlated-noise tutorial, Question 5.9](https://arxiv.org/abs/2506.08201) asks a broader question concerning the tradeoff between restrictions on the strategy matrix and attainable utility.

Your result answers the sensitivity question exactly for at most five participations in arbitrary real model dimension. It does not settle the full workload-dependent optimization question.

The main limitation for language-model training is that the dimension-two formula for arbitrary \(k\) has restricted direct applicability. The exact unrestricted-dimensional cases \(k=3,4,5\) are the practically relevant part. Strategies with entrywise nonnegative \(C^\top C\) already have sensitivity ratio one.

The elementary proof and the identification of two finite-dimensional positive Grothendieck constants retain independent mathematical interest. The claim that the underlying sharp planar inequality is new would conflict with Theorem 1 of Božin and Melentijević.

---

## Ranking for a paper on user-level or group-level private language-model training

| Rank | Result | Mathematical value | Relevance to private training |
|---:|---|---|---|
| 1 | **I. Same-rate comparison for general sampling laws** | Solid | Very high. Real-order accounting, arbitrary independent likelihood factors, repeated participation, and correlated Gaussian noise. |
| 2 | **II. Strict separation for all Gaussian allocation counts** | Deep with the extension proved above | High. Resolves a published open question and determines the entire add-direction ordering. |
| 3 | **III. Universal counterexample to Conjecture 6.2** | Solid | Very high for multi-attribution privacy. The small-rate practical significance depends on the contribution count and graph structure. |
| 4 | **IV. Exact sensitivity constants** | Solid elementary proof, routine consequence of recent geometric prior art | Medium. Sharp unrestricted-dimensional results for three through five participations. |

The strongest coherent paper is **I and II together**. They establish two complementary exact statements about the same sampling mechanisms. Matched Poisson accounting controls a substantial class of convex privacy functionals at every finite parameter, while the true hockey-stick ordering reverses throughout the entire threshold interval \((0,1]\). The general \(k\)-allocation boundary argument makes the separation considerably stronger than the original balls-in-bins observation.