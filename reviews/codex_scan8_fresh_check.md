# codex review (recent papers and the classical Gaussian calibration check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan8_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan8.md`; its claim names differ from the theorem names of the final document `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| F1. The local multiplier fails for every \(\alpha>2\), in every \(d\ge2\) | FULLY PROVED | NOT FOUND | [2602.04895v2, Theorems 5.2 and 5.3](https://arxiv.org/html/2602.04895v2), 27 Nov 2026 | Medium |
| F1. The local multiplier holds globally for \(1<\alpha\le2\) | FULLY PROVED | NOT FOUND | [2602.04895v2, Appendix E](https://arxiv.org/html/2602.04895v2), 27 Nov 2026 | Medium |
| F1. The two large-order limits | FULLY PROVED | PARTLY KNOWN | [2602.04895v2, Proposition 4.3](https://arxiv.org/html/2602.04895v2), 27 Nov 2026 | Medium |
| F1. The general Fisher-information criterion can always recover linear dependence on Fisher information | FALSE | NOT FOUND | [2602.04895v2, Appendix C.4](https://arxiv.org/html/2602.04895v2), 27 Nov 2026 | Medium |
| F1. The Gaussian Gram mechanism admits a global \(O(d^{-1})\) bound for each fixed order | FULLY PROVED | NOT FOUND | [2602.04895v2, Theorem 5.3](https://arxiv.org/html/2602.04895v2), 27 Nov 2026 | Medium |
| F2. Validity for fixed \(\delta\) is an interval in \(\varepsilon\) | FULLY PROVED | FOLLOWS EASILY | [Balle and Wang, Theorem 8](https://arxiv.org/pdf/1805.06530), 7 Jun 2018 | High |
| F2. The exact uniform threshold is \(3.78686019316\ldots\) | FULLY PROVED | PARTLY KNOWN | [Zhao et al., Remark 2](https://arxiv.org/pdf/1911.12060), 7 Dec 2019. [Vinterbo, Section 4](https://arxiv.org/pdf/2012.10523), 21 Jan 2021 | Medium to high |
| F2. At \(\delta=10^{-5}\), 8 succeeds and 10 fails | FULLY PROVED | FOLLOWS EASILY | [Zhao et al., Remark 2](https://arxiv.org/pdf/1911.12060), 7 Dec 2019 | High |
| F2. The constant \(1.0101\) suffices for \(\varepsilon\le1\) | FULLY PROVED | NOT FOUND | [Vinterbo, Theorem 5](https://arxiv.org/pdf/2012.10523), 21 Jan 2021 | Medium |
| F3. The printed per-token privacy inequality, with positive scores giving budgets 5 and 4 | FALSE | NOT FOUND | [PeCL, published Appendix G](https://aclanthology.org/2026.emnlp-main.39.pdf), Oct 2026 | Low to medium |
| F3. The two Gaussian laws with budgets 10 and 9 require \(\delta>0.9998\) | FULLY PROVED | FOLLOWS EASILY | [Normal Distributions Indistinguishability Spectrum, Theorem 1](https://arxiv.org/pdf/2309.01243), 18 May 2026 | Medium |
| F3. The note's particular origin-centered event proves \(\delta\ge0.9998\) at level 10 | FALSE | FOLLOWS EASILY | [Normal Distributions Indistinguishability Spectrum, Theorem 1](https://arxiv.org/pdf/2309.01243), 18 May 2026 | High |
| F3. Exact privacy curve for two isotropic Gaussians with different scales | FULLY PROVED | FOLLOWS EASILY | [Normal Distributions Indistinguishability Spectrum, Theorem 1](https://arxiv.org/pdf/2309.01243), 18 May 2026 | High |
| F3. One common noise scale calibrated to the smallest budget, using sensitivity \(2C\) | FULLY PROVED | KNOWN | [Balle and Wang, Theorem 8](https://arxiv.org/pdf/1805.06530), 7 Jun 2018 | High |

## 1. F1. Privacy amplification under unlimited synthetic release

### 1.1 What the paper asks

I read the [version history](https://arxiv.org/abs/2602.04895) and the [latest manuscript](https://arxiv.org/html/2602.04895v2). Version 2 is dated 27 November 2026. Its comment identifies NeurIPS 2026.

The precise question in Section 7 asks:

> whether this criterion can be improved to recover the local rates globally.

The surrounding discussion matters.

* Proposition 3.2 gives a general comparison criterion involving Fisher information and a higher-order Rényi divergence envelope.
* Theorem 5.1 provides the Fisher information bound for the Gaussian Gram family.
* Theorem 5.2 gives the local multiplier.
* Theorem 5.3 gives a global bound with square-root dependence.
* The paragraph following Theorem 5.3 explicitly discusses the possibility of an \(O(d^{-1})\) rate.
* Appendix C.4 discusses recovering dependence on \(I\) in place of dependence on \(\sqrt I\).

The note answers one precise interpretation of the question. It asks whether the **exact local multiplier** holds globally.

The printed question is broader. In particular, failure of that multiplier at order 4 does not rule out a global \(O(d^{-1})\) bound at order 4.

I obtain three separate conclusions.

1. The exact multiplier has an order threshold at 2.
2. The Gaussian Gram family admits a global \(O(d^{-1})\) bound at each fixed order.
3. The hypotheses of the general comparison criterion alone permit square-root dependence.

Theorems 5.1, 5.2 and 5.3 survive the counterexample.

### 1.2 Setting and notation

Let \(N\) be a standard Gaussian \(d\times k\) matrix. Define

\[
P_X=\mathcal L((X+N)^\top(X+N)).
\]

Write

\[
c=\frac{d-1}{2},\qquad
R=\max(\|V\|_F,\|W\|_F),\qquad
\Delta=\|V-W\|_F.
\]

The proposed multiplier is

\[
L(R)=\frac{R^2}{R^2+c}.
\]

The original Gaussian divergence is \(\alpha\Delta^2/2\).

For \(k=1\), write \(P_a\) for the law of \(\|ae_1+N\|\). Squaring is a measurable bijection on the nonnegative half-line. It preserves Rényi divergence.

The local multiplier question for parallel vectors becomes

\[
D_\alpha(P_a\Vert P_b)
\le
\frac{\alpha(a-b)^2}{2}
\frac{\max(a,b)^2}{\max(a,b)^2+c}.
\tag{1}
\]

Throughout this section, \(d\ge2\) and \(\alpha>1\).

### 1.3 Independent reconstruction of the example

For \(d=3\), the radial density is

\[
p_a(r)=\frac r a\{\phi(r-a)-\phi(r+a)\},
\qquad r>0,\quad a>0.
\]

Here \(\phi\) denotes the standard normal density.

My independent integral for \((\alpha,a,b)=(4,3,2)\) is

\[
D_4
=
2+\frac13\log\left(
\frac8{81}\int_0^\infty
r\phi(r-6)
\frac{(1-e^{-6r})^4}{(1-e^{-4r})^3}\,dr
\right).
\]

I obtained

\[
\boxed{
D_4=
1.82558398858444760652477057143099004615271365663640
}
\]

The proposed right-hand side is exactly \(1.8\).

The excess is

\[
0.02558398858444760652477057143099004615271365663640.
\]

The amplification factor is approximately \(0.9127919942922238\). The proposed factor is \(0.9\).

I checked this value by direct quadrature at 96 decimal digits and by an independent interval calculation at 100 decimal digits.

The interval calculation used \(u=e^{-2r}\) and

\[
\frac{(1-u^3)^4}{(1-u^2)^3}
=
\frac{(1-u)(1+u+u^2)^4}{(1+u)^3}.
\]

I expanded \(1/(1+u)^3\) in powers of \((1-u)/2\) through degree 224. Each required Gaussian integral reduces to a normal Mills ratio. I enclosed those ratios using the positive continued fraction and an interval for its final remainder.

The computed enclosure had width below \(10^{-58}\).

### 1.4 A short exact proof of the counterexample

**Theorem.** Let \(P_a\) have the density above. Then

\[
D_4(P_3\Vert P_2)>
2+\frac13\log\frac{16}{27}>
\frac95.
\]

**Proof.**

For fixed \(r>0\), the function

\[
g(x)=\log(1-e^{-2rx})
\]

is strictly concave on \(x>0\). Indeed,

\[
g''(x)=
-\frac{4r^2e^{2rx}}{(e^{2rx}-1)^2}<0.
\]

Since \(3=\frac34\cdot2+\frac14\cdot6\),

\[
4g(3)>3g(2)+g(6).
\]

Exponentiating gives

\[
\frac{(1-e^{-6r})^4}{(1-e^{-4r})^3}
>1-e^{-12r}.
\]

Completing the Gaussian square gives the pointwise inequality

\[
\frac{p_3(r)^4}{p_2(r)^3}
>
e^6\frac{16}{27}p_6(r).
\]

Integrate. The density \(p_6\) has mass one. Hence

\[
D_4(P_3\Vert P_2)>
2+\frac13\log(16/27).
\]

Finally,

\[
e^{3/5}>
1+\frac35+\frac12\left(\frac35\right)^2
=\frac{89}{50}>\frac{27}{16}.
\]

Thus \(\log(16/27)>-3/5\). This proves the result. \(\square\)

This proof avoids numerical integration and Gaussian tail estimates.

The strict violation is attained by the stated finite parameters.

### 1.5 Failure above order 2 in every dimension

**Theorem.** For every integer \(d\ge2\) and every real \(\alpha>2\), there exist finite \(a>b>0\) violating (1).

**Proof.**

Put \(c=(d-1)/2\). Let \(U\) be uniform on the unit sphere, and define

\[
J_d(t)=\mathbb E e^{tU_1}.
\]

For \(t\to\infty\),

\[
J_d(t)\sim K_d e^t t^{-c}
\tag{2}
\]

for a positive constant \(K_d\).

To verify this, the density of \(U_1\) is proportional to

\[
(1-u^2)^{c-1},\qquad -1<u<1.
\]

The contribution from \(u<0\), after multiplication by \(e^{-t}t^c\), tends to zero.

On \(u\in[0,1]\), substitute \(y=t(1-u)\). The resulting integrand is proportional to

\[
e^{-y}y^{c-1}(2-y/t)^{c-1}\mathbf1_{\{y\le t\}}.
\]

It is dominated by a constant times \(e^{-y}y^{c-1}\). Dominated convergence proves (2), including \(d=2\).

The radial density has the exact representation

\[
p_a(r)=p_0(r)e^{-a^2/2}J_d(ar).
\]

Substitution of (2), with the normalizing constants evaluated from the sphere density, gives

\[
p_a(r)\sim \phi(r-a)(r/a)^c
\]

whenever \(ar\to\infty\).

Fix \(x>0\). Set

\[
b=t,\qquad a=(1+x)t,\qquad m=(1+\alpha x)t.
\]

Write \(G=\alpha(\alpha-1)(a-b)^2/2\).

For every fixed real \(y\), set \(r=m+y\). Then

\[
e^{-G}p_a(r)^\alpha p_b(r)^{1-\alpha}
\longrightarrow
\phi(y)
\left(\frac{1+\alpha x}{(1+x)^\alpha}\right)^c.
\]

Extend the integrand by zero on \(y<-m\).

Fatou's lemma gives

\[
\liminf_{t\to\infty}
\left[D_\alpha(P_a\Vert P_b)
-\frac{\alpha(a-b)^2}{2}\right]
\ge
\frac{c}{\alpha-1}
\bigl[\log(1+\alpha x)-\alpha\log(1+x)\bigr].
\]

The difference between the original Gaussian divergence and the proposed bound converges to

\[
\frac{c\alpha x^2}{2(1+x)^2}.
\]

Consequently, the limiting lower bound on the excess in (1), divided by \(c\), is

\[
F_\alpha(x)=
\frac{\log(1+\alpha x)-\alpha\log(1+x)}{\alpha-1}
+\frac{\alpha x^2}{2(1+x)^2}.
\]

Taylor expansion at zero gives

\[
F_\alpha(x)
=
\frac{\alpha(\alpha-2)}3x^3+O(x^4).
\]

For \(\alpha>2\), choose a sufficiently small fixed positive \(x\). Then \(F_\alpha(x)>0\).

The positive lower limit implies strict violation for all sufficiently large finite \(t\). \(\square\)

The note's expansion identifies the correct threshold. Fatou's lemma supplies the missing control of the integral. A two-sided asymptotic expansion is unnecessary.

### 1.6 The order range \(1<\alpha\le2\)

**Verdict: FULLY PROVED.**

I obtain the conjectured inequality. The proof uses interpolation of norms of test functions. The auxiliary estimate comes from the rotational symmetry used in Appendix E of the paper.

I give the one-column proof first.

#### Lemma 1. An interpolated score estimate

Let \(x>0\), \(Z\sim N(0,1)\), and \(T\sim\chi^2_{d-1}\) independently. Set

\[
Y=(x+Z)^2+T.
\]

For every bounded measurable \(f\),

\[
\mathbb E[f(Y)(T-2c)]
=
2cx^{-1}\mathbb E[f(Y)Z].
\tag{3}
\]

**Proof.**

Let \(N\) be the full standard Gaussian vector. Rotate the coordinates \(1,j\), where \(j>1\), in \(xe_1+N\).

The rotation preserves \(Y\). Differentiate the corresponding Gaussian change of variables at angle zero, with the test function \(f(Y)N_j\). This gives

\[
x\mathbb E[f(Y)(N_j^2-1)]
=\mathbb E[f(Y)Z].
\]

All differentiated densities are dominated locally by an integrable Gaussian times a polynomial and an exponential of a linear function.

Sum over \(j=2,\ldots,d\). \(\square\)

For \(v\ge0\), the random variable

\[
S_t=(v-ct/x)Z+\frac t2(T-2c)
\]

therefore has the same expectation as \(vZ\) against every bounded function of \(Y\).

For \(0\le t<1\),

\[
\log\mathbb E e^{S_t}
=\frac12(v-ct/x)^2+c[-\log(1-t)-t].
\]

Call its minimum \(J_x(v)\).

The unique minimizing \(t\) satisfies

\[
v=\frac{ct}{x}+\frac{xt}{1-t}.
\tag{4}
\]

Differentiating the minimum with respect to \(v\) gives

\[
J_x'(v)=v-\frac{ct}{x}.
\]

From (4),

\[
\frac{t}{x}
=\frac{v}{c+x^2/(1-t)}
\ge \frac{v}{c+x^2+xv}.
\]

Thus

\[
J_x(v)\le
\frac{v^2}{2}
-c\int_0^v\frac{w}{c+x^2+xw}\,dw.
\tag{5}
\]

For \(v\le0\), choose \(t=vx/(x^2+c)\le0\).

The elementary inequality

\[
-\log(1-t)-t\le t^2/2
\quad(t\le0)
\]

gives the bound

\[
J_x(v)\le\frac{v^2}{2}\frac{x^2}{x^2+c}.
\tag{6}
\]

Here \(J_x(v)\) for negative \(v\) denotes the infimum over all admissible \(t<1\).

#### Lemma 2. Norm interpolation

Let \(a,b\ge0\), \(a\ne b\), and put

\[
q=\frac{\alpha}{\alpha-1},\qquad
u_0=\frac1q,\qquad
m=\alpha a-(\alpha-1)b.
\]

For \(u_0\le u\le1\), define

\[
x(u)=m-\frac{(\alpha-1)(a-b)}u.
\]

Then \(x(u_0)=b\), \(x(1)=a\), and

\[
v(u)=ux'(u)=m-x(u).
\]

For a bounded positive measurable function \(f\), bounded away from zero, let

\[
F(u)=u\log \mathbb E_{P_{x(u)}} f^{1/u}.
\]

Here \(f\) may be viewed as a function of the squared radius.

Let \(\nu_u\) be the probability measure obtained by tilting the underlying Gaussian law by \(f^{1/u}\).

Differentiation gives

\[
F'(u)
=
\mathbb E_{\nu_u}[v(u)Z]
-
D_{\rm KL}(\nu_u\Vert\gamma),
\]

where \(\gamma\) is the underlying standard Gaussian law.

Equation (3) permits replacing \(vZ\) by \(S_t\).

The entropy inequality

\[
\mathbb E_\nu S-D_{\rm KL}(\nu\Vert\gamma)
\le\log\mathbb E_\gamma e^S
\]

follows directly from nonnegativity of relative entropy against the exponentially tilted measure.

Therefore,

\[
F'(u)\le J_{x(u)}(v(u)).
\]

Integrate from \(u_0\) to 1. Take the supremum over test functions using \(L^p\) duality. This yields

\[
D_\alpha(P_a\Vert P_b)
\le
q\int_{u_0}^1J_{x(u)}(v(u))\,du.
\tag{7}
\]

Bounded positive test functions suffice by truncation and monotone convergence. Endpoint values with \(x=0\) follow by integrating over the interior and taking limits. \(\square\)

#### Theorem. The local multiplier holds through order 2

For \(1<\alpha\le2\), inequality (1) holds.

**Proof for \(a>b\).**

Write \(h=a-b>0\).

Under the change of variables \(x=x(u)\),

\[
v^2du=(\alpha-1)h\,dx.
\]

Combining (5) and (7), with \(w=sv\), gives

\[
\frac{D_\alpha(P_a\Vert P_b)}{\alpha h^2/2}
\le
1-c\,\mathbb E
\frac1{c+X^2+SX(m-X)}.
\tag{8}
\]

Here \(X\) is uniform on \([b,a]\). The independent variable \(S\) has density \(2s\) on \([0,1]\).

By Jensen's inequality,

\[
\frac{D_\alpha}{\alpha h^2/2}
\le\frac{B}{c+B},
\]

where

\[
B=\frac13\mathbb E X^2+\frac23m\mathbb E X.
\]

Since \(m=a+(\alpha-1)h\), \(B\) increases with \(\alpha\).

At \(\alpha=2\),

\[
\begin{aligned}
B
&=\frac13(a^2-ah+h^2/3)
+\frac23(a+h)(a-h/2)\\
&=a^2-\frac29h^2.
\end{aligned}
\]

Hence \(B<a^2\). This proves (1), with strict inequality.

**Proof for \(a<b\).**

Use (6) in (7). Since \(x(u)\le b\),

\[
J_{x(u)}(v(u))
\le\frac{v(u)^2}{2}\frac{b^2}{b^2+c}.
\]

The identity

\[
q\int_{u_0}^1v(u)^2du=\alpha(a-b)^2
\]

completes the proof.

This direction actually holds for every \(\alpha>1\). \(\square\)

**Attainment.** For \(a\ne b\), the inequality is strict in the proved order range. The value 2 is included in the set of orders with a universal guarantee. Every larger order has an attained finite counterexample.

### 1.7 Extension to Gaussian Gram matrices

I checked whether the preceding argument depended essentially on \(k=1\). It admits the following extension.

**Theorem.** Let \(d\ge2\), \(k\ge1\), and \(V,W\in\mathbb R^{d\times k}\). For \(1<\alpha\le2\),

\[
D_\alpha(P_V\Vert P_W)
\le
\frac{\alpha\Delta^2}{2}\frac{R^2}{R^2+c}.
\tag{9}
\]

For every \(\alpha>1\),

\[
D_\alpha(P_V\Vert P_W)
\le
\frac{\alpha\Delta^2}{2}
\frac{R^2+\frac23(\alpha-\frac12)R\Delta}
{c+R^2+\frac23(\alpha-\frac12)R\Delta}.
\tag{10}
\]

For fixed \(R,\Delta,\alpha\), equation (10) is \(O(d^{-1})\).

**Proof.**

The Gram law is unchanged by left orthogonal transformations of its parameter.

Choose an orthogonal transformation of \(W\) minimizing its distance from \(V\). Such a transformation exists by compactness.

Use this transformed \(W\) throughout the proof. The new distance is at most the original distance. Both stated right-hand sides increase with distance.

If the new distance is zero, the laws coincide.

Otherwise put

\[
H=(V-W)/\Delta,\qquad X=V-s\Delta H,\qquad 0\le s\le1.
\]

The first-order condition for the minimizing rotation implies

\[
\langle H,AX\rangle_F=0
\]

for every skew-symmetric matrix \(A\).

Let \(A_{ij}=E_{ij}-E_{ji}\), \(i<j\). Define a linear map \(T_X\) whose columns are the vectorizations of \(A_{ij}X\).

Set

\[
B_X=\frac12(T_XT_H^\top+T_HT_X^\top).
\]

Regard the standard Gaussian matrix \(N\) as a vector.

For every bounded function \(f\) of \((X+N)^\top(X+N)\), rotation and differentiation give

\[
\mathbb E f
\left(N^\top B_XN-\operatorname{tr}B_X\right)
=(d-1)\mathbb E f\langle H,N\rangle.
\tag{11}
\]

Indeed, for each \(A=A_{ij}\), the differentiated identity is

\[
\mathbb E f\bigl[
\langle AH,N\rangle\langle AX,N\rangle
-\langle AH,AX\rangle
\bigr]
=
\mathbb E f\langle AH,AN\rangle.
\]

Sum over \(i<j\) and use \(\sum A_{ij}^\top A_{ij}=(d-1)I\).

Write

\[
g=\langle X,H\rangle,\qquad
r^2=\|X\|_F^2-g^2,\qquad
M=g^2+r^2/2,\qquad
\mu=(\|X\|_F+g)/2.
\]

We need three linear algebra bounds:

\[
B_XH=0,\qquad
\lambda_{\max}(B_X)\le\mu,\qquad
\operatorname{tr}(B_X^2)\le(d-1)M.
\tag{12}
\]

The first follows from the rotation condition and skew-symmetry.

For the second, let \(Z\) have Frobenius norm one. Then

\[
\langle Z,B_XZ\rangle=\langle X,T_ZT_Z^\top H\rangle.
\]

The matrix \(T_ZT_Z^\top\) is a positive contraction. This follows from

\[
\sum_{i<j}\langle U,A_{ij}Z\rangle^2
\le\|U\|_F^2\|Z\|_F^2,
\]

which follows by applying the triangle inequality and the exterior-product identity column by column.

For every positive contraction \(K\),

\[
\langle X,KH\rangle
=\frac12\langle X,H\rangle+
\frac12\langle X,(2K-I)H\rangle
\le\frac{g+\|X\|_F}{2}.
\]

For the third bound, expansion of the entries of \(T_X,T_H\), using symmetry of \(XH^\top\), gives

\[
2\operatorname{tr}(B_X^2)
=(d-2)(\|X^\top H\|_F^2+\|XH^\top\|_F^2)
+\|X\|_F^2+g^2.
\]

The required estimate follows from

\[
\|X^\top H\|_F^2+\|XH^\top\|_F^2
\le\|X\|_F^2+g^2.
\]

A direct proof of this last inequality uses the two commuting swaps of the row and column factors of \(X\otimes H\). The quadratic form of \((I-S_{\rm row})(I-S_{\rm col})\) is nonnegative. Expanding it gives the displayed inequality.

Now interpolate exactly as in Lemma 2 along the matrix segment. The scalar \(v\) is positive and equals \((\alpha-1+s)\Delta\).

By (11), the score \(v\langle H,N\rangle\) can be replaced inside the tilted expectation by

\[
(v-ct)\langle H,N\rangle
+\frac t2(N^\top B_XN-\operatorname{tr}B_X).
\]

The first identity in (12) makes the linear Gaussian coordinate independent of the quadratic form.

For \(t\ge0\) with \(\mu t<1\), diagonalize \(B_X\). Its logarithmic moment generating function is bounded by

\[
\frac{(v-ct)^2}{2}
+cM\int_0^t\frac{z}{1-\mu z}\,dz.
\]

Indeed, the derivative of the centered quadratic contribution is

\[
\frac t2\sum_j\frac{\lambda_j^2}{1-t\lambda_j}
\le \frac{cMt}{1-\mu t}.
\]

Minimization in \(t\) yields

\[
v=ct+\frac{Mt}{1-\mu t}.
\]

Consequently,

\[
t\ge\frac{v}{c+M+\mu v}.
\]

Exactly as in (5), the minimized expression is bounded by

\[
\frac{v^2}{2}-c\int_0^v
\frac{w}{c+M+\mu w}\,dw.
\]

The interpolation and Jensen steps therefore give

\[
\frac{D_\alpha(P_V\Vert P_W)}{\alpha\Delta^2/2}
\le\frac{\overline B}{c+\overline B},
\]

where

\[
\overline B=\int_0^1
\left[M(s)+\frac23\mu(s)(\alpha-1+s)\Delta\right]ds.
\tag{13}
\]

Since \(M\le R^2\) and \(\mu\le R\), equation (10) follows immediately.

For (9), it suffices to consider \(\alpha=2\) in (13).

Divide the parameters in (13) by \(\Delta\). In these units,

\[
g(s)=a-s,\qquad
r^2=\text{constant},\qquad
R^2=\max(a^2,(a-1)^2)+r^2.
\]

Put \(A=\max(a,1-a)\ge1/2\).

Replacing \(a\) by \(A\) preserves the integral of \(g^2\). It increases \(\mu(s)\) pointwise when a replacement is needed.

Weighted Jensen applied to \(\sqrt{(A-s)^2+r^2}\), with weight \(1+s\), gives

\[
\overline B\le
A^2+\frac{r^2}{2}-\frac A2+\frac1{18}
+\frac12\sqrt{A^2-\frac{10A}{9}+\frac7{18}+r^2}.
\]

It remains to prove

\[
\sqrt{A^2-\frac{10A}{9}+\frac7{18}+r^2}
\le A-\frac19+r^2.
\]

The right side is positive. The difference of its square and the radicand is

\[
\frac{8A}{9}-\frac{61}{162}
+\left(2A-\frac{11}{9}\right)r^2+r^4.
\]

Since \(A\ge1/2\), this is at least

\[
\frac{11}{162}-\frac29r^2+r^4
=
\left(r^2-\frac19\right)^2+\frac1{18}>0.
\]

Restore the original units. This proves (9). \(\square\)

I independently checked the matrix identities and inequalities in (12) on 250 randomly generated matrix pairs. I also checked 160 numerical radial divergences against the interpolated bounds.

The proof above supplies the mathematical justification. The numerical checks provide additional checks of the algebra.

### 1.8 The general Fisher-information question

There is a separate limitation to the abstract criterion in Proposition 3.2.

**Counterexample.** Fix \(\alpha>1\). Put \(\beta=2\alpha-1\).

For small \(\rho>0\), define

\[
p=\rho^{\beta/(\beta-1)},\qquad
P_t=\operatorname{Bernoulli}(p+\lambda\rho t^2),
\qquad 0\le t\le1.
\]

Take fixed \(0<\lambda<1\). Extend the formula to an open interval containing \([0,1]\), with \(\rho\) small enough to keep the probabilities strictly between zero and one.

This family satisfies Definition C.2. All likelihood ratios have two coordinates. Their derivatives of every fixed order are finite.

Write \(q_t=p+\lambda\rho t^2\). Then

\[
I(t)=\frac{4\lambda^2\rho^2t^2}{q_t(1-q_t)}
\le8\lambda\rho
\]

for sufficiently small \(\rho\).

For the higher-order moment, convexity in \(q_t\) gives

\[
\exp((\beta-1)D_\beta(P_t\Vert P_0))
\le1+t^2\left[
\exp((\beta-1)D_\beta(P_1\Vert P_0))-1
\right].
\]

Also,

\[
(p+\lambda\rho)^\beta p^{1-\beta}
\le(2\lambda)^\beta
\]

for sufficiently small \(\rho\). The second Bernoulli term is at most one.

Thus

\[
D_\beta(P_t\Vert P_0)
\le\frac{(2\lambda)^\beta}{\beta-1}t^2.
\]

This is a fixed quadratic envelope independent of \(\rho\). Choosing \(\lambda\) sufficiently small even gives the Gaussian envelope \(\beta t^2/2\).

At order \(\alpha\),

\[
(p+\lambda\rho)^\alpha p^{1-\alpha}
\ge\lambda^\alpha\sqrt\rho.
\]

The other term is at least \(1-O(\rho)\). Therefore,

\[
D_\alpha(P_1\Vert P_0)=\Omega(\sqrt\rho).
\]

Meanwhile \(\sup I=O(\rho)\).

No uniform bound linear in \(\sup I\), with a constant depending only on this higher-order envelope and the fixed order, can hold for all such families.

The square-root dependence is genuine under these hypotheses.

This counterexample addresses the general criterion. Equations (9) and (10) use additional Gaussian structure.

### 1.9 Large orders and attainment

**Theorem.** For \(a>b\ge0\),

\[
\lim_{\alpha\to\infty}
\frac{D_\alpha(P_a\Vert P_b)}
{\alpha(a-b)^2/2}=1.
\]

For \(0\le a<b\),

\[
D_\alpha(P_a\Vert P_b)
<
\frac{b^2-a^2}{2}
\quad(1<\alpha<\infty),
\]

and

\[
D_\infty(P_a\Vert P_b)=\frac{b^2-a^2}{2}.
\]

**Proof.**

The likelihood ratio is

\[
\ell(r)=
e^{(b^2-a^2)/2}\frac{J_d(ar)}{J_d(br)}.
\]

When \(a<b\), \(J_d(t)=\mathbb E\cosh(tU_1)\) is strictly increasing for \(t>0\).

Thus \(\ell(r)<e^{(b^2-a^2)/2}\) for \(r>0\). Its limit at zero is exactly that constant. Every sufficiently small ball has positive probability under \(P_b\).

This proves the essential supremum and the strict finite-order bound. The \(L^p\) limit proves convergence to the cap.

When \(a>b\), choose \(0<\tau<(a-b)/a\), and let

\[
p_\tau=\Pr(U_1\ge1-\tau)>0.
\]

Then

\[
\ell(r)\ge
e^{(b^2-a^2)/2}p_\tau
e^{(a-b-a\tau)r}.
\]

Under \(P_b\), the radius dominates \(b+Z\) pointwise, with \(Z\) standard normal.

Put \(s=\alpha(a-b-a\tau)>0\). Then

\[
\mathbb E_{P_b}\ell^\alpha
\ge
p_\tau^\alpha
e^{\alpha(b^2-a^2)/2}
e^{sb+s^2/2}.
\]

Divide the logarithm by \(\alpha-1\), then by \(\alpha(a-b)^2/2\). The lower limit is at least

\[
\frac{(a-b-a\tau)^2}{(a-b)^2}.
\]

Let \(\tau\downarrow0\). Data processing supplies the upper bound one. \(\square\)

For fixed distinct parallel parameters, the amplification factor is strictly below one at every finite order. Strictness follows from strict conditional Jensen. The original Gaussian likelihood ratio varies along spheres of positive conditional measure.

Thus one is a least upper bound over orders, approached in the limit.

In the opposite direction the likelihood ratio reaches its supremum at radius zero in the continuous extension. The singleton has probability zero. The value is an essential supremum.

### 1.10 Prior art

The source paper proves the local bound and a weaker global bound. Proposition 4.3 also proves a worst-case result when parameters are allowed to diverge. That result varies the means at fixed order.

The limits in Section 1.9 fix the means and vary the order.

I located one citing work through the literature searches. Its bibliography explicitly cites 2602.04895.

[Privacy and Release Size in Synthetic Data: Optimal Disclosure Power](https://arxiv.org/html/2612.18601v1), 9 December 2026, studies membership-test power, training asymptotics and release capacity. I read its related-work discussion, main theorem statements, the direct Rényi testing envelope and the relevant references. I found no order threshold for the noncentral chi law.

I also checked the local archive of the requested GitHub repository.

The repository contains two distinct objects bearing the number 17.

* The manuscript index identifies a paper on pure-DP design-adaptive regression and generalized linear models.
* The Lean module `Paper17_SyntheticInference.lean` concerns uncertainty preservation in private synthetic data.

I read the latter's theorem mapping, formalization scope, declaration inventory and the relevant theorem statements. These include Gaussian tradeoffs, chi-square contraction, localized chi-square convergence, clipped private means, Wishart invertibility and Student statistics.

Its chi-square contraction theorem bounds chi-square divergence using a GDP guarantee. Its localized chi-square theorem concerns Gaussian mean estimation. I found no result about the Rényi divergence of the Gaussian Gram release in F1.

I also read the abstract and theorem headings of the separate regression manuscript.

I did not find the threshold, the finite counterexample, the fixed-parameter large-order statements, or the global interpolation estimate in the searched sources.

The collision risk remains medium. The question is explicit and recent.

## 2. F2. Exact range of the classical Gaussian calibration

### 2.1 Exact characterization

Assume \(\Delta>0\), \(\varepsilon>0\), \(0<\delta<1\) and \(c\ge1\).

Consider

\[
\sigma=\frac{\Delta\sqrt{2\log(c/\delta)}}{\varepsilon}.
\]

Let

\[
D(\varepsilon,z)
=
\Phi\left(\frac{\varepsilon}{2z}-z\right)
-
e^\varepsilon\Phi\left(-\frac{\varepsilon}{2z}-z\right),
\]

and write

\[
h(\varepsilon,z)=e^{z^2/2}D(\varepsilon,z).
\]

The exact worst-case privacy requirement is

\[
D(\varepsilon,z)\le\delta,\qquad
z=\sqrt{2\log(c/\delta)}.
\]

The necessity statement assumes the sensitivity is attained. It also holds for a least upper bound on the actual sensitivity, by continuity and an approximating sequence of neighboring pairs.

For a loose sensitivity upper bound, the formula gives a uniform sufficient condition.

Define

\[
B(\varepsilon,z)=
\frac{\varepsilon}{\sqrt{2\pi}z^3}
\exp\left(
\frac{\varepsilon}{2}
-\frac{\varepsilon^2}{8z^2}
\right).
\]

The exact uniform threshold for \(c=5/4\) is the unique solution of

\[
\boxed{
h(\varepsilon_*,z_*)=
B(\varepsilon_*,z_*)=\frac54,
\qquad
0<z_*<\frac{\varepsilon_*}{\sqrt{12}}.
}
\tag{14}
\]

My numerical solution is

\[
\begin{aligned}
\varepsilon_*&=
3.78686019316080852437050142863593121616155264135154,\\
z_*&=
0.81571746340953174940810816796620826192831562064586,\\
\delta_*&=
0.89623382133398932689602206768308173986153851687721.
\end{aligned}
\]

The worst \(\delta\) is **strictly inside** \((0,1)\).

It is unique. The threshold is attained.

I independently enclosed the threshold between

\[
3.78686019316<\varepsilon_*<3.78686019317.
\]

### 2.2 Complete proof of the interval property

The [analytic Gaussian mechanism theorem](https://arxiv.org/pdf/1805.06530) gives the exact privacy profile.

Fix \(z>0\). Put

\[
t=z+\frac{\varepsilon}{2z}.
\]

Differentiating gives

\[
\frac{\partial D}{\partial\varepsilon}
=
e^\varepsilon\left(\frac{\phi(t)}z-\Phi(-t)\right).
\]

For \(t>0\), the Mills inequality gives

\[
\Phi(-t)=\int_t^\infty\phi(u)\,du
<
\int_t^\infty\frac ut\phi(u)\,du
=\frac{\phi(t)}t.
\]

Since \(t>z\), the derivative is positive.

Moreover,

\[
\lim_{\varepsilon\downarrow0}D(\varepsilon,z)=0,
\qquad
\lim_{\varepsilon\to\infty}D(\varepsilon,z)=1.
\]

For the second limit, use

\[
e^\varepsilon\Phi(-t)
<
\frac{e^\varepsilon\phi(t)}t
=
\frac{\phi(z-\varepsilon/(2z))}t\to0.
\]

For every fixed \(\delta\in(0,1)\), there is a unique positive root \(G_c(\delta)\) of

\[
D\left(G_c(\delta),\sqrt{2\log(c/\delta)}\right)=\delta.
\tag{15}
\]

The exact validity interval is

\[
\boxed{0<\varepsilon\le G_c(\delta).}
\]

The value zero is excluded because the scale formula divides by \(\varepsilon\).

### 2.3 Complete proof of the unique maximum

The note establishes monotonicity in \(\varepsilon\). It leaves uniqueness of the maximum in \(z\) to a grid search.

The following derivative identity resolves that issue.

For fixed \(E>0\),

\[
\frac{\partial h}{\partial z}
=z(h-B).
\tag{16}
\]

Also,

\[
\frac{\partial B}{\partial z}
=
B\left(-\frac3z+\frac{E^2}{4z^3}\right).
\]

Thus \(B\) increases strictly until \(z_0=E/\sqrt{12}\) and decreases strictly afterwards.

Let

\[
K(z)=e^{-z^2/2}(h(E,z)-B(E,z)).
\]

Equation (16) implies

\[
K'(z)=-e^{-z^2/2}B_z(E,z).
\]

Consequently \(K\) decreases strictly on \((0,z_0)\) and increases strictly on \((z_0,\infty)\).

Its endpoint limits are

\[
K(0+)=1,\qquad K(+\infty)=0.
\]

The second limit and strict increase on \((z_0,\infty)\) imply \(K(z_0)<0\).

There is exactly one zero \(z_E\in(0,z_0)\).

From (16), \(h(E,z)\) increases strictly up to \(z_E\) and decreases strictly afterwards.

Hence

\[
c_*(E)=\max_{z>0}h(E,z)=B(E,z_E).
\tag{17}
\]

The maximum is attained uniquely.

Since \(h(E,0+)=1\) and its initial derivative has positive sign, \(c_*(E)>1\).

The maximum varies continuously with \(E\), by the unique root characterization and the strict sign change of \(K\).

It is strictly increasing. For \(E_2>E_1\), evaluate \(h(E_2,\cdot)\) at the maximizer for \(E_1\) and use strict monotonicity in \(E\).

Also,

\[
1<c_*(E)<e^{E^2/24},
\]

because \(D<1\) and \(z_E<E/\sqrt{12}\).

Thus \(c_*(E)\to1\) as \(E\downarrow0\).

Finally, for every fixed \(z>0\),

\[
\lim_{E\to\infty}h(E,z)=e^{z^2/2}.
\]

Letting \(z\) grow shows that \(c_*(E)\to\infty\).

Therefore \(c_*(E)=5/4\) has exactly one positive solution.

### 2.4 Uniform validity and attainment

For fixed \(c\ge1\), the transformation

\[
\delta=ce^{-z^2/2}
\]

maps \(z>\sqrt{2\log c}\) bijectively onto \((0,1)\).

For smaller positive \(z\),

\[
h(E,z)<e^{z^2/2}\le c.
\]

Consequently,

\[
\forall\delta\in(0,1),\
\forall\varepsilon\in(0,E],\
D\left(\varepsilon,\sqrt{2\log(c/\delta)}\right)\le\delta
\]

is equivalent to

\[
c\ge c_*(E).
\]

This proves the note's characterization.

At the threshold,

\[
\delta_*=c_*(E)e^{-z_E^2/2}
=D(E,z_E)\in(0,1).
\]

Hence the maximizer belongs to the actual calibration domain.

For the standard constant \(5/4\), the smallest fixed-\(\delta\) threshold is attained uniquely at \(\delta_*\).

The two limits \(G_{5/4}(\delta)\to\infty\) as \(\delta\downarrow0\) and as \(\delta\uparrow1\) follow from the strict profile inequalities for each fixed finite \(E\) near those endpoints.

For the first endpoint, use \(h(E,z)\to0\) as \(z\to\infty\), which follows from the Mills upper bound. For the second endpoint, \(D(E,\sqrt{2\log(5/4)})<1\).

### 2.5 Numerical checks

The first four rows directly compare my roots with Remark 2 of Zhao et al.

| \(\delta\) | Printed value | Independently computed \(G_{5/4}(\delta)\) |
|---|---:|---:|
| \(10^{-3}\) | 7.47 | 7.4634743701155063 |
| \(10^{-4}\) | 8.00 | 7.9909926060924259 |
| \(10^{-5}\) | 8.43 | 8.4197713015363407 |
| \(10^{-6}\) | 8.79 | 8.7820917522189868 |

All four printed values are above the exact crossing.

I did not find documentation explaining their numerical precision. Their eventual-failure statements remain true with those upper thresholds.

At \(\delta=10^{-5}\),

\[
\frac{\delta_{\rm true}(8)}{10^{-5}}
=
0.79705955180868179139353181553258634447819699736705,
\]

and

\[
\frac{\delta_{\rm true}(10)}{10^{-5}}
=
2.26537436479342309080787661382988493885181168305329.
\]

At \(\delta=10^{-6}\),

\[
\frac{\delta_{\rm true}(9)}{10^{-6}}
=
1.12437640649434675355741310283737979511264918336589,
\]

and

\[
\frac{\delta_{\rm true}(10)}{10^{-6}}
=
1.90216380934978529372537963477558642219701644706544.
\]

The optimal uniform constant for \(E=1\) is

\[
c_*(1)=
1.01001292256643861656047207365608436296049833894731.
\]

Its maximizer is

\[
z_1=0.15582080175995575743028505449009432152650279956118.
\]

Thus \(1.0101\) is valid.

### 2.6 Numerical certification of the threshold

I used the convergent series

\[
\Phi(x)
=
\frac12+\phi(x)
\sum_{j=0}^\infty\frac{x^{2j+1}}{(2j+1)!!}.
\]

It follows by differentiating the right-hand side and evaluating at zero.

For \(|x|<7\), after term 240 the ratio of successive absolute terms is below \(49/483\). A geometric tail bound applies.

The interval script used 100 decimal digits. It enclosed the omitted series tail within \(10^{-100}\) for the evaluated arguments.

For each \(E\) in the following table, the two values of \(z\) have opposite signs of \(h-B\), positive at the left endpoint.

| \(E\) | Enclosure of \(z_E\) | Enclosure of \(c_*(E)\) |
|---|---|---|
| 3.78686019316 | \((0.815717463409312,\ 0.815717463409313)\) | \((1.24999999999986,\ 1.24999999999987)\) |
| 3.78686019317 | \((0.815717463412019,\ 0.815717463412020)\) | \((1.25000000000153,\ 1.25000000000154)\) |
| 1 | \((0.155820801759955,\ 0.155820801759956)\) | \((1.0100129225664,\ 1.0100129225665)\) |

Equation (17) and monotonicity of \(B\) before \(E/\sqrt{12}\) turn these evaluations into enclosures of the global maximum.

The longer decimal expansions above are numerical results. The shorter interval statements are the certified inequalities.

### 2.7 What is known

**Balle and Wang, 2018.** [Theorems 1, 4 and 8](https://arxiv.org/pdf/1805.06530).

Theorem 1 gives the classical sufficient calibration for \(\varepsilon,\delta\in(0,1)\).

Theorem 4 gives a necessary lower bound of order \(\Delta/\sqrt{\varepsilon}\) under a stated restriction on \(\delta\). This proves the eventual failure of the classical scaling in that regime.

Theorem 8 gives the exact Gaussian privacy profile. The interval property follows by substitution, differentiation and the Mills inequality in Section 2.2.

**Zhao et al., 2019.** [Theorem 1, Remark 2 and Appendix B](https://arxiv.org/pdf/1911.12060).

Theorem 1 covers arbitrary positive functions \(F(\delta)\) in the calibration \(F(\delta)\Delta/\varepsilon\).

For every fixed \(0<\delta<1\), eventual failure is proved.

Appendix B proves this by showing that the corresponding privacy expression approaches its maximal failure value. Remark 2 prints the four thresholds for the \(1.25\) formula.

Their proof does not establish the unique maximum in (17).

**Vinterbo, 2021.** [Theorem 5 and Section 4](https://arxiv.org/pdf/2012.10523).

This is closer prior art than the note records.

Section 4 substitutes the classical scale into the exact Gaussian privacy criterion. It explicitly studies the sign of the resulting two-variable function and plots the failure region.

Theorem 5 gives a different sufficient calibration valid for all positive \(\varepsilon\).

I found no exact uniform threshold, uniqueness proof for its worst \(\delta\), or optimal constant \(c_*(1)\) in that paper.

**Less is More, 2024 revision.** [Theorems 1 and 2](https://arxiv.org/pdf/2306.02256).

These reproduce the classical and analytic guarantee conditions. Their stated classical range uses \(\varepsilon\in(0,1)\). I found no calculation of the uniform threshold in the relevant passages.

The novelty in F2 is concentrated in the exact extremum, its uniqueness, the sharp uniform calibration constant, and their rigorous numerical evaluation.

## 3. F3. PeCL

### 3.1 Version-specific verdicts

I read all three accessible versions relevant to the question.

* [arXiv v1](https://arxiv.org/html/2509.12958v1), 16 September 2025.
* [arXiv v2](https://arxiv.org/html/2509.12958v2), 22 May 2026.
* [EMNLP 2026 proceedings, pages 847 to 861](https://aclanthology.org/2026.emnlp-main.39.pdf), October 2026.

The published version contains additional evidence about zero-score tokens.

The example labels below distinguish the mechanisms precisely.

* **A** uses the note's Gaussian pair with budgets 10 and 9 and the factor \(2C\).
* **B** uses positive scores giving budgets 5 and 4, with each version's actual noise formula.
* **C** uses a zero-score token and a positive-score replacement. It applies the printed instruction to skip noise at score zero.
* **D** uses two equal positive budgets of 9, opposite clipped embeddings, and the stated formula.

| Version and example | Verdict | Basis |
|---|---|---|
| v1, A | NOT CONFIRMED | Equation (5) uses \(C\) in the numerator. It also excludes zero-score tokens from Gaussian perturbation. |
| v1, B | CONFIRMED AS PRINTED FAILS | Both scores are positive. Equation (6) explicitly compares replacement token sequences. The actual scale ratio is \(5/4\). |
| v1, C | CONFIRMED AS PRINTED FAILS | The implementation description assigns zero scores to stopwords. A deterministic output and a continuous output are distinguishable with probability one. |
| v1, D | CONFIRMED AS PRINTED FAILS | The noise formula also misses the factor two required by its own sensitivity argument. |
| v2, A | DEPENDS ON A READING | Equation (7) supplies the stated Gaussian formula. The sentence following it excludes the zero-score endpoint. |
| v2, B | CONFIRMED AS PRINTED FAILS | Both tokens receive Gaussian noise. The score and budget equations admit the pair. |
| v2, C | DEPENDS ON A READING | The zero-score exclusion is explicit. Applicability of the per-token claim to tokens with an undefined budget is ambiguous. |
| v2, D | CONFIRMED AS PRINTED FAILS | At the allowed hyperparameter values, positive equal scores can give budget 9. The fixed-scale classical calibration fails for the antipodal pair. |
| Published, A | DEPENDS ON A READING | Section 3.2 excludes zero-score tokens from perturbation. Table 3 assigns them positive noise. |
| Published, B | CONFIRMED AS PRINTED FAILS | Equations (1) to (7) and Appendix G apply to both positive-score tokens. |
| Published, C | DEPENDS ON A READING | Section 3.2 and the numerical case study describe different zero-score behavior. |
| Published, D | CONFIRMED AS PRINTED FAILS | The common scale is insufficient for the stated sensitivity at budget 9 and \(\delta=10^{-6}\). |

Example B is the strongest direct referee finding. It avoids the zero-score ambiguity and any reliance on a particular trained model's realized scores.

### 3.2 The actual statements and mechanisms

#### Version 1

The main text contains the token sensitivity rule, budget rule, noise rule and an explicit privacy inequality.

The appendix labels the claim **Theorem 1**, with the title Per-token Differential Privacy Guarantee.

Its neighboring inputs are token sequences differing only in the token at one position. Equation (6) compares the resulting perturbed embeddings for that position.

The noise rule in Equation (5) is

\[
\widetilde e_i
=
\operatorname{clip}(e_i,C)+N(0,\sigma_i^2 I),
\qquad
\sigma_i=
\frac{C\sqrt{2\log(1.25/\delta)}}{\varepsilon_i}.
\tag{18}
\]

The theoretical appendix repeats this scale.

Lemma 1 bounds the replacement sensitivity by \(2C\).

The proof of Theorem 1 invokes a scale with numerator \(2C\), then asserts that the actual scale meets it.

These two expressions differ by a factor of two.

The appendix's implementation details also say that stopwords receive score zero.

#### Version 2

Section 3.2 defines the noisy embedding by Equation (7),

\[
\widetilde e_i
=
\operatorname{clip}(e_i,C)+N(0,\sigma_i^2 I),
\qquad
\sigma_i=
\frac{2C\sqrt{2\log(1.25/\delta)}}{\varepsilon_i}.
\tag{19}
\]

The embedding comes directly from the vocabulary lookup table, before the transformer layers.

The formal privacy statement is Proposition 1 of Appendix H.

In my own words, it claims that the mechanism producing the perturbed embedding gives each input token its assigned approximate local differential privacy guarantee.

Definition 1 compares any two inputs differing in one entry, including replacement of one token. It quantifies over every measurable event.

Lemma 1 compares the clipped embeddings of two tokens.

The proof invokes the Gaussian mechanism at sensitivity \(2C\). It contains no comparison between unequal noise scales.

The experimental settings in Appendix G specify the scoring weight \(0.5\), lower budget 1, upper budget 10, and \(\delta=10^{-6}\).

#### Published version

The published version retains the scale in (19).

Proposition 1 appears in Appendix G. The implementation parameters appear in Appendix F. The statement and proof have the same relevant mathematical content as v2.

Section 4.5 and Table 3 add a material detail.

The table gives zero-score stopwords budget 10 and noise standard deviation \(0.53\). Section 3.2 says that only nonzero-score tokens receive noise.

Those two descriptions require separate treatment.

The table's noise values are numerically consistent with \(2C\approx1\) in (19). I did not find a printed explicit value of \(C\) establishing this interpretation.

### 3.3 Modeling choices

| Modeling choice | Verdict | Reason |
|---|---|---|
| Replace one token in the same position of two equal-length sequences | MATCHES THE PAPER | Explicit in v1. Consistent with Definition 1 and Lemma 1 in all versions. |
| Keep the preceding context fixed | MATCHES THE PAPER | A replacement can share its entire prefix. |
| Compare two different vocabulary embeddings | MATCHES THE PAPER | Lemma 1 explicitly compares embeddings associated with different tokens. |
| Observe the perturbed embedding at the changed position | MATCHES THE PAPER | This is the output named in the privacy theorem. |
| Observe the entire sequence of perturbed embeddings | MATCHES THE PAPER for a marginal counterexample | Projection onto the changed coordinate preserves any valid guarantee. |
| Observe the final trained model or only its generated text | CANNOT TELL | The counterexample establishes failure for the stated embedding mechanism. The final output requires separate analysis. |
| Use the secret token to determine its score and budget | MATCHES THE PAPER | The score uses the token's predictive probability and corpus statistics. |
| Use independent isotropic Gaussian coordinates | MATCHES THE PAPER | The covariance is \(\sigma_i^2 I\). |
| Use numerator \(2C\) | MATCHES THE PAPER for v2 and published | Equation (7). |
| Use numerator \(2C\) in v1 | DIFFERS | Equation (5) and the appendix specify \(C\). |
| Use \(\delta=10^{-6}\) | MATCHES THE PAPER | Implementation details. |
| Use budget bounds 1 and 10 | MATCHES THE PAPER | Main text and implementation details. |
| Use scoring weight \(0.5\) | MATCHES THE PAPER | Experimental setting. |
| Use dimension 4096 | MATCHES THE PAPER | The implementation identifies LLaMA-2-7B-hf. Its hidden width is independently documented in [Table 2 of 2406.18972v1](https://arxiv.org/html/2406.18972v1). |
| Set \(C=1\) for a scale-invariant calculation | MATCHES THE PAPER | Dividing all embeddings and noise by \(C>0\) preserves the divergence. |
| Assume both clipped means have norm exactly \(C\) | MATCHES THE PAPER as a permitted instance | The theorem admits such means. Their occurrence in the experiments was not established. |
| Assume actual experimental token scores give budgets 10 and 9 at one prefix | CANNOT TELL | No such neighboring pair was supplied or measured. |
| Apply Gaussian noise to a score-zero token | DIFFERS from the main-text instruction | The published case study supplies a second reading. |
| Assume the two comparisons use one common budget independent of the replaced token | DIFFERS | The stated allocation computes the budget using the token itself. |
| Apply the unlearning threshold \(0.6\) as a noise threshold | DIFFERS | The threshold controls the unlearning term. Positive scores below it still receive perturbation. |

### 3.4 Are budgets 10 and 9 possible?

The score is

\[
S(t)=1-\exp[-\gamma S_1(t)-(1-\gamma)S_2(t)],
\]

where I use \(\gamma\) for the paper's scoring coefficient.

The budget is

\[
\varepsilon(t)=1+9(1-S(t))^2.
\]

At \(\gamma=1/2\), putting \(p(t)=P_\theta(t\mid\text{prefix})\) gives

\[
\varepsilon(t)=1+9p(t)e^{-S_2(t)}.
\tag{20}
\]

If \(S_2(t)\ge0\), then

\[
\varepsilon(t)\le1+9p(t).
\]

Two distinct tokens at the same prefix satisfy \(p_1+p_2\le1\).

It follows that

\[
\varepsilon_1+\varepsilon_2\le11.
\tag{21}
\]

The pair 10 and 9 violates (21).

The scoring formula gives an additional obstruction. Exact budget 10 requires score zero. The main-text noise instruction excludes that endpoint.

Even allowing the potentially negative contextual score in Equation (3) does not make budgets 10 and 9 attainable at one prefix in the stated six-task setting.

Indeed,

\[
S_2(t)\ge-\log(7/6),
\]

because the task-support count is at most six and the normalized frequencies are at most one.

Consequently,

\[
\varepsilon_1+\varepsilon_2
\le2+9(7/6)=12.5.
\]

The same issue applies to the note's 10 versus 9.5 comparison.

The 10 versus 9 Gaussian calculation is a valid mathematical illustration of scale leakage. Its identification with the experimental neighboring pair is unsupported.

### 3.5 An admissible pair with the experimental scoring weight

Take two distinct non-stopword tokens \(A,B\).

Use six tasks. Arrange that both tokens have normalized frequency at least \(0.2\) in the first five tasks and below \(0.2\) in the sixth.

For instance, give each token frequency 30 in the first five tasks, with a maximum frequency of 100 in each of those tasks. Give them frequency zero in the sixth.

A single replacement in one of the first five tasks leaves the support counts equal to five.

For both tokens,

\[
S_2=\frac16\sum_{n=1}^6 p_n\log\frac6{1+5}=0.
\]

Fix a common prefix and a model predictive distribution with

\[
p(A)=\frac49,\qquad
p(B)=\frac39.
\]

The remaining probability \(2/9\) can be distributed among the other vocabulary entries.

These are valid positive model probabilities. No hypothesis of Proposition 1 requires a particular numerical predictive distribution.

At \(\gamma=1/2\),

\[
S(A)=1-\sqrt{4/9}=\frac13,
\]

and

\[
S(B)=1-\sqrt{3/9}=1-\frac1{\sqrt3}.
\]

Both scores are strictly between zero and one.

Equation (20) yields

\[
\varepsilon_A=5,\qquad \varepsilon_B=4.
\]

Both tokens receive Gaussian noise under every version.

In all three versions,

\[
\frac{\sigma_B}{\sigma_A}=\frac54.
\]

This construction meets the stated budget range, the experimental scoring coefficient, the positive-score rule and the score nonnegativity hypotheses.

It is a counterexample to the universal mathematical assertion. It does not establish that these exact probabilities occurred in a particular training run.

### 3.6 Independent numerical reconstruction

I used the noncentral chi-square distribution of the squared norm.

For \(Y\sim N(m,s^2I_d)\),

\[
\frac{\|Y\|^2}{s^2}\sim\chi'^2_d(\|m\|^2/s^2).
\]

For the note's origin-centered event, I used

\[
t=\frac{2[d\log(s_2/s_1)-\varepsilon]}
{s_1^{-2}-s_2^{-2}}.
\]

This threshold is optimal when the means coincide at the origin. It is also a valid test threshold for the stated norm-one means.

For \(d=4096\), \(\delta=10^{-6}\), \(C=1\), budgets 10 and 9, and formula (19), I obtained

\[
t=
4983.65331162454795129371622329050023258766164239613.
\]

At this threshold,

\[
P_1(\|Y\|^2\le t)=
0.99987853954683414736158916521064695894639763010218,
\]

\[
P_2(\|Y\|^2\le t)=
3.58400447886690377000974159887566882702208298042962
\times10^{-9}.
\]

At privacy level 10, the resulting event discrepancy is

\[
\boxed{
0.99979959659477195143421040296983248740501910190205
}.
\]

At privacy level 9, it is

\[
0.99984949805774508276361744255163790693570255290038.
\]

The first value rounds to \(0.99980\). The strict lower bound \(0.9998\) requires another event.

For comparison, the v1 formula gives the corresponding level-10 discrepancy

\[
0.99979444438970769430023297184865377784723007579807.
\]

For the admissible positive-score example B, I obtain the following.

| Formula | \(\varepsilon_A,\varepsilon_B\) | Origin-centered event discrepancy at the larger budget |
|---|---|---:|
| v1 | 5, 4 | \(0.99999999999999999999990532883570187033\) |
| v2 and published | 5, 4 | \(0.99999999999999999999990688711237101204\) |
| v2 and published | 10, 9.5 | \(0.45223501634934171118\) |

The 5 versus 4 example alone contradicts the claimed \(10^{-6}\) guarantee by a wide margin.

I computed the noncentral chi-square CDF using its Poisson expansion and a recurrence in the shape parameter. I independently checked the 10 versus 9 numbers using interval arithmetic and the finite central gamma sum.

### 3.7 Both interpretations of \(\varepsilon_i\)

For two neighboring inputs, write their laws as \(P_i,P_j\).

Two natural readings are

\[
P_i(S)\le e^{\varepsilon_i}P_j(S)+\delta
\tag{22}
\]

and

\[
P_i(S)\le e^{\varepsilon_j}P_j(S)+\delta.
\tag{23}
\]

If one event satisfies

\[
P_i(S)-e^{\max(\varepsilon_i,\varepsilon_j)}P_j(S)>\delta,
\]

then both readings fail for that ordered pair.

The calculations above meet this condition.

There is also a stronger result. For the stated Gaussian scales, **each ordered direction** fails even when evaluated at the larger budget.

The next section proves this assertion independently of the two means.

### 3.8 Exact privacy curve for secret-dependent Gaussian scales

Let

\[
P=N(m_1,s_1^2I_d),\qquad
Q=N(m_2,s_2^2I_d),
\]

where \(d\ge1\), \(s_1,s_2>0\), and \(\varepsilon\ge0\).

Define the directional hockey-stick divergence

\[
H_\varepsilon(P,Q)=
\sup_S\{P(S)-e^\varepsilon Q(S)\}.
\]

The least \(\delta\) for symmetric adjacency is

\[
\delta_{\rm pair}(\varepsilon)
=
\max\{H_\varepsilon(P,Q),H_\varepsilon(Q,P)\}.
\tag{24}
\]

The supremum over events is always attained by the likelihood-ratio event.

#### Equal scales

If \(s_1=s_2=s\) and \(m_1\ne m_2\), put

\[
\mu=\frac{\|m_1-m_2\|}{s}.
\]

Both directions equal

\[
\Phi(\mu/2-\varepsilon/\mu)
-e^\varepsilon\Phi(-\mu/2-\varepsilon/\mu).
\]

When the means also coincide, both divergences are zero.

#### Unequal scales

Put

\[
D=s_2^2-s_1^2,\qquad h=\|m_1-m_2\|,
\]

\[
o=\frac{s_2^2m_1-s_1^2m_2}{D},
\]

\[
K=d\log(s_2/s_1)+\frac{h^2}{2D},
\]

and

\[
T=\frac{2s_1^2s_2^2}{D}(K-\varepsilon).
\]

The noncentrality parameters are

\[
\lambda_1=\frac{s_1^2h^2}{D^2},
\qquad
\lambda_2=\frac{s_2^2h^2}{D^2}.
\]

Let \(F_{d,\lambda}\) be the CDF of the noncentral chi-square distribution, extended by zero on nonpositive arguments.

If \(D>0\),

\[
\boxed{
H_\varepsilon(P,Q)=
F_{d,\lambda_1}(T/s_1^2)
-e^\varepsilon F_{d,\lambda_2}(T/s_2^2).
}
\tag{25}
\]

If \(D<0\), write \(\overline F=1-F\). Then

\[
\boxed{
H_\varepsilon(P,Q)=
\overline F_{d,\lambda_1}(T/s_1^2)
-e^\varepsilon\overline F_{d,\lambda_2}(T/s_2^2).
}
\tag{26}
\]

**Proof.**

The log likelihood ratio is

\[
\log\frac{p(y)}{q(y)}
=
d\log(s_2/s_1)
+\frac{\|y-m_2\|^2}{2s_2^2}
-\frac{\|y-m_1\|^2}{2s_1^2}.
\]

Complete the square:

\[
\log\frac{p(y)}{q(y)}
=
K-\frac{D}{2s_1^2s_2^2}\|y-o\|^2.
\]

The positive part of \(p-e^\varepsilon q\) is supported on the ball with squared radius \(T\) when \(D>0\), and on its exterior when \(D<0\).

Under \(P\),

\[
\frac{\|Y-o\|^2}{s_1^2}
\sim\chi'^2_d(\lambda_1).
\]

Under \(Q\), the corresponding law has noncentrality \(\lambda_2\).

Integrating over the optimal event gives (25) and (26). \(\square\)

This is an isotropic specialization of [Wei et al., Theorem 1, version 4](https://arxiv.org/pdf/2309.01243). Their result gives the exact directional privacy curve for arbitrary nonsingular Gaussian covariance matrices through generalized chi-square probabilities.

### 3.9 A strict \(0.9998\) lower bound for the 10 versus 9 Gaussian pair

The following observation removes all assumptions on embedding directions and norms.

**Lemma.** For fixed \(s_1,s_2\), each directional Gaussian hockey-stick divergence is minimized when the two means coincide.

**Proof.**

Assume first that \(s_1<s_2\).

Take the optimal ball for the equal-mean experiment. Translate its center to \(m_1\).

Under \(P\), its probability remains exactly the equal-mean probability.

Under \(Q\), its probability is at most the equal-mean probability.

For the last assertion, rotate the displacement onto the first coordinate. Condition on the other coordinates. Each ball section in the first coordinate is an interval of fixed length centered at zero. A normal distribution assigns maximal probability to such an interval when its mean is zero.

Thus the event discrepancy is at least its equal-mean value.

For the reverse direction, use the exterior of the optimal equal-mean ball centered at the mean of the narrower distribution. Its probability under the broader distribution increases when the centers separate. The probability under the narrower distribution stays fixed. \(\square\)

For equal means, the exact formula uses central chi-square probabilities alone.

Let \(a,b\) denote the two budgets, so the noise scales are proportional to \(1/a,1/b\).

Define

\[
x=\frac{2[d\log(a/b)-\varepsilon]a^2}{a^2-b^2},
\qquad y=x\frac{b^2}{a^2}.
\]

When \(a>b\), the equal-mean divergence is

\[
F_d(x)-e^\varepsilon F_d(y).
\]

When \(a<b\), it is

\[
\overline F_d(x)-e^\varepsilon\overline F_d(y).
\]

The following are certified numerical lower bounds for arbitrary means. The numbers shown are the equal-mean values.

| Ordered budgets | Privacy level | Equal-mean divergence |
|---|---:|---:|
| 10 to 9 | 10 | 0.99980064369728083533097196943886852118 |
| 9 to 10 | 10 | 0.99985960214931401370997785362360455889 |
| 10 to 9 | 9 | 0.99986896783611454266338407088262627992 |
| 9 to 10 | 9 | 0.99990466492164379095784825377097891562 |

These values are independent of the common proportionality constant in the noise scale. They apply to both v1 and v2 Gaussian formulas.

For \(d=4096\), I used the exact identity

\[
\Pr(\chi^2_{4096}>x)
=
e^{-x/2}\sum_{j=0}^{2047}\frac{(x/2)^j}{j!}.
\]

Interval evaluation establishes the strict inequalities against \(0.9998\).

The equal-mean minimum is attained. For distinct means, the optimal divergence can be larger.

### 3.10 An elementary proof for the positive-score example

**Theorem.** Let \(d=4096\), \(s>0\), and \(m_1,m_2\in\mathbb R^d\). Put

\[
P=N(m_1,s^2I),\qquad
Q=N(m_2,(5s/4)^2I).
\]

Then

\[
H_5(P,Q)>0.9998.
\tag{27}
\]

**Proof.**

Take

\[
S=\{\|Y-m_1\|^2\le5000s^2\}.
\]

Under \(P\), the normalized squared norm is \(\chi^2_{4096}\).

The Gaussian integral gives

\[
\mathbb E e^{t\chi^2_d}=(1-2t)^{-d/2}.
\]

Markov's inequality at \(t=1/10\) yields

\[
P(S^c)
\le e^{-500}(5/4)^{2048}.
\]

Using \(\log(5/4)<0.224\),

\[
P(S^c)<e^{-41}.
\]

Under \(Q\), the normalized squared radius has the form \(\|Z+u\|^2\) for standard Gaussian \(Z\) and some vector \(u\).

On \(S\),

\[
\|Z+u\|^2\le3200.
\]

For \(\lambda>0\), completing the square gives

\[
\mathbb E e^{-\lambda\|Z+u\|^2}
=
(1+2\lambda)^{-d/2}
\exp\left(-\frac{\lambda\|u\|^2}{1+2\lambda}\right)
\le(1+2\lambda)^{-d/2}.
\]

Take \(\lambda=1/10\). Then

\[
Q(S)\le e^{320}(5/6)^{2048}.
\]

Since \(\log(6/5)>0.18\),

\[
Q(S)<e^{-48}.
\]

Therefore,

\[
P(S)-e^5Q(S)
>
1-e^{-41}-e^{-43}
>0.9998.
\]

The logarithm estimates follow from the alternating series for \(\log(1+x)\). The final inequality follows already from \(e>2\). \(\square\)

This establishes the failure using admissible positive-score tokens, both printed noise formulas, arbitrary clipped means and both interpretations of the privacy budget.

### 3.11 A shorter proof using one coordinate

A smaller Lean theorem suffices to establish the basic defect.

**Theorem.** Let \(d\ge1\), \(s>0\), and \(m_1,m_2\in\mathbb R^d\). Put

\[
P=N(m_1,(2s)^2I),\qquad Q=N(m_2,s^2I).
\]

Then

\[
H_4(P,Q)>10^{-6}.
\tag{28}
\]

**Proof.**

Choose a unit vector \(u\) such that

\[
\langle u,m_1-m_2\rangle\ge0.
\]

Either orientation of any fixed coordinate gives such a choice.

Take the half-space

\[
S=\{y:\langle u,y-m_1\rangle\ge8s\}.
\]

Then

\[
P(S)=\Phi(-4),
\qquad Q(S)\le\Phi(-8).
\]

For the first tail,

\[
\Phi(-4)
\ge\int_4^{4.1}\phi(t)\,dt
\ge\frac1{10}\phi(4.1)
>\frac{e^{-9}}{30}.
\]

The last inequality uses \(\sqrt{2\pi}<3\) and \(4.1^2/2<9\).

For the second tail, the Gaussian exponential moment gives

\[
\Phi(-8)\le e^{-32}.
\]

Hence

\[
P(S)-e^4Q(S)>
\frac{e^{-9}}{30}-e^{-28}.
\]

Using \(2<e<3\),

\[
\frac{e^{-9}}{30}-e^{-28}
>
\frac1{30\cdot3^9}-\frac1{2^{28}}
>10^{-6}.
\]

This proves (28). \(\square\)

Budgets 2 and 4 give precisely this scale ratio.

They arise under the paper's experimental scoring weight with \(S_2=0\), \(p_1=1/9\), and \(p_2=1/3\).

Both scores are positive. The remaining probability is \(5/9\).

This example works in dimension one. The proof also works directly in the stated dimension 4096.

### 3.12 The exact failing step in the printed proof

The standard Gaussian mechanism argument compares

\[
N(f(x),\sigma^2I)
\quad\text{and}\quad
N(f(x'),\sigma^2I).
\]

Its likelihood ratio is affine in the observation.

Equations (18) and (19) permit

\[
N(f(x),\sigma(x)^2I)
\quad\text{and}\quad
N(f(x'),\sigma(x')^2I),
\]

with unequal scales.

Their log likelihood ratio contains the additional terms

\[
d\log\frac{\sigma(x')}{\sigma(x)}
+
\frac12\left[
\frac1{\sigma(x')^2}-\frac1{\sigma(x)^2}
\right]\|y\|^2.
\]

The proof goes from the sensitivity bound to the Gaussian guarantee without controlling these terms.

There are two additional issues.

* The classical calibration has a limited validity range. At the stated \(\delta\), budget 9 already exceeds its exact fixed-\(\delta\) threshold.
* Version 1 specifies half the standard deviation used in its own sensitivity argument.

For v1, even fixing the budget at 1 and using its printed scale gives an exact worst-case delta of approximately

\[
0.00076597482596889224603.
\]

This uses two antipodal embeddings of norm \(C\) with separation \(2C\).

For v2 and the published version, a positive equal-budget example also exists. Choose \(S_2=0\), \(p_1=p_2=1/3\), and

\[
\gamma=\frac{\log(9/8)}{2\log3}.
\]

This is an allowed scoring coefficient in \((0,1)\). Both budgets equal 9. Both scores are positive.

For antipodal clipped embeddings the exact privacy profile gives

\[
\delta_{\rm true}
=
1.12437640649434675\ldots\times10^{-6}.
\]

This is example D in the verdict table. It uses the general permitted scoring coefficient range. The positive-score example B additionally uses the experimental coefficient \(0.5\).

### 3.13 What stays valid

**Lemma 1.** The sensitivity bound is correct.

For clipped embeddings \(m_1,m_2\),

\[
\|m_1-m_2\|\le\|m_1\|+\|m_2\|\le2C.
\]

The bound is attained by antipodal vectors of norm \(C\).

**Lemma 2.** Its conditional mathematical statement is correct.

If \(S_1,S_2\ge0\) and \(0\le\gamma\le1\), then

\[
0\le1-e^{-\gamma S_1-(1-\gamma)S_2}<1
\]

for finite scores.

The contextual formula alone does not ensure \(S_2\ge0\). A token with support in every task has

\[
\log\frac N{1+N}<0.
\]

The hypothesis of Lemma 2 therefore needs separate verification.

**Corollary 1.** Its conditional statement is correct. A score in \([0,1]\) gives a budget in the stated interval.

**Remark 1.** I cannot certify its sequence-level composition claim. The per-token guarantee fails. Token replacement can also change the predicted scores of later tokens. Moreover, composing \(L\) approximate-DP mechanisms with individual failure probabilities \(\delta\) generally introduces \(L\delta\) before the additional composition failure parameter.

**Experiments.** These counterexamples establish no claim about the measured accuracy, backward transfer, unlearning performance or actual extraction success of the trained models.

### 3.14 Smallest change giving a valid guarantee

For the stated replacement adjacency, one common scale calibrated to the smallest budget gives a direct correction.

**Theorem.** Let \(C>0\), \(0<\delta<1\), and \(d\ge1\).

Suppose all possible clipped embeddings satisfy

\[
\|m(t)\|\le C.
\]

For every token, release

\[
M(t)=m(t)+N(0,\sigma^2I_d),
\qquad
\sigma=2C\sqrt{2\log(1.25/\delta)}.
\tag{29}
\]

Apply the same release rule to zero-score tokens.

Then for every pair of tokens and every measurable event \(S\),

\[
\Pr(M(t)\in S)
\le e\Pr(M(t')\in S)+\delta.
\]

Consequently the release satisfies either personalized inequality with any assigned budgets at least one.

**Proof.**

The sensitivity is at most \(2C\).

Let \(z=\sqrt{2\log(1.25/\delta)}\).

The worst normalized mean displacement is at most \(1/z\).

The exact Gaussian privacy profile increases with normalized displacement. Its derivative is the positive normal density evaluated at the corresponding likelihood-ratio threshold.

Thus the least directional delta is bounded by \(D(1,z)\).

Section 2.3 gives

\[
e^{z^2/2}D(1,z)
\le c_*(1)<e^{1/24}<5/4.
\]

Therefore

\[
D(1,z)<\frac54e^{-z^2/2}=\delta.
\]

The result follows. Monotonicity in the advertised budget proves the final assertion. \(\square\)

A statement retaining different scales at different positions is also valid under an explicit invariance hypothesis.

At each compared position, the scale must agree on the two neighboring inputs. If that common scale uses the classical calibration, its budget must satisfy (15). At \(\delta=10^{-6}\), the endpoint is \(8.7820917522189867\ldots\).

If the scale genuinely depends on the secret replacement, the exact condition is (24) to (26) for every neighboring pair.

### 3.15 High-dimensional limit

**Theorem.** Fix \(0<s_1<s_2\), \(\varepsilon\ge0\), and \(C<\infty\). For each dimension \(d\), let \(\|m_{i,d}\|\le C\).

Then

\[
H_\varepsilon\bigl(
N(m_{1,d},s_1^2I_d),
N(m_{2,d},s_2^2I_d)
\bigr)\longrightarrow1.
\]

The reverse divergence also tends to one.

**Proof.**

For \(Y=m+sZ\),

\[
\mathbb E\frac{\|Y\|^2}{d}
=s^2+\frac{\|m\|^2}{d},
\]

and

\[
\operatorname{Var}\left(\frac{\|Y\|^2}{d}\right)
=\frac{2s^4}{d}
+\frac{4s^2\|m\|^2}{d^2}.
\]

Chebyshev's inequality gives convergence in probability to \(s^2\).

Choose a fixed threshold strictly between \(s_1^2\) and \(s_2^2\). The probability of the lower-radius event converges to one for the narrower Gaussian and zero for the broader Gaussian.

Its discrepancy converges to one. The complement proves the reverse assertion. \(\square\)

For positive finite scales in finite dimension, both laws have strictly positive densities. The divergence is strictly below one.

Thus one is the least upper bound over dimension. It is approached in the limit.

If a release is deterministic on one token and continuously distributed on another, the singleton event instead gives divergence exactly one at finite dimension.

### 3.16 Prior art and reports of this problem

The closest source for the exact Gaussian calculation is:

[Wei, Lu, Magdon-Ismail and Zikas, The Normal Distributions Indistinguishability Spectrum and its Application to Privacy-Preserving Machine Learning](https://arxiv.org/abs/2309.01243), first submitted 3 September 2023, version 4 dated 18 May 2026.

Their [Theorem 1](https://arxiv.org/pdf/2309.01243) expresses the privacy spectrum for two general Gaussian laws through two generalized chi-square CDFs.

The isotropic specialization follows by setting both covariance matrices to scalar multiples of the identity and completing the square. This gives (25) and (26).

Other close sources are:

* [Generalized PTR](https://arxiv.org/pdf/2301.00301), 31 December 2022. I read the passages about data-dependent privacy analysis and the appendix's analytic comparison of Gaussian laws with different covariance matrices.
* [The Relative Gaussian Mechanism](https://arxiv.org/pdf/2308.15250), 29 August 2023, revised 19 March 2024. Appendix A, Lemma 2, gives the Rényi divergence of Gaussian laws with different isotropic variances. Its dimension-dependent logarithmic term directly identifies the problem.
* [Average-Case Averages](https://arxiv.org/pdf/1906.02830), June 2019. I checked the relevant smooth-sensitivity and noise-distribution material. This is background for controlling changes in scale.

I searched by the source arXiv number, its title, the token-level mechanism, score-dependent Gaussian variance, unequal noise scales, adaptive budgets, embedding privacy and counterexamples.

I found no accessible source reporting the particular failure of the PeCL inequality.

I checked the relevant passages of [2512.01748v1](https://arxiv.org/html/2512.01748v1) and searched [2509.23246v1](https://arxiv.org/html/2509.23246v1) for the source citation.

I also located [2609.29711](https://arxiv.org/abs/2609.29711), which compares against PeCL. I read its abstract and indexed passages. They discuss empirical privacy and continual-learning performance. Its full manuscript was unavailable through the browser service.

The prior-art verdict for the paper-specific counterexample is **NOT FOUND**. The general Gaussian phenomenon is known.

### 3.17 Public wording

> Proposition 1 of the EMNLP 2026 version claims a per-token approximate local differential privacy guarantee for the perturbed embedding. The inequality as printed fails for an admissible pair of positive sensitivity scores. Take dimension 4096, failure parameter \(10^{-6}\), scoring coefficient \(1/2\), and budgets 5 and 4. The scoring equations admit this pair at a common prefix. The corresponding Gaussian standard deviations have ratio \(5/4\). A measurable ball has probability discrepancy greater than \(0.9998\) at privacy level 5. The proof invokes a Gaussian calibration for a common covariance. The two token-dependent covariance matrices require a separate privacy analysis. This counterexample concerns the stated embedding mechanism. It establishes no conclusion about the reported empirical performance or the privacy profile of a particular trained model.

## 4. Ranking for Lean formalization

| Rank | Result | Importance for private training and language model use | Collision risk | Expected proof length |
|---|---|---|---|---|
| 1 | F3. Positive-score counterexample using budgets 2 and 4 | High for token-dependent embedding perturbation | Low to medium for the paper-specific result | Short |
| 2 | F1. Exact order-4 counterexample and order threshold | High mathematical significance. Indirect application to language models | Medium | Short to medium for the concrete example. Long for the global theorem |
| 3 | F2. Exact uniform calibration threshold | High for Gaussian calibration across applications | Medium to high | Medium for the symbolic characterization. Longer for sharp numerical certification |

### 4.1 Rank 1. F3

**Primary Lean statement.**

Let \(E\) be a nontrivial finite-dimensional real inner-product space. Let \(m_1,m_2\in E\) and \(s>0\).

Define

\[
P=(z\mapsto m_1+z)_*\operatorname{isoGaussian}(E,2s),
\]

\[
Q=(z\mapsto m_2+z)_*\operatorname{isoGaussian}(E,s).
\]

Then

\[
\neg\operatorname{Indist}
\left(\operatorname{Curve.approx}(4,10^{-6}),P,Q\right).
\]

The complete proof is Section 3.11.

The theorem requires one Gaussian half-space calculation, a lower bound on a normal tail and an upper bound on another tail.

The existing relevant declarations include:

* `isoGaussian`
* `isoGaussian_halfspace`
* `indist_approx_iff`
* `Indist.map`

The application to the paper uses

\[
s=\frac{2C\sqrt{2\log(1250000)}}4
\]

for v2 and published, and

\[
s=\frac{C\sqrt{2\log(1250000)}}4
\]

for v1.

The two budgets arise from the explicit probabilities and contextual scores given in Section 3.11.

**Stronger Lean statement.**

In dimension 4096, for arbitrary \(m_1,m_2\) and \(s>0\),

\[
H_5(N(m_1,s^2I),N(m_2,25s^2I/16))>4999/5000.
\]

The complete elementary proof is Section 3.10.

The short statement establishes the defect with the existing Gaussian half-space machinery. The stronger statement establishes its magnitude at the paper's embedding width.

### 4.2 Rank 2. F1

**Primary Lean statement.**

For \(a>0\), define the probability measure \(P_a\) on \(\mathbb R\) by its density

\[
p_a(r)=
\mathbf1_{\{r>0\}}
\frac r a(\phi(r-a)-\phi(r+a)).
\]

Then

\[
\neg\operatorname{RenyiLE}(4,9/5,P_3,P_2).
\]

The complete divergence proof is Section 1.4.

The remaining distributional identity has the following elementary proof.

Let \(Z_1,Z_2,Z_3\) be independent standard normal random variables. Put

\[
X=a+Z_1,\qquad T=Z_2^2+Z_3^2.
\]

By polar integration in the last two coordinates,

\[
T\sim\operatorname{Exp}(1/2).
\]

Conditionally on \(X=x\), the density of \(\sqrt{x^2+T}\) at \(r>|x|\) is

\[
r e^{-(r^2-x^2)/2}.
\]

Integrating over \(x\),

\[
\begin{aligned}
p_a(r)
&=\int_{-r}^r
r e^{-(r^2-x^2)/2}\phi(x-a)\,dx\\
&=\frac r{\sqrt{2\pi}}e^{-(r^2+a^2)/2}
\int_{-r}^r e^{ax}\,dx\\
&=\frac r a(\phi(r-a)-\phi(r+a)).
\end{aligned}
\]

This proves normalization and the Gaussian norm identity.

The squared-radius map preserves the Rényi moment. Therefore the theorem yields the exact \(d=3,k=1\) Gaussian Gram counterexample.

The definition of `RenyiLE` in `DPLean/Renyi/Basic.lean` is especially convenient here. Section 1.4 produces a lower bound on the defining moment itself:

\[
\int\left(\frac{dP_3}{dP_2}\right)^4dP_2
>
e^6\frac{16}{27}
>
e^{27/5}.
\]

No logarithmic numerical enclosure is required.

**General threshold Lean statement.**

For every integer \(d\ge2\), every \(1<\alpha\le2\), and every \(a,b\ge0\),

\[
\operatorname{RenyiLE}
\left(
\alpha,
\frac{\alpha(a-b)^2\max(a,b)^2}
{2\max(a,b)^2+d-1},
P_a,P_b
\right).
\]

Here \(P_a\) is the norm pushforward of the \(d\)-dimensional isotropic Gaussian translated by \(ae_1\).

For every \(d\ge2\) and \(\alpha>2\), there exists a pair violating this statement.

The complete proofs are Sections 1.5 and 1.6.

The matrix extension is Section 1.7. It has additional requirements involving finite-dimensional matrix spectral theory, Gaussian quadratic forms and norm interpolation.

### 4.3 Rank 3. F2

**Primary Lean statement.**

Let \(z>0\). Define

\[
F_z(e)=\Phi(e/(2z)-z)-e^e\Phi(-e/(2z)-z).
\]

Then \(F_z\) is strictly increasing on \((0,\infty)\), with limits zero and one at the respective endpoints.

For each \(0<\delta<1\), there exists a unique \(E>0\) such that

\[
F_z(E)=\delta.
\]

For all \(e>0\),

\[
F_z(e)\le\delta\iff e\le E.
\]

The complete proof is Section 2.2.

The Gaussian mechanism application uses `deltaGauss`, `deltaGauss_exact` and `gaussian_mechanism_approx_iff`.

The latter declaration requires an attaining neighboring pair. That hypothesis should appear explicitly in the necessity statement.

**Concrete Lean statement.**

Let

\[
z=\sqrt{2\log125000}.
\]

Then

\[
F_z(8)<10^{-5},
\qquad
F_z(10)>2\cdot10^{-5}.
\]

**Proof.**

For \(t>0\), integration by parts gives the two-sided Mills inequalities

\[
\frac{t}{1+t^2}\phi(t)<\Phi(-t)<\frac{\phi(t)}t.
\]

For the lower bound, write

\[
\Phi(-t)=\frac{\phi(t)}t-\int_t^\infty\frac{\phi(x)}{x^2}\,dx
\]

and bound the last integral by \(\Phi(-t)/t^2\).

Put

\[
u=z-e/(2z),\qquad v=z+e/(2z).
\]

Then \(e^e\phi(v)=\phi(u)\). Hence

\[
\phi(u)\left(\frac{u}{1+u^2}-\frac1v\right)
<F_z(e)
<
\phi(u)\left(\frac1u-\frac{v}{1+v^2}\right).
\]

The elementary numerical bounds needed are

\[
4.844<z<4.845,
\]

\[
\phi(4.018)<0.000125,\qquad
\phi(3.814)>0.000275.
\]

I checked all three by interval arithmetic. They can also be certified by the positive exponential series with a geometric remainder and rational bounds on \(\pi\).

For \(e=8\),

\[
u>4.018,\qquad v<5.671.
\]

Since \(t/(1+t^2)\) decreases for \(t>1\),

\[
F_z(8)
<
0.000125
\left(\frac1{4.018}
-\frac{5.671}{1+5.671^2}\right)
<10^{-5}.
\]

For \(e=10\),

\[
1<u<3.814,\qquad v>5.876.
\]

Thus

\[
F_z(10)
>
0.000275
\left(\frac{3.814}{1+3.814^2}
-\frac1{5.876}\right)
>2\cdot10^{-5}.
\]

All remaining comparisons are rational arithmetic. \(\square\)

**Sharp uniform statement.**

For \(c=5/4\), there exist unique \(E,z>0\) satisfying (14), and

\[
3.78686019316<E<3.78686019317.
\]

For all \(\varepsilon>0\),

\[
\left[
\forall\delta\in(0,1),\
\delta_G\left(
\varepsilon,
\frac{\varepsilon}{\sqrt{2\log((5/4)/\delta)}}
\right)
\le\delta
\right]
\iff
\varepsilon\le E.
\]

Sections 2.2 to 2.4 give the complete analytic proof. Section 2.6 gives a finite numerical certificate.

## 5. Reading record and verification limits

### 5.1 Local material read

I read `scan8_fresh_sweep3.md` in full.

I inspected the mathematical and numerical scripts:

* `synth.py`, `synth2.py`, `ex3.py`, `cert3.py`, `dir.py`
* `classic.py`, `classic2.py`, `classic3.py`
* `pecl.py`, `pecl2.py`

I inspected the verdict table, verification standard and relevant section structure of `reviews/codex_scan6_decode_check.md`.

I read Section 2.1 of `reviews/codex_scan7_lean_audit_b4.md`.

I searched for `codex_scan5_fresh_check.md` and alternative filenames containing both `scan5` and `fresh`. I found no corresponding review.

I checked the relevant declarations and statements in:

* `DPLean/Core/GaussianMulti.lean`
* `DPLean/Core/GaussianProfile.lean`
* `DPLean/Core/GaussianTight.lean`
* `DPLean/Core/NormalCDF.lean`
* `DPLean/Core/Indist.lean`
* `DPLean/Renyi/Basic.lean`

There was no separate `DPLean/Gaussian/` directory in the inspected workspace.

I used the pre-existing local archives of the public repository's index, Paper 17 regression manuscript and `Paper17_SyntheticInference.lean`. I inspected the theorem mapping and relevant statements. I did not independently check every proof in that module.

### 5.2 External papers read

| Source | Material read |
|---|---|
| [2602.04895v2](https://arxiv.org/html/2602.04895v2) | Mechanism, amplification definition, Propositions 3.1, 3.2, 4.2, 4.3, Theorems 5.1 to 5.3, conclusion, regularity definition, relevant parts of Appendices C and E |
| [2612.18601v1](https://arxiv.org/html/2612.18601v1) | Introduction, related work, main theorem statements, Rényi testing envelope, relevant bibliography |
| [2506.05101](https://arxiv.org/abs/2506.05101) | Abstract |
| [2507.14684](https://arxiv.org/abs/2507.14684) | Abstract |
| [1805.06530](https://arxiv.org/pdf/1805.06530) | Classical guarantee, large-budget limitation, analytic Gaussian criterion |
| [1911.12060](https://arxiv.org/pdf/1911.12060) | Theorem 1, Remark 2, discussion of threshold values, Appendix B proof and relevant optimal-calibration material |
| [2012.10523](https://arxiv.org/pdf/2012.10523) | Main scale bounds, Theorem 5, Section 4 and relevant comparisons |
| [2306.02256](https://arxiv.org/pdf/2306.02256) | Relevant Gaussian guarantee statements and utility comparison |
| [2509.12958v1](https://arxiv.org/html/2509.12958v1) | Token mechanism, explicit adjacency and event inequality, experimental settings, contextual score details, implementation details, complete theoretical privacy appendix |
| [2509.12958v2](https://arxiv.org/html/2509.12958v2) | Sections 3.1 to 3.3, relevant experimental passages, Appendix G, complete Appendix H |
| [EMNLP 2026 publication](https://aclanthology.org/2026.emnlp-main.39.pdf) | Section 3.2, relevant unlearning passages, Section 4.5, Table 3, Appendix F, complete Appendix G |
| [2309.01243](https://arxiv.org/pdf/2309.01243) | Gaussian spectrum representation, Theorem 1, equal-covariance and covariance-change discussion |
| [2308.15250](https://arxiv.org/pdf/2308.15250) | Relative Gaussian mechanism passages, unequal-variance Rényi formula |
| [2301.00301](https://arxiv.org/pdf/2301.00301) | Data-dependent privacy passages and comparison of differing Gaussian covariance matrices |
| [1906.02830](https://arxiv.org/pdf/1906.02830) | Relevant smooth-sensitivity material |
| [2406.18972v1](https://arxiv.org/html/2406.18972v1) | Model configuration in Table 2 |
| [2512.01748v1](https://arxiv.org/html/2512.01748v1) | Targeted passages on adaptive token noise and source citation search |
| [2509.23246v1](https://arxiv.org/html/2509.23246v1) | Targeted citation search |
| [2609.29711](https://arxiv.org/abs/2609.29711) | Abstract and indexed passages |

### 5.3 Not read

* OpenReview.
* ePrint.
* Project Euclid.
* The full manuscript of 2609.29711.
* The full text of 2506.05101 and 2507.14684.
* A current remote copy of the separately named GitHub Paper 17 manuscript or its synthetic-inference TeX source.
* A complete current OpenAlex or Semantic Scholar citation graph.
* The original textbook proof of the classical Gaussian calibration.
* The source papers' training code, model checkpoints, private corpora and realized token probabilities.

The browser service could retrieve the relevant arXiv pages and the actual EMNLP proceedings paper. Its citation API requests were unavailable. Consequently the citation search is incomplete.

The prior-art verdicts record what I found through 24 December 2026. They do not establish publication priority.

### 5.4 Independent work performed

I wrote and executed three scripts under `scratch/night8/codex_s8_fresh/`.

| Script | Verification |
|---|---|
| `independent.py` | Independent 96-digit Gaussian radial integration, calibration roots, noncentral chi-square probabilities and directional event discrepancies |
| `enclosures.py` | 100-digit interval arithmetic, certification of the F1 integral, F2 threshold brackets and F3 Gaussian probability bounds |
| `check_score.py` | 250 matrix identity and inequality checks, plus 160 radial integral comparisons |

All three completed successfully.

The requested `uv run` invocation was blocked by cache permissions. The escalation request failed. I used an existing local Python environment containing the numerical libraries, with bytecode writing disabled.

I did not run `lake build`, compile Lean, change project source files, save downloaded papers, or terminate any processes.

The FULLY PROVED verdicts concern the mathematical proofs in this report. The new results have not been kernel-checked.