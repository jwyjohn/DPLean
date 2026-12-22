> Note for this repository: this is the original text of the review. `CLAIM.md`, `BLUEPRINT.md`, `BLUEPRINT2.md` and the files in `scratch/` are working files. They are not in this repository. The findings were applied after the review.

# 1. Findings

## CRITICAL

**C1. Conditional independence is essential.**  
`CLAIM.md`, lines 3–7. `BLUEPRINT.md`, lines 4–6.

The claim requires independent local randomization conditional on the inputs, and a uniform permutation independent of the reports and inputs. The product measures in Step 3 already rely on these assumptions.

Without independent local randomness, the claim is false. Let the input alphabet be binary, let every other input be zero, and let all users share a uniform random bit \(B\). Each user reports
\[
Y_i=X_i\oplus B.
\]
Every individual randomizer is \(0\)-DP. For every \(n\ge2\), the shuffled reports are all identical exactly when \(X_1=0\). Consequently, for uniform \(X_1\),
\[
I(X_1;Z)=\log 2.
\]

**Fix.** State both independence assumptions explicitly. Under the usual interpretation of the shuffle model, they already hold.

## MAJOR

**M1. The mutual information identity fails on arbitrary measurable spaces.**  
`BLUEPRINT.md`, lines 4–6, 18–22, 37–43.

The setting needs a measurable input space and a probability kernel \(K\). Even with those assumptions, the identity
\[
D(\mu\otimes K\Vert \mu\otimes\bar K)
=\int D(K_d\Vert\bar K)\,d\mu(d)
\]
can fail on arbitrary measurable output spaces.

Here is a counterexample with bounded likelihood ratios.

Take \(X=[0,1]\) with Lebesgue measure, and
\[
Y=\{-1,1\}^{[0,1]}
\]
with the product sigma algebra and fair product measure \(Q\). For \(0<c<1\), define
\[
\frac{dK_d}{dQ}(y)=1+c\,y_d.
\]

Every measurable output event depends on at most countably many coordinates. Consequently, for every measurable \(A\subseteq Y\),
\[
K_d(A)=Q(A)
\]
outside a countable set of \(d\). This defines a measurable kernel satisfying pure DP with \(E=(1+c)/(1-c)\).

The joint law is exactly \(\mu\otimes Q\), so its mutual information is zero. Nevertheless, every individual conditional divergence equals
\[
\frac{1+c}{2}\log(1+c)+\frac{1-c}{2}\log(1-c)>0.
\]

There is an additional measurability problem. Replacing \(c\) by \(c\,1_H(d)\), where \(H\) is a nonmeasurable subset of \([0,1]\), still defines a measurable kernel, while the conditional divergence becomes nonmeasurable.

**Fix.** For the blueprint's integral identities, assume a countably generated output sigma algebra and a measurable probability kernel. For the general measurable-space theorem, use joint KL and finite measurable partitions. The proof in Section 4 below includes this extension.

This distinction matters for the repository's `mutualInfo` definition, which uses joint KL.

**M2. Claim 3 does not follow directly from the displayed proof of Theorem U.**  
`CLAIM.md`, lines 21–23. `BLUEPRINT.md`, lines 43–48.

Theorem U replaces every individual reference-dependent constant \(J_s\) by \(C^*\). That establishes the universal bound but discards the information needed for the comparison with the average homogeneous coefficient.

There is a direct repair within the blueprint. Retain the \(J_s\) in the quadratic term and use
\[
\mathbb E_{N_0}\frac{W_s^2}{\bar W}
=1+\mathbb E_{N_0}\frac{(W_s-\bar W)^2}{\bar W}
\le 1+\frac{4E(E-1)^2}{|U|}.
\]
Averaging over uniformly chosen subsets \(S\) of the prescribed size gives the claimed comparison at first order.

The independent proof in Section 4 establishes the stronger relative error \(O_E(1/n)\).

**M3. Claim 2 requires an attainment argument.**  
`CLAIM.md`, lines 17–19. `BLUEPRINT.md`, lines 55–60.

Approximating two real fractions by \(i/k,j/k\) proves that the supremum is \(C^*\). It does not establish a maximum among finite mechanisms.

For unrestricted alphabets, exact attainment follows by replacing \(\mathbb Z/k\mathbb Z\) with the circle \(\mathbb R/\mathbb Z\), using Haar probability measure and translated intervals of the optimal lengths. Every calculation in Step 5 then holds exactly.

The distinction is genuine. For \(E>3\), equality forces the high-class inclusion probability
\[
q=\frac1{1+\sqrt{1+E}}.
\]
For a finite optimal design, its high-class incidence matrix \(A\) would admit probability vectors \(w,\mu\) satisfying
\[
Aw=q\mathbf1,\qquad A^\top\mu=q\mathbf1.
\]
The first system, including normalization and nonnegativity, has rational coefficients. The second system forces \(q\) to be the same for every feasible solution of the first system, by multiplication by \(\mu^\top\). A nonempty rational polytope has a rational point, so \(q\) must be rational. At \(E=4\), this is impossible.

**Fix.** State a supremum for finite alphabets and a maximum for unrestricted alphabets. Theorem L already has the correct finite-alphabet quantifiers.

## MINOR

**m1. The common part in Step 2 needs an existence proof.**

Fix a genuine reference law \(R=K_{x_0}\), write \(h_d=dK_d/dR\), and take the essential infimum
\[
a=\mathop{\rm ess\,inf}_d h_d.
\]
Then \(1/E\le a\le1\), and pairwise DP gives
\[
a\le h_d\le Ea
\]
almost everywhere for each \(d\). Set
\[
\gamma=\int a\,dR,\qquad dQ=\frac a\gamma\,dR.
\]
This gives exactly the common part used in the blueprint.

The essential infimum avoids an unjustified intersection of uncountably many full-measure sets.

**m2. The reference hypothesis in Step 2 is sufficient.**

Every \(R_s=K_{x_s}\) is admissible. The same certificate also works for any mixture of the randomizer's laws, since mixtures preserve the common envelope. An arbitrary unrelated reference measure would invalidate the argument.

**m3. Step 4 needs conditional expectation notation.**

The right sides of lines 41–42 contain random weights. The inequalities at that point are conditional on the coordinates in \(U\cup\{i_0\}\). The subsequent averaging is correct.

**m4. Claim 4 lacks its promised explicit constant.**

The choice \(|U|\approx\sqrt m\) and the unfinished expression for \(m\le1\) do not supply an explicit \(K(E)\).

Section 4 proves the stronger bound
\[
S_n\le \frac{C^*}{2n}
+\frac{C^*}{n^2}
\left(1+\frac{8E(E-1)^2}{E+1}\right)
\]
for every \(n\ge1\).

**m5. Endpoint conventions.**

At \(E=1\), all laws coincide and all information quantities vanish. The design's formula for \(\alpha\) and the ratio \(C^*/v\) are undefined there. The latter has continuous extension \(1\).

The numerical statement \(0.81\le C^*/v\le1\) is correct for \(E>1\). Its minimum is approximately \(0.8148305565\).

**m6. The covariance inverse in Claim 3 is singular in full coordinates.**

Use the Moore–Penrose inverse on the zero-sum subspace, or delete one common-support coordinate from both covariance matrices.

# 2. Verdict per theorem

## Step 1. Certificate

**Correct for every \(E\ge1\).**

Write \(s=s^*\) and subtract \(s(x-1)\) from the left side of (1). The unconstrained maximizing point is
\[
x_*=\frac{(E+1)m-s}{2},
\]
and the maximum is
\[
F(m)=\frac{((E+1)m-s)^2}{4}-Em^2+s.
\]
Its quadratic coefficient is \((E-1)^2/4\ge0\).

For \(1\le E\le3\),
\[
F(1)=\frac{(E-1-s)^2}{4}
=F(1/E)
=\frac{(1-1/E+s)^2}{4}
=C^*.
\]
Convexity proves the bound.

For \(E\ge3\), put \(t=\sqrt{1+E}\). The transition point is
\[
m_0=\frac{s}{E-1}=\frac{t-1}{t+1}\in[1/E,1].
\]
On \([1/E,m_0]\), the constrained maximum is \(s(1-m)\), bounded by
\[
s(1-1/E)=C^*.
\]
On \([m_0,1]\), convexity gives the result from
\[
F(m_0)=s(1-m_0)\le C^*,\qquad F(1)=C^*.
\]

The branch transition and both slopes are correct.

## Step 2. Extremal problem

**Correct subject to M1 and M3.**

The quadratic inequality follows from
\[
(r_d-\gamma)(r_d-E\gamma)\le0.
\]
The substitution \(m=\gamma/\rho,\ x=\bar r/\rho\) satisfies precisely the certificate's domain. Multiplication by \(\rho\) and integration cancel the affine term because both densities integrate to one.

The subtraction of the two chi-square divergences is also correct.

## Step 3. Heterogeneous lift

**Correct.**

The proposed arrangement is a permutation of the original product laws. Its displayed density has the correct numerator and denominator in all three affected slots.

For fixed \(z_{i_0}\), define
\[
a_u=\frac{\rho_u(z_{i_0})}{|U|\bar q(z_{i_0})}.
\]
Then
\[
\sum_u a_u=1,\qquad
W_s=\sum_u a_u\frac{\rho_s(z_u)}{\rho_u(z_u)}.
\]

This proves all of the following.

* \(W_s\) depends only on \(U\cup\{i_0\}\). The index \(s\) determines which fixed density is evaluated at \(z_u\).
* \(1/E\le W_s\le E\).
* Conditional on \(z_{i_0}\), the summands are independent under \(N_0\).
* The conditional mean is one.

For \(H\in[1/E,E]\) of mean one,
\[
\operatorname{Var}(H)\le(E-1)(1-1/E)=\sigma^2.
\]
Consequently,
\[
\begin{aligned}
\operatorname{Var}(W_s\mid z_{i_0})
&=\sum_u a_u^2\chi^2(R_s\Vert R_u)\\
&\le \sigma^2\max_u a_u\\
&\le\frac{(E-1)^2}{|U|}.
\end{aligned}
\]

The different \(W_s\) can be dependent. The blueprint never needs their mutual independence.

## Step 4. Information bound

**Correct, including the signs and constants.**

With \(\phi(x)=x\log x+1-x\), the golden formula follows by expanding the logarithms relative to \(N\).

The exact identity
\[
\phi(1+x)=
\frac{x^2}{2}-\frac{x^3}{6}
+x^4\int_0^1\frac{t^2(1-t)}{1+tx}\,dt
\]
proves both Taylor inequalities for \(x\ge-1\). The integral lies in \([0,1/3]\), including the endpoint by continuity.

The change of measure \(dN=\bar W\,dN_0\) leaves the conditional product law of the \(S\)-coordinates unchanged.

For centered summands \(X_s=h_{d,s}-1\),
\[
-(1-1/E)X_s^2\le X_s^3\le(E-1)X_s^2.
\]
The upper bound for \(\phi(t_d)\) uses the negative third-moment bound. The lower bound for \(\phi(\bar u)\) uses the positive third-moment bound. Their combined coefficient is exactly
\[
\frac{\sigma^2(E-1/E)}6.
\]

For \(X=\sum_s\lambda_sX_s\), conditional independence gives
\[
\mathbb E X^4
\le (E-1)^2\sigma^2\ell^2\Lambda
+3\sigma^4\ell\Lambda.
\]
Here \(\Lambda^2\le\ell\Lambda\). This verifies the two fourth-moment terms.

Finally, writing \(k=|S|\),
\[
\begin{aligned}
\mathbb E_N\Lambda
&=\frac1{k^2}\mathbb E_{N_0}
\frac{\sum_s W_s^2}{\bar W}\\
&=\frac1k\left(
1+\mathbb E_{N_0}
\frac{k^{-1}\sum_s(W_s-\bar W)^2}{\bar W}
\right)\\
&\le \frac1k\left(1+\frac{E(E-1)^2}{|U|}\right).
\end{aligned}
\]
The last step uses the minimizing property of the sample mean for squared deviations.

## Theorem U

**Valid as displayed for every admissible split**, with the independence and measurability qualifications above.

Its \(O_E(n^{-3/2})\) consequence is correct. An explicit stronger consequence appears below.

## Theorem U0

**Valid for every \(n\ge1\).**

In the homogeneous case the shuffled density relative to \(R^{\otimes n}\) is exactly the average of the \(n\) likelihood ratios. All weights equal \(1/n\), giving the stated formula directly.

The same moment calculation in the opposite direction proves
\[
\left|I-\frac{J}{2n}\right|
\le
\frac1{n^2}\left(
\frac{\sigma^2(E-1/E)}6+\sigma^4+
\frac{(E-1)^2\sigma^2}{3n}
\right).
\]

## Step 5 and Theorem L

**Valid.**

On a low symbol, the possible likelihood ratios relative to the reference are \(1/E,1\). On a high symbol they are \(1,E\). Every pair of inputs, including the reference input, therefore satisfies the DP inequality.

Writing \(p=i/k,\ q=j/k\), normalization follows from
\[
\alpha a+(1-\alpha)b=1.
\]
Since \(a\le1\le b\),
\[
\alpha=\frac{b-1}{b-a}\in[0,1]
\]
whenever \(b>a\).

The two variances give
\[
J=\alpha(1-a)(a-1/E)
 +(1-\alpha)(b-1)(E-b),
\]
which simplifies to the blueprint's expression.

The exact optimal fractions are
\[
(p,q,\alpha)=
\begin{cases}
\displaystyle
\left(\frac{3-E}{4},\frac{E+1}{4E},\frac12\right),
&1<E\le3,\\[6pt]
\displaystyle
\left(0,\frac1{1+\sqrt{1+E}},
1-\frac1{\sqrt{1+E}}\right),
&E\ge3.
\end{cases}
\]

All three parameters belong to \([0,1]\). Substituting them gives respectively
\[
J=\frac{(E^2-1)^2}{16E^2},
\qquad
J=\frac{(E-1)^2}{(1+\sqrt{1+E})^2}.
\]
Both equal \(C^*\).

For any \(c<C^*/2\), choose one finite design with \(J>2c\). The homogeneous remainder bound then proves \(I>c/n\) for all sufficiently large \(n\), with that same fixed design.

# 3. Numerical checks

I wrote and ran two independent numerical programs.

* check.py (local file, not included) enumerates shuffled histograms using exact integer probability weights and evaluates the logarithms numerically.
* projection.py (local file, not included) checks the matrix coefficient, the signed-measure identity used below, and the individual information inequalities.

All generated code is confined to `scratch/codex_sharp/`. I did not run `lake build`.

## Exhaustive finite enumeration

The tested families included binary output probabilities with denominator 8, ternary probabilities with denominator 6, two or three distinct input laws, uniform and asymmetric priors, all background compositions in the respective small grids, and cyclic designs with \(2\le k\le5\).

The cyclic tests included \(E=1.01,1.25,1.5,2,2.999,3,3.001,4,8,15,35\).

Results:

* **Theorem U:** 168,197 evaluations, zero violations. Largest observed ratio of information to upper bound was \(0.59438169\).
* **Theorem U0:** 16,160 small-sample evaluations, zero violations. Largest ratio was \(0.99452654\).
* **Homogeneous two-sided remainder:** 14,748 evaluations, zero violations.
* **Extremal certificate:** 5,314 reference-dependent evaluations, zero violations beyond floating-point rounding.
* **Heterogeneous matrix comparison:** 52,123 evaluations, zero violations beyond floating-point rounding.
* **New two-sided bound in Section 4:** 52,123 evaluations, zero violations.

I also tested 12,000 additional randomly generated channels and background distributions against the matrix inequalities. The largest observed ratio of \(J/C^*\) was \(0.99995431\).

## Lower-bound mechanisms

For larger \(n\), I evaluated the exact finite binomial and multinomial sums associated with the design. These calculations were independently compared against histogram enumeration for small \(n\).

The following values are \(2nI\), with \(n=8,128,1024\), respectively.

* \(E=2,\ (k,i,j)=(8,2,3)\).  
  \(0.13819940,\ 0.14048944,\ 0.14060817\).  
  Exact \(J=C^*=0.140625\).

* \(E=3,\ (k,i,j)=(3,0,1)\).  
  \(0.42661498,\ 0.44365385,\ 0.44434770\).  
  Exact \(J=C^*=4/9\).

* \(E=4,\ (k,i,j)=(100,0,31)\).  
  \(0.81743639,\ 0.85812414,\ 0.85926519\).  
  \(J=0.85941964,\ C^*=0.85942353\).

* \(E=8,\ (k,i,j)=(4,0,1)\).  
  \(2.76256002,\ 3.06527283,\ 3.06292608\).  
  Exact \(J=C^*=3.0625\).

* \(E=35,\ (k,i,j)=(7,0,1)\).  
  \(13.40230139,\ 24.24711353,\ 23.67493704\).  
  Exact \(J=C^*=23.59183673\).

The \(E=8\) and \(E=35\) examples also refute a hypothetical finite-sample inequality \(2nI\le C^*\).

## Heterogeneous matrix limit

I used the three rows
\[
R_1=(4,1,1)/6,\quad
R_2=(1,4,1)/6,\quad
R_3=(1,1,4)/6
\]
with prior \((1,2,3)/6\) and equal numbers of the first two background laws.

The matrix prediction and homogeneous average are
\[
T=0.65238095238,\qquad
\frac{J_1+J_2}{2}=0.71354166667.
\]

Exact histogram enumeration gives
\[
\begin{array}{c|r}
n&2nI\\ \hline
9&0.65861719462\\
33&0.65649806400\\
65&0.65462898068\\
129&0.65354890015
\end{array}
\]

The predicted coefficient agrees with the observed convergence.

The separate verification of the signed-measure identity below covered 675 configurations, including five interpolation parameters. The largest absolute discrepancy in the histogram likelihood ratios was \(1.72\times10^{-15}\).

# 4. A stronger proof for heterogeneous users

There is a direct proof with **relative error \(O_E(1/n)\)**. It also establishes the matrix formula and Claim 3. It avoids the partition into \(S,U\) and the third- and fourth-moment estimates.

## Theorem

Let \(m=n-1\ge1\), let \(R_1,\ldots,R_m\) be the background laws, and put
\[
R_*=\mathbb E_d K_d,\qquad
\Delta_d=K_d-R_*.
\]

For finite output alphabets, define
\[
\Sigma=\frac1m\sum_{i=1}^m
\bigl(\operatorname{diag}(R_i)-R_iR_i^\top\bigr),
\quad
C=\mathbb E_d[\Delta_d\Delta_d^\top],
\quad
T=\operatorname{tr}(\Sigma^\dagger C).
\]

Write
\[
D_E=\frac{4E(E-1)^2}{E+1}.
\]

Then
\[
\boxed{
\frac{T}{2(m+E)}
\le I
\le
\frac{T}{2m}\left(1+\frac{D_E}{m}\right).
}
\tag{3}
\]

Moreover,
\[
\boxed{
T\le\frac1m\sum_{i=1}^m J_i\le C^*.
}
\tag{4}
\]

Consequently,
\[
2nI=T\bigl(1+O_E(1/n)\bigr)
\]
uniformly over the randomizer, input law, output alphabet and background inputs. When \(T=0\), (3) gives \(I=0\) exactly.

## Proof

### A. Interpolate the target law

Fix \(d\), abbreviate \(\Delta=\Delta_d\), and let
\[
R_0=R_*+t\Delta,\qquad 0\le t\le1.
\]

Let \(P_t\) be the shuffled law with target \(R_0\) and backgrounds \(R_1,\ldots,R_m\). By linearity,
\[
P_t=\bar P+t(P_d-\bar P).
\]

Define
\[
\mathcal F_t=\sum_z
\frac{(P_d(z)-\bar P(z))^2}{P_t(z)}.
\]

Twice differentiating \(D(P_t\Vert\bar P)\) and integrating gives
\[
D(P_d\Vert\bar P)
=\int_0^1(1-t)\mathcal F_t\,dt.
\tag{5}
\]

The first derivative at zero vanishes because the signed measure has total mass zero. Pairwise DP ensures common support throughout the interpolation.

It suffices to bound \(\mathcal F_t\) uniformly in \(t\).

### B. Choose the optimal linear statistic

Remove zero-probability output symbols and solve
\[
\Sigma f=\Delta
\]
on the zero-sum subspace.

Define
\[
g_i=f-\mathbb E_{R_i}f,\qquad
v_i=\mathbb E_{R_i}g_i^2,\qquad
V=\frac1m\sum_{i=1}^m v_i.
\]

These definitions imply
\[
\frac1m\sum_{i=1}^m g_iR_i=\Delta,
\tag{6}
\]
as an identity of signed measures, and
\[
V=f^\top\Sigma f
=\Delta^\top\Sigma^\dagger\Delta.
\tag{7}
\]

For \(V=0\), the conditional divergence is zero. Assume \(V>0\) below.

### C. Lower bound

Use the observable symmetric statistic
\[
L(z)=\sum_{i=0}^m f(z_i).
\]

Under \(P_t\),
\[
\operatorname{Var}(L)
=mV+\operatorname{Var}_{R_0}(f).
\]

Since \(R_0\le E R_i\),
\[
\operatorname{Var}_{R_0}(f)
\le\mathbb E_{R_0}(f-\mathbb E_{R_i}f)^2
\le E v_i.
\]
Average over \(i\) to obtain
\[
\operatorname{Var}_{P_t}(L)\le(m+E)V.
\]

The difference in expectations under \(P_d\) and \(\bar P\) is
\[
\int L\,d(P_d-\bar P)=\Delta^\top f=V.
\]

Cauchy–Schwarz now gives
\[
V^2\le \mathcal F_t(m+E)V,
\]
hence
\[
\mathcal F_t\ge\frac{V}{m+E}.
\tag{8}
\]

### D. Construct a signed lift for the upper bound

Work under the independent product measure
\[
N=R_0\otimes R_1\otimes\cdots\otimes R_m.
\]

Write \(r_i\) for the probability masses. Define
\[
G=\frac1m\sum_{i=1}^m g_i(z_i).
\]

For \(1\le i\le m\) and \(0\le j\le m,\ j\ne i\), define
\[
B_{ij}
=g_i(z_i)
\frac{r_i(z_j)-r_0(z_j)}{r_j(z_j)}
\frac{r_j(z_0)}{r_0(z_0)}.
\]
In particular, when \(j=0\), the last factor is one.

Set
\[
B=\frac1{m^2}\sum_{i=1}^m\sum_{j\ne i}B_{ij}.
\]

Let \(\mathcal S\) denote uniform shuffling, acting linearly on signed measures. The key identity is
\[
\boxed{\mathcal S((G+B)N)=P_d-\bar P.}
\tag{9}
\]

To verify it, fix \(i\).

The signed measure \(g_i(z_i)N\) places \(g_iR_i\) in slot \(i\) and \(R_0\) in slot zero.

For \(j\ne0,i\), the signed measure \(B_{ij}N\) places

* \(g_iR_i\) in slot \(i\),
* \(R_i-R_0\) in slot \(j\),
* \(R_j\) in slot zero.

Exchanging slots zero and \(j\) leaves the shuffled law unchanged. Thus, after shuffling, every \(B_{ij}N\) has the same image as the signed measure with \(g_iR_i\) in slot \(i\), \(R_i-R_0\) in slot zero and the remaining background laws unchanged.

This is also exactly the \(j=0\) case.

Adding the contribution from \(G\) replaces \(R_0\) in slot zero by \(R_i\). Exchanging zero and \(i\) then places \(g_iR_i\) in the target slot with all original background laws restored.

Averaging over \(i\) and applying (6) proves (9).

The density of the shuffled signed measure is therefore a conditional expectation of \(G+B\). Jensen's inequality yields
\[
\mathcal F_t\le\mathbb E_N(G+B)^2.
\tag{10}
\]

### E. Bound the second moment

Independence gives
\[
\mathbb E_NG^2=\frac V m.
\]

Also,
\[
\mathbb E_N GB=0.
\tag{11}
\]

Indeed, for \(j\ne0\), the two factors involving coordinates \(i,j\) are centered and independent conditional on \(z_0\). For \(j=0\), the factor \((r_i-r_0)/r_0\) is centered under \(R_0\).

For the remaining second moment, condition on \(z_0\). Each \(B_{ij}\) with \(j\ne0\) is centered separately in the two independent coordinates \(i,j\). Each \(B_{i0}\) is centered in coordinate \(i\).

Consequently, cross terms vanish between different coordinate subsets. The only possible two-term groups are \(B_{ij},B_{ji}\) with positive \(i,j\). Applying \((a+b)^2\le2a^2+2b^2\) gives
\[
\mathbb E_NB^2
\le\frac2{m^4}\sum_i\sum_{j\ne i}
\mathbb E_NB_{ij}^2.
\tag{12}
\]

Put \(b=E-1\). The pairwise likelihood bounds imply
\[
\frac{|r_i-r_0|}{r_j}\le b,
\qquad
|r_i-r_0|\le\frac b{E+1}(r_i+r_0).
\]
Therefore
\[
\sum_y\frac{(r_i(y)-r_0(y))^2}{r_j(y)}
\le\frac{2b^2}{E+1}.
\tag{13}
\]
Furthermore,
\[
\sum_y\frac{r_j(y)^2}{r_0(y)}\le E.
\]

For \(j\ne0\), independence of the three coordinates gives
\[
\mathbb E_NB_{ij}^2
\le\frac{2Eb^2}{E+1}v_i.
\]
The same bound holds for \(j=0\) directly from (13).

There are exactly \(m\) choices of \(j\) for each \(i\). Substitution into (12) gives
\[
\mathbb E_NB^2
\le\frac{4Eb^2}{E+1}\frac V{m^2}
=\frac{D_EV}{m^2}.
\]

Combining this with (10) and (11) proves
\[
\mathcal F_t
\le\frac V m\left(1+\frac{D_E}{m}\right).
\tag{14}
\]

### F. Integrate and average

Integrating (8) and (14) against \(1-t\) in (5) yields
\[
\frac{V}{2(m+E)}
\le D(P_d\Vert\bar P)
\le\frac V{2m}\left(1+\frac{D_E}{m}\right).
\]

Averaging over \(d\) proves (3), since
\[
\mathbb E_dV
=\operatorname{tr}(\Sigma^\dagger C)=T.
\]

### G. Compare with homogeneous backgrounds

The variational identity
\[
V=\sup_f\left\{
2\Delta^\top f-\frac1m\sum_i\operatorname{Var}_{R_i}(f)
\right\}
\]
implies
\[
\begin{aligned}
V
&\le\frac1m\sum_i
\sup_f\{2\Delta^\top f-\operatorname{Var}_{R_i}(f)\}\\
&=\frac1m\sum_i\sum_y\frac{\Delta(y)^2}{R_i(y)}.
\end{aligned}
\]

Averaging over \(d\) gives
\[
T\le\frac1m\sum_i J_i.
\]
Step 2 bounds each \(J_i\) by \(C^*\). This proves (4).

For a homogeneous background \(R\), the variational formula gives equality \(T=J_R\).

### H. Arbitrary measurable output spaces

For each finite measurable partition \(\pi\) of the report space, apply the preceding proof to the coarsened randomizer. Write \(I_\pi,T_\pi\) for its two quantities.

Joint KL satisfies
\[
I=\sup_\pi I_\pi.
\]
This follows from approximation by the rectangle algebra on the input and report product space. Every finite family of report-coordinate sets can be refined into one common finite partition of the single-report space.

Define
\[
T=\sup_\pi T_\pi.
\]
Both inequalities in (3) have coefficients independent of the partition. Taking suprema proves (3) on arbitrary measurable output spaces as well.

For countably generated spaces this definition agrees with increasing finite-partition approximation. The upper bound \(T\le C^*\) holds without any joint-density selection.

### I. Explicit remainder and sharp limit

For \(n\ge2\), equations (3) and (4) give
\[
S_n\le
\frac{C^*}{2(n-1)}
\left(1+\frac{D_E}{n-1}\right).
\]

Since \(n/(n-1)\le2\),
\[
\boxed{
S_n\le\frac{C^*}{2n}
+\frac{C^*(1+2D_E)}{n^2}.
}
\]

For \(n=1\), the elementary inequality \(D\le\chi^2\) and Step 2 with reference \(\bar K\) give \(S_1\le C^*\), which is covered by the same bound.

The homogeneous lower-bound designs and (3) also yield, for \(n\ge2\),
\[
\boxed{
\frac{C^*}{2(n-1+E)}
\le S_n
\le
\frac{C^*}{2(n-1)}
\left(1+\frac{D_E}{n-1}\right).
}
\]

In particular,
\[
\boxed{\lim_{n\to\infty}2nS_n=C^*.}
\]

This proves Claims 1, 3 and 4 with a uniform relative error of order \(1/n\).

# 5. Known theorem giving \(C^*\) directly

I could not identify a published theorem giving this exact piecewise constant.

I checked the literature on shuffle mutual information, asymptotic privacy amplification, shuffle indices, and extremal local differential privacy channels. The directly relevant accessible paper, [Su, Cheng and Wang, *Mutual Information Bounds in the Shuffle Model*](https://arxiv.org/abs/2511.15051), states a different upper coefficient.

I could not independently retrieve the historical April 2026 version of ePrint 2026/667 during this review. I therefore cannot certify priority or rule out an equivalent theorem in that manuscript or subsequent work.