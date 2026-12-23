> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

[Full referee report, 112 lines](codex_night2_order_k_audit_full.md)

## Task 1. Theorem 1

**Verdict: correct.** I found no gap requiring repair.

| Statement | Verdict | Independent verification |
|---|---|---|
| (1) | Correct | Positive reweighting preserves stability. The diagonal rational function has simple nonpositive poles with positive residues. Differentiating the inclusion probability gives the covariance row sum. |
| Lemma 1, (7) | Correct | Total covariance gives the stated induction inequality. A negative covariance would force every remaining coefficient to be strictly positive, so the summation contradiction applies. |
| Lemma 2, (8) | Correct | Gaussian translation establishes monotonicity of \(g\). The count covariance gives exactly the required sum of deviations. |
| Lemma 3, (9) | Correct | The endpoint calculation and fourth derivative argument work throughout \(3/2\le p<2\), including \(p=3/2\). The covariance argument works for \(p\ge2\). |
| Lemma 4, (10) | Correct | The admissible class is compact, invariant under the required field variations, and closed under conditioning and marginalization. |
| Heat identity, (11) | Correct | Gaussian integration by parts and the quotient rule give precisely the stated drift coefficient. |
| Differential inequality, (12) | Correct | Both derivatives of the tilted marginal are correct. The covariance bound and scalar curvature inequality give the claimed sign. |
| Final comparison, (2) | Correct | Successive integration gives the product moment. The strictness argument for uniform fixed size is valid. |

### Maximum argument

For unnormalized integrals \(A=WB\), Gaussian integration by parts gives

\[
2W_{t_i}=W_{xx}+(2B_x/B-1)W_x,
\qquad B_x/B=h_i.
\]

At a positive penalized maximum, the two field directions give

\[
W_x=(m(q_j))_x,\qquad
W_{xx}\le(m(q_j))_{xx}.
\]

Decreasing the selected positive time gives \(W_{t_i}\ge\varepsilon\), including when that time equals its upper endpoint.

I checked the potentially problematic boundary cases individually.

* For \(q_i\in\{0,1\}\), the field curve is constant and \(W_{t_i}=0\).
* For \(C_{ij}=0\), the right side of (12) vanishes, which still contradicts the positive penalty.
* For \(q_j\in\{0,1\}\), the posterior is constant and (10) is equality.
* At \(t_i=0\), continuity follows from domination. The proof only differentiates positive times.
* Support faces allow both field directions because positive reweighting preserves support.
* The limit \(\varepsilon\downarrow0\) is pointwise. Convergence of maximizing indices is unnecessary.

### Counterexample search

I used whole-line trapezoidal integration under the product measure weighted by \(Y^p\), shifted Gaussian mixture sampling, scrambled Sobol integration and exact overlap sums.

| Test | Result |
|---|---:|
| Unequal signal comparisons, \(n=2,3\) | 750 passed |
| Additional comparisons, \(n=4,5,6\) | 360 passed |
| Individual posterior comparisons | 1,950 passed |
| Increasing event covariance checks | 68,040 passed |
| Heat identity checks | 444 passed |

The search included determinantal laws, weighted spanning trees, their marginals and externally reweighted uniform fixed-size laws. I tested all six requested orders, with signals ranging from \(10^{-4}\) to \(6\).

The smallest posterior log gap required higher precision. Two integration meshes at 55 decimal digits agreed on

\[
1.20822189811007\times10^{-15}.
\]

The maximum normalized residual in (11) was \(1.78\times10^{-15}\).

The smallest individual deviation \(h_i/p-q_i\) was \(-0.365698\). This confirms the importance of selecting one coordinate in Lemma 2.

## Task 2. Finite bounds

**Equation (3): correct.**

| Statement | Verdict | Verification |
|---|---|---|
| (13) | Correct | Independent replica variance calculation and exact polynomial interpolation reproduced the coefficient. |
| (15) | Correct | Both normalization factors and the sign of the logarithmic difference agree. |
| (16) | Correct | Both pairs follow from Jensen under the respective probability measures. |
| (17) | Correct | The conditional expectation ratio and both concavity arguments hold. |
| (18) | Correct | The conditional binomial representation, variance identity, likelihood ratio ordering and derivative estimate all hold. |
| (19) | Correct | The quadratic bound in \(\rho\) and persistence at larger orders follow as claimed. |

For the conditional variance identity, summing the consecutive mass recurrence gives

\[
(1-x)(1-y)\mathbb E J^2
=xy(kd-nm+\mathbb E J^2).
\]

Using \(kdxy=\mu^2\), \(nxy=\mu z\) and \(1-x-y=\rho\) yields exactly

\[
\rho\operatorname{Var}J=(\mu-m)(\mu+\rho m).
\]

The subsequent variance comparison gives

\[
z(\log K)'\le2\rho.
\]

Integration from zero establishes (18). Consequently,

\[
C\ge pv\alpha^2\psi(\ell),\qquad
\log\mathbb E_QW^p\le2\alpha\psi(\ell).
\]

The sufficient condition \(p(p-1)v\ge2\), combined with Theorem 1, gives the upper endpoint in (3).

### Independent numerical checks

I integrated out the common Gaussian mean and evaluated the residual likelihood through elementary symmetric polynomial recursion. Small signals used three exact moment controls.

* All 60 upper endpoint tests across 15 pairs with \(n\le40\) gave positive gaps.
* All 15 tests below the lower endpoint gave negative gaps.
* The conditional variance and derivative identities passed 2,800 exact rational checks.
* Exact Bernstein coefficient calculations verified the second moment derivative inequality for all 400 pairs with \(2\le n\le40,\ k\le n/2\).
* The maximum absolute logarithmic residual in (15) across 13,440 input vectors was \(6.83\times10^{-13}\).

At \(n=40,k=1,a=0.75,p=1.5\), Monte Carlo alone was inconclusive. Independent Laplace transform integration gave \(\Delta=1.42855105\times10^{-6}\).

## Task 3. Equation (14)

**Correct, including strictness.**

I independently enumerated partitions of up to six omitted indices and interpolated the exact cumulants. The resulting cubic coefficient is

\[
-\frac{R(6n^4-30n^3+43n^2-20n+3)}
{12n^5(n-1)}.
\]

Substitution of \(n=x+3\) gives the stated positive polynomial. Continuity in \(p\) at a fixed sufficiently small positive signal proves strictness for the infimum.

All four numerical critical-order tests at \(n=3,4,20,40\) gave negative gaps.

## Task 4. Dense asymptotic

| Statements | Verdict |
|---|---|
| (4), (25), (26) | Correct |
| (20), (21) | Correct |
| (22), (23), (24) | Correct |
| (5), (6) | Correct at the requested level of review |

I checked the limiting regimes \(b/H\to0\), \(b/H\to\lambda\in(0,\infty)\), and \(b/H\to\infty\), including bounded \(d\) and arbitrarily small positive signals. I found no unverified step that affects the claimed asymptotic.

## Exact hypotheses

**Theorem 1**

* Finite \(n\ge1\) and a probability law on subsets of the coordinates.
* Under every strictly positive finite external field, all off-diagonal covariances are nonpositive and every covariance row sum is nonnegative.
* Independent standard Gaussian noises with deterministic finite \(a_i\ge0\) and centering \(-a_i^2/2\).
* Original marginal inclusion probabilities \(q_i\) in the product comparison.
* Real finite \(p\ge3/2\).

Strong Rayleigh stability suffices. Deterministic coordinates, support zeros and zero signals are allowed. For uniform \(k\)-subsets with \(1\le k<n\), strictness holds exactly when at least two signals are positive.

**Bound (3)**

* Integers \(n\ge2\) and \(1\le k<n\).
* Uniform sampling over all \(k\)-subsets.
* The same independent Gaussian model with one common finite signal \(a>0\).
* The threshold defined through every real \(p\ge r\) and every \(a>0\).
* \(v=k(n-k)/n\).

All numerical checks are diagnostic. The proof verdicts follow from the analytical calculations. All review files and computational results are confined to `scratch/codex_night2j/`.