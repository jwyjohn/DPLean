> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Claim or equation | Verdict |
|---|---|
| Theorem A, simultaneous eventual equality | **Correct** |
| Theorem B, every balanced length | **Correct** |
| (1)–(2), sixth order obstruction | Correct |
| (3), Taylor integral, Beta identity and arbitrary \(U\) | Correct |
| (4)–(6), conditional count representation | Correct |
| (7), compactness and order restriction | Correct |
| (8), scalar inequality and derivatives | Correct |
| (9), local limit theorem and positive variance limits | Correct |
| (10)–(12), moment expansions and omitted counts | Correct |
| (13)–(15), cost estimates and uniform remainders | Correct |
| (16), bounded and unbounded time cases | Correct |
| (17)–(19), symmetry and time bound | Correct |
| (20), large posterior variance | Correct |
| (21)–(22), order reduction and mixed moments | Correct |
| (23)–(25), finite certificate and uniform majorant | Correct |
| Independent exact certificate | **Passed** |
| Independent numerical tests | **320 of 320 positive** |

[Full referee report](codex_night2_exact_order_k_audit_full.md) · Numerical enclosures · Independent exact certificate · Numerical implementation

## 1. Proof audit

I found no mathematical gap requiring repair in Sections 1 through 4, conditional on the earlier audited comparison theorem.

The full report contains the equation-by-equation derivations, including the following checks.

**Equation (3).** The normalized Taylor remainder has coefficients
\[
\frac{(2-\alpha)^{\overline j}}{3^{\overline j}},
\]
exactly the moments of the stated Beta distribution. Jensen gives the required lower bound on the remainder. Its negative sign in the subsequent expression for \(y^p\) produces the required upper bound. Completing the square works pointwise for every jointly defined \(U\) satisfying the stated integrability conditions.

**Compactness.** Every strict violation necessarily satisfies
\[
\frac18\le\alpha v<\frac2p.
\]
The upper restriction follows directly from (4) through (6) and the decreasing function \(\psi(x)/x^2\). The proof covers fixed and diverging \(k\), both possible limiting sampling proportions, both posterior variance regimes, all compatible order limits and all extended time limits.

**Equation (8).** The derivative identities are correct. In particular, the remaining algebraic inequality admits the explicit decomposition
\[
2\delta D'-2m(1-m)
=m(m-q)+(\delta-m)(\delta\rho-m+q)\ge0.
\]

**Equation (11).** Writing \(N_j=\binom nj\) and \(m_i=Ez^i\), my independent enumeration gives
\[
\begin{aligned}
(n-1)^4 EU^4
={}&N_2m_4^2+18N_3m_4\rho^2\\
&+36N_3m_3^2\rho+90N_4\rho^4 .
\end{aligned}
\]
The support multiplicities in the product estimate also give the claimed uniform bound. All subsequent remainder estimates survive the sparse regime.

**Strict limiting gaps.** The positive posterior variance argument has the strict entropy gap \(\psi(e)/2<e^2/4\). In the bounded time, vanishing variance regime, the most delicate fixed case \(k=2\) has upper limiting coefficient at most \(1/2+16/15<2\). The diverging time argument retains a separation of at least \(1/3-o(1)\) after normalization by \(\eta\).

## 2. Exact certificate

I reconstructed the polynomials from the report before reading the supplied certificate. The independent implementation computes the mixed moments directly from coordinate multiplicities and uses a direct Bernstein basis transformation for the sign checks.

| Polynomial family | Polynomials | Coefficients | Negative | Zero |
|---|---:|---:|---:|---:|
| (23) | 1 | 27 | 0 | 1 |
| (24) | 124 | 8,302 | 0 | 62 |
| (25) | 2 | 130 | 0 | 1 |
| **Total** | **127** | **8,459** | **0** | **64** |

Every zero occurs at the constant coefficient of an interval beginning at zero. All remaining coefficients are strictly positive.

The comparison program established exact rational polynomial equality with the supplied certificate in all 127 cases.

## 3. Independent numerical tests

I tested \(p_0=1+c(k,T)\) and \(p_1=p_0+10^{-4}\) at sixteen signals from \(0.02\) through \(6\).

The entries below are lower bounds on the smallest log gap across the tested signals, rounded downward.

| \((k,T)\) | At \(p_0\) | At \(p_1\) |
|---|---:|---:|
| (2,4) | 9.479e-14 | 4.840e-13 |
| (2,5) | 1.037e-13 | 4.460e-13 |
| (3,6) | 4.684e-14 | 3.772e-13 |
| (3,7) | 5.523e-14 | 3.665e-13 |
| (2,8) | 5.504e-14 | 2.503e-13 |
| (4,8) | 3.056e-14 | 3.371e-13 |
| (5,10) | 2.255e-14 | 3.163e-13 |
| (2,50) | 4.755e-16 | 7.974e-15 |
| (10,30) | 1.183e-14 | 2.239e-13 |
| (20,40) | 4.480e-15 | 2.662e-13 |

The numerical method bounds the fractional uniform-law moment using integer conditional-count moments and Hermite interpolation with signed remainders. It uses 92-digit interval arithmetic, explicit Gaussian integration error bounds and integer convolution. The balanced \((20,40)\) case additionally uses an exact finite Fourier reduction.

The smallest gap occurred at \((2,50),p_0,a=0.02\), with enclosure
\[
4.75579132904367\times10^{-16}
\le\Delta\le
4.75579132904370\times10^{-16}.
\]

The maximum relative midpoint error bound across all tests was below \(1.972\%\). At \(a=0.02\), every relative midpoint error bound was below \(3.38\times10^{-12}\). The full report derives the error allowances and records their dependence on interval arithmetic.

## 4. Exact statement for quotation

> Let \(Z_1,\ldots,Z_T\) be independent standard normal variables, let \(\xi_i=\exp(aZ_i-a^2/2)\) with a common \(a>0\), and set \(q=k/T\), \(X=e_k(\xi_1,\ldots,\xi_T)/\binom Tk\) for the uniform law on \(k\)-subsets and \(Y=\prod_{i=1}^T(1-q+q\xi_i)\) for independent Bernoulli inclusion. There exists an absolute integer \(T_0\) such that for all integers \(T\ge T_0\) and \(1\le k\le T/2\), and also for all integers \(T=2k\ge2\) and for \(k=1,\ T\ge2\), the smallest order \(r\ge1\) for which \(\mathbb E X^p\le\mathbb E Y^p\) holds for every real \(p\ge r\) and every \(a>0\) is \(p_*(k,T)=1+(T-k)/(2k(T-1))\). For every fixed \(1<p<p_*(k,T)\) the inequality reverses strictly for all sufficiently small positive \(a\). The same threshold holds for products over any positive finite number of independent epochs with the same \(k,T\) and common signal. The upper comparison also holds with different positive signals across independent epochs, each signal common within its epoch.

Theorem A provides an existential cutoff. The unrestricted finite asymmetric case \(2\le k<T/2\) remains open under these two proofs.

All audit files are confined to `scratch/codex_night2o/`. No project files were edited, no repository content was transmitted externally, and `lake build` was never invoked.