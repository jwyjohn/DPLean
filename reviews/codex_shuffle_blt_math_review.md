### S1. Correct after a small fix

**Minor, lines 61–64.** Define \(0\Delta_0=0\). When \(|V|=k\ge1\), define \(f_u=k\Delta_k(V\setminus\{u\},(h,z))\) directly. The displayed expression currently invokes an undefined \(N_k\) with coefficient zero. The empty-set case occurs at the final step of any run, including \(n=1\). Use the one-step argument with \(f=0,c=0\) and omit the residual integrals.

Everything else checks out. Splitting at \(\{\alpha\ge\beta'\}\) proves \(M\le R_u\), including singular residuals. Since \(\alpha+\beta'=1\) almost everywhere, the density denominator is positive almost everywhere. The argument works separately at each history, without jointly measurable density choices.

The convexity calculation, uniform injections, permutation recursion, both exterior \(\gamma\) ranges and comparison density are correct. Tightness holds under H1–H3.

### S2. Correct after adding the Blackwell argument

**Moderate omission.** All hockey-stick inequalities imply convex ordering of the likelihood ratios. Strassen's martingale coupling then gives a single randomized post-processing kernel from the comparison counts to the transcript. The construction works for arbitrary measurable transcript spaces. Handle \(\varepsilon_0=0\) separately by equality of laws.

This establishes exactly the original FMT Theorem 3.1 for every divergence satisfying data processing.

- **Theorem 3.2:** correct, with its original constants.
- **Corollary 4.3:** correct, including the original range \(\alpha<n/(16\varepsilon_0e^{\varepsilon_0})\). I verified this independently from the count distribution.
- **Theorem 5.2:** false. See the counterexample below.

### S3. Correct

For the blueprint example, take \(\gamma=3\) and the ordered event \(S=\{AA,AD,DA\}\).

| Experiment | \(P(S)\) | \(Q(S)\) | Maximum hockey-stick divergence |
|---|---:|---:|---:|
| Actual shuffle | \(173/500\) | \(1/10\) | \(23/500\) |
| Merged comparison, optimal event \(AA\) | \(1/25\) | \(1/100\) | \(1/100\) |

The decomposition in FMT (4) uses \(Q_1^0=\delta_A,Q_1^1=\delta_B\), with residual distributions \((16/25,9/25)\) and \((1/10,9/10)\) on \(C,D\). Moreover, \(\mathrm{TV}\le3p_R\) forces \(p_R\ge1/10\). Thus \(p_R=p^*=1/10\), directly refuting Lemma 3.5.

**Minor qualification for Wang et al.** Their variation hypothesis covers every input pair. The ordinary row has TV \(27/50\) from either special row. Use a binary input domain for the first randomizer and a constant ordinary distribution for the second.

**Independent counterexample to FMT Theorem 5.2 and Wang Theorem 4.7.** Take ordinary four-category randomized response, \(e^{\varepsilon_0}=4\), datasets \((A,C),(B,C)\), and \(\gamma=3\). The event \(\{AA,AC,CA\}\) gives \(3/49\), exceeding the claimed comparison divergence \(2/49\). Here \(p^*=1/7\).

### B. Correct

The conjecture requires both normalized squared errors at radius \(e^{-1/n}\). The first alone implies, for \(n\ge2\),

\[
\boxed{d\ge\frac{\log^2(n/2)}{4\pi^2}-\frac12.}
\]

The degree convention, partial fractions, Cauchy projection, interval transformation and complex-root inequality all check out. The logarithmic integral is exactly \(4\sum_{j\ge0}(2j+1)^{-2}=\pi^2/2\).

Cancel common factors first. Circle zeros of \(r\) violate the first bound. Circle poles violate the second. Isolated logarithmic singularities in step 5 are integrable. Complex coefficients pose no difficulty.

### Independent numerical tests

All 6,232 sampled protocols passed for \(1\le n\le4\), including adaptive randomizers, extreme points, equality cases and 720 exact rational tests. The largest floating-point excess was below \(10^{-14}\).

Detailed proof checks and derivations (local file, not included) · Numerical tests (local file, not included) · Exact tests (local file, not included) · Counterexamples (local file, not included)

Project files were untouched.