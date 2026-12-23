> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Public theorem in `DPLean` | Verdict | Scope checked |
| :--- | :--- | :--- |
| `CountBound.lean:19` `matchProb_zero` | OK | Positive integer counts. At zero correlation the match probability is the binomial mass at its mean. |
| `CountBound.lean:376` `matchProb_le` | OK | Positive counts, \(0\le\rho<1\). Equality at zero. |
| `LabelScalar.lean:62` `label_variance_mem` | OK | Bounded measurable posterior, interior mean. The upper endpoint is strict. |
| `LabelScalar.lean:73` `label_odds` | OK | The balance equation is attainable and all expectations are finite. |
| `LabelScalar.lean:241` `label_exponent` | OK | Scalar implication for real \(T>0\), with the inclusive variance condition. |
| `OrderLargeK.lean:586` `uniform_rpow_le_of_large` | Wording | One epoch, \(1<p\le2\), common likelihood ratio law, finite moment and \(p(p-1)v\ge2\). The module description misses a normalization. |
| `OrderLargeK.lean:671` `uniform_block_rpow_le_of_large` | Wording | Same hypotheses for a finite number of independent epochs, including zero. |
| `OrderLargeK.lean:687` `uniform_two_sided_of_large` | OK | Common standardized Gaussian shift, independent coordinates. Both directions compare to Poisson remove. |
| `OrderSharpK.lean:772` `poisson_lt_uniform_moment` | Wording | Fixed order strictly inside the stated interval, positive finite epoch count, sufficiently large finite Gaussian noise. The displayed expansion is per epoch. |
| `Extensions.lean:25` `samplerLR_neg_rpow_le_prod` | Wording | Sampler add versus matched independent **remove**, with arbitrary fixed real Gaussian shifts by coordinate. |
| `Extensions.lean:54` `negAssoc_rpow_le` | Wording | Independence under the reference law and given the selected set. The allocation mixture can have dependent outputs. |
| `Extensions.lean:71` `uniform_rpow_le_of_order` | Wording | The full disjunction in E, for finite epochs and a common likelihood ratio law with finite order-\(p\) moment. |

## Lean checks

I ran `lake env lean` separately on each of the five source paths under `DPLean/Allocation/`. Each process exited with status 0 and printed no diagnostics. The toolchain pin is Lean 4.34.1. The checks used the existing compiled imports. I made no project edits and ran no build.

Axioms.lean imports the five modules and issues an individual `#print axioms` for each theorem in the table. All 12 returned exactly `[propext, Classical.choice, Quot.sound]`. The other public declaration in these files is the definition `matchProb`. The verdict “Wording” concerns the interpretation or documentation. All 12 mathematical implications are valid.

Integrability.lean independently proves `Review.finite_moment`, `Review.finite_moment_lp` and `Review.gaussian_powers`. Each reported the same three axioms. Response.lean runs the exact rational checks below. Each scratch file passed `lake env lean`.

## E. Meaning of the comparison

Use \(T=|\iota|\ge1\), \(n=|\kappa|<\infty\), \(q=k/T\), \(v=Tq(1-q)\). For one step let \(Q\) be the absent law and \(P\) the participating law. Under the absent experiment the transcript has law \(Q_0=Q^{\otimes nT}\). In the present experiment draw a hidden subset in each epoch independently of the noise and the other epochs. Given the subsets, draw independent coordinates from \(P\) on selected steps and \(Q\) elsewhere. Allocation uses a uniform subset of size \(k\) in each epoch. Poisson sampling here means independent Bernoulli inclusion at rate \(q\).

For \(P\ll Q\) choose a measurable, everywhere finite, nonnegative version of \(\xi=dP/dQ\), redefining it on a measurable null set as needed. Its mean is one. For any subset law \(\pi\), the product density formula followed by a finite mixture gives

\[
L_\pi(z)=\frac{dP_\pi}{dQ_0}(z)
 =\sum_S\pi(S)\prod_{i\in S}\xi(z_i).
\]

This is `samplerLR` in `Dominance.lean:29`. The two subset laws and their independent products are in `Defs.lean`, lines 79 to 95. In one epoch

\[
L_U=\binom Tk^{-1}\sum_{|S|=k}\prod_{i\in S}\xi_i,
\qquad L_B=\prod_i(1-q+q\xi_i).
\]

Here \(U\) denotes allocation and \(B\) denotes Poisson sampling. The block likelihoods multiply. For \(p>1\),

\[
M_\pi(p)=E_{Q_0}L_\pi^p,\qquad
D_p(P_\pi\Vert Q_0)=\frac{\log M_\pi(p)}{p-1}.
\]

Both moments are at least one by Jensen. Applying the increasing log transform gives the divergence claim. The Lean conclusions compare real moment integrals. Identifying the density of the output laws and taking this transform are mathematical corollaries.

**Which laws qualify.** Every fixed pair of probability measures on a common measurable space with \(P\ll Q\) and \(E_Q\xi^p<\infty\) qualifies. No density with respect to Lebesgue measure, Gaussian symmetry, strict positivity, or higher moment is required. Conversely any admissible \(\xi\) defines \(P(A)=\int_A\xi\,dQ\). Even coordinate pairs on different spaces with the same likelihood ratio distribution under their respective reference laws can be reduced to that common distribution on the real line. The finite moment refers to the likelihood ratio, independently of the magnitude of the raw noise.

* For \(n>0,k>0\), if \(P\not\ll Q\), a witness \(Q(A)=0<P(A)\) has probability \(qP(A)>0\) in any given coordinate under both present laws. Both extended remove divergences are infinite. The density of the absolutely continuous part loses the singular mass and has mean below one.
* If \(P\ll Q\) but \(E_Q\xi^p=\infty\), the projection onto one coordinate has density \(1-q+q\xi\ge q\xi\). Conditional Jensen gives infinite remove moments for both mechanisms when \(n,k>0\). Neither infinite case is an instance of the real integral theorem. With no selected coordinates or no epochs both experiments agree regardless of the one step pair.
* With general noise E gives no add bound. For example, if \(Q(\xi=0)>0\) and \(k>0\), all ratios can vanish in one epoch with positive reference probability. Then allocation has infinite add divergence. For \(q<1\), \(L_B\ge(1-q)^{nT}>0\). A negative real power at zero in Lean cannot represent that singular divergence.
* E concerns this hidden subset experiment. Revealing the subset, choosing it using the outputs, history dependent step laws, correlated reference noise and general adaptive training require separate arguments. A postprocessing or domination argument can give an upper bound for a particular algorithm. Comparing the divergences of two separately postprocessed experiments does not follow from the moment inequality alone.

**Order ranges.** The two `of_large` remove theorems require \(1<p\le2\) and \(p(p-1)v\ge2\). The block theorem raises both one epoch moments to the power \(n\) (`OrderLargeK.lean:561,681`). The full E is `uniform_rpow_le_of_order`. Its \(p\ge2\) branch uses `blocks_le_poisson`, `MemLp` and `integral_samplerLR_rpow_le` (`Extensions.lean:83,84,88`), including \(p=2\) even when \(v<1\). The remaining branch uses the block theorem.

## Integrability and satisfiability

**Both sides are integrable.** On a finite product of probability spaces let \(Y_S=\prod_{i\in S}\xi_i\). For every probability sampler and \(p\ge1\),

\[
0\le L_\pi^p\le\sum_S\pi(S)Y_S^p,\qquad
E\sum_S\pi(S)Y_S^p=\sum_S\pi(S)\prod_{i\in S}E\xi_i^p<\infty.
\]

The first step is pointwise Jensen. The second uses independence under the reference measure. Likewise \(E L_\pi=1\). The mean hypothesis itself forces integrability since a nonintegrable real Bochner integral would equal zero. This argument covers both samplers, either order branch, arbitrary finite blocks and the heterogeneous laws in H. No public comparison relies on the zero convention.

* In `Dominance.lean:407,425,449` the proof constructs `MemLp` for products and finite sums, then uses `hI hπ` and `hI hπ'` for the two samplers. For the lower orders `OrderLargeK.lean:52,388,470` supplies integrable mixture powers and weighted count probabilities. The independent scratch proof also covers the outer product integrals whose factorization identities can be stated without integrability.
* For Gaussian shifts, \(X_i=\exp(a_i Z_i-a_i^2/2)\) and \(E X_i^t=\exp((t^2-t)a_i^2/2)\) for every real \(t\). Pick any \(S\) with \(\pi(S)>0\). Then \(L_\pi\ge\pi(S)Y_S>0\), so \(L_\pi^{1-p}\le(\pi(S)Y_S)^{1-p}\) is integrable. This also proves equivalence of the two laws. The imported Gaussian proof uses a geometric mean bound in `RenyiTwoSided.lean:166,236`. The strict comparison checks both positive powers explicitly at `OrderSharpK.lean:706,707`.
* The count theorems concern finite sums. The factors with \(j>d\) vanish by the binomial coefficient even though subtraction on natural numbers truncates. For example \(k=d=1\) gives match probability \((1+\rho^2)/2\). All probabilities in the theorems are valid. The polynomial definition has unrestricted real inputs.
* In `LabelScalar`, \(0\le r<1\) makes all integrands bounded. The identity \(E[r(1-r)]=q(1-q)-\operatorname{Var}(r)>0\) gives \(\rho<1\). Take \(r=1/4,3/4\) with equal probabilities. Then \(q=1/2,\rho=1/4,\alpha=1,s=3/8,T=4\) satisfies both balance and odds and attains equality in the order condition. A constant \(r=q\) gives \(\rho=0,s=q\). More generally \(s=E[r(1-r)^\alpha]/E[(1-r)^\alpha]\) is interior. For an actual step law `exists_tilt_point` at `OrderLargeK.lean:64` uses continuity and opposite endpoint signs. The scalar assumptions arise from that change of measure.

## F and H. Directions and dependence

**F.** In `OrderSharp.lean:20` and `OrderThreshold.lean:345`, the reference coordinates are independent standard normals and every participating coordinate gets the same fixed real standardized shift \(a\). Unit signal and positive noise standard deviation \(\sigma\) give \(a=1/\sigma\). Equivalence of the laws gives

\[
D_p(Q_0\Vert P_\pi)=\frac{1}{p-1}\log E_{Q_0}L_\pi^{1-p}.
\]

Thus the maximum in F represents the worse of the two directions. For \(p\ge3/2\) the proof invokes `uniform_two_sided` in `OrderGeneral.lean:397`. Below \(3/2\) it combines the block result with `uniform_add_moment_le` in `OrderBlocks.lean:327`. There is no upper restriction on \(p\) in F. A nonconstant example below \(3/2\) is \(T=18,k=9,p=4/3,a=1\).

**H, Gaussian add.** `StrongNegDep` in `NegDep.lean:24` requires nonnegative weights and, after every positive coordinate tilt and normalization, nonpositive pair covariances and nonnegative covariances of each indicator with the subset size. `IsSampler` supplies normalization. Uniform fixed size laws qualify (`NegDep.lean:517`), as do probability laws satisfying `StronglyRayleigh` (`StronglyRayleigh.lean:243`). The signals \(a_i\) may differ, vanish or have either sign. With \(q_i=\Pr_\pi(i\in S)\), the right side in `Extensions.lean:27` is

\[
\prod_i E(1-q_i+q_iX_i)^p.
\]

By `ScalarCurvature.lean:16` this is the matched independent **remove** moment. The proof compares sampler add to its own remove, and then uses `OrderGeneral.lean:347`. An add versus add reading is false. Take uniform \(k=1,T=2,p=2,a_1=a_2=3\). When both normals are nonpositive, an event of probability \(1/4\), \(L_U\le e^{-9/2}\). Hence \(E L_U^{-1}\ge e^{9/2}/4>4\), whereas \(L_B\ge1/4\) gives \(E L_B^{-1}\le4\).

**H, general remove.** `NegAssoc` in `NegAssoc.lean:24` tests increasing functions on disjoint coordinate sets. A uniform singleton among two positions is a nontrivial example, since the indicators are complementary. The theorem permits different normalized negatively associated subset laws by epoch and different spaces, reference laws and ratios by step. It requires a finite order-\(\alpha\) moment at every step, even steps of inclusion probability zero. A single epoch covers any such finite sampler. Several epochs use a product of sampler laws and compare to independent Bernoulli choices with each original marginal. One can also take one epoch over the entire coordinate set if the joint sampler is negatively associated. The reference outputs are independent, and present outputs are conditionally independent given the set. Under uniform singleton allocation on two steps the joint probability of an event \(A\) at both steps is \(P(A)Q(A)\), whereas the product of the marginals is \(((P(A)+Q(A))/2)^2\).

## G. Strict reversal and the threshold

Fix \(1\le k<T\), \(n\ge1\), and write \(b=(T-k)/(2k(T-1))\). For each fixed \(1<p<1+b\) the conclusion is \(\exists a_0>0\) such that for every \(0<a\le a_0\), \(M_B(p)<M_U(p)\). This is every finite \(\sigma\ge1/a_0\) for a unit shift. The proof chooses the bound in one epoch and uses a strictly increasing positive integer power. Thus the same bound works for all positive finite epoch counts. The quantifier over \(p\) precedes the choice of \(a_0\). At \(a=0\) both moments equal one.

For a coefficient check, the difference in the pair inclusion probabilities, allocation minus Poisson, is

\[
\delta=\frac{k(k-1)}{T(T-1)}-q^2=-\frac{q(1-q)}{T-1}.
\]

The constant and linear coefficients of the two multilinear likelihoods agree. Put \(c=E(X_i-1)^2=e^{a^2}-1\). For a pair, the second and third Taylor terms give the coefficient \(p(p-1)\delta((p-1)q^2+\delta/2)\) multiplying \(c^2\) in allocation minus Poisson. Distinct centered monomials are orthogonal, and the fourth order terms from the common linear part cancel. Substituting \(c^2=a^4+O(a^6)\) and switching the sign gives, for one epoch,

\[
M_B(p)-M_U(p)
=\frac{p(p-1)k^3(T-k)}{2T^3}\,(p-1-b)a^4+O(a^5).
\]

The proof controls the integrated remainder with a Gaussian envelope (`OrderSharpK.lean:116,683,756`). For \(n\) fixed epochs the coefficient is multiplied by \(n\), since both single epoch moments tend to one. The public theorem states the strict sign. At \(p=1+b\) the coefficient vanishes and this sign argument gives no conclusion.

**Existence of the least eventual threshold.** Define \(p_*\) as the least \(s>1\) such that the comparison holds for every \(p\ge s\) and every \(\sigma>0\). Consider

\[
\mathcal F=\{p>1:\exists a>0,\ M_U(p,a)>M_B(p,a)\}.
\]

For fixed \(a\), on a compact interval of orders with upper endpoint \(R\), the integrand is bounded by \(1+L^R\). Gaussian integrability and dominated convergence make each moment continuous in the order. Thus \(\mathcal F\) is open. It contains \((1,1+b)\) by G. It is bounded above by both \(3/2\) from `uniform_two_sided` and the positive solution of \(p(p-1)v=2\) from F. Hence \(p_*=\sup\mathcal F\) lies outside \(\mathcal F\), and every smaller candidate misses a failure at a larger order. Therefore

\[
\boxed{\frac{T-k}{2k(T-1)}\le p_*-1\le
\min\left\{\frac12,\frac{\sqrt{1+8/v}-1}{2}\right\}.}
\]

This argument is an additional mathematical deduction. The five files do not define \(p_*\) or prove a single crossing. The same threshold works for the worse Gaussian direction by `uniform_add_moment_le`. For \(k=1\) the bounds coincide, as formalized by `OrderThreshold.lean:457,472`. For \(k>1\) the bounds alone leave the exact threshold open.

## Boundary cases

| Case | Meaning and Lean coverage |
| :--- | :--- |
| \(k=0\) | Both samplers always select the empty set. All moments are one. E applies at \(p\ge2\). The variance condition is impossible. |
| \(k=T\) | Both always select all coordinates. The common remove moment is \((E_Q\xi^p)^{nT}\). For the Gaussian shift both directions give \(\exp(nT p(p-1)a^2/2)\). E applies at \(p\ge2\). |
| \(T=1\) | Only the preceding cases occur. For these endpoints the equality is also immediate at \(1<p<2\), outside E's sufficient condition. |
| \(T=0\) | The uniform E and F statements require a nonempty step type. G implies \(T\ge2\). H permits an empty coordinate set, giving unit moments. |
| \(n=0\) | The reference law on the empty product has mass one, the block sampler is concentrated on the empty subset, and both moments are one. Block inequalities include this case when their numerical assumptions hold. G explicitly requires `Nonempty κ`. |
| \(a=0\) or \(\xi=1\) almost surely | Both ratios are one. G requires a strictly positive signal. |

## Exact non-Gaussian examples

Take binary randomized response with truth probability \(3/4\), with absent input 0 and present input 1. Then \(Q(1)=1/4\), \(P(1)=3/4\), \(\xi(1)=3\), \(\xi(0)=1/3\). The mean is one and all moments are finite. Use one epoch, \(p=4/3\) and \(q=1/2\) in both tests.

Given \(m\) ones the reference probability and the two likelihoods are

\[
w_m=\binom Tm\frac{3^{T-m}}{4^T},\quad
u_m=\binom Tk^{-1}\sum_{j=0}^k
\binom mj\binom{T-m}{k-j}3^{2j-k},\quad
b_m=2^m(2/3)^{T-m}.
\]

The exact moments are \(M_U=\sum_{m=0}^T w_m\sqrt[3]{u_m^4}\) and \(M_B=\sum_{m=0}^T w_m\sqrt[3]{b_m^4}=[2^{4/3}/4+3(2/3)^{4/3}/4]^T\). For \(k=1,T=2\), \(u_m\) takes the values \(1/3,5/3,3\) with weights \(9/16,6/16,1/16\).

| \((k,T)\) | \(p(p-1)v\) | Allocation moment | Poisson moment |
| :--- | :--- | :--- | :--- |
| \((9,18)\) | \(2\) | \([2.943657544951,2.943657544952]\) | \([3.199876944572,3.199876944573]\) |
| \((1,2)\) | \(2/9\) | \([1.141446471808,1.141446471809]\) | \([1.137957178233,1.137957178234]\) |

The first has \(M_U<M_B\) at the inclusive boundary. The second has \(M_U>M_B\) outside the condition. `Response.lean` checks the reference mass, both likelihood means and every rational enclosure \(0\le l,\ l^3\le x^4<u^3\) with \(u-l=10^{-18}\). It sums with exact rational weights and rounds outwards. These are executable arithmetic checks, separate from the kernel proofs of the general inequalities.

## Referee assessment of E

I found a short argument for the upper range and a shorter derivation of the count bound for the lower range. I found no published theorem giving all of E directly at the exact rate, with constant one, uniformly over the step law and finite \(T\). This is a literature search finding, with no claim of priority.

**For \(p\ge2\).** Write \(L=L_U\) and \(F(S)=E[L^{p-1}Y_S]\). These expectations are finite by Hölder. Weighting by \(Y_S\) independently size biases the selected ratio variables. Each size biased variable stochastically dominates its original, since \(E[Xh(X)]\ge E[X]E[h(X)]\) for increasing bounded \(h\). Couple the two versions in increasing order in each coordinate. The polynomial \(L\) has nonnegative coefficients and is increasing and supermodular on nonnegative inputs. Composing it with the increasing convex power \(x^{p-1}\) preserves these properties. Taking expectations after the coupling makes \(F\) supermodular in \(S\).

Under the common law \(F\) depends only on subset size, so its values form a convex sequence. Jensen at the binomial count's mean \(k\) gives \(E L^p\le E[L^{p-1}L_B]\). Hölder and division by \(\|L\|_p^{p-1}>0\) finish the proof. For H the supermodular comparison for negatively associated indicators yields the same conclusion without symmetry. This step is the theorem of [Christofides and Vaggelatou](https://www.sciencedirect.com/science/article/pii/S0047259X03000642). For \(1<p<2\) the power used in this argument is concave.

**For \(1<p\le2\).** The change of measure in `OrderLargeK` reduces the problem to a count probability. Write \(\alpha=p-1,d=T-k,A=1-s+s\xi,M=E_Q A^p\), and \(d\nu=A^p dQ/M\). Choose \(s\) so \(r=s\xi/A\) has mean \(q\) under \(\nu\). Put \(\rho=\operatorname{Var}_\nu(r)/(q(1-q))\). Given the observations draw independent Bernoulli labels with probabilities \(r_i\). Let \(C\) be the conditional probability of exactly \(k\) successes and \(b_t=\binom Tk t^k(1-t)^d\). Then

\[
L_U=(\prod_i A_i)C/b_s,\quad E_{\nu^T}C=b_q,\quad
W=C/b_q,\quad E_{\nu^T}W^2=H(\rho)/b_q.
\]

Here \(H(\rho)\) is the match probability for independent binomials of sizes \(k,d\) with success probabilities \(x=(1-q)(1-\rho),y=q(1-\rho)\). Two conditionally independent label draws both have count \(k\) with probability \(E C^2\). Given the first draw has count \(k\), the second loses and gains independent binomial counts, and retains the count with probability \(H\). Hence \(E C^2=b_qH\). At \(\rho=0\), \(E W^2=1\) and \(H=b_q\). This distinction matters for the documentation at `OrderLargeK.lean:15,317,387`. The proof at lines 470 to 503 uses the correct normalization.

**Short derivation of the count estimate.** By symmetry take \(k\le d\). Given equality of the binomials let \(J\) be their common count, \(m=EJ\) under this conditioning and \(\mu=kx=dy\). Complement the second group of bits. The conditioning now fixes the total to \(d\) in \(k\) independent Bernoulli \(x\) and \(d\) independent Bernoulli \(1-y\) trials. This is a positive coordinate tilt of a uniform size \(d\) sampler. Pairwise negative correlation follows from `strongNegDep_uniform` at `NegDep.lean:517`. Exchangeability within the first group gives \(\operatorname{Var}J\le m(1-m/k)\).

The consecutive weights \(w_j=\Pr(B_1=j)\Pr(B_2=j)\) obey

\[
(j+1)^2(1-x)(1-y)w_{j+1}=xy(k-j)(d-j)w_j.
\]

Summing gives \(\rho E J^2=\mu^2-\mu(1-\rho)m\), equivalently \((\mu-m)(\mu+\rho m)=\rho\operatorname{Var}J\). Thus \(m\le\mu\) and

\[
\mu(\mu-m)=\rho(EJ^2-\mu m)
\le\rho m[1+(1-1/k)m-\mu]\le\rho\mu(1-x).
\]

Differentiating the binomial weights and using \(y\le x\) now yields

\[
(\log H)'=\frac{(1+\rho)(\mu-m)}{(1-\rho)(1-x)(1-y)}
\le\frac{2\rho}{1-\rho}.
\]

Integrating from zero proves \(\log(H/b_q)\le2[-\log(1-\rho)-\rho]\). This replaces the weighted covariance calculation with a known property of fixed size sampling. The remaining comparison still needs the tilt and the scalar inequalities.

In detail, set \(D=q^2/s+(1-q)^2/(1-s)\), \(K=q\log(q/s)+(1-q)\log((1-q)/(1-s))\). Interpolation gives \(E W^p\le(E W^2)^\alpha\). Jensen under \(\nu\) gives \(E_Q(1-q+q\xi)^p\ge MD^p\). The common factor \(M^T\) cancels and

\[
\log(M_U/M_B)\le2\alpha[-\log(1-\rho)-\rho]-pT(\log D-K)\le0.
\]

The last inequality uses `label_odds` and `label_exponent` precisely when \(p(p-1)v\ge2\) in this proof. It incurs no multiplicative loss.

**Related results.** [Feldman and Shenfeld](https://arxiv.org/abs/2502.08202) give an asymptotic rate \((1+o(1))k/T\). [Che and Xu, Theorem 3.2 and problems O4 and O5](https://arxiv.org/abs/2609.01944) treat matched Gaussian remove at integer orders with a nonnegative Gram matrix and discuss extensions beyond Gaussian noise and to real orders. H addresses the independent coordinate remove part of O4. The full accounting and general dependence questions are wider.

A close probability result is [Han and Niles-Weed, Corollary 1.4 and Theorem 1.1](https://arxiv.org/pdf/2607.23836). Under \(\nu\), use the two laws with densities \(r/q\) and \((1-r)/(1-q)\), repeated \(k\) and \(d\) times. The permutation mixture has density \(W\) relative to \(\nu^T\). Its overlap matrix has eigenvalues \(1,\rho\) and zeros, since the two centered densities are multiples of \(r-q\). The corollary bounds \(E W^2-1\) by \(C\rho^2/(1-\rho)\), with an available constant \(C=24\). The count estimate here gives \(E W^2-1\le\rho^2+O(\rho^3)\) near zero. The published constant leaves a gap in precisely this use of the estimate at the order boundary.

## Exact replacement text

### CountBound.lean

Line 14, `matchProb`

```lean
/-- For `x, y ∈ [0, 1]`, the probability that independent `Bin(k, x)` and `Bin(d, y)`
counts are equal. -/
```

### OrderLargeK.lean

Lines 5 to 17, module documentation

```lean
/-!
# Rényi moments of uniform random allocation at lower orders

Let `T > 0`, `k ≤ T`, `q = k / T` and `v = T q (1 - q)`. Under the reference law the
step likelihood ratios are independent copies of a nonnegative random variable
with mean one and finite moment of order `p`. For `1 < p ≤ 2` and `p (p - 1) v ≥ 2`,
the remove moment of uniform allocation of k steps is at most the remove moment
of independent Bernoulli sampling at rate q. This holds for one epoch and for
any finite number of independent epochs. For independent Gaussian steps with
a common standardized shift, both directions are bounded by the Poisson remove
moment for every `p > 1` with `p (p - 1) v ≥ 2`.

Set `A = 1 - s + s ξ` and tilt each reference coordinate by `A ^ p / E[A ^ p]`.
Choose s so that `r = s ξ / A` has tilted mean q. Let C be the conditional
probability of exactly k successes in independent Bernoulli trials with the
observed probabilities r. Write `b(t) = Pr(Bin(T, t) = k)`. The allocation density
relative to the original reference law is `(∏ A) C / b(s)`. Under the tilted
product law, `W = C / b(q)` has mean one and second moment equal to the match
probability in `matchProb_le` divided by `b(q)`. Interpolation gives
`E[W ^ p] ≤ E[W ^ 2] ^ (p - 1)`. The final comparison uses `label_odds` and
`label_exponent`.
-/
```

Line 317, `sum_pair_eq_matchProb`

```lean
/-- For a fixed first label set of size k, summing the pair weights over second
sets of size k gives the first set's weight times the binomial match polynomial. -/
```

Line 387, `count_moment_le`

```lean
/-- Integrability and a weighted moment bound for the conditional probability
of exactly k successful labels. Each coordinate has weight g with integral M. -/
```

Line 585, `uniform_rpow_le_of_large`

```lean
/-- In one epoch, uniform allocation has remove moment at most that of Poisson
sampling at rate `k / T` when `1 < p ≤ 2` and `p (p - 1) k (T - k) / T ≥ 2`.
Under the reference product law the steps use the same measurable nonnegative
likelihood ratio ξ of mean one and finite moment of order p. -/
```

Line 670, `uniform_block_rpow_le_of_large`

```lean
/-- The remove moment comparison in `uniform_rpow_le_of_large` for any finite
number of independent epochs, with the same step law, k and T in every epoch. -/
```

Line 686, `uniform_two_sided_of_large`

```lean
/-- For independent Gaussian steps with common standardized shift a and any
finite number of independent epochs, both allocation directions are bounded
by the Poisson remove moment at rate `k / T` for every real `α > 1` satisfying
`α (α - 1) k (T - k) / T ≥ 2`. -/
```

### OrderSharpK.lean

Lines 3 to 12, module documentation

```lean
/-!
# A necessary order bound for Gaussian random allocation

Fix `1 ≤ k < T`, a positive finite number of independent epochs, and
`1 < p < 1 + (T - k) / (2 k (T - 1))`. For independent Gaussian steps with
common standardized shift `a = 1 / σ`, the allocation remove moment strictly
exceeds the Poisson remove moment at rate `k / T` for all sufficiently large
finite σ. For `k = 1` the threshold is exactly `3/2` by `order_threshold`.

For one epoch, as a tends to zero from above, the Poisson remove moment minus
the allocation remove moment has expansion
`p (p - 1) k ^ 3 (T - k) / (2 T ^ 3) * (p - 1 - (T - k) / (2 k (T - 1))) * a ^ 4 + o (a ^ 4)`.
Independent epochs raise both moments to the same positive integer power,
preserving the strict comparison.
-/
```

Line 115, `abs_stepRatio_sub_one_le`

```lean
/-- For `0 < a ≤ 1`, the absolute deviation of the Gaussian step ratio from one
is bounded by a times a function of z alone. -/
```

Line 518, `integrable_one_add_rpow`

```lean
/-- For `0 ≤ p ≤ 2` and `0 < a ≤ 1`, the Gaussian envelope bound on W and
`W ≥ -1` imply integrability of the measurable power `(1 + W) ^ p`. -/
```

Line 771, `poisson_lt_uniform_moment`

```lean
/-- Fix `1 ≤ k < T`, at least one independent epoch and a real order
`1 < p < 1 + (T - k) / (2 k (T - 1))`. For all sufficiently small positive common
Gaussian shifts a, the Poisson remove moment at rate `k / T` is strictly below
the uniform allocation remove moment. -/
```

### Extensions.lean

Lines 4 to 16, module documentation

```lean
/-!
# Three moment comparisons with independent Bernoulli sampling

Each right side is the remove moment for independent sampling with the same
coordinate inclusion probabilities. Reference outputs have a product law.

* `samplerLR_neg_rpow_le_prod` bounds the add moment for a probability sampler
  satisfying `StrongNegDep`, with a fixed Gaussian shift per coordinate and
  real order `p ≥ 3/2`.
* `negAssoc_rpow_le` bounds the remove moment for independent epochs of
  negatively associated probability samplers at real order `α ≥ 2`. Each
  coordinate may have its own nonnegative likelihood ratio of mean one and
  finite moment of order α. This covers the independent coordinate remove
  comparison in the setting of problem O4 of arXiv 2609.01944.
* `uniform_rpow_le_of_order` bounds the remove moment for independent epochs
  of uniform allocation of k out of T steps. The step likelihood ratios are
  identically distributed, nonnegative and of mean one, with finite moment
  of order p. The order satisfies `p ≥ 2` or both `p > 1` and
  `p (p - 1) k (T - k) / T ≥ 2`.
-/
```

Line 24, `samplerLR_neg_rpow_le_prod`

```lean
/-- For a probability sampler satisfying `StrongNegDep` and independent Gaussian
steps with fixed shifts `a i`, the add moment at real order `p ≥ 3/2` is at most
the remove moment of independent sampling with rates `incl π i`. -/
```

Lines 52 to 53, `negAssoc_rpow_le`

```lean
/-- For independent epochs with negatively associated probability samplers,
the remove moment at real order `α ≥ 2` is at most the matched Poisson remove
moment. Outputs are independent under the reference law and conditionally
independent given the sampled sets. Each step may use a different measurable
nonnegative likelihood ratio of mean one and finite moment of order α. -/
```

Line 70, `uniform_rpow_le_of_order`

```lean
/-- For any finite number of independent epochs, uniform allocation of k out of
T steps has remove moment at most the Poisson remove moment at rate `k / T`.
Under the reference product law each step uses the same measurable nonnegative
likelihood ratio of mean one and finite moment of order p. Assume `p ≥ 2` or
both `p > 1` and `p (p - 1) k (T - k) / T ≥ 2`. -/
```
