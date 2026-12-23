> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| File | Public theorem | Verdict | Finding |
|---|---|---|---|
| NegDep:119 | `StrongNegDep.tiltAt` | OK | Preserves both covariance conditions under positive tilting. |
| NegDep:130 | `StrongNegDep.const_mul` | OK | Includes multiplication by zero. |
| NegDep:140 | `isClosed_strongNegDep` | OK | Closedness in the full space of weights. |
| NegDep:160 | `StrongNegDep.incl₂_le` | OK | Requires normalization and distinct coordinates. |
| NegDep:358 | `StrongNegDep.count_cov` | wording | Proves the covariance numerator inequality, including zero total mass. |
| NegDep:407 | `StrongNegDep.exists_incl_mul_le` | OK | Requires a nonempty coordinate set and a function depending only on that set. |
| NegDep:517 | `strongNegDep_uniform` | wording | Includes \(k>T\), where all weights vanish. |
| NegDep:580 | `incl_uniform` | OK | Both \(T>0\) and \(k\le T\) are explicit. |
| NegDep:605 | `incl_mem_Icc` | OK | Correct marginal probability bounds. |
| StronglyRayleigh:243 | `StronglyRayleigh.strongNegDep` | OK | Establishes both conditions for every positive external field. |
| StronglyRayleigh:419 | `stronglyRayleigh_poisson` | OK | Includes deterministic coordinates with rates zero and one. |
| StronglyRayleigh:437 | `StronglyRayleigh.block` | OK | Allows different laws in different blocks. |
| ScalarCurvature:260 | `stepMoment_zero` | OK | Zero sampling rate gives moment one. |
| ScalarCurvature:263 | `stepMoment_zero_noise` | wording | The parameter set to zero is the signal. |
| ScalarCurvature:267 | `stepMoment_abs` | wording | Unrestricted rates permit nonintegrable expressions. |
| ScalarCurvature:280 | `continuousOn_stepMoment` | OK | Continuity on the closed rate interval for \(p\ge1\). |
| ScalarCurvature:285 | `stepMoment_nonneg` | OK | Valid for every real exponent on the probability domain. |
| ScalarCurvature:289 | `exists_stepMoment_deriv` | wording | Derivatives and curvature are asserted on the open rate interval. |
| PowerHeat:484 | `continuousOn_gaussMoment` | OK | Joint continuity for nonnegative weights, including zero mass. |
| PowerHeat:517 | `gaussMoment_pos` | OK | Positive total mass is explicit. |
| PowerHeat:524 | `gaussMoment_const_mul` | OK | Algebraic homogeneity under Mathlib's real-power conventions. |
| PowerHeat:534 | `gaussMoment_zero` | OK | All signals zero, normalized sampler, arbitrary real exponent. |
| PowerHeat:541 | `gaussMoment_single` | wording | Negative `s` also allowed, giving zero signal. |
| PowerHeat:565 | `gaussMoment_sq` | wording | Signed weights and negative powers permit nonintegrability. |
| PowerHeat:649 | `shiftMoment_mono` | OK | Nonnegative weights and \(p\ge1\) suffice. |
| PowerHeat:652 | `shiftMoment_inter` | wording | Exact identity even for signed weights and nonintegrable expressions. |
| PowerHeat:662 | `sum_shiftMoment` | OK | Correct identity for unnormalized nonnegative weights. |
| PowerHeat:681 | `gaussMoment_heat` | OK | Differentiated coordinate has strictly positive squared signal. |
| OrderGeneral:25 | `second_deriv_nonpos_of_isLocalMax` | OK | Local differentiability assumptions suffice. |
| OrderGeneral:311 | `gaussMoment_update_le` | wording | Allows a negative replacement parameter `s`. |
| OrderGeneral:346 | `samplerLR_rpow_le_prod` | OK | Claim B with arbitrary coordinate signals. |
| OrderGeneral:372 | `sampler_moment_le_poisson` | OK | Claim B with repeated independent epochs. |
| OrderGeneral:383 | `stronglyRayleigh_moment_le_poisson` | OK | Correct strongly Rayleigh specialization. |
| OrderGeneral:389 | `uniform_moment_le` | OK | Remove direction of A for every admissible \(k\). |
| OrderGeneral:395 | `uniform_two_sided` | OK | Claim A exactly at the moment level. |
| NegAssoc:99 | `NegAssoc.le_poisson` | OK | Full supermodular order with matching marginals. |
| NegAssoc:147 | `negAssoc_renyi_two_sided` | wording | Claim C holds. The documentation needs to distinguish sampler independence from Gaussian output independence. |
| AddMoment:272 | `poisson_add_moment_le_uniform` | OK | Claim D exactly at the moment level, including the trivial endpoint \(\alpha=1\). |

## 1. Lean verification

All seven files passed `lake env lean FILE`.

I ran `#print axioms` separately for **all 38 public theorems**. Every result was exactly

```lean
[propext, Classical.choice, Quot.sound]
```

There were no additional axioms, `sorryAx`, or proof failures.

`PowerHeat.lean` produced six unused section variable warnings for `[DecidableEq ι]`, at lines 484, 517, 524, 534, 565 and 662. These have no mathematical consequence.

Verification files:

* Axioms.lean
* Complete axiom output
* PowerHeat warnings

I made no project file changes. All review files are under `scratch/codex_night2l/`. I used the existing compiled dependencies and the local paper text.

## 2. Mathematical interpretation and integrability

### Likelihood ratios and directions

Write \(Q=N(0,I)\) and

\[
L_\pi(x)=
\sum_S\pi(S)\exp\left(
\langle v_S,x\rangle-\frac{\|v_S\|^2}{2}
\right).
\]

For independent scalar steps, \(v_S=(a_i1_{i\in S})_i\). For `negAssoc_renyi_two_sided`, \(v_S=\sum_{i\in S}a_i\).

The definitions `stepRatio`, `samplerLR`, `samplerMoment` and `mixLR` agree with these formulas.

For \(\alpha>1\),

\[
D_\alpha(P_\pi\Vert Q)
=\frac{\log E_Q[L_\pi^\alpha]}{\alpha-1},
\qquad
D_\alpha(Q\Vert P_\pi)
=\frac{\log E_Q[L_\pi^{1-\alpha}]}{\alpha-1}.
\]

The direction conventions in A through D are correct.

The public results establish moment inequalities. Their interpretation as Rényi divergence inequalities follows from the formulas above, positivity, finiteness and monotonicity of the logarithm. The seven files do not themselves state equalities with a measure-theoretic Rényi divergence definition.

### All integrals in A through D are meaningful

I independently formalized and checked three integrability results in Integrability.lean.

| Scratch theorem | Verified conclusion |
|---|---|
| `NightReview.scalar` | Strict positivity of the scalar likelihood ratio and integrability of every real power for \(q\in[0,1]\). |
| `NightReview.product` | Strict positivity and integrability of every real power of `samplerLR` for any `IsSampler` and arbitrary coordinate signals. |
| `NightReview.gaussian` | Strict positivity and integrability of every real power of `mixLR` for any finite probability mixture of Gaussian shifts. |

All three passed Lean with the same three standard axioms. Verification output.

The underlying bound is elementary. Let \(Y_j>0\) and let \(p_j\) be probability weights. For every real \(r\),

\[
0<\left(\sum_jp_jY_j\right)^r
\le \sum_jY_j^r.
\]

For \(r\ge0\), use the largest component. For \(r\le0\), use the smallest component.

Every Gaussian component satisfies

\[
E_Q\left[
 \exp\left(\langle v,X\rangle-\|v\|^2/2\right)^r
\right]
=
\exp\left(\frac{r^2-r}{2}\|v\|^2\right)<\infty.
\]

This handles positive and negative exponents, deterministic coordinates, zero signals and arbitrarily large finite signals.

The existing proofs also contain relevant integrability arguments:

* `ScalarCurvature.lean:99` controls the scalar integrands, including those used in derivatives.
* `PowerHeat.lean:284,298` controls products with likelihood powers and the Gaussian moments.
* `RenyiTwoSided.lean:153,166,235–236` establishes both exponent ranges for Gaussian mixtures.
* `AddMoment.lean` establishes integrability of the negative powers of uniform allocation and of the mixed tangent terms.
* `GaussianDominance.lean:216–223` supplies the positive-power integrability used by C.

**No inequality in A through D relies on the default value of a nonintegrable Bochner integral.**

### Unrestricted helper identities

There is a genuine nonintegrability example outside the sampler domain.

Take `a = 1`, `r = 2`, `p = -2`. The scalar base is

\[
B(z)=-1+2e^{z-1/2}.
\]

It has a simple zero at \(z_0=1/2-\log 2\). Near that point, \(B(z)^{-2}\) behaves like \(|z-z_0|^{-2}\), and the standard Gaussian density is strictly positive.

The integral diverges. Lean assigns the Bochner integral value zero.

This example applies to:

* `stepMoment_abs`, directly.
* `gaussMoment_sq`, using a singleton coordinate type with weights \(\pi(\varnothing)=-1\) and \(\pi(\{i\})=2\).
* `shiftMoment_inter`, using the same weights, \(t_i=1\), \(p=-1\) and \(S=\varnothing\).

The identities remain valid under Lean's definitions. Their probabilistic interpretations require the relevant domain restrictions.

`gaussMoment_const_mul` also permits `c = 0` and arbitrary real powers. Mathlib assigns \(0^0=1\) and \(0^r=0\) for \(r\ne0\). Its use in `OrderGeneral.lean` involves a strictly positive normalizing multiplier.

### Boundary cases

| Case | Consequence |
|---|---|
| \(k>T\) | `uniformSampler` has zero total mass. Only `strongNegDep_uniform` admits this case among the relevant uniform-law results. |
| \(k=0\) | Both samplers return the empty set. All comparison moments equal one. |
| \(k=T\) | Both samplers are deterministic full participation. Their Gaussian add and remove moments coincide. |
| \(T=0\) | A and D exclude this through `[Nonempty ι]`. The other results admit the well-defined empty product where applicable. |
| Empty epoch type | The block sampler is concentrated on the empty set. All moments equal one. |
| \(a=0\) | The likelihood ratio is identically one. |
| \(a<0\) | Gaussian reflection preserves the moments. For unit sensitivity the physical noise scale is \(1/|a|\) when \(a\ne0\). |
| Negative `t i` or `s` | `Real.sqrt` returns zero. The corresponding signal vanishes. |
| \(\alpha=1\) in D | Both moments equal one. The theorem supplies no KL inequality at this endpoint. |

In the proof of B, `gaussMoment_sq` supplies parameters \(t_i=a_i^2\ge0\). The heat equation is applied only where the differentiated parameter is positive.

The maximum principle in `OrderGeneral.lean` also handles the sampling rate endpoints correctly. The zero covariance branch uses a constant rate. The strictly negative covariance branch establishes \(0<r<1\) before applying `exists_stepMoment_deriv`.

## 3. Dependence definitions

### `StronglyRayleigh`

`StronglyRayleigh.lean:18` requires nonnegative coefficients and

\[
\sum_S\pi(S)\prod_{i\in S}z_i\ne0
\quad\text{whenever every }\operatorname{Im}z_i>0.
\]

Together with `IsSampler`, this is the usual Borcea, Brändén and Liggett definition for a probability measure on the Boolean cube.

The polynomial is automatically multiaffine and has real coefficients. The nonvanishing condition excludes the identically zero polynomial.

Normalization is separate. Positive rescaling preserves stability.

### `NegAssoc`

`NegAssoc.lean:24` agrees with Joag-Dev and Proschan for Boolean probability vectors.

The use of globally monotone functions on `Finset ι` imposes no extra restriction. Every increasing function on subsets of \(J\) extends to the full cube by \(S\mapsto f(S\cap J)\).

All functions have finite ranges, so covariance integrability is automatic for probability laws.

`NegAssoc` alone permits signed weights. For example, on one coordinate, weights \((-1,2)\) have total mass one and satisfy the displayed inequalities because one of the two disjoint coordinate sets must be empty. `IsSampler` excludes such weights in both public results.

### `StrongNegDep`

For a positive external field \(w\), write

\[
\pi_w(S)=
\frac{\pi(S)\prod_{i\in S}w_i}
{\sum_R\pi(R)\prod_{i\in R}w_i}.
\]

For a nonzero nonnegative law, the two fields of `StrongNegDep` say precisely

\[
\operatorname{Cov}_{\pi_w}(X_i,X_j)\le0
\quad(i\ne j),
\qquad
\operatorname{Cov}_{\pi_w}(X_i,|S|)\ge0.
\]

Equivalently, every tilted covariance matrix has nonpositive off-diagonal entries and nonnegative row sums.

The `wsum` inequalities correctly clear the squared normalizing denominator.

This is a specifically defined dependence condition. The `size` condition is substantive. It distinguishes B from a theorem covering arbitrary negatively associated laws.

The zero weight function satisfies `StrongNegDep`. Every application in A and B that needs a probability law separately requires `IsSampler`.

## 4. Concrete nontrivial instances

### A nonuniform strongly Rayleigh law

Take \(T=2\) with

\[
\pi(\{1\})=\frac13,\qquad
\pi(\{2\})=\frac23.
\]

All other weights vanish.

Its generating polynomial is

\[
g(z_1,z_2)=\frac13z_1+\frac23z_2.
\]

The imaginary part is strictly positive whenever both arguments have positive imaginary parts.

Under every positive tilt, the sampler still selects exactly one coordinate. The size covariance is zero, and the pair covariance is \(-q_1q_2<0\).

I checked all of the following in Lean:

* `IsSampler pi2`
* Unequal singleton probabilities
* `StronglyRayleigh pi2`
* `StrongNegDep pi2`
* `NegAssoc pi2`

Examples.lean and verification output.

The scratch proof of negative association also covers arbitrary probability laws supported on singletons.

### A negatively associated law outside B

Take \(T=3\).

| Subset | Probability |
|---|---:|
| \(\{1\}\) | \(1/10\) |
| \(\{2\}\) | \(3/10\) |
| \(\{3\}\) | \(3/10\) |
| \(\{2,3\}\) | \(3/10\) |

Its marginals are \((1/10,3/5,3/5)\).

I checked all 354 combinations of ordered disjoint coordinate sets and increasing indicator events using exact rational arithmetic. Every covariance inequality holds. This suffices for arbitrary increasing real functions by decomposition into upper-level indicators.

However,

\[
\operatorname{Cov}(X_1,|S|)
=\frac1{10}-\frac1{10}\frac{13}{10}
=-\frac3{100}.
\]

Thus `StrongNegDep.size` fails already at the unit external field. By `StronglyRayleigh.strongNegDep`, this law also fails strong Rayleigh stability.

Exact enumeration.

This gives a concrete instance covered by C whose orders below two remain outside B.

## 5. Comparison with arXiv 2609.01944

I used the supplied local paper text.

### What the paper already proves

| Result | Scope |
|---|---|
| Theorem 3.2, lines 238–265 | General NA, matched marginals, entrywise nonnegative symmetric \(G\), integer \(\alpha\ge2\), remove direction. |
| Theorem 4.3, lines 388–402 | \(k=1\), fixed noise, large \(T\), real orders below four. The leading coefficient vanishes at \(3/2\). |
| Proposition 7.1, lines 840–863 | \(k=1\), fixed integer \(\alpha\ge2\), fixed positive noise, eventual add dominance by Poisson remove. |
| Section 9, lines 873–906 | Explicitly identifies the integer-order limitation and the outstanding finite-parameter add question. |

**No sentence in the paper implies the full statement of A or C.**

In particular, the paper's supermodular comparison in the proof of Theorem 3.2 applies to a function of an integer number of independent copies. It does not give the real-order Gaussian mixture comparison used by C.

The asymptotic expansion in Theorem 4.3 provides no finite-parameter sign at the endpoint \(3/2\). The paper's numerical observations following Proposition 7.1 also supply no universal finite-parameter proof.

### Exactly what O5 receives

| Part of O5 | Status from these results |
|---|---|
| Uniform allocation, i.i.d. Gaussian noise, arbitrary \(k\), real \(\alpha\ge3/2\), remove | **Answered by A.** |
| Same setting, add against Poisson remove | **Answered by A**, including finite parameters and arbitrary independent epochs. |
| Strongly Rayleigh and `StrongNegDep`, diagonal Gaussian signals, real \(\alpha\ge3/2\), remove | **Answered by B.** |
| Same setting, add against Poisson remove | **Follows from B and `mixLR_neg_rpow_le`.** |
| General NA, entrywise nonnegative Gaussian Gram matrix, real \(\alpha\ge2\), both directions | **Answered by C.** |
| General NA, diagonal Gaussian signals, \(3/2\le\alpha<2\) | **Remains open outside the hypotheses of B.** |
| General NA, nondiagonal nonnegative Gaussian Gram matrix, \(3/2\le\alpha<2\) | **Remains open.** |
| Uniform allocation, add against Poisson add | **D establishes the reverse weak inequality for every \(\alpha>1\).** |

I independently checked the add consequence of B in Lean for arbitrary coordinate signals. See `NightReview.diagonal` in Scope.lean.

There are two additional scope distinctions.

* C requires an actual Gram matrix, hence positive semidefiniteness. The paper's integer occupancy inequality also permits entrywise nonnegative symmetric matrices without positive semidefiniteness.
* C concerns the fixed Gaussian mixture pair. The hypotheses do not quantify over worst-case gradient choices or adaptive mechanisms. The mechanism-level questions require separate arguments.

D compares \(D_\alpha(Q\Vert P_{\rm Pois})\) with \(D_\alpha(Q\Vert P_{\rm alloc})\). Proposition 7.1 compares \(D_\alpha(Q\Vert P_{\rm alloc})\) with \(D_\alpha(P_{\rm Pois}\Vert Q)\). These comparisons coexist.

### O4

O4 asks about extensions beyond Gaussian noise and a possible common \(f\)-DP formulation.

There is a partial consequence of `NegAssoc.le_poisson` together with the existing `Dominance.lean:444` theorem `integral_samplerLR_rpow_le`.

For independent steps with measurable nonnegative likelihood ratios of mean one and finite \(\alpha\)-moments, every NA sampler satisfies the matched independent remove comparison for real \(\alpha\ge2\).

I verified this composition in `NightReview.beyond` in Scope.lean. Both scratch consequences passed the axiom check.

The general \(f\)-DP formulation, arbitrary dependent noise, the corresponding general add comparison and the extension down to \(3/2\) remain outside this result.

## 6. Independent numerical stress test

I used Boost.Multiprecision with MPFR at 60 decimal digits, direct integration of the Gaussian mixture likelihoods and deterministic quadrature on two successively finer grids.

For uniform allocation, I integrated the common Gaussian direction analytically and the remaining orthogonal directions numerically. The correlated examples use direct two-dimensional Gaussian integration.

Each calculation checks total Gaussian mass, mean likelihood one and the exact second-moment identity

\[
E_Q[L_\pi^2]=\sum_{S,R}\pi(S)\pi(R)e^{\langle v_S,v_R\rangle}.
\]

### Test cases

| Label | Parameters |
|---|---|
| A21 | Uniform \(T=2,k=1\). |
| A31 | Uniform \(T=3,k=1\). |
| A32 | Uniform \(T=3,k=2\). |
| C3 | The three-coordinate NA law above, with shifts \(s(3/5,4/5),s(1,0),s(5/13,12/13)\). |
| C22 | Two independent two-coordinate singleton samplers with probabilities \((1/3,2/3)\) and \((3/4,1/4)\). Shifts \(s(1,0),s(3/5,4/5),s(3/10,2/5),s(1/2,0)\). |

Both C examples have nonnegative nondiagonal Gram matrices. C22 includes positive inner products across epochs.

I tested every combination of the five cases, signals \(s=0.001,1,4\), and orders \(1.5,1.51,1.75,2,2.5\).

Define the two logarithmic gaps

\[
R=\log\frac{E_Q[L_{\rm Pois}^\alpha]}{E_Q[L_\pi^\alpha]},
\qquad
A=\log\frac{E_Q[L_{\rm Pois}^\alpha]}{E_Q[L_\pi^{1-\alpha}]}.
\]

Positive values support the claimed inequalities.

The following table gives \(R\) for representative small and large signals.

| Case | Signal | 1.5 | 1.51 | 1.75 | 2 | 2.5 |
|---|---:|---:|---:|---:|---:|---:|
| A21 | 0.001 | 8.7891e-21 | 4.8132e-16 | 2.0508e-14 | 6.2500e-14 | 2.3438e-13 |
| A31 | 0.001 | 3.8580e-21 | 2.8523e-16 | 1.2153e-14 | 3.7037e-14 | 1.3889e-13 |
| A32 | 0.001 | 4.1667e-14 | 4.3924e-14 | 1.2153e-13 | 2.5926e-13 | 7.6389e-13 |
| C3 | 0.001 | 8.7213e-14 | 9.0808e-14 | 2.0618e-13 | 3.9579e-13 | 1.0481e-12 |
| C22 | 0.001 | 1.7218e-13 | 1.7975e-13 | 4.2726e-13 | 8.4298e-13 | 2.3003e-12 |
| A21 | 4 | 4.27258 | 4.42566 | 8.59392 | 13.9206 | 27.5740 |
| A31 | 4 | 7.62788 | 7.92437 | 16.0566 | 26.5069 | 53.4083 |
| A32 | 4 | 4.72772 | 4.88689 | 9.19530 | 14.6658 | 28.6069 |
| C3 | 4 | 21.6503 | 22.2945 | 39.7434 | 61.9749 | 118.853 |
| C22 | 4 | 25.8123 | 26.5889 | 47.5570 | 74.1954 | 142.276 |

All 75 combinations produced positive \(R\) and \(A\). All 45 uniform cases also satisfied D strictly.

| Diagnostic | Result |
|---|---:|
| Smallest remove gap | \(3.8580260738\times10^{-21}\) |
| Smallest add gap | \(2.2376535333\times10^{-20}\) |
| Smallest logarithmic gap in D | \(5.5555539352\times10^{-14}\) |
| Largest change in a log moment between grids | \(1.130\times10^{-28}\) |
| Largest error in the normalization and second-moment checks | \(1.968\times10^{-45}\) |

The smallest remove gap occurs at \(T=3,k=1,\alpha=1.5,s=0.001\). Ordinary double precision cannot reliably resolve that comparison by direct subtraction.

The C calculations below order two are exploratory. Their positive values do not settle the remaining part of O5. The grid comparisons provide empirical convergence checks without certified interval enclosures.

Numerical implementation · All 75 results with both directional moments

## 7. Exact replacement docstrings

### `NegDep.lean`

`StrongNegDep.count_cov`

```lean
/-- For nonnegative weights satisfying `StrongNegDep`, the covariance
numerator of `#(S ∩ J)` and any increasing function of `S ∩ J` is
nonnegative. The inequality also holds when the total mass is zero. -/
```

`strongNegDep_uniform`

```lean
/-- The uniform weights on sets of cardinality `k` satisfy `StrongNegDep`.
For `k ≤ Fintype.card ι` these weights form a probability law.
For larger `k` all weights are zero. -/
```

### `StronglyRayleigh.lean`

`StronglyRayleigh`

```lean
/-- The weights are nonnegative and their multiaffine generating
polynomial is nonzero whenever every variable has strictly positive
imaginary part. Together with `IsSampler`, this is the strongly
Rayleigh property of Borcea, Brändén and Liggett. -/
```

### `ScalarCurvature.lean`

`stepMoment`

```lean
/-- For `0 ≤ r ≤ 1`, the moment of order `p` of the likelihood ratio
of one Poisson sampling step with standardized Gaussian signal `a`.
The integral is finite for every real `p` on this rate interval. -/
```

`stepMoment_zero_noise` needs a docstring clarifying the existing identifier.

```lean
/-- At zero signal the likelihood ratio is identically one.
The reference noise remains standard Gaussian. -/
```

`stepMoment_abs`

```lean
/-- Reflection of the standard Gaussian preserves this integral for
every real `a`, `p` and `r`. For `0 ≤ r ≤ 1` both integrals are finite
likelihood ratio moments. -/
```

`exists_stepMoment_deriv`

```lean
/-- For `p ≥ 3/2` and `0 < r < 1`, the first two rate derivatives
of `m = stepMoment a p` are nonnegative and satisfy
`r * m''(r) ≤ 2 * (p - 1) * m'(r)`. -/
```

### `PowerHeat.lean`

`gaussMoment`

```lean
/-- The Gaussian integral of the power `p` of the weighted likelihood
sum with signals `√(t i)`. Each nonpositive `t i` gives signal zero.
For `IsSampler π` this is a finite likelihood ratio moment for every
real `p`. -/
```

`shiftMoment`

```lean
/-- The integral of the power `p - 1` of the weighted likelihood sum
under the Gaussian shifted on the coordinates in `S`, with signals
`√(t i)`. The definition also applies when `π S = 0`. -/
```

`gaussMoment_single`

```lean
/-- With signal `√s` at coordinate `j` and zero signals elsewhere,
the Gaussian moment equals the scalar moment at rate `incl π j`.
For `s ≤ 0` all signals vanish. -/
```

`gaussMoment_sq`

```lean
/-- Coordinatewise Gaussian reflection identifies the integral with
signals `a i` with the integral using squared parameters `a i ^ 2`.
For `IsSampler π` both integrals are finite for every real `p`. -/
```

`shiftMoment_inter`

```lean
/-- Removing coordinates with nonpositive `t i` from the shift set
leaves the integrand unchanged. This identity requires no
integrability assumption. -/
```

### `OrderGeneral.lean`

`gaussMoment_update_le`

```lean
/-- For a sampler satisfying `StrongNegDep` and `p ≥ 3/2`, replacing
the zero signal at `j` by `√s` increases the Gaussian moment by at
most the scalar moment factor at rate `incl π j`. For `s ≤ 0` the
signal remains zero. -/
```

`uniform_two_sided`

```lean
/-- For uniform allocation of `k` out of `T` steps in each independent
epoch, with independent standard Gaussian noise and common signal `a`,
both likelihood ratio moments of real Rényi order `α ≥ 3/2` are bounded
by the remove moment of Poisson sampling at rate `k / T`. -/
```

### `NegAssoc.lean`

`NegAssoc`

```lean
/-- The covariance inequalities for increasing real functions of
disjoint coordinate sets. Together with `IsSampler`, these express
negative association in the sense of Joag-Dev and Proschan. -/
```

`negAssoc_renyi_two_sided`

```lean
/-- For independent negatively associated epoch samplers and real
orders `α ≥ 2`, both Gaussian mixture moments are bounded by the remove
moment of independent sampling with matching inclusion probabilities.
The epoch laws may differ. The shift for `S` is `∑ i ∈ S, a i` in a
common standard Gaussian space. All pairwise inner products of the
shift vectors, including across epochs, must be nonnegative. -/
```

### `AddMoment.lean`

`poisson_add_moment_le_uniform`

```lean
/-- For uniform allocation of `k` out of `T` steps in each independent
epoch, with independent standard Gaussian noise and common signal `a`,
the add moment of Poisson sampling at rate `k / T` is at most the add
moment of uniform allocation for every real `α ≥ 1`. At `α = 1` both
moments equal one. -/
```