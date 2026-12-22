> Note for this repository: this is the original text of the review. `CLAIM.md`, `BLUEPRINT.md`, `BLUEPRINT2.md` and the files in `scratch/` are working files. They are not in this repository. The findings were applied after the review.

## 1. Findings, ordered by severity

### Major. The restriction to binary inputs is misstated in the accompanying documentation

**`docs/洗牌与缓冲区猜想.md:250`**

The claim that the optimal leading constant is \(\sinh^2(\varepsilon_0/2)\) whenever \(X_1\) has only two possible values is false.

The binary result requires the **entire input alphabet** to have cardinality two. A prior supported on two inputs can coexist with a third input used by the other users.

An explicit counterexample takes \(E=\exp(\varepsilon_0)=3\) and ternary randomized response with rows

\[
P=\frac{(3,1,1)}5,\qquad
P'=\frac{(1,3,1)}5,\qquad
R=\frac{(1,1,3)}5.
\]

Give the target user the uniform prior on the first two inputs and every other user the third input. The leading constant is

\[
\frac14\sum_y\frac{(P(y)-P'(y))^2}{R(y)}
=\frac25
>\frac13
=\sinh^2(\varepsilon_0/2).
\]

Independent enumeration gives \(2nI=0.3995626333\) at \(n=128\).

This issue affects the interpretation of the result and the novelty discussion. The reviewed Lean theorems are unaffected.

### Minor. The module documentation overstates attainment

**`SharpBound.lean:9–13,667–672`**  
**`SharpConstant.lean:6–8,257–261`**

`worstInfo` is an extended-real supremum over finite input and output alphabets. The phrase “largest mutual information” suggests attainment, which the theorem does not establish.

The lower construction has the precise quantifiers

\[
\forall c<C^*(E),\quad
\exists K,\mu,x_0,\quad
\forall m\ge1,\quad\forall i_0,\quad
I\ge\frac{c}{2(m+E)}.
\]

The randomizer may depend on \(c\). Lean provides no finite randomizer attaining the endpoint for every \(E\).

There is a genuine arithmetic obstruction for the extremal functional at \(E=4\). Equality requires a high-class inclusion probability

\[
p=\frac{\sqrt5-1}{4}.
\]

For a finite equality design, let \(M\) be its zero-one incidence matrix. The row normalization and column equality conditions give probability vectors \(u,w\) satisfying

\[
Mw=p\mathbf1,\qquad M^\top u=p\mathbf1.
\]

These conditions make \(p\) the value of a finite rational matrix game, so \(p\) must be rational. This excludes equality for the finite extremal design at \(E=4\).

The supremum formulation in Lean handles this correctly.

### Minor. `shuffleChi` has a junk value outside its intended domain

**`ShuffleKLExact.lean:21–31`**

At \(m=0\), the variance term is zero under Lean's real division convention. Consequently,

\[
\operatorname{scoreForm}(f)=2\int f(r-s)\,dQ.
\]

Whenever a bounded measurable function separates the target laws, scaling it makes the set in `sSup` unbounded above. Mathlib's `Real.sSup_of_not_bddAbove` gives zero.

I proved this behavior directly in `scratch/codex_sharp/RefereeAudit.lean:56`.

All five public theorems concerning the exact score require \(m\ge1\). Their conclusions are safe. The unconditional definition and its docstring have a wider domain than the meaningful mathematical quantity.

### Minor. Two auxiliary descriptions omit relevant measurability conditions

**`MutualInfoDensity.lean:7–10,222–230,263–271`**

The upper theorem accepts separately measurable densities and an integrable majorant \(F\). On arbitrary measurable spaces, the map

\[
d\longmapsto\int\operatorname{klFun}(t_d)\,dN
\]

need not be measurable. The module description writes its expectation without stating this qualification.

The actual theorem uses the measurable majorant correctly. The lower theorem explicitly requires joint measurability.

**`SignedLiftMoment.lean:290–296`**

`integral_liftTerm_sq_le` has no measurability or square-integrability hypothesis on \(g_i\). Its Lean statement is valid with the totalized Bochner integral, which returns zero for nonintegrable functions. The interpretation as an ordinary second-moment inequality requires integrability.

The subsequent `integral_liftScore_sq_le` supplies boundedness and measurability, so this has no effect on the main results.

### Scope. The full heterogeneous mutual-information expansion in Section 4 has no corresponding public Lean theorem

**`SharpBound.lean:245–294`**  
**`ShuffleKLExact.lean:321–352`**  
**`reviews/codex_sharp_math_review.md:442–489,708–765`**

Section 4 states a configuration-specific mutual-information expansion with coefficient

\[
T=\operatorname{tr}(\Sigma^\dagger C).
\]

The Lean development proves the configuration-specific KL bound and the universal mutual-information bound. On finite alphabets, averaging the former supplies the intermediate result mathematically.

The public Lean statements do not explicitly establish the trace formula, its averaged two-sided mutual-information bound, or the finite-partition characterization of \(T\) on arbitrary measurable spaces.

This distinction matters when describing the extent of the formalization.

## 2. Verdict per theorem

All line numbers below refer to `DPLean/Shuffle/`.

| Declaration | Verdict | Reason |
|---|---|---|
| `mutualInfo`, `KLDivergence.lean:25` | Pass | Joint KL against the product of the correct marginals, in nats. |
| `shuffleLaw`, `BlanketShuffle.lean:21` | Pass | Independent reports, uniform permutation, correct factorial normalization. |
| `shuffleKernel`, `MutualInformation.lean:156` | Pass | Replaces exactly the target input and preserves every background input. |
| `sharpConst`, `SharpConstant.lean:17` | Pass | Both formulas are correct and agree at \(E=3\). |
| `sharpConst_certificate`, line 102 | Pass | Correct pointwise inequality. Its hypotheses even allow \(x>Em\). |
| `integral_sharpConst_le`, line 159 | Pass | Correct integrated certificate with strictly positive denominator. |
| `exists_design`, line 258 | Pass | Rational approximation uses positive denominators and the correct strict inequality. |
| `integral_symm_mul_liftScore`, `SignedLift.lean:355` | Pass | Correct signed-measure identity for bounded symmetric tests. |
| `integral_liftScore_sq_le`, `SignedLiftMoment.lean:345` | Pass | Correct centering, \(m^{-2}\) normalization of the sum of variances, and remainder. |
| `klDiv_le_of_dual`, `KLInterpolation.lean:175` | Pass | Correct interpolation direction and factor \(1/2\). |
| `le_klDiv_of_secondMoment`, line 225 | Pass | Correct lower bound with explicitly positive \(W\). |
| `klDiv_shuffleLaw_le_of_score`, `ShuffleKL.lean:374` | Pass | General feasible family of centered scores. |
| `le_klDiv_shuffleLaw_of_score`, line 460 | Pass | Correct normal equation and leading variance. The hypotheses imply \(e\ge1\). |
| `mutualInfo_comp_le`, `MutualInfoDensity.lean:21` | Pass | Correct output data processing. |
| `mutualInfo_le_of_density`, line 222 | Pass | Valid measurable-majorant formulation. |
| `le_mutualInfo_of_density`, line 263 | Pass | Joint measurability is explicit. |
| `mutualInfo_shuffleKernel_le_sharp`, `SharpBound.lean:154` | Pass | Arbitrary measurable spaces, all priors, all fixed backgrounds, all target indices. |
| `exists_le_mutualInfo_shuffleKernel`, line 646 | Pass | One finite mechanism and prior work simultaneously for every \(m\ge1\) and every target index. |
| `worstInfo`, line 668 | Pass | Correct finite-alphabet supremum. |
| `worstInfo_mem_Icc`, line 686 | Pass | Correct endpoints, normalization and boundary case. |
| `tendsto_worstInfo`, line 714 | Pass | Correct limit of \(2nI\) for each fixed \(\varepsilon_0\). |
| `scoreForm`, `ShuffleKLExact.lean:23` | Pass | Correct linear term and average centered variance. |
| `shuffleChi`, line 29 | Pass on intended domain | Finite attained supremum under the theorem hypotheses. |
| `exists_score`, line 148 | Pass | Bounded measurable solution exists even on arbitrary measurable spaces. |
| `shuffleChi_eq`, line 251 | Pass | Correct identification of the optimum with the mean variance. |
| `klDiv_shuffleLaw_mem_Icc`, line 321 | Pass | Correct KL direction and both endpoint constants. |
| `shuffleChi_same`, line 355 | Pass | Correct homogeneous formula. |
| `shuffleChi_le`, line 377 | Pass | Correct average of homogeneous reference values. |

### Boundary and quantifier audit

**\(m=0\).** The sharp inequalities explicitly require \(m\ge1\). The limit proof only uses those inequalities eventually. The value of `worstInfo ε₀ 0` therefore cannot corrupt the limit.

**\(E=1\).** `sharpConst 1 = 0` and `liftError 1 = 0`. The common-density conditions force equal report laws. Both KL and mutual information vanish. I additionally verified `worstInfo 0 m = 0` for every \(m\ge1\) in Lean.

**Negative \(c\).** The lower theorem permits negative \(c\), for which `ENNReal.ofReal` produces zero. This is harmless because positive \(c<C^*(E)\) exist whenever \(\varepsilon_0>0\), and the supremum proof uses positive approximations whenever needed.

**Empty alphabets.** The `Fin 0` branches cannot contribute a positive value. The probability-measure and input-vector hypotheses exclude the relevant empty cases. I verified that `Fin k` carries the discrete measurable space.

**Boundedness of `worstInfo`.** The upper theorem gives a finite common upper bound for every admissible term in the supremum. There is no unbounded-real-supremum issue because the codomain is `ℝ≥0∞`.

**Boundedness and attainment of `shuffleChi`.** Put

\[
B(f,h)=\frac1m\sum_i\operatorname{Cov}_{R_i}(f,h).
\]

For any solution \(f_*\) of the normal equation,

\[
\int h(r-s)\,dQ=B(f_*,h).
\]

Hence

\[
\operatorname{scoreForm}(h)
=B(f_*,f_*)-B(h-f_*,h-f_*).
\]

This proves attainment and boundedness simultaneously. The Lean proof at `ShuffleKLExact.lean:291` explicitly uses `IsGreatest.csSup_eq`.

The extra density hypothesis on the overwritten target slot is redundant. Any admissible density can fill that slot.

### Axiom check

I ran `lake env lean scratch/codex_sharp/RefereeAudit.lean` successfully against the available compiled modules.

All **33 checked declarations**, including all five theorems in `ShuffleKLExact.lean`, report exactly

```text
[propext, Classical.choice, Quot.sound]
```

No `sorryAx`, custom axiom, or native evaluation axiom appeared.

The scratch file also contains the checked boundary examples. I did not run `lake build`.

## 3. Numerical checks

Independent implementations are in referee.py (local file, not included) and referee_lift.py (local file, not included).

I used rational probabilities, integer histogram weights, exact rational covariance calculations and 60-digit decimal logarithms. The enumeration involves no sampling.

I independently checked the histogram calculation against explicit enumeration of all permutations for a four-user example.

### Exhaustive finite grid

The grid consists of all ten strictly positive ternary probability vectors whose coordinates are integer multiples of \(1/6\). Each instance uses its actual maximum likelihood ratio as \(E\).

| Check | Cases | Failures |
|---|---:|---:|
| Mutual-information upper bound | 74,800 | 0 |
| Extremal functional \(J\le C^*\) | 6,600 | 0 |
| `klDiv_shuffleLaw_mem_Icc` | 28,500 | 0 |
| `shuffleChi_le` | 28,500 | 0 |
| `shuffleChi_same` | 3,000 | 0 |
| Mutual information at \(E=1\) | 3,400 | 0 |
| KL with identical targets | 2,850 | 0 |

The mutual-information enumeration includes 40,800 heterogeneous configurations. The inequality in `shuffleChi_le` was strict in 22,896 cases.

For `shuffleChi`, I independently solved the covariance normal equation in rational arithmetic, fixing the last coordinate of \(f\) to zero. I verified all three coordinates of the normal equation and the equality between its quadratic value and the mean variance.

One heterogeneous example has

\[
R_1=(1,1,4)/6,\quad R_2=(4,1,1)/6,
\quad r=(1,4,1)/6,\quad s=(3,1,2)/6.
\]

It gives

\[
\begin{aligned}
\operatorname{shuffleChi}&=194/105,\\
\text{mean homogeneous value}&=97/48,\\
\mathrm{KL}&=0.289154913603,\\
\text{Lean interval}&=[0.153968253968,\ 7.113333333333].
\end{aligned}
\]

### Lower-bound designs

I constructed the cyclic designs directly, verified every row sum and every likelihood-ratio constraint, and computed the exact extremal functional before enumerating the shuffled experiment.

Here \(k\) is the group order and \(i,j\) are the two subset sizes.

| \(E\) | \((k,i,j)\) | Exact \(J=C^*\) | \(2nI,\ n=5\) | \(2nI,\ n=17\) | \(2nI,\ n=65\) |
|---:|---:|---:|---:|---:|---:|
| 2 | (8,2,3) | \(9/64\) | 0.136504 | 0.139551 | 0.140356 |
| 3 | (3,0,1) | \(4/9\) | 0.410888 | 0.437477 | 0.442850 |
| 8 | (4,0,1) | \(49/16\) | 2.427732 | 3.012278 | 3.066225 |

Every tested design satisfied both endpoints of `worstInfo_mem_Icc`, including \(n=2\).

The lower endpoint concerns a supremum. Testing it requires suitable witnesses. An arbitrary admissible mechanism can have zero mutual information.

At \(E=8,\ n=128\), I obtain

\[
2nI=3.06527283097>3.0625=C^*.
\]

Thus the leading approximation \(C^*/(2n)\) alone fails as a universal finite-sample upper bound.

## 4. Comparison with Theorem D

Write

\[
E=\exp(\varepsilon_0),\quad
v=(\sqrt E-1)^2,\quad C=C^*(E),\quad
D=\frac{4E(E-1)^2}{E+1}.
\]

The two upper bounds are

\[
U_F=\frac{C}{2(n-1)}
\left(1+\frac{D}{n-1}\right)
\]

and, from `MutualInformation.lean:38–41`,

\[
U_D=\min\left\{
\log(1+v/n),\
\frac{v}{2n}
\left(1+\frac{2(E-1)}{n+1}
+\frac{4(E-1)^2}{(n+1)^2}\right)
\right\}.
\]

### Exact integer thresholds

All four requested thresholds are correct. I also verified the intermediate value \(\varepsilon_0=3\).

| \(\varepsilon_0\) | First \(n\) with \(U_F<U_D\) | Ratio at \(n-1\) | Ratio at \(n\) |
|---:|---:|---:|---:|
| 0.5 | **7** | 1.001419319390 | 0.970325522268 |
| 1 | **27** | 1.003895421204 | 0.997470164363 |
| 2 | **1,335** | 1.000013985460 | 0.999947653090 |
| 3 | **33,221** | 1.000001036695 | 0.999999863141 |
| 4 | **693,173** | 1.000000006844 | 0.999999983956 |

The ratios are \(U_F/U_D\), with both branches of the minimum evaluated.

### Why each threshold holds for all larger \(n\)

For \(E>1\), put

\[
x=\frac1{n-1},\quad a=E-1,\quad R=C/v.
\]

Comparison with the quadratic branch reduces to \(P(x)<0\), where

\[
P(x)=R(1+x)(1+Dx)(1+2x)^2
-(1+2x)^2-2ax(1+2x)-4a^2x^2.
\]

Its coefficients in increasing degree are

\[
R-1,\quad R(5+D)-4-2a,\quad
R(8+5D)-4-4a-4a^2,\quad
R(4+8D),\quad4RD.
\]

The constant coefficient is negative. The last three are positive, using \(R>0.8\) and \(D\ge2a^2\). Descartes' rule therefore gives exactly one positive root.

For the logarithmic branch, the comparison becomes

\[
R(1+x)(1+Dx)
<
\frac{2\log(1+z)}{z},
\qquad z=\frac{vx}{1+x}.
\]

The left side increases with \(x\), and the right side decreases. This branch also has a unique crossing.

Consequently, for every fixed positive \(\varepsilon_0\), the improved region is precisely an integer tail. At \(\varepsilon_0=0\), both bounds vanish.

### Minimum of the leading-constant ratio

Let \(u=\sqrt E\). For \(1<u\le\sqrt3\),

\[
R=\left(\frac{(u+1)(u^2+1)}{4u^2}\right)^2.
\]

The derivative of its positive square root has the sign of

\[
u^3-u-2.
\]

For \(u\ge\sqrt3\),

\[
R=\left(\frac{u+1}{1+\sqrt{1+u^2}}\right)^2,
\]

which is strictly increasing.

The unique positive minimizing root gives

\[
\begin{aligned}
u_*&=1.521379706804568,\\
E_*&=2.314596212276752,\\
\varepsilon_{0,*}&=0.839235249982196,\\
\boxed{R_{\min}}&=\boxed{0.814830556516128}.
\end{aligned}
\]

The maximum reduction in the leading constant is approximately **18.5169%**.

## 5. A smaller second-order term

### Universal mutual-information bound

**Yes.** A further permutation in the signed lift, combined with Theorem D, gives the following bound on paper for every \(E\ge1\) and \(m\ge1\).

\[
\boxed{
I\le\frac{C^*(E)}{2m}
\left(1+\frac{\min\{D_E,9E\}}m\right).
}
\]

This reduces the large-\(E\) growth of the relative-error coefficient from quadratic to linear.

### Argument

Use the notation of `BLUEPRINT2.md`. Rename the target slot \(0\), write \(q=(1-t)s+tr\), and let

\[
L=\frac{2(E-1)^2}{E+1},\qquad
V=\frac1m\sum_i v_i.
\]

Define

\[
U_{ij}=\frac{\rho_i(z_j)-q(z_j)}{\rho_j(z_j)},
\qquad
H_k=\frac{\rho_k(z_0)}{q(z_0)}.
\]

For \(m\ge3\), use the following lift. All indices in the sums describe background users and are pairwise distinct within each summand.

\[
\begin{aligned}
A&=\frac1m\sum_i g_i(z_i),\\
B&=\frac1{m(m-1)}\sum_{i\ne j}g_i(z_i)U_{ij},\\
C_3&=\frac1{m(m-1)(m-2)}
\sum_{i,j,k\ {\rm distinct}}
g_i(z_i)U_{ij}U_{jk}H_k.
\end{aligned}
\]

**Lift identity.** Against a symmetric test, exchange slots \(0,k\) in \(C_3\). This moves \(\rho_j-q\) into slot zero and restores \(\rho_k\) in slot \(k\). Adding \(B\) replaces \(q\) in slot zero by \(\rho_j\).

Exchanging slots \(0,j\) now moves \(\rho_i-q\) into slot zero. Adding \(A\) and exchanging \(0,i\) gives exactly the original signed target difference. Averaging uses \(\sum_i g_i\rho_i=m(r-s)\).

**Second moment.** Conditional on \(z_0\), every factor involving a background coordinate is centered. Distinct coordinate subsets are orthogonal. Each unordered pair has two orderings, and each unordered triple has six.

The existing one-coordinate estimates give

\[
\mathbb E U_{ij}^2\le L,\qquad
\mathbb E H_k^2\le E.
\]

Therefore

\[
\begin{aligned}
\mathbb EA^2&=V/m,\\
\mathbb EB^2&\le\frac{2LV}{m(m-1)},\\
\mathbb EC_3^2&\le
\frac{6L^2EV}{m(m-1)(m-2)}.
\end{aligned}
\]

All three cross terms vanish. The existing interpolation argument yields

\[
\boxed{
\mathrm{KL}\le\frac{V}{2m}
\left(
1+\frac{2L}{m-1}
+\frac{6L^2E}{(m-1)(m-2)}
\right).
}
\tag{1}
\]

The same averaging argument as `SharpBound.lean:245–294` replaces \(V\) by \(C^*(E)\) for the universal information bound.

For \(E\ge3\) and \(m>5E^2\), use \(L\le2(E-1)\) and \(m/(m-2)\le E/(E-1)\). The effective error coefficient in (1) is bounded by

\[
\frac{2Lm}{m-1}
+\frac{6L^2Em}{(m-1)(m-2)}
\le4E+\frac{24E^3}{m}
<9E.
\]

For \(m\le5E^2\), Theorem D supplies the remaining argument. Put \(a=(E-1)/(m+2)\). Then

\[
\min(2,1+2a+4a^2)\le1+4a,
\]

and the second branch of `sharpConst` gives

\[
\frac v{C^*}
=\left(\frac{1+\sqrt{E+1}}{1+\sqrt E}\right)^2
\le1+\frac1E.
\]

It follows that

\[
\begin{aligned}
m\left(\frac{2mI}{C^*}-1\right)
&\le \frac mE+
4(1+1/E)(E-1)\\
&\le9E.
\end{aligned}
\]

For \(1\le E\le3\), the existing \(D_E\le4E\) already suffices.

I checked the modified lift identity exactly on heterogeneous ternary examples with \(m=3,4,5\) and \(t=0,2/5,1\). The signed histogram weights agreed exactly, and all cross terms were zero.

### Limitation for the configuration-specific KL theorem

A uniform \(O(E)\) replacement in `klDiv_shuffleLaw_mem_Icc`, retaining its configuration-specific coefficient `shuffleChi`, is impossible.

For integer \(E\ge3\), take \(m=E\) identical backgrounds and three-symbol laws

\[
R=\frac{(E/2,E/2,1)}{E+1},\quad
s=\frac{(1,1,E-1)}{E+1},\quad
r=\frac{(3/2,1/2,E-1)}{E+1}.
\]

The pairwise likelihood ratios are at most \(E\), and

\[
V=\operatorname{shuffleChi}=\frac1{E(E+1)}.
\]

Consider the event that every report belongs to the first two symbols. It has the same probability under both experiments,

\[
p=\frac2{E+1}\left(\frac E{E+1}\right)^m.
\]

Conditionally, the reference experiment consists of \(n\) fair coins. The other experiment contains one uniformly hidden coin with probabilities \(3/4,1/4\). Its likelihood ratio is \(1+\bar X/2\), where the \(X_i\) are independent uniform signs under the reference law.

Symmetry and convexity give conditional KL at least \(1/(8n)\). Thus any coefficient \(D'_E\) satisfying the proposed KL bound must obey

\[
D'_E\ge
E\left[
\frac E2\left(\frac E{E+1}\right)^{E+1}-1
\right]
=\Omega(E^2).
\]

Exact enumeration corroborates the obstruction.

| \(E=m\) | Required coefficient from actual KL | \(9E\) |
|---:|---:|---:|
| 16 | 37.4702 | 144 |
| 64 | 715.7499 | 576 |
| 128 | 2938.6141 | 1152 |

The distinction is consequential. The universal information bound admits the linear improvement because Theorem D controls the intermediate range of \(m\). The configuration-specific relative KL remainder has intrinsically quadratic worst-case dependence on \(E\).

These improvements and the obstruction are mathematical arguments with numerical verification. They have not been formalized in Lean.

## 6. Novelty assessment

I used both supplied prior-art reviews and checked the relevant primary literature. The novelty judgments below are qualified by the available literature, particularly the announced separate shuffle-DP manuscript of Su, Cheng and Wang.

### Established results and routine extensions

**Homogeneous leading term.** Su, Cheng and Wang already obtained the coefficient

\[
\mathbb E_d\chi^2(K_d\Vert R)
-\chi^2(\bar K\Vert R)
\]

for a fixed mechanism with independent identically distributed background reports. Their result gives the homogeneous asymptotic lower bound once an extremal design is available. [Mutual Information Bounds in the Shuffle Model, Lemma 1](https://arxiv.org/pdf/2511.15051)

**Staircase structure.** The column utility

\[
z\longmapsto\frac{\operatorname{Var}_\mu(z_X)}{z_{x_0}}
\]

is convex and positively homogeneous. The staircase mechanism theorem and linear-program reduction of Kairouz, Oh and Viswanath apply directly. The symmetry reduction for an input group fixing the reference symbol is also consistent with the orbit formulation of Nam, Park and Lee. [Extremal Mechanisms for Local Differential Privacy, Theorems 2 and 4](https://arxiv.org/pdf/1407.1338), [Optimal Privacy-Utility Trade-Offs in LDP, Theorem 11](https://arxiv.org/pdf/2605.02319)

**Homogeneous backgrounds at first order.** Once the variational coefficient is available,

\[
\sup_f\frac1m\sum_i F_i(f)
\le\frac1m\sum_i\sup_f F_i(f)
\]

immediately gives `shuffleChi_le`. Shvets already proves the binary-input endpoint result through convexity of the inverse covariance. The extension to an arbitrary number of input values is routine. [Fixed-Composition Shuffle Asymptotics, Proposition 3.4](https://arxiv.org/pdf/2602.09029)

**Binary input alphabet.** Binary randomized response, postprocessing, and the sharp pairwise chi-square bound explain the coefficient \((E-1)^2/(4E)\). [Shvets, Growing Alphabets in Canonical Shuffle Experiments, Theorem 4.2](https://arxiv.org/pdf/2603.18080)

**Analytic tools.** KL interpolation, the variational representation of a quadratic form, Cauchy–Schwarz, conditional expectation, and orthogonality of centered products are standard.

The threshold \(E=3\) also occurs in earlier local-DP optimization problems for different functionals. [Ye and Barg, Lemma IV.6](https://arxiv.org/pdf/1702.00610)

### Contributions I would accept as new

**1. The exact piecewise value of the extremal functional.**

I found no earlier source for

\[
C^*(E)=
\begin{cases}
\displaystyle\left(\frac{E^2-1}{4E}\right)^2,&E\le3,\\[6pt]
\displaystyle\left(\frac{E-1}{1+\sqrt{1+E}}\right)^2,&E\ge3.
\end{cases}
\]

The certificate and the matching designs give a concise solution of an optimization problem whose general structure is known. The closed form and the location of its transition for this particular functional are credible original contributions.

**2. The uniform heterogeneous KL expansion.**

In my assessment, this is the strongest mathematical contribution. The signed lift gives explicit two-sided bounds with the exact configuration-dependent coefficient, uniformly over the output alphabet, background composition and measurable space.

The existing binary fixed-composition Fisher expansion establishes important special cases. The signed lift supplies a direct proof with substantially broader uniformity.

**3. The sharp limit after taking the supremum over mechanisms.**

The result

\[
\lim_{n\to\infty}2nS_n=C^*(E)
\]

requires an upper bound uniform over mechanisms whose alphabets and parameters may vary with \(n\). Fixed-mechanism expansions do not alone justify exchanging the supremum and the limit.

The formalization establishes this uniformity explicitly.

**4. The explicit finite-sample remainder with the sharp coefficient.**

The supplied DP review records the April 2026 version of Su, Cheng and Wang's ePrint, Theorem 17, with leading coefficient \(v\) and an \(O(n^{-3/2})\) remainder. Its optimality qualification concerns the blanket decomposition framework.

The November version of [ePrint 2026/667](https://eprint.iacr.asia/2026/667) concerns the decoy model and announces a separate shuffle-DP analysis. The local November PDF confirms that distinction.

The present bounds give an explicit absolute \(O_E(n^{-2})\) remainder with the optimized coefficient. I found no prior result establishing that combination of sharpness, rate and uniformity.

### Referee-acceptable novelty wording

> We determine the exact first-order constant of the worst-case mutual information in the single-message shuffle model for every fixed local privacy parameter. The constant has a closed-form expression with a transition at \(\varepsilon_0=\log 3\).
>
> For heterogeneous background reports, we establish a two-sided finite-sample KL bound whose leading coefficient is a variational expression involving the average background covariance. A signed lift of the difference of the shuffled laws gives an explicit relative error of order \(1/n\), uniformly over the mechanism and the background configuration.
>
> The homogeneous leading functional is due to Su, Cheng and Wang. The staircase mechanism structure follows from known extremal results for local differential privacy. We solve the remaining extremal problem in closed form and establish the uniform estimates required to determine the limit of the worst-case mutual information.