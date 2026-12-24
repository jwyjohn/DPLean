# codex review (decoding check), 23 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan4_*.md`, `scan3_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The list of claims that the reviewer checked is `reviews/claims_scan4.md`; its claim names differ from the theorem names of the final document `docs/离散高斯、解码、抽样率与审计.md`.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| A. Exact softmax privacy in the box | Fully proved | PARTLY KNOWN. The general formula follows easily from the earlier argument. | [Weggenmann and Kerschbaum, Theorem 3.4](https://arxiv.org/pdf/1805.00904), 2 May 2018 | High |
| A. Exact adaptive pure composition | Fully proved, as a worst-case statement | FOLLOWS EASILY FROM A NAMED SOURCE | [Weggenmann and Kerschbaum, §3.4.2](https://arxiv.org/pdf/1805.00904), 2 May 2018 | High |
| B1. Exact one-token privacy profile | Fully proved | PARTLY KNOWN | [Ganev et al., Theorem 3.1](https://arxiv.org/html/2610.17249v1), 12 Oct 2026 | Medium-high |
| B2. Closed profile and threshold | Fully proved for \(b>0\). Undefined first branch at \(b=0\). | PARTLY KNOWN | [Ganev et al.](https://arxiv.org/html/2610.17249v1), 12 Oct 2026 | Medium-high |
| B. Clamped logistic representation | Correct with endpoint conventions. One exception to the nonbinary claim. | PARTLY KNOWN | [Chen, Pandey and Awan, §3.2](https://arxiv.org/pdf/2611.01218), 31 Oct 2026 | Medium |
| C1. Exact PF privacy for \(2D\le R\) | Fully proved | KNOWN in substance | [McKenna and Sheldon, §§3.1–3.2](https://arxiv.org/pdf/2010.12603), 23 Oct 2020 | High |
| C1. Exact PF privacy for \(2D>R\) | Fully proved | NOT FOUND | [Lebensold, Precup and Balle, Theorem 8](https://arxiv.org/pdf/2402.06137), 9 Feb 2024 | Medium-low |
| C2. Strict privacy ordering | Fully proved | NOT FOUND in full generality | [McKenna and Sheldon](https://arxiv.org/pdf/2010.12603), 23 Oct 2020 | Medium-low |
| D. Strict utility reversal | Fully proved | NOT FOUND | [Liu, Wan and Gündüz, Theorem 3.6](https://arxiv.org/html/2609.21899v1), 18 Sep 2026 | Medium-low |
| D. Extension to \(R/2<D<R\) | Fully proved below | NOT FOUND | [Zhao, Li and Wang, Theorem 3.1](https://arxiv.org/html/2402.05864v3), 15 Mar 2025 revision | Medium-low |
| D. PF dominance for \(0<D\le R/2\) | Fully proved below, including stochastic dominance | NOT FOUND at equal exact budgets | [McKenna and Sheldon, Theorem 2](https://arxiv.org/pdf/2010.12603), 23 Oct 2020 | Low-medium |
| E1. Exact adaptive reduction | Fully proved under the gap condition | FOLLOWS EASILY FROM A NAMED SOURCE | [Dong, Durfee and Rogers, Lemmas 4.1 and 4.2](https://arxiv.org/html/1909.13830v2), 30 Sep 2019 | High |
| E2. Equal nonadaptive parameters | Fully proved for \(b>0\) under the gap condition | FOLLOWS EASILY FROM A NAMED SOURCE | [Dong, Durfee and Rogers, Lemma 5.4](https://arxiv.org/html/1909.13830v2), 30 Sep 2019 | High |
| F. Hidden best-of-\(n\) supremum | Fully proved for \(n\ge2\), with the stated nonattainment qualification | FOLLOWS EASILY FROM A NAMED SOURCE together with A | [Jain, Bhattad and Chowdhury, Proposition 3.2](https://arxiv.org/html/2608.26324v1), 26 Aug 2026 | Medium-high |
| G1. Total failure of private top-\(k\) | Fully proved | FOLLOWS EASILY FROM A NAMED SOURCE | [InvisibleInk, §4](https://arxiv.org/html/2507.02974v3), 30 Jun 2025 | High |
| G2. Sharp nucleus threshold | Fully proved | NOT FOUND | [Zhao, Li and Wang, Appendix B.2](https://arxiv.org/html/2402.05864v3), 15 Mar 2025 revision | Medium |

## 1. Scope of the review

I read all sections 0 through 11 of `scan4_decoding.md`. I also read the relevant numerical scripts, the proposed Lean signatures, and the existing definition of `DPLean.permuteFlip`.

I used the following assumptions throughout.

* \(V\ge2\) and \(\tau>0\).
* The score box and sensitivity bound hold uniformly over input pairs.
* Every score pair satisfying these constraints is admissible.
* The observer receives the sampled outputs only.
* Probabilities are mathematical probabilities.

The exact parameters describe worst cases over this class. A particular language model can have a smaller privacy parameter.

I wrote and ran three independent scripts under `scratch/night5/codex_decode/`. I used an existing Python environment containing NumPy, SciPy and mpmath. The requested `uv run` invocation could not access its cache under the sandbox, and the approval request failed.

I did not run `lake build`. I did not modify project files outside the designated directory. I did not save downloaded papers or other downloaded material to disk.

## 2. A. Exact pure privacy of softmax

**Verdict: fully proved.**

There is an especially direct proof.

Fix an output \(y\). Put

\[
X=\sum_{j\ne y}\exp((s'_j-s'_y)/\tau).
\]

Then \(X\le(V-1)e^a\). The sensitivity assumption gives

\[
\sum_{j\ne y}\exp((s_j-s_y)/\tau)\ge e^{-2b}X.
\]

Consequently,

\[
\frac{P_s(y)}{P_{s'}(y)}
\le \frac{1+X}{1+e^{-2b}X}.
\]

The derivative of the expression on the right is

\[
\frac{1-e^{-2b}}{(1+e^{-2b}X)^2}\ge0.
\]

The maximum is therefore

\[
\boxed{\epsilon_*=
\log\frac{1+(V-1)e^a}{1+(V-1)e^{a-2b}}.}
\]

Every inequality becomes equality for

\[
s'_y=0,\quad s'_j=R,\qquad
s_y=D,\quad s_j=R-D.
\]

All four score values are legal. All coordinate changes have magnitude \(D\).

The log-odds argument in the note is also correct. In particular, the derivative of \(\log\sigma\) has the required monotonicity.

### Strict inequalities

Writing \(H=(V-1)e^a\), the lower bound reduces to

\[
(e^b-1)(He^{-b}-1)\ge0.
\]

For \(b>0\), equality holds precisely when \(V=2\) and \(a=b\).

The upper bound is strict for every \(b>0\), because \(X\) is finite.

### Adaptive composition

For a released transcript \(y_{1:T}\), the likelihood ratio is the product of the conditional likelihood ratios along that transcript.

Each factor is at most \(e^{\epsilon_*}\).

The same neighbouring inputs can implement the extremal pair at every step. The transcript consisting of \(T\) copies of \(y\) has positive probability and ratio \(e^{T\epsilon_*}\).

Thus the exact worst-case parameter is \(T\epsilon_*\).

This argument requires the conditional sensitivity assumption at every reachable history. It also requires the full sequence to be observable.

### Averaging over shards

The construction with \(m-1\) unchanged shards works.

Choose the unchanged shards to have score zero on \(y\) and \(R\) elsewhere. Change the remaining shard from this same vector to its complement.

The resulting averages realize the extremal pair with \(D=R/m\).

### Prior art

The most important additional source I found is [SynTF, Theorem 3.4 and §3.4.2](https://arxiv.org/pdf/1805.00904).

The authors use a finite output space of size \(L\). They introduce a bound on the score variation across outputs. Their alternative privacy guarantee is

\[
\bar\epsilon+
\log\frac{e^{-\bar\epsilon/2}+L-1}
{e^{\bar\epsilon/2}+L-1}.
\]

Substituting \(L=V\) and \(\bar\epsilon=2a\) gives

\[
\log\frac{1+(V-1)e^a}{1+(V-1)e^{-a}}.
\]

This is exactly A at \(D=R\).

Their proof explicitly separates the selected output from the other \(L-1\) outputs. It also rewrites the probabilities using score differences.

Retaining the sensitivity relation between the two sums gives the general \(D<R\) formula in the short proof above.

Their §3.4.2 also discusses exact privacy loss for a fixed probability matrix and attainment under repeated sampling.

**The claim that the finite-vocabulary improvement was entirely absent from the literature is false.** The simultaneous use of the two distinct constraints remains a narrower contribution.

## 3. C1. Exact pure privacy of permute-and-flip

**Verdict: fully proved.**

I examined every reduction in this proof.

### 3.1. The exponential-noise representation

[Ding et al., Theorem 5](https://arxiv.org/pdf/2105.07260) establishes equality of the output distributions of PF and report-noisy-max with independent exponential noise.

The scale is important. After dividing scores by \(\tau\), the noise has rate one.

Condition on the selected candidate's noise \(E_y=e\). Candidate \(y\) wins precisely when every competing noise satisfies

\[
E_j\le e-d_j,\qquad
d_j=(s_j-s_y)/\tau.
\]

Thus

\[
g(d)=\int_0^\infty
e^{-e}\prod_{j\ne y}(1-e^{d_j-e})_+\,de.
\]

The positive part is necessary. It accounts for the support of exponential noise.

There is also a direct verification from PF.

Let \(p_i=\exp((s_i-\max s)/\tau)\). Give every candidate an independent uniform permutation priority. Independently draw its acceptance coin.

Conditional on \(y\)'s priority being \(t\), its winning probability is

\[
p_y\prod_{j\ne y}(1-tp_j).
\]

Integration gives

\[
P(y)=p_y\int_0^1\prod_{j\ne y}(1-tp_j)\,dt.
\]

Expanding the product gives the finite inclusion-exclusion formula in [McKenna and Sheldon, Lemma 2](https://arxiv.org/pdf/2010.12603).

Both representations agree with the recursive mechanism in the project.

### 3.2. The reduction to \(\widehat d\)

We have

\[
d'_j\le d_j+2b,\qquad d'_j\le a.
\]

Define

\[
c=a-2b,\qquad \widehat d_j=\min(d_j,c).
\]

Then

\[
d'_j\le \widehat d_j+2b.
\]

The function \(g\) is nonincreasing in each coordinate. Hence

\[
g(d)\le g(\widehat d),\qquad
g(d')\ge g(\widehat d+2b).
\]

All denominators are strictly positive.

It follows that

\[
\frac{g(d)}{g(d')}
\le
\frac{g(\widehat d)}{g(\widehat d+2b)}.
\]

This remains valid even without proving that every intermediate vector corresponds to an admissible original score vector. The extremal vector will be realized explicitly.

### 3.3. The change of variables

Define

\[
\phi_d(z)=e^{-z}\prod_j(1-e^{d_j-z})_+.
\]

Substituting \(e=z+2b\) in the denominator gives

\[
\frac{g(d)}{g(d+2b)}
=e^{2b}F(d),
\]

where

\[
F(d)=
\frac{\int_0^\infty\phi_d(z)\,dz}
{\int_{-2b}^\infty\phi_d(z)\,dz}.
\]

The factor \(e^{2b}\) and both integration limits are correct.

### 3.4. Rigorous proof of monotonicity

Increase one coordinate from \(d_i\) to \(\widetilde d_i\ge d_i\).

On the support of the original density, the multiplier is

\[
h(z)=
\frac{(e^z-e^{\widetilde d_i})_+}{e^z-e^{d_i}}.
\]

Set it equal to zero below the original support.

For \(z>\widetilde d_i\),

\[
h'(z)=
\frac{e^z(e^{\widetilde d_i}-e^{d_i})}
{(e^z-e^{d_i})^2}\ge0.
\]

Below \(\widetilde d_i\), the multiplier is zero wherever relevant.

Normalize \(\phi_d\) on \([-2b,\infty)\) to obtain a probability measure \(\mu\). Let \(I(z)=\mathbf 1_{\{z\ge0\}}\).

Then

\[
F(\widetilde d)-F(d)
=
\frac{\operatorname{Cov}_{\mu}(I,h)}
{\mathbb E_{\mu}h}.
\]

The denominator is positive. The covariance is nonnegative because

\[
2\operatorname{Cov}_{\mu}(I,h)
=
\iint (I(x)-I(y))(h(x)-h(y))\,d\mu(x)d\mu(y)
\ge0.
\]

This proves coordinatewise monotonicity. It also handles changes of support.

The maximum is attained when every coordinate equals \(c\).

### 3.5. Case \(2b\le a\)

Here \(c\ge0\).

The integrand vanishes below \(c\). The numerator and denominator defining \(F\) are equal.

Therefore

\[
\boxed{\epsilon_{\rm PF}=2b.}
\]

This includes the boundary \(2b=a\).

### 3.6. Case \(2b>a\)

Here \(c<0\). Put \(r=e^c\in(0,1)\).

The common-coordinate integrand is

\[
e^{-z}(1-re^{-z})_+^{V-1}.
\]

Using \(u=re^{-z}\),

\[
\int_0^\infty\phi_c(z)\,dz
=\frac{1-(1-r)^V}{Vr}.
\]

Since \(c\ge-2b\),

\[
\int_{-2b}^\infty\phi_c(z)\,dz
=\int_c^\infty\phi_c(z)\,dz
=\frac1{Vr}.
\]

Thus

\[
\boxed{
\epsilon_{\rm PF}
=2b+\log(1-(1-e^{a-2b})^V).
}
\]

### 3.7. Attainment

The pair from A satisfies \(d_j=c\) and \(d'_j=a\) for every competitor.

The denominator probability is \(e^{-a}/V\).

For \(c\ge0\), the numerator probability is \(e^{-c}/V\).

For \(c<0\), it is

\[
\frac{1-(1-r)^V}{Vr}.
\]

Both ratios give the claimed values.

The proof also handles \(D=0\), where the parameter is zero.

### 3.8. Independent exhaustive numerical verification

I evaluated PF through the recursion

\[
P_S(y)=
\frac{p_y+\sum_{j\in S\setminus\{y\}}
(1-p_j)P_{S\setminus\{j\}}(y)}{|S|}.
\]

I used every score vector on each grid.

For each numerator vector, I computed the minimum denominator probability over its entire coordinatewise neighbourhood. Successive one-dimensional minimum filters calculate this Cartesian-product minimum exactly on the grid.

Permutation symmetry allows fixing the selected output to the first coordinate.

The grids had 401 points per coordinate for \(V=2\), 101 for \(V=3\), and 41 for \(V=4\).

I tested \(a=1,3\) and \(b/a=0,0.2,0.4,0.5,0.6,0.8,1\).

The table gives the observed maximum log ratios.

| \(a\) | \(b\) | \(V=2\) | \(V=3\) | \(V=4\) |
|---:|---:|---:|---:|---:|
| 1 | 0.2 | 0.400000 | 0.400000 | 0.400000 |
| 1 | 0.4 | 0.800000 | 0.800000 | 0.800000 |
| 1 | 0.5 | 1.000000 | 1.000000 | 1.000000 |
| 1 | 0.6 | 1.166589 | 1.194026 | 1.198920 |
| 1 | 0.8 | 1.372383 | 1.503656 | 1.557676 |
| 1 | 1.0 | 1.489880 | 1.708871 | 1.826050 |
| 3 | 0.6 | 1.200000 | 1.200000 | 1.200000 |
| 3 | 1.2 | 2.400000 | 2.400000 | 2.400000 |
| 3 | 1.5 | 3.000000 | 3.000000 | 3.000000 |
| 3 | 1.8 | 3.372383 | 3.503656 | 3.557676 |
| 3 | 2.4 | 3.606882 | 3.928783 | 4.135582 |
| 3 | 3.0 | 3.667939 | 4.048412 | 4.311320 |

Every entry agrees with C1.

The largest absolute discrepancy across all 42 settings, including zero sensitivity, was \(8.89\times10^{-16}\).

I separately verified attainment at the stated pair. I ran the same exhaustive maximization for softmax. Its maximum discrepancy was below \(5\times10^{-16}\).

### 3.9. Prior art

McKenna and Sheldon explicitly identify tight privacy constraints when an item's disadvantage is at least twice the sensitivity.

Their Proposition 2 reduces the privacy calculation to increasing the selected coordinate by \(2\Delta\). Their discussion following Theorem 1 and their recurrence calculation establish equality in the relevant regime.

Shift invariance converts their extremal configuration into the admissible box pair whenever \(2D\le R\).

Thus the first branch has a direct published precedent.

For \(D=R\), coordinatewise monotonicity alone identifies the two opposite extreme vectors because every pair of score vectors is neighbouring. Their probability formula then gives the second branch at this endpoint.

The intermediate region

\[
R/2<D<R
\]

contains the main additional mathematical content of C1.

[Lebensold, Precup and Balle](https://arxiv.org/pdf/2402.06137) use the same extremal score configuration for Gaussian report-noisy-max. Their Theorem 8 and Appendix A establish a Gaussian-specific monotonicity argument.

I found no statement in that paper giving the exponential-noise formula. Its proof uses Gaussian distribution identities.

I found no source stating the complete second branch of C1.

## 4. C2. Strict privacy ordering

**Verdict: fully proved.**

For \(2b\le a\), the result follows immediately from A and C1.

For \(2b>a\), define

\[
A=e^a,\qquad r=e^{a-2b}.
\]

We have \(0<r<1\) and \(A\ge1/r\).

The desired inequality is

\[
\frac{1/A+V-1}{1+(V-1)r}
<
\frac{1-(1-r)^V}{r}.
\]

The left side decreases in \(A\). Its maximum occurs at \(A=1/r\).

Set \(u=1-r\). After multiplication by positive denominators, the difference becomes

\[
u\left(2-u-Vu^{V-1}+(V-1)u^V\right).
\]

Let the bracket be \(k(u)\). Direct differentiation gives

\[
k'(u)=-1-V(V-1)u^{V-2}(1-u)<0.
\]

Since \(k(1)=0\), the bracket is positive throughout \((0,1)\).

This includes \(V=2\).

The strict inequality disappears at \(D=0\), as required.

**Prior art.** The first branch follows by combining the earlier tight PF observation with the finite-output softmax argument. I found no source giving the strict ordering over the full parameter domain.

## 5. D. The reversal at equal exact budgets

**Verdict: fully proved.**

Assume \(R=D>0\). Put \(m=V-1\),

\[
A=e^{R/\tau_{\rm SM}},\qquad
B=e^{R/\tau_{\rm PF}}.
\]

### 5.1. Losses and privacy budgets

On the vector with \(m\) good items and one bad item,

\[
L_{\rm SM}=\frac{R}{1+mA}.
\]

The bad item can win PF only when it appears first and accepts. Therefore

\[
L_{\rm PF}=\frac{R}{VB}.
\]

The exact budgets satisfy

\[
e^\epsilon=\frac{A(1+mA)}{A+m}
\]

and

\[
e^\epsilon=\Pi(B)
=B\sum_{j=0}^{V-1}(1-B^{-1})^j.
\]

Both functions increase strictly from one to infinity as their arguments increase from one to infinity.

Consequently, the required temperatures exist and are unique.

### 5.2. Algebraic comparison

The PF parameter giving equal loss is

\[
B_0=\frac{1+mA}{V}.
\]

Since \(\Pi\) is strictly increasing, softmax has smaller loss precisely when

\[
\Pi(B_0)>e^\epsilon.
\]

Let \(x=1-B_0^{-1}\).

I independently checked the substitution and cross multiplication. The difference reduces to

\[
x^2[1-(V-1)x^{V-2}+(V-2)x^{V-1}].
\]

For \(V\ge3\), the bracket has derivative

\[
-(V-1)(V-2)x^{V-3}(1-x)<0.
\]

Its value at one is zero.

The difference is strictly positive for every \(x\in(0,1)\).

For \(V=2\), the bracket vanishes identically.

### 5.3. Exact arithmetic

I used rational values of \(A>1\). Each such value defines an exact budget through

\[
e^\epsilon=A(1+mA)/(A+m).
\]

I evaluated the PF numerator and denominator probabilities recursively using exact fractions at \(B_0\).

This establishes the direction of the comparison without numerical inversion of \(\Pi\).

| Vocabulary size | Distinct exact budgets | Strict softmax victories | Equalities |
|---:|---:|---:|---:|
| 2 | 1,158 | 0 | 1,158 |
| 3 | 1,158 | 1,158 | 0 |
| 4 | 1,158 | 1,158 | 0 |
| 5 | 1,158 | 1,158 | 0 |

The tested values included \(A=1+10^{-30}\) and \(A=10^{30}\).

For the example \(V=3\), \(e^\epsilon=6\),

\[
A=4,\qquad B=\frac{9+\sqrt{69}}6.
\]

The losses are

\[
L_{\rm SM}=\frac R9,\qquad
L_{\rm PF}=\frac{2R}{9+\sqrt{69}}
=0.1155626895\ldots R.
\]

The example is correct.

### 5.4. Magnitude

I reproduced all the ratios in Section 4 of the note.

| \(V\) | \(\epsilon=0.1\) | 1 | 2 | 4 | 6 | 8 | 12 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1.000567 | 1.025854 | 1.040468 | 1.014887 | 1.002407 | 1.000334 | 1.000006 |
| 16 | 1.000083 | 1.008542 | 1.036477 | 1.129940 | 1.112442 | 1.030046 | 1.000643 |
| 100 | 1.000013 | 1.001290 | 1.005501 | 1.028286 | 1.092356 | 1.170247 | 1.026358 |

The large-\(V\) numerical calculation is also reproducible.

Take \(y=V/B\) and \(h=1-e^{-y}\). In the regime where \(A\) and \(B\) scale linearly with \(V\), the limiting ratio is

\[
f(y)=\frac{h/y+\sqrt{h^2/y^2+4h}}2.
\]

Numerical maximization gives

\[
y=1.41284068\ldots,\qquad
f(y)=1.17781422\ldots.
\]

The note identifies this as a numerical result. That qualification is appropriate. A rigorous maximization and interchange of limit and supremum are absent.

I also reproduced the reported ratio \(1.24861202\) for \(V=100\), \(D/R=0.6\), and \(\epsilon=26\).

## 6. Two further results concerning D

The two unresolved temperature regimes in Section 4 admit direct proofs.

### 6.1. Reversal throughout \(R/2<D\le R\)

**Verdict: proved here.**

Again put \(m=V-1\). Define

\[
t=\frac{2D}{R}-1\in(0,1].
\]

The exact budgets now satisfy

\[
E_{\rm SM}(A)=\frac{1+mA}{1+mA^{-t}},
\]

\[
E_{\rm PF}(B)
=B\sum_{j=0}^{V-1}(1-B^{-t})^j,
\]

where \(E=e^\epsilon\).

Set

\[
B_0=\frac{1+mA}{V},\quad
x=1-B_0^{-1},\quad
u=1-B_0^{-t}.
\]

The equal-loss comparison reduces to

\[
(1+mA^{-t})\sum_{j=0}^{V-1}u^j>V.
\]

We have

\[
A=B_0(1+x/m).
\]

Concavity gives

\[
(1+x/m)^t\le1+tx/m.
\]

The same concavity, applied at \(1-x\), gives

\[
u=1-(1-x)^t\ge tx.
\]

Therefore

\[
A^{-t}
=\frac{1-u}{(1+x/m)^t}
\ge \frac{1-u}{1+u/m}.
\]

Substituting this lower bound reduces the desired inequality to

\[
\sum_{j=0}^{V-1}u^j>
\frac{m+u}{m-(m-1)u}.
\]

This is precisely the polynomial inequality proved in D.

It holds strictly for \(V\ge3\).

For \(V=2\) and \(0<t<1\), the preceding concavity inequality is strict. This gives strict reversal there as well.

Thus on the one-bad-item vector,

\[
\boxed{
L_{\rm SM}<L_{\rm PF}
\quad\text{for }R/2<D<R,\ V\ge2.
}
\]

At \(D=R\), the equality exception is exactly \(V=2\).

### 6.2. PF dominance throughout \(0<D\le R/2\)

**Verdict: proved here for every score vector.**

The result is stronger than the expected-loss statement. PF first-order stochastically dominates softmax in selected score.

Let

\[
t=\frac{2D}{R}\in(0,1].
\]

At equal exact budgets,

\[
B^t=\frac{1+mA}{1+mA^{1-t}}.
\]

By concavity of \(z^{1-t}\),

\[
\frac{1+mA^{1-t}}V
\le
\left(\frac{1+mA}{V}\right)^{1-t}.
\]

Consequently,

\[
B\ge \frac{1+mA}{V}.
\]

Rearranging,

\[
\frac AB\le 1+\frac{1-B^{-1}}m.
\]

C2 gives \(A>B\).

Define PF acceptance weights

\[
p_i=B^{(s_i-\max s)/R}.
\]

Let \(q=\min_i p_i\). The constant-score case is immediate, so assume \(q<1\).

Set

\[
\gamma=\frac{\log A}{\log B}>1.
\]

The softmax probabilities are proportional to \(p_i^\gamma\).

Write \(q=B^{-z}\) with \(0<z\le1\). Concavity again gives

\[
q^{1-\gamma}
=(A/B)^z
\le
1+\frac{1-q}{m}.
\]

Define the convex function

\[
w(p)=q^{1-\gamma}p^\gamma.
\]

It has

\[
w(q)=q,\qquad
w(1)\le 1+\frac{1-q}{m}.
\]

Its secant line therefore bounds it above throughout \([q,1]\),

\[
w(p)\le p+\frac{p-q}{m}.
\]

Choose an index \(i\) with \(p_i=q\). Let \(\bar p\) be the average of the remaining \(m\) acceptance weights.

Summing the secant inequality yields

\[
\sum_j w(p_j)\le V\bar p.
\]

The PF integral and the arithmetic-geometric mean inequality give

\[
\begin{aligned}
P_{\rm PF}(i)
&=q\int_0^1\prod_{j\ne i}(1-p_j u)\,du\\
&\le q\int_0^1(1-\bar p u)^m\,du\\
&=\frac{q[1-(1-\bar p)^V]}{V\bar p}\\
&\le \frac q{V\bar p}\\
&\le P_{\rm SM}(i).
\end{aligned}
\]

We have established the required ordering at the lowest score.

It remains to extend this to all lower tails.

Define

\[
H(u)=\prod_j(1-p_j u).
\]

The probability ratio at candidate \(i\) is

\[
\frac{P_{\rm PF}(i)}{P_{\rm SM}(i)}
=
\left(\sum_jp_j^\gamma\right)
p_i^{1-\gamma}
\int_0^1\frac{H(u)}{1-p_i u}\,du.
\]

As a function of \(x=\log p_i\), the logarithm of this expression is convex.

Indeed, for fixed \(u<1\),

\[
-\log(1-ue^x)
\]

is convex. Integration preserves log-convexity by Hölder's inequality. The remaining logarithmic term is affine in \(x\).

The sublevel set where the probability ratio is at most one is therefore an interval. It contains the smallest \(x\).

After sorting candidates by increasing score, the differences

\[
P_{\rm PF}(i)-P_{\rm SM}(i)
\]

can change sign at most once, from nonpositive to nonnegative.

Their total is zero. Every lower-tail cumulative difference is consequently nonpositive.

Hence

\[
\boxed{
\Pr_{\rm PF}(s_{\rm selected}\le c)
\le
\Pr_{\rm SM}(s_{\rm selected}\le c)
}
\]

for every threshold \(c\).

In particular,

\[
\boxed{
\mathbb E L_{\rm PF}\le\mathbb E L_{\rm SM}.
}
\]

I independently checked this stronger claim using the full recursive PF distribution. I evaluated all sorted score vectors on a 21-point grid with maximum fixed at the upper endpoint. Common-shift invariance covers the remaining grid vectors.

I used four sensitivity ratios and seven softmax temperatures.

| \(V\) | Comparisons | Largest positive lower-tail discrepancy |
|---:|---:|---:|
| 2 | 588 | \(1.7\times10^{-21}\) |
| 3 | 6,468 | \(5.6\times10^{-17}\) |
| 4 | 49,588 | \(3.4\times10^{-17}\) |
| 5 | 297,528 | \(1.1\times10^{-16}\) |
| 6 | 1,487,640 | \(1.5\times10^{-16}\) |

The total was 1,841,812 comparisons.

This resolves the open question in the note under its mathematical assumptions.

## 7. What D does not establish

### The one-good-item vector

The reported numerical results are correct.

There is also a direct proof for \(D=R\).

At the exact common budget \(E=e^\epsilon\), the probability of selecting the unique good item is

\[
P_{\rm PF}(\mathrm{good})
=\frac{E}{VB},
\]

and

\[
P_{\rm SM}(\mathrm{good})
=\frac{E}{1+mA}.
\]

The proof of D establishes \(VB<1+mA\) for \(V\ge3\).

Thus PF has strictly smaller loss on the one-good-item vector for every positive budget.

The two mechanisms have opposite utility orderings on these two vectors.

### Worst endpoint-valued vector

I checked all twelve settings in `t7_fair.py`.

| \(V\) | \(\epsilon=1\) | 2 | 4 | 8 |
|---:|---:|---:|---:|---:|
| 3 | 0.972422 | 0.903887 | 0.786358 | 0.750753 |
| 5 | 0.987225 | 0.935221 | 0.748581 | 0.628324 |
| 8 | 0.995413 | 0.970002 | 0.808571 | 0.581319 |

These are PF loss divided by softmax loss.

The worst vector among nonconstant vectors with entries in \(\{0,R\}\) has one good item for both mechanisms. Increasing the number of good items decreases the probability of selecting a bad item.

For PF, this follows by coupling the permutation and acceptance uniforms after changing a bad item into a good item.

The numerical claim therefore holds for all positive budgets and \(V\ge3\) in this endpoint-valued family.

The scripts do not optimize the score gap over arbitrary two-level vectors.

### Published dominance theorems

The reversal is compatible with the published fixed-temperature results.

It is also compatible with Zhao et al.'s stability definition. Their stability condition quantifies over perturbation magnitudes. The box problem calibrates a particular maximum perturbation and restricts the score domain.

The distinction matters because the exact box guarantee permits different temperatures.

## 8. B. Exact approximate-DP profile

### B1

**Verdict: fully proved.**

For an event \(S\) of cardinality \(j\), write

\[
\ell=\log\frac{\sum_{i\in S}e^{s_i/\tau}}
{\sum_{i\notin S}e^{s_i/\tau}}.
\]

The two log-sum-exp terms give

\[
w_j-a\le\ell,\ell'\le w_j+a,
\qquad
\ell-\ell'\le2b.
\]

The two cases in the note correctly establish the upper bound.

For attainment, let \(d=\tau(\ell-w_j)\). The allowed interval is

\[
2D-R\le d\le R.
\]

One explicit choice is

\[
u=\max(D,d),\qquad v=u-d.
\]

Then \(u\in[D,R]\) and \(v\in[0,R-D]\). Shifting the two groups by \(-D\) and \(+D\) gives the required neighbouring pair.

This also verifies attainability when an interval degenerates to a point.

The outer maximum with zero is necessary.

The stationary point is correct. Set \(x=e^\ell\). The derivative changes sign according to a positive multiple of

\[
e^{2b}+x-e^{b+\epsilon/2}(1+x).
\]

Its root gives exactly the stated \(\ell_*\).

### B2

**Verdict: fully proved for \(b>0\).**

Successive interval centres differ by

\[
\log\frac{(j+1)(V-j)}{j(V-j-1)}.
\]

The largest difference occurs at either endpoint.

Thus the gap condition is correct.

Under this condition, the union is

\[
[-K+2b,K],\qquad K=a+\log(V-1).
\]

The unconstrained maximizer satisfies \(\ell_*\le b\). The upper endpoint cannot truncate it.

Solving \(\ell_*=2b-K\) gives

\[
e^{\epsilon_c/2}=pe^{-b}+(1-p)e^b.
\]

Substitution gives both branches of the profile and

\[
\delta_c=p^2(1-e^{-2b}).
\]

My independent evaluations gave

| \(V\) | \(a\) | \(b\) | \(\delta_c\) |
|---:|---:|---:|---:|
| 32,000 | 20 | 0.2 | \(3.0442200\times10^{-27}\) |
| 1,000 | 4 | 1 | \(1.5864309\times10^{-8}\) |

The numerical examples are correct.

I also checked B1 on 21-point score grids for \(V=2,3,4\), five sensitivity ratios and 41 privacy parameters. The largest grid shortfall was \(0.000247379\). No grid value exceeded the formula beyond numerical precision.

### Boundary cases

At \(b=0\), every neighbouring pair has identical output distributions.

The exact profile is identically zero.

The first branch of B2 contains \(0/0\) at \(b=\epsilon=0\). The displayed formula is undefined there.

### Clamped logistic representation

The shifted logistic construction is correct under the gap condition.

Take the distribution with location \(2b\) as the numerator law and the distribution with location zero as the denominator law.

Clamp both to \([2b-K,K]\).

Threshold tests in the continuous interior produce

\[
P(X>c)=\sigma(2b-c),\qquad
Q(X>c)=\sigma(-c).
\]

Endpoint atoms require inclusive thresholds or randomized tests.

There is one exception to the assertion that the envelope is nonbinary.

For \(V=2\) and \(a=b>0\), the clamp interval is \([b,b]\). Literal clamping to that single point produces identical distributions.

The desired envelope in this case is binary randomized response.

The limiting construction retains the two tails as distinct atoms. Ordinary clamping merges them.

Thus the literal clamped-distribution statement is **false in this degenerate case**.

For \(K>b\) and \(b>0\), the canonical curve has a genuine continuous interior.

### Composition of the clamped pair

The upper-bound claim follows from domination by the one-step testing envelope.

The assertion of general strictness also has a direct justification.

Let \(X=dP/dQ\) denote the canonical likelihood ratio. Its law has a continuous component around one whenever \(K>b\).

For two steps at global \(\epsilon=0\), the continuation objective is

\[
f(x)=\mathbb E[(xX-1)_+].
\]

It is strictly convex near one.

Each attainable extremal first-step box pair is binary. Its likelihood-ratio law is dominated in convex order by the canonical law. It cannot reproduce the continuous range of likelihood ratios near one.

The convolution with the canonical second step therefore gives a strict improvement in the upper bound at this objective. Compactness of the permitted first-step parameter interval preserves strictness after maximization.

This provides the missing justification for the general nonattainment statement, away from the binary degeneration.

### Prior art

[Ganev et al., Theorem 3.1](https://arxiv.org/html/2610.17249v1) gives the exact unrestricted bounded-range privacy profile

\[
\frac{(e^{\nu/2}-e^{\epsilon/2})^2}{e^\nu-1}.
\]

Setting \(\nu=2b\) gives the first branch of B2.

Their Appendix A also discusses the loss of tightness under convolution of the dominating privacy-loss distribution.

[Chen, Pandey and Awan, §3.2 and Appendix C](https://arxiv.org/pdf/2611.01218) give the logistic trade-off envelope and use the binary log-odds inequality.

They attribute the logistic connection to Jinshuo Dong's 2020 dissertation.

The finite collection of cardinality-dependent intervals, the gap condition, and the clipping threshold remain absent from the sources I checked.

## 9. E. Composition

### E1

**Verdict: fully proved under the stated gap condition.**

Let \(L=\log(dP/dQ)\). Write \(l=\inf L\) and \(h=\sup L\).

The constraints imply

\[
h-l\le2b,\qquad -\epsilon_*\le l\le h\le\epsilon_*.
\]

A suitable \(t\) exists in

\[
[\max(h,2b-\epsilon_*),\ \min(l+2b,\epsilon_*)].
\]

Nonemptiness follows from the three inequalities and \(\epsilon_*\ge b\).

The corresponding binary experiment has likelihood ratios

\[
e^t,\qquad e^{t-2b}.
\]

Every experiment with ratios in this interval is a post-processing of that binary experiment.

[Dong, Durfee and Rogers, Lemmas 4.1 and 4.2](https://arxiv.org/html/1909.13830v2) establish the relevant reduction and its adaptive version.

The box realization follows from B1. The function

\[
t(\ell)=\log\frac{\sigma(\ell)}{\sigma(\ell-2b)}
\]

decreases continuously. Its endpoint values are \(\epsilon_*\) and \(2b-\epsilon_*\).

The gap condition permits every intermediate value.

For adaptive composition, the simulated experiment may use auxiliary randomness. Conditioning on its random seed gives deterministic adaptive choices. Averaging over seeds cannot exceed the worst deterministic choice.

The theorem is correct as a statement about worst-case privacy profiles.

The literal assertion that the sets of all distributions coincide would be too strong. The proof establishes equivalence for the optimization problem through post-processing.

### E2

**Verdict: fully proved for \(b>0\).**

The proposed expression

\[
q_t=\frac{e^{-t}-e^{-2b}}{1-e^{-2b}}
\]

is exactly the denominator probability of the higher likelihood ratio.

For a pair of parameters \(t_1,t_2\) with fixed sum, put \(x_i=e^{-t_i}\). Then \(x_1x_2\) is constant.

The probability of zero low outcomes is proportional to

\[
x_1x_2-e^{-2b}(x_1+x_2)+e^{-4b}.
\]

The probability of two low outcomes is proportional to

\[
1-x_1-x_2+x_1x_2.
\]

Averaging \(t_1,t_2\) decreases \(x_1+x_2\). Both extreme probabilities increase.

The mean likelihood ratio stays one.

This is a mean-preserving spread. Multiplication by an independent nonnegative likelihood ratio preserves the comparison for every convex payoff.

The compactness argument establishing equal parameters is valid.

The \(b=0\) expression for \(q_t\) is undefined. The composition profile there is zero.

### Numerical composition discrepancy

The first bounded-range-only entry of Section 5 is inaccurate.

I used the exact stationary-point construction from Dong, Durfee and Rogers, Theorem 3. For each \(k=0,\ldots,T-1\), evaluate

\[
t_k=\frac{\epsilon+2b(k+1)}{T+1}
\]

after projection onto the admissible interval.

The objective can be calculated under the numerator distribution with stable exponential differences.

| \(V,a,b,T\) | Exact pure cost | Bounded range alone | Bounded range with pure cap |
|---|---:|---:|---:|
| \(126348,29,29,896\) | 36509.12145 | **48380.41314** | 36509.12144 |
| \(16,3.9,3.9,1\) | 6.34425 | 7.79367 | 6.34423 |
| \(16,3.9,3.9,100\) | 634.42471 | 580.92135 | 580.92135 |
| \(16,0.39,0.39,100\) | 73.02340 | 23.22722 | 23.22722 |
| \(32000,20,0.2,256\) | 102.40000 | 18.05592 | 18.05592 |
| \(2,1,1,100\) | 100.00000 | 86.39489 | 79.84132 |

All values use \(\delta=10^{-5}\).

The first row's maximizing stationary point has \(k=7\) and \(t=54.4530804259\ldots\).

The original script samples 4,000 possible values of \(t\). This misses the optimum.

The final column gives a class upper bound wherever the gap condition fails.

### Interpretation of the numerical table

The general claim that the box provides no gain for many tokens at moderate privacy budgets is false.

For \(V=2\), \(a=b=0.1\), \(T=100\), and \(\delta=10^{-5}\), the exact values are

\[
\epsilon_{\rm BR}=4.361718,\qquad
\epsilon_{\rm box}=4.306791.
\]

For \(V=2\), \(a=b=0.2\), with the same horizon and delta,

\[
\epsilon_{\rm BR}=9.932194,\qquad
\epsilon_{\rm box}=9.748254.
\]

The large-vocabulary examples support the narrower empirical observation that the gain can be negligible.

### Prior art

[Durfee and Rogers, Definition 4.2 and Lemma 4.3](https://arxiv.org/pdf/1905.04273) introduced the bounded-range analysis relevant here.

[Dong, Durfee and Rogers](https://arxiv.org/html/1909.13830v2) provide the binary reduction, optimal composition, and parameter averaging.

Their quality-score range is the oscillation of the changes across outputs. The absolute score box supplies an additional condition.

[Cesar and Rogers](https://arxiv.org/pdf/2004.07223) study the composition of pure-DP mechanisms and bounded-range mechanisms in common sequences.

The subinterval restriction follows immediately once A and the realizability calculation are available.

I classify both E results as easy deductions.

## 10. F. Private best-of-\(n\)

**Verdict: fully proved with the stated quantifiers.**

For a fixed candidate list and an event \(S\) containing \(j\) candidate positions, the minimum denominator probability is

\[
q_j=\frac{j}{j+(n-j)e^a}.
\]

The corresponding ratio is bounded by

\[
r_j=\frac{j+(n-j)e^a}
{j+(n-j)e^{a-2b}}.
\]

For \(b>0\), this decreases strictly in \(j\).

The conditional inequality

\[
P(S\mid Y_{1:n})\le r_1Q(S\mid Y_{1:n})
\]

survives averaging because the candidate law is identical on neighbouring inputs.

For the lower bound, take an event with base probability \(\eta\). Use the extremal two-group rewards.

The ratio becomes

\[
\frac{\sum_{j=1}^n{n\choose j}\eta^j(1-\eta)^{n-j}p_j}
{\sum_{j=1}^n{n\choose j}\eta^j(1-\eta)^{n-j}q_j}.
\]

The first-order terms in \(\eta\) give \(p_1/q_1\).

For every \(\eta>0\), the event that all candidates belong to \(S\) has probability \(\eta^n>0\). Its conditional ratio is one.

Therefore every positive-probability event has strictly smaller ratio for \(n\ge2\) and \(b>0\).

For a fixed finite base law, compactness of the admissible reward pairs and finiteness of the output events give a strictly smaller maximum.

An atomless law admits events of arbitrarily small positive mass. This establishes the exact supremum over admissible reward functions for that law.

The atomless statement requires this maximization over reward functions. A fixed constant reward function gives zero privacy loss.

For \(n=1\), the released candidate follows the public base law. Its privacy cost is zero.

### Independent test

I used exact fractions with \(e^a=8\), \(e^b\in\{2,4,8\}\), and \(n\in\{2,3,5,16\}\).

I evaluated thirteen base masses from one through \(10^{-12}\).

Every tested sequence increased strictly toward the claimed supremum as the event became rarer. Every positive event mass gave a strict inequality.

### Prior art

[Privacy Without Regret, Theorem 3.1 and Proposition 3.2](https://arxiv.org/html/2608.26324v1) directly studies this hidden-candidate mechanism.

The paper gives the nominal \(2\Delta_r/\sigma\) privacy guarantee. It also gives the exact marginal probability of selecting a candidate value through an expectation over the other \(n-1\) candidates.

Its Appendix G.3 explicitly uses the bounded reward range as a sensitivity bound in the implementation.

Combining that marginal formula with A and a rare two-point base distribution gives F quickly.

[ExpBoN](https://arxiv.org/html/2609.21899v1) studies exponential-noise selection from hidden candidates. Its primary results concern utility, stability and regret.

I found no statement of the finite-law supremum and strict nonattainment in either paper.

## 11. G. Truncation

### G1. Private top-\(k\)

**Verdict: fully proved.**

Assume \(1\le k\le V/2\) and \(D>0\).

Choose two disjoint \(k\)-sets. Assign score \(D\) to the first set under one input and to the second set under the other input. Give all remaining coordinates zero.

Each top-\(k\) set is uniquely determined. The two output supports are disjoint.

For the first support \(S\),

\[
P(S)-e^\epsilon Q(S)=1.
\]

The exact profile is therefore one at every finite \(\epsilon\).

[InvisibleInk, §4](https://arxiv.org/html/2507.02974v3) explicitly identifies the support-loss problem of private top-\(k\).

[Zhao, Li and Wang, Appendix B.2](https://arxiv.org/html/2402.05864v3) also give a finite-dimensional example of instability.

The disjoint-support strengthening is immediate once enough candidates are available.

### G2. Nucleus sampling

**Verdict: fully proved.**

Let \(N\) and \(N'\) be disjoint nuclei.

Then

\[
P(N)\ge\pi,\qquad Q(N)\le1-\pi.
\]

The event log-odds difference is at least

\[
2\log\frac{\pi}{1-\pi}.
\]

The softmax sensitivity bound makes this difference at most \(2b\).

Consequently,

\[
\pi\le\sigma(b).
\]

For even \(V\), partition the candidates into equal halves. Assign \(D\) to one half and zero to the other. Exchange the assignments on the neighbouring input.

Each high half has mass exactly \(\sigma(b)\).

At equality, the shortest prefix reaches the target at or before the end of the high half. The two nuclei are disjoint, independently of within-group tie breaking.

I checked exact rational thresholds using score multiples of \(\log2\), vocabulary sizes \(2,4,6\), and three positive values of \(b\). The checks included the threshold itself and values on either side.

When \(\pi>\sigma(b)\), every pair shares at least one candidate. The original probability of every candidate is bounded below by

\[
q=\frac1{1+(V-1)e^a}.
\]

Renormalization only increases retained probabilities. Thus the overlap is uniformly positive. In particular, for \(\epsilon\ge0\),

\[
\delta(\epsilon)\le1-q<1.
\]

This verifies the note's claim that total failure disappears above the threshold.

Finite pure privacy can still fail because the two supports may differ.

### Prior art

[SubMix](https://arxiv.org/pdf/2201.00971) discusses possible additional leakage from top-\(k\) and nucleus decoding.

[Zhao et al.](https://arxiv.org/html/2402.05864v3) explicitly demonstrate instability of top-\(p\) sampling.

The event log-odds inequality is established in the bounded-range literature.

I did not find the sharp \(\sigma(b)\) threshold or the matching even-vocabulary construction.

## 12. Detailed prior-art audit

### 12.1. McKenna and Sheldon

I read the theorem statements, the relevant propositions, the probability formulas, and the appendix proof passages in [arXiv 2010.12603](https://arxiv.org/pdf/2010.12603). I searched the full extracted paper for boundedness, range, tightness, exact privacy, and score restrictions.

| Result | Content relevant to this review |
|---|---|
| Theorem 1 | PF is regular and satisfies the nominal pure-DP guarantee. The surrounding discussion identifies tight constraints. |
| Theorem 2 | PF dominates the exponential mechanism in expected error and error tails at common calibration. |
| Theorem 3 | Overall optimality on a bounded \(2\Delta\)-lattice for sufficiently large nominal privacy parameter. |
| Proposition 1 | Standard utility guarantee for the exponential mechanism. |
| Proposition 2 | Privacy reduction to a selected-coordinate displacement of \(2\Delta\). |
| Proposition 3 | PF satisfies the proposed recurrence. |
| Proposition 4 | The mechanisms' worst expected errors occur in a one-good-item family. |
| Proposition 5 | A logarithmic lower bound on worst expected error. |
| Proposition 6 | Pareto optimality on the \(2\Delta\)-lattice. |
| Lemma 2 | Exact inclusion-exclusion formula for PF probabilities. |
| Remark 1 | Improved privacy under monotone quality functions. |

Theorem 3 explicitly uses a bounded lattice. The claim that the paper never considers bounded scores would be inaccurate.

That lattice serves a utility optimization over a finite family of score vectors. The theorem does not calculate the exact privacy parameter after restricting the neighbouring score domain to the box in this review.

The paper also discusses the score-range improvement of Dong, Durfee and Rogers.

I found no complete C1 second branch, C2, or D.

### 12.2. Other primary theoretical sources

| Source | Material read | Finding |
|---|---|---|
| [Ding et al., 15 May 2021](https://arxiv.org/pdf/2105.07260) | Algorithms 1 through 4, Lemmas 2 through 4, Theorem 5 and equivalence proof | Establishes the PF representation used by C1. |
| [Zhao, Li and Wang, 8 Feb 2024, revised 15 Mar 2025](https://arxiv.org/html/2402.05864v3) | Definition 2.1, Fact 2.2, Theorem 3.1, stability discussion and Appendix B | Fixed-temperature dominance. Explicit top-\(k\) and nucleus instability. |
| [Lebensold, Precup and Balle, 9 Feb 2024](https://arxiv.org/pdf/2402.06137) | Theorem 8, appendix Theorem 12 and Lemmas 13 through 16 | Same worst score geometry for Gaussian noise. |
| [Durfee and Rogers, 10 May 2019](https://arxiv.org/pdf/1905.04273) | §4.2, Definition 4.2, Corollary 4.2, Lemma 4.3 | Bounded-range characterization. |
| [Dong, Durfee and Rogers, 30 Sep 2019](https://arxiv.org/html/1909.13830v2) | Score range, generalized response, Theorems 3 and 4, §§4–5, averaging and stationary points | Core of E. |
| [Cesar and Rogers, Apr 2020](https://arxiv.org/pdf/2004.07223) | Composition results for several privacy classes | Related composition problem. |
| [Harrison and Manurangsi, Oct 2025](https://arxiv.org/html/2510.25746v1) | Bounded-range section and Theorem 24 | Sharp zCDP conversion. |
| [Ganev et al., 12 Oct 2026](https://arxiv.org/html/2610.17249v1) | §3, Theorem 3.1 and Appendix A | Unrestricted privacy profile and dominating distribution. |
| [Chen, Pandey and Awan, 31 Oct 2026](https://arxiv.org/pdf/2611.01218) | §3.2, Definition 12, Theorem 13, Appendix C and logistic discussion | Binary odds argument and logistic envelope. |
| [ExpBoN, 18 Sep 2026](https://arxiv.org/html/2609.21899v1) | §§3.3–3.4, Theorems 3.6 and 3.7, relevant appendix passages | Common-temperature selection reward dominance. |
| [Privacy Without Regret, 26 Aug 2026](https://arxiv.org/html/2608.26324v1) | Theorem 3.1, Proposition 3.2, Theorem 4.1, privacy proofs and Appendix G.3 | Hidden softmax selection with nominal calibration. |
| [DP-Diffuse, 20 Dec 2026](https://arxiv.org/html/2612.33609v1) | Algorithm, adaptive accounting, Lemmas 2 and 3 | Bounded confidence sensitivity and exponential position selection. |
| [SynTF, 2 May 2018](https://arxiv.org/pdf/1805.00904) | §§3.3–3.4, Theorem 3.4 and proof, tight privacy discussion | Exact overlap with A's \(D=R\) upper bound. |

There are two bibliographic corrections.

The Durfee and Rogers paper is arXiv **1905.04273**. The three-author composition paper is **1909.13830**.

[arXiv 2001.00123](https://arxiv.org/abs/2001.00123) is a tensor-network paper. I checked its title and metadata only.

### 12.3. Private language-model prediction

| Source | Material read | Relevant result |
|---|---|---|
| [Amin et al., 16 Jul 2024](https://arxiv.org/html/2407.12108v2) | Private token selection, Theorem 1 discussion, Appendix D, Lemmas 3 and 4 | Aggregated clipped logits, sensitivity \(c/s\), zCDP accounting. |
| [PMixED, 22 Mar 2024](https://arxiv.org/html/2403.15638v3) | Algorithm and §5 privacy analysis | Rényi-constrained probability mixtures. |
| [SubMix, 4 Jan 2022](https://arxiv.org/pdf/2201.00971) | Prediction algorithm, privacy analysis and limitations | Probability mixing and leakage concerns for truncation. |
| [Majmudar et al., 26 May 2022](https://arxiv.org/pdf/2205.13621) | Perturbation mechanism and Theorem 1 | Uniform mixing gives a finite-vocabulary pure-DP bound. |
| [Tang et al., Sep 2023](https://arxiv.org/pdf/2309.11765) | Algorithm 1, Theorem 4.2, Appendix A including Theorem A.4 | Public vocabulary restriction and exponential-noise noisy-max with standard privacy calibration. |
| [Wu et al., May 2023](https://arxiv.org/pdf/2305.01639) | Private classification and generation mechanisms, keyword selection appendix | Joint exponential selection and propose-test-release. |
| [InvisibleInk, Jun 2025, revised May 2026](https://arxiv.org/html/2507.02974v3) | Main mechanism, private top-\(k\) discussion, clipping and accounting passages | Support failure and public candidate construction. |
| [DP-MLM, Jul 2024](https://arxiv.org/html/2407.00637v1) | Clipping construction and Theorem 1 | Standard exponential-mechanism calibration. |
| [The Limits of Word Level Differential Privacy, May 2022](https://arxiv.org/pdf/2205.02130) | Decoder privacy argument | Explicit logits in \([0,1]\), nominal \(2\Delta/T\) accounting. |
| [Differential Privacy in Generative AI Agents, Mar 2026](https://arxiv.org/html/2603.17902v1) | Proposition 1 and Corollary 1 | Nominal token and sequence bounds. |
| [Only Pay What You Must Spend, Sep 2026](https://arxiv.org/html/2609.27406v1) | Clipped contrastive decoding and accounting | Sensitivity-based zCDP guarantee. |

Majmudar et al.'s Theorem 1 superficially resembles A because it depends explicitly on vocabulary size.

Its mechanism mixes a probability distribution with the uniform distribution. Its formula does not establish the clipped-score softmax result.

The closest application of A among these papers is the clipped-logit aggregation of Amin et al.

The closest application of C1 is Tang et al.'s exponential-noise selection.

The closest application of F is PrivBoN.

### 12.4. Citation search and additional literature

I performed repeated searches using combinations of the following concepts.

* Exponential mechanism, finite output space, bounded utility, exact privacy loss, tight privacy, alternative privacy bounds.
* Clipped logits, softmax, exact epsilon, sensitivity, vocabulary size.
* Permute-and-flip, bounded scores, equal privacy, optimal selection, tight report-noisy-max.
* Bounded range, pure privacy, simultaneous constraints, optimal composition.
* Private best-of-\(n\), bounded rewards, inference-time alignment.
* Nucleus sampling, top-\(p\), disjoint supports, differential privacy.

I searched both general web results and the full-text academic search facility.

I attempted OpenAlex DOI lookups and filtered works queries for all four requested papers. I attempted Semantic Scholar citation and paper graph queries for all four papers. I also followed the Semantic Scholar links provided by their arXiv pages.

**OpenAlex and Semantic Scholar citation lists were not read.** Their endpoints were inaccessible through the available web tools.

I obtained partial independent citation coverage through actual paper reference lists, full-text searches and the following Pith listings.

| Target | Citation evidence examined |
|---|---|
| 2010.12603 | [Pith listing](https://pith.science/citations/93fe3e96-c47d-456f-8551-24d2db373565), direct citations in Ding, Zhao, Tang, ExpBoN and later selection papers |
| 2402.05864 | [Pith listing](https://pith.science/citations/5d1a5c11-8f9d-49d5-89dc-635ac901660a), fifteen listed citing titles, and the direct citation in ExpBoN |
| 2402.06137 | [Pith paper page](https://pith.science/paper/2402.06137), direct citation and theorem use in Privacy Without Regret |
| 2610.17249 | [Pith listing](https://pith.science/citations/d46ddd8b-8852-4de2-9cdd-0642122ab4d2), direct citation in Syntheto |

The citation listings are incomplete. I used them as discovery aids.

Additional primary texts inspected include the selection sections of [Differential Privacy for Symbolic Trajectories](https://arxiv.org/html/2603.28903v1), [Differentially Private Multi-objective Selection](https://arxiv.org/html/2412.14380v1), and [Local Sensitivity in Exponential Selection](https://arxiv.org/html/2610.11870v1).

I also checked the relevant passages or searched the retrieved text of [Syntheto](https://arxiv.org/pdf/2612.11466), [the private M-estimation paper](https://arxiv.org/html/2611.38389v1), [Privacy-Aware In-Context Learning](https://arxiv.org/html/2509.13625v1), and [DP synthetic text generation for RAG](https://arxiv.org/html/2510.06719v1).

I found no additional exact formula for C1 or equal-exact-budget reversal in these texts.

The missing comprehensive citation lists leave real uncertainty about priority.

## 13. AI-assisted sources

### Continuable Intelligence

I inspected the [repository index](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results) and retrieved the problem README pages for all **184 distinct problem folders** linked by that index.

The available index lists releases through 11 December 2026.

I screened the problem descriptions for the relevant mechanisms, score bounds, privacy profiles, and terminology.

I examined the two potentially confusing matches separately.

* [Subsampled Gaussian privacy](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy) concerns Gaussian privacy curves and their crossings.
* [Pointwise noise multipliers](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/pointwise-noise-multipliers) concerns data-driven control.

I found no matching result in the 184 descriptions.

I did not inspect every Lean proof or accompanying research paper in those folders.

### mfine15/dp-theory-verified

I examined all 32 entries in the [repository's paper index](https://github.com/mfine15/dp-theory-verified).

Paper 31 is particularly relevant.

I read the one-token testing section, the conditional Rényi-cost lemma, and the associated proof passages in [Last-Iterate and Sampling Privacy for Anchored Preference Learning](https://raw.githubusercontent.com/mfine15/dp-theory-verified/main/papers/31-anchored-preference-privacy/paper.tex).

I also checked the corresponding declarations in [AnchoredPreferencePrivacy.lean](https://raw.githubusercontent.com/mfine15/dp-theory-verified/main/lean/DPTheory/Papers/AnchoredPreferencePrivacy.lean).

The theorem `softmax_odds` establishes the event-odds inequality used in B.

The paper permits a free logistic intercept. It constrains oscillation of the logit changes and studies its interaction with training noise.

The cardinality-dependent attainable intervals of B1 do not appear in the inspected statements.

This is a closer predecessor to B than the repository title search in the note identified.

### Google DeepMind

I read the [formal-papers repository documentation](https://github.com/google-deepmind/formal-papers) and checked its public project page.

The project now separates common library material from year-specific paper repositories.

I attempted individual paper documentation pages for the main arXiv identifiers in this review. Those pages were inaccessible.

**A comprehensive declaration search across the year-specific repositories was not completed.**

### SampCert

I read the [SampCert project description](https://github.com/leanprover/SampCert), the root [Lean import module](https://raw.githubusercontent.com/leanprover/SampCert/main/SampCert.lean), and the unbounded-maximum query module and privacy file.

The inspected material concerns general privacy systems, sampling, histograms, threshold mechanisms, and related queries.

I found no matching box-softmax or PF theorem in the inspected declarations.

I did not read every source file.

### Drew Stone

I read the entries on the [research page](https://drewstone.github.io/research/), including the 15 December 2026 shuffling privacy result.

I found no matching decoding or selection result.

### Zenodo

I searched indexed material for the period from 23 September through 23 December 2026, using the mechanism names, bounded-range composition, private decoding, softmax, and privacy-loss terminology.

The relevant record I could identify was **Zenodo 25136479**, dated 12 December 2026.

I read the associated [Evidence Press release](https://evidencepress.org/releases/adaptive-choice-bounded-range-privacy/), including its theorem descriptions and certified composition examples.

It studies the adaptivity gap for bounded-range mechanisms.

I found no restricted-\(t\) box result in the release.

The Zenodo record and API endpoints themselves were inaccessible. I did not read the deposited evidence package. Coverage of the three-month period is incomplete.

## 14. Explicit reading limitations

The primary theoretical papers were read through their web-accessible text, including the relevant theorem statements and proof passages. I used text extraction from arXiv's web reader where experimental HTML was unavailable.

I did not read every paragraph of every application paper. The tables above identify the portions examined.

I did not use screenshots or visual inspection.

The following sources or materials were **not read**.

* ePrint at `eprint.iacr.org`.
* OpenReview.
* Project Euclid.
* The four complete OpenAlex citation lists.
* The four complete Semantic Scholar citation lists.
* The original 2020 Dong dissertation. Its logistic result was checked through the explicit attribution in Chen, Pandey and Awan.
* The Zenodo deposit for record 25136479.
* All unindexed Zenodo records from the requested three months.
* The inaccessible year-specific DeepMind paper documentation.
* The complete proofs of every result in the AI-assisted repositories.
* The complete texts of the fifteen papers appearing in the Zhao Pith citation listing.
* The full paper corresponding to the unrelated arXiv identifier 2001.00123.

I did not attempt to bypass bot checks.

The NOT FOUND verdicts describe the literature actually searched. They do not certify worldwide priority.

## 15. Other statements in the note

| Statement | Verdict |
|---|---|
| The pure privacy improvement equals \(\log(1+(e^{2b}-1)q)\) | Correct. This is an identity. |
| A smaller public candidate set decreases \(\epsilon_*\) | Strictly correct for \(b>0\) and candidate counts at least two. |
| Gumbel-max implements softmax | Correct. |
| The box leaves bounded-range width \(2b\) attainable | Correct. |
| The 896-token numerical example gives approximately 75,485 | Correct. My result was 75,485.12148. |
| The stated three best-of-16 pure budgets | Correct up to rounding. |
| The original PF tests constitute an exhaustive search | They are random tests. The independent checks here exhaust the specified grids. |
| Summing the PF integral probabilities verifies equivalence with the recursion | Insufficient on its own. The permutation-priority proof above establishes equivalence. |
| The clamped logistic envelope is always nonbinary | False at \(V=2,\ a=b\). |
| Many tokens and moderate budgets eliminate every gain from clipping | False in general. |
| A private choice of clipping boundaries automatically invalidates all related privacy arguments | Too broad. The theorem applies whenever the resulting scores satisfy uniform public box and sensitivity bounds. |
| The proposed Lean signatures establish the results | They are statements containing proof placeholders. I did not compile them. |

## 16. Value for language models and publication risk

These results directly improve privacy accounting for inference systems that release sampled tokens from uniformly bounded private logits.  
Their relevance to DP training is indirect because they do not reduce the privacy cost of releasing trained weights or establish a new DP-SGD accountant.  
The strongest contribution is the exact PF calibration combined with the change in utility ordering across the sensitivity threshold \(D=R/2\).  
The earlier SynTF bound and recent bounded-range work create a high collision risk for the softmax and composition calculations.  
I judge the risk of another group publishing the complete PF calibration and equal-budget threshold results within weeks to be low to medium, with meaningful uncertainty from the incomplete citation search.