# codex review (Lean audit of the vector and truncation theorems), 24 December 2026

> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. The findings were applied after the review. The line numbers refer to working versions of `docs/离散高斯、解码、抽样率与审计.md`, `README.md`, `docs/文献对照.md` and the two Lean files at the time of the review; they differ from the line numbers in this repository. Section 3 of the review (an exact threshold for an odd number of candidates) is the reviewer's own derivation on paper; it is not checked in Lean.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| G6. Vector mechanism | OK | The definitions describe independent discrete Gaussian noise and the intended integer translation. |
| G6. Composition and sensitivity | OK | Both upper bounds are correct. The equality and strict inequality conditions are correct. |
| G6. Exact parameter | OK | The coordinate lower bound and the exact result for one changed coordinate are correct. |
| G6. English README | PROBLEM | It attributes exactness to \(\Delta_2\mu_*\). This is false even in dimension one. |
| G6. Section 2.9 | PROBLEM | Two sentences need more precise qualifications about composition and sensitivity. |
| G6. Numerical correction factors | OK | All four values round correctly. |
| H6. `IsNucleus` | OK | It characterizes the shortest qualifying prefix under arbitrary tie orders. |
| H6. Truncated distributions | PROBLEM | The sampling interpretation requires positive retained mass. Several passages omit this condition. |
| H6. Complete privacy failure | OK | The Lean theorem supplies the event witnessing failure. The full profile equality follows for probability laws. |
| H6. Even vocabulary threshold | OK | The threshold is sharp, including equality. One hypothesis of the equivalence is redundant. |
| H6. Odd vocabulary | OK | The overlap theorem remains valid. The sharp threshold depends on both \(a\) and \(b\). |
| H6. Numerical threshold table | OK | All five rows round correctly. |
| H6. Numerical example | PROBLEM | The rounded value 4.39 is used as an exact cutoff. |
| H6. Weak privacy bound | OK | The proof gives the stated bound for every event and every \(\varepsilon\ge0\). |
| H6. Meaning of overlap | PROBLEM | Saying that overlap gives no privacy guarantee is too broad. |
| H7. Lean theorem | OK | The construction works for every admissible positive \(b\) and \(2k\le V\). |
| H7. Prose | PROBLEM | Several passages omit the restriction \(2k\le V\). |
| Section 6 | PROBLEM | The mathematics is correct. The introductory description of formalization status conflicts with the revised row. |
| Section 7. Novelty | OK | The two qualified “not found” claims agree with the earlier reports and my search. |
| Section 7. Closest sources | PROBLEM | The descriptions of Guo et al. and Zhao et al. need qualifications. |
| Section 9 | OK | The theorem names and model descriptions match the files, subject to positive retained mass. |
| Markdown tables | PROBLEM | Two new formulas break their table rows when rendered. |
| `Vector.lean` module documentation | OK | The mathematical claims and limitations are accurate. |
| `Nucleus.lean` module documentation | PROBLEM | Some hypotheses are implicit. The top-k conclusion is too broad. The numerical example needs clearer wording. |

## 1. G6. Vector discrete Gaussian

### 1.1. Definitions and theorem statements

**`DPLean/DiscreteGaussian/Vector.lean:38–83, 109–122`**

The definitions are faithful.

* `dgVec a d` is the product of \(d\) copies of `dgMeasure a`.
* `dgVecShift a D` is its image under \(x\mapsto x+D\).
* `dgVecShift_eq_pi` establishes the product representation after translation.
* `dgMuVec a D` uses the natural absolute value of every integer coordinate.

The underlying scalar definitions agree with the prose. See `DPLean/DiscreteGaussian/Basic.lean:30–49`, `Tradeoff.lean:30–33` and `Shift.lean:37`.

The interpretation uses \(a=1/\sigma>0\).

`indist_gdp_pi` proves the directional composition statement for probability measures. Its induction includes the empty product. `symIndist_gdp_dgVecShift` applies it in both directions.

The scalar result used at lines 115–120 is the exact characterization in `Shift.lean:136–137`. Zero coordinates receive parameter zero explicitly.

There is no circular assumption. No hypothesis assumes the vector privacy guarantee.

The sensitivity theorem concerns a fixed neighboring pair. Applying it to every neighboring pair of a query gives the mechanism guarantee. A common translation of both output distributions preserves the guarantee.

### 1.2. Upper and lower bounds

**`Vector.lean:124–205`**

Write \(M(D)\) for the smallest nonnegative GDP parameter of the vector pair. Write

\[
B(D)=\sqrt{\sum_i\mu(|D_i|)^2}.
\]

The following inequalities are correct.

\[
\max_i\mu(|D_i|)
\le M(D)\le B(D)
\le \|D\|_2\mu_*.
\]

The maximum is understood for positive dimension. The empty product has parameter zero.

The last inequality follows coordinate by coordinate from

\[
\mu(0)=0,\qquad \mu(1)=\mu_*,
\qquad \mu(n)<n\mu_*\quad(n\ge2).
\]

Consequently:

* `dgMuVec_eq_of_natAbs_le_one` gives equality when every coordinate has magnitude at most one.
* `dgMuVec_lt` gives strict inequality whenever some coordinate has magnitude at least two.
* `norm_mul_lt_dgMuVec` gives \(B(D)>\|D\|_2/\sigma\) for every nonzero shift.
* `dgMuShift_le_of_symIndist_dgVecShift` gives the lower bound by projection onto a changed coordinate.
* `symIndist_gdp_dgVecShift_single_iff` gives the exact parameter when one coordinate changes.

The sentence about the true parameter lying between the maximum and the composition bound is correct. The minimum exists. The admissible parameters form a nonempty closed subset of \([0,\infty)\). Closedness also follows from the event inequalities in `DPLean/Core/Curve.lean:271–274`.

The distinction between the composition bound and the true parameter matters. The earlier report already establishes a strict example.

For \(D=(1,1)\) and \(\sigma=1\),

\[
M(D)\approx1.4449259184,\qquad
B(D)=\sqrt2\mu_*\approx1.4789.
\]

See `reviews/codex_scan4_dgauss_check.md:535–551, 821–864`.

### 1.3. Incorrect exactness claim in the English README

**`README.md:5`, sentence beginning “Added on 24 December 2026”**

The phrase “the bound \((\Delta_2\cdot\mu_*)\)-GDP, exact when one coordinate changes” is false.

Take \(d=1\), \(D=(2)\), \(\Delta_2=2\), and \(\sigma=1\).

The exact parameter is

\[
\mu(2)=2.089873284515478\ldots
\]

The sensitivity bound is

\[
2\mu_*=2.091520239031934\ldots
\]

The strict inequality holds for every \(\sigma>0\) by `Shift.lean:111–116`.

The sharper bound \(B(D)\) is exact in this example.

**Proposed sentence**

> Added on 24 December 2026. For an integer vector with independent discrete Gaussian noise, the GDP parameter is at most \(\sqrt{\sum_i\mu(|D_i|)^2}\le\Delta_2\mu_*\). The first bound is exact when one coordinate changes.

The Chinese item 5 at `README.md:225` correctly identifies the sharper bound as exact.

### 1.4. Composition wording and sensitivity

**`docs/离散高斯、解码、抽样率与审计.md:180`**

The composition explanation can be read as claiming that the smallest parameter of the product equals the square root of the sum of squares.

`indist_gdp_pi` proves sufficiency. The strict example above demonstrates the distinction.

**Proposed sentence**

> The GDP composition theorem gives the product pair the valid GDP bound \(\sqrt{\sum_i\mu_i^2}\).

**Same file, line 184**

The statement about the unknown exact parameter is reasonable as a statement about the general problem. The earlier report already solves particular cases with multiple changed coordinates.

**Proposed sentence**

> For shifts in two or more coordinates, we have no general formula for the smallest GDP parameter.

**Same file, line 187**

The sentence about \(\Delta/\sigma\) needs two qualifications.

First, G3 establishes failure for a unit shift. G5 establishes failure for arbitrary positive integer shifts.

Second, the preceding theorem permits a loose sensitivity bound. For a unit shift at \(\sigma=1\), choosing \(\Delta=2\) gives a valid parameter \(2/\sigma=2\).

**Proposed sentence**

> The rule \(\Delta/\sigma\) can underestimate privacy loss. For a single changed coordinate of magnitude \(\Delta\ge1\), G3 and G5 give \(\mu(\Delta)>\Delta/\sigma\).

### 1.5. Correction factors

**`docs/离散高斯、解码、抽样率与审计.md:146–151, 187`**

I recomputed the values with 60 decimal digits of working precision.

I used

\[
p_0=\left(\sum_{j\in\mathbb Z}
e^{-j^2/(2\sigma^2)}\right)^{-1},
\qquad
\mu_*=2\Phi^{-1}\left(\frac{1+p_0}{2}\right).
\]

| \(\sigma\) | Recomputed \(\mu_*\) | Recomputed \(\sigma\mu_*\) | Printed factor | Verdict |
|---:|---:|---:|---:|---|
| 0.5 | 2.488381904226 | 1.244190952113 | 1.244 | OK |
| 1 | 1.045760119516 | 1.045760119516 | 1.046 | OK |
| 2 | 0.505325436469 | 1.010650872939 | 1.011 | OK |
| 5 | 0.200334505064 | 1.001672525319 | 1.0017 | OK |

The four correction factors are correct.

### 1.6. Literature comparison document

**`docs/文献对照.md:227`, sentence beginning “12 月 24 日的补充”**

The formula and inequality are correct.

The phrase covering all other cases includes the zero shift. Its exact parameter is zero. The general limitation concerns shifts in at least two coordinates.

The notation also inherits \(\mu(n)\) from a definition for nonzero shifts. The vector formula uses \(\mu(0)=0\).

**Proposed sentence**

> For an integer shift \(D\) with independent discrete Gaussian noise, the GDP parameter is at most \(\sqrt{\sum_i\mu(|D_i|)^2}\le\|D\|_2\mu_*\), with \(\mu(0)=0\). The first bound is exact when at most one coordinate changes. The general case with multiple changed coordinates remains open.

## 2. H6. Nucleus sampling

### 2.1. Does `IsNucleus` model the intended decoder?

**`DPLean/Selection/Nucleus.lean:81–115`**

Yes, for the stated shortest-prefix convention.

The three conditions are exactly the required conditions for nonnegative probabilities.

Suppose a decreasing probability order produces a shortest qualifying prefix \(N\).

Every retained candidate is at least as probable as every excluded candidate. Its mass reaches \(\pi\). Removing its last candidate drops the mass below \(\pi\).

The last candidate has minimum probability in \(N\). Removing any other candidate drops the mass by at least as much. Thus every deletion satisfies the third condition.

Conversely, suppose `IsNucleus p π N` holds.

Order candidates by decreasing probability. Within a boundary tie, put the members of \(N\) first. The first condition permits this ordering.

The second condition establishes that the prefix \(N\) reaches the target. The third condition establishes that its immediately preceding prefix fails. Nonnegativity handles every shorter prefix.

Thus the definition describes precisely the sets obtainable by choosing a tie order.

It does not encode one fixed global tie order. This matters when interpreting existential claims about neighboring inputs.

The standard definition appears in [Holtzman et al., Section 3.1](https://arxiv.org/pdf/1904.09751#page=4). The exact boundary convention also agrees with [Hugging Face Transformers v4.57.1, `TopPLogitsWarper`](https://github.com/huggingface/transformers/blob/v4.57.1/src/transformers/generation/logits_process.py#L445-L466) under exact arithmetic and the default minimum of one retained token.

Implementations with a larger minimum number of retained tokens, additional filtering or a strict cumulative threshold have different semantics.

**`Nucleus.lean:10–11` and `docs/离散高斯、解码、抽样率与审计.md:574`**

The tie-order wording could be made unambiguous.

**Proposed sentence**

> `IsNucleus p π N` holds exactly when some ordering by decreasing probability, with an arbitrary order within ties, produces \(N\) as the shortest prefix reaching \(\pi\).

### 2.2. Positive target mass and normalization

**`Nucleus.lean:83–87, 119–136`**

`IsNucleus` accepts arbitrary real targets. This has several consequences.

* For \(\pi\le0\), the empty set satisfies `IsNucleus`.
* For positive softmax probabilities and \(\pi\le0\), it is the only nucleus.
* At \(\pi=1\), the entire vocabulary is retained.
* For \(\pi>1\), a nonempty softmax distribution has no nucleus.

`truncLaw` is the correct conditional distribution when its retained mass is positive.

For an empty retained set, it is identically zero. Its total mass is zero.

Similarly, `IsTopK` permits \(k=0\). Its retained set is then empty.

These are legitimate mathematical definitions. The empty cases do not describe sampling mechanisms that produce a token.

**Affected passages**

* `docs/离散高斯、解码、抽样率与审计.md:34–35, 288–301, 574`
* `README.md:5, 233`
* `Nucleus.lean:9–15, 23–28`

**Proposed sentence**

> Assume a finite nonempty vocabulary, \(0<\pi\le1\) for nucleus sampling and \(1\le k\le V\) for top-k sampling. The truncated law is obtained by renormalizing the positive softmax mass of the retained set.

### 2.3. Does `trunc_profile_eq_one_of_disjoint` prove the profile claim?

**`Nucleus.lean:139–146`**

The theorem proves the identity

\[
P_N(N)-e^\varepsilon Q_{N'}(N)=1.
\]

It proves this for every real \(\varepsilon\).

Its hypotheses require disjoint retained sets and positive retained mass for the first distribution. They suffice for this identity.

The theorem does not explicitly take a supremum over events. It also allows arbitrary real weights.

For probability distributions, the missing argument is immediate. Every event \(S\) satisfies

\[
P_N(S)-e^\varepsilon Q_{N'}(S)\le1.
\]

The event \(N\) attains one. Consequently,

\[
\delta_{P_N,Q_{N'}}(\varepsilon)=1.
\]

The reverse direction follows from the event \(N'\). The symmetric profile and the worst-case mechanism profile therefore equal one as well.

For arbitrary signed weights, the event identity alone does not imply that one is the greatest event difference.

For example, take retained weights \(2,-1\) on the first two candidates. Their total is one. Give the second distribution all its mass on a third candidate. The first singleton event has difference two.

I checked the full maximum statement in Lean in `scratch/night6/codex_lean_a/Check.lean:41–74`, including normalization of both nucleus distributions.

The intended privacy conclusion is correct for the decoder.

**Proposed sentence for `Nucleus.lean:139–140` and the main document, line 290**

> For two probability laws with positive retained mass and disjoint retained sets, the event \(N\) attains the largest possible difference of one for every real \(\varepsilon\). Hence the privacy profile equals one.

### 2.4. Threshold and overlap

**`Nucleus.lean:49–77, 150–213`**

The definition

\[
\theta(b)=\frac{e^b}{1+e^b}
\]

is correct. Its positivity, strict increase, upper bound and inverse relation are correct.

`softmax_odds_le` proves the division-free inequality

\[
P(S)Q(S^c)\le e^{2b}Q(S)P(S^c).
\]

Only the coordinate change bound is needed here.

If \(N,N'\) are disjoint and have respective masses at least \(\pi\), then

\[
P(N)\ge\pi,\qquad Q(N)\le1-\pi.
\]

The odds inequality gives

\[
\pi^2\le e^{2b}(1-\pi)^2.
\]

Thus \(\pi\le\theta(b)\).

`nucleus_inter_nonempty` is stronger than the nucleus statement in the prose. It applies to arbitrary sets with sufficient mass. It requires neither minimality nor sorting.

The proof works for every finite vocabulary size. It also handles \(\pi=1\) through the division-free argument.

**`docs/离散高斯、解码、抽样率与审计.md:303`**

The displayed odds argument divides by \(1-\pi\). It needs an endpoint qualification.

**Proposed sentence**

> Disjointness implies \(\pi^2\le e^{2b}(1-\pi)^2\), hence \(\pi\le\theta(b)\). This argument also covers \(\pi=1\).

### 2.5. The matching construction

**`Nucleus.lean:280–374`**

`halfScore H b` assigns score \(b\) on \(H\) and zero elsewhere.

For a nonempty vocabulary of even size, choose complementary halves \(H,H^c\).

Their respective high-score masses are exactly

\[
\frac{(V/2)e^b}{(V/2)e^b+V/2}=\theta(b).
\]

When \(b>0\), every high-score candidate ranks strictly above every low-score candidate.

Consequently, for \(\pi\le\theta(b)\), each nucleus stays in its own high half. This holds at equality. It also holds under every tie order within the halves.

`nucleus_disjoint_of_le` proves this universal statement for the explicit construction.

`exists_disjoint_nuclei_iff` proves an existential equivalence. It includes existence of both nuclei. Its witnesses are genuine.

The universal statement about all tie orders in Section 3.6 is justified by combining the construction with `nucleus_disjoint_of_le`.

### 2.6. Which hypotheses are necessary?

**`Nucleus.lean:354–374`**

| Hypothesis | Necessary? | Reason |
|---|---|---|
| `hb : 0 < b` | Can be weakened | The existential equivalence remains true at \(b=0\) when tie orders may differ. |
| `hba : b ≤ a` | Yes, for the stated threshold | The clipping range limits the achievable score changes. |
| `hπ1 : π ≤ 1` | No | The reverse implication already gives \(\pi\le\theta(b)<1\). |
| `hV : Even V` | Yes, for this general sharp formula | Odd vocabularies can have a smaller threshold. |
| `hV0 : 0 < V` | Yes | An empty vocabulary cannot reach a positive target. |
| `0 < π` | Needed for sampling | The set equivalence remains true at nonpositive targets through empty nuclei. |

I checked the equivalence without `hπ1` in Lean in `Check.lean:26–39`.

At \(b=0\), the two score vectors must agree. Uniform probabilities permit disjoint nuclei for \(\pi\le1/2\) if the two tie orders can differ.

A fixed decoder using the same tie order on identical scores gives identical nuclei. Strict positivity of \(b\) is important for the tie-independent construction and its privacy interpretation.

For the condition \(b\le a\), take \(V=2\), \(a=0\), \(b=1\), and \(\pi=0.6\). Both score vectors must be zero. Both nuclei contain both candidates. Yet \(0.6<\theta(1)\).

The effective score change bound is \(\min(a,b)\) when \(a,b\ge0\).

The nonempty-vocabulary assumption already appears in `docs/离散高斯、解码、抽样率与审计.md:208`. The score restrictions appear at line 214. The detailed H6 statement at lines 298–301 is correct in that context.

The standalone English README and module overview need these conditions.

**Proposed sentence**

> For a positive even vocabulary size, \(0<b\le a\) and \(0<\pi\le1\), neighboring score vectors with disjoint nuclei exist if and only if \(\pi\le e^b/(1+e^b)\).

## 3. Odd vocabulary sizes

**`docs/离散高斯、解码、抽样率与审计.md:319` and `Nucleus.lean:37–38`**

The stated limitation of the formalization is accurate.

I obtained the following exact threshold for odd vocabulary sizes. This is a separate mathematical derivation. It has not been formalized in Lean.

Let

\[
V=2m+1,\qquad m\ge1,\qquad
E=e^b,\qquad T=e^a,\qquad 0<b\le a.
\]

Define

\[
R_1=\frac{mTE}{mT+E},
\]

\[
R_2=\min\left\{
E,\frac{mT}{m+1},\frac{mE^2}{m+1}
\right\},
\qquad R=\max\{R_1,R_2\}.
\]

For the existential tie choices in `IsNucleus`, the exact criterion is

\[
\boxed{\quad
\text{Disjoint nuclei exist}
\iff
0<\pi\le\frac{R}{1+R}.
\quad}
\]

Here the sampling domain is \(0<\pi\le1\).

For \(V=1\), disjoint nonempty nuclei are impossible.

### 3.1. Upper bound

Let \(A,B\) be disjoint nuclei. Exchange the two inputs if necessary so that \(k=|A|\le |B|=\ell\). Put \(r=V-k-\ell\).

Let \(X\) be the first input's unnormalized softmax mass on \(A\). Let \(Y\) be the second input's unnormalized mass on \(B\).

**Case 1. At least one candidate lies outside both sets.**

Here \(r\ge1\).

The two retained-mass odds are bounded by

\[
\frac{X}{Y/E+r},
\qquad
\frac{Y}{X/E+r}.
\]

The smaller of these is at most

\[
\frac{\min(X,Y)}{\min(X,Y)/E+r}.
\]

Since \(k\le m\), we have \(\min(X,Y)\le mT\). The resulting upper bound is \(R_1\).

**Case 2. The two nuclei cover the vocabulary.**

Here \(r=0\), \(k\le m\) and \(\ell\ge m+1\).

H6 bounds the smaller odds by \(E\).

The box bounds the first odds by \(kT/\ell\).

The ranking condition on the second input implies \(s'_i\le s'_j\) for \(i\in A\), \(j\in B\). The coordinate change bound gives \(s_i-s_j\le2b\).

Therefore the first odds are also bounded by \(kE^2/\ell\).

Together these give \(R_2\).

### 3.2. Attainment

For \(R_1\), split the vocabulary into groups of sizes \(m,m,1\).

Use the following group scores.

| Group | First input | Second input |
|---|---:|---:|
| First \(m\) candidates | \(a\) | \(a-b\) |
| Second \(m\) candidates | \(a-b\) | \(a\) |
| Remaining candidate | \(0\) | \(0\) |

Each high group has odds \(R_1\). The two high groups are disjoint.

For \(R_2\), use groups of sizes \(m,m+1\). Put

\[
u=\min\left\{a,2b,b+\log\frac{m+1}{m}\right\}.
\]

| Group | First input | Second input |
|---|---:|---:|
| First \(m\) candidates | \(u\) | \(u-b\) |
| Remaining \(m+1\) candidates | \(0\) | \(b\) |

The first group's odds on the first input equal \(R_2\). The second group's odds on the second input are at least \(E\).

If \(u=2b\), the second input has a boundary tie. Put the second group first in that tie.

Taking shortest qualifying prefixes gives disjoint nuclei for each target up to the stated threshold.

I checked both constructions using exact rational weights in 270 parameter combinations. I also enumerated small integer-weight grids for vocabulary sizes two through five.

### 3.3. When does the even threshold remain sharp?

For odd \(V=2m+1\), the threshold \(\theta(b)\) is attainable under existential tie choices exactly when

\[
b\ge\log\frac{m+1}{m}
\quad\text{and}\quad
a-b\ge\log\frac{m+1}{m}.
\]

For example, \(V=3\) and \(a=b=\log2\) give the sharp target threshold \(1/2\). The even-vocabulary formula gives \(2/3\).

With \(V=3\), \(a=\log4\) and \(b=\log2\), the target \(2/3\) becomes attainable. One construction uses scores

\[
(\log4,0,0),\qquad
(\log2,\log2,\log2).
\]

The second input must break its tie favorably.

The parity restriction in the Lean equivalence is therefore mathematically meaningful.

## 4. Privacy above the threshold

### 4.1. The weak bound

**`Nucleus.lean:215–276`**

The proof is correct.

For scores in \([0,a]\), every candidate has original probability at least

\[
q=\frac1{1+(V-1)e^a}.
\]

Renormalization increases or preserves the probability of every retained candidate.

Above the threshold, the two retained sets have a common candidate \(i_0\). Both truncated distributions assign it probability at least \(q\).

For any event \(S\), there are two cases.

* If \(i_0\in S\), then \(Q(S)\ge q\).
* If \(i_0\notin S\), then \(P(S)\le1-q\).

For \(\varepsilon\ge0\), both give

\[
P(S)-e^\varepsilon Q(S)\le1-q.
\]

The reverse direction follows by exchanging the inputs.

Thus the claimed profile bound is correct. The assumptions imply \(V\ge1\), so \(q>0\).

The restriction \(\varepsilon\ge0\) matters. For sufficiently negative \(\varepsilon\), the entire vocabulary can violate this upper bound.

### 4.2. Meaning of a common candidate

**`docs/离散高斯、解码、抽样率与审计.md:318` and `README.md:233`**

The phrase “a common candidate is not a privacy guarantee” is too broad.

Under the box assumptions, a common candidate gives a genuine approximate DP guarantee. Its numerical value can be extremely weak.

Pure DP can still fail.

For example, take

\[
s=(2,1,0),\qquad s'=(2,0,1),
\qquad a=2,\quad b=1,\quad \pi=0.9.
\]

Here \(\theta(1)\approx0.7311\).

The two largest original probabilities sum to approximately \(0.90997\). The nuclei are \(\{1,2\}\) and \(\{1,3\}\).

They share candidate 1. Candidate 2 has truncated probability \(1/(1+e)\) under the first input and zero under the second.

No finite pure DP parameter exists for this pair.

**Proposed sentence**

> A common retained candidate rules out complete privacy failure. Under the clipping assumptions it gives the weak approximate DP bound \(\delta(\varepsilon)\le1-1/(1+(V-1)e^a)\) for \(\varepsilon\ge0\). Pure DP can still fail.

The statement at line 320 about the unknown exact profile is reasonable as a statement about the general worst-case problem.

**Proposed sentence**

> We have no general formula for the worst-case privacy profile of nucleus sampling above the threshold.

### 4.3. Numerical thresholds

**`docs/离散高斯、解码、抽样率与审计.md:305–315`**

| Target \(\pi\) | Recomputed \(b\) | Recomputed \(2b\) | Printed row |
|---:|---:|---:|---|
| 0.50 | 0 | 0 | OK |
| 0.80 | 1.386294361120 | 2.772588722240 | OK |
| 0.90 | 2.197224577336 | 4.394449154672 | OK |
| 0.95 | 2.944438979166 | 5.888877958333 | OK |
| 0.99 | 4.595119850135 | 9.190239700269 | OK |

The table is correct.

At line 315, the second comparison uses \(4.39\) as the exact threshold.

Take \(2b=4.392\). This satisfies \(2b\ge4.39\), yet

\[
2b<2\log9.
\]

The overlap theorem still applies. Complete failure is impossible.

**Proposed sentence**

> For \(\pi=0.9\), overlap is guaranteed when \(2D/\tau<2\log9\). For positive even \(V\), complete failure is possible when \(2D/\tau\ge2\log9\). The cutoff is approximately \(4.39445\).

The approximation \(b=\log9\approx2.2\) at `README.md:233` is correct.

## 5. H7. Top-k sampling

**`Nucleus.lean:117–120, 376–415`**

`IsTopK` describes a set of exactly \(k\) candidates satisfying the ranking condition.

It permits arbitrary tie choices. Implementations that retain every candidate tied at the cutoff can retain more than \(k\) items. For example, [Hugging Face Transformers v4.57.1](https://github.com/huggingface/transformers/blob/v4.57.1/src/transformers/generation/logits_process.py#L501-L513) uses a strict comparison with the kth score.

This distinction does not affect the H7 construction. Its high-score group contains precisely \(k\) candidates. There is a strict gap at the cutoff.

`exists_disjoint_topK` proves existence of both top-k sets. It also proves that every admissible choice on the first input is disjoint from every admissible choice on the second.

The construction works whenever \(0<b\le a\) and \(2k\le V\).

The case \(k=0\) is trivial and gives no sampling distribution.

For \(1\le k\le V\), the restriction \(2k\le V\) is necessary. Every pair of sets of size \(k\) satisfies

\[
|N\cap N'|\ge2k-V.
\]

When \(2k>V\), complete failure through disjoint support is impossible.

In particular, \(k=V\) recovers the full softmax law.

I checked the full maximum event difference for positive \(k\) in `Check.lean:76–88`.

**Affected passages**

* `docs/离散高斯、解码、抽样率与审计.md:294`
* `README.md:5, 233`
* `Nucleus.lean:27–28, 405–406`

The H7 theorem rows at lines 35 and 292 of the main document already include the essential cardinality restriction.

**Proposed sentence**

> For \(1\le k\le V/2\), top-k truncation can cause complete privacy failure for every \(0<b\le a\), however small \(b\) is. When \(2k>V\), every two top-k sets overlap.

## 6. Vector lower bound and multiple releases

**`docs/离散高斯、解码、抽样率与审计.md:492–497`**

The revised row contains three mathematically correct statements.

1. The single-release sensitivity guarantee is \(\Delta\mu_*\)-GDP.
2. Every nonzero integer shift fails GDP at \(\|D\|_2/\sigma\).
3. The adaptive composition guarantee is

\[
\sqrt{\sum_t\Delta_t^2\mu_*(\sigma_t)^2}.
\]

The last statement requires the conditional mechanism guarantee for every previous transcript. The row states the required deterministic sensitivity and scale conditions.

The earlier report gives the relevant arguments at `reviews/codex_scan4_dgauss_check.md:491–533, 553–654`.

The second statement follows from a short independent argument.

Put \(\nu=\|D\|_2/\sigma\). The discrete product experiment has likelihood-ratio second moment \(e^{\nu^2}\). This follows from [Canonne, Kamath and Steinke, Proposition 5](https://arxiv.org/pdf/2004.00010#page=6), with Rényi order two.

The Gaussian experiment with parameter \(\nu\) has the same second moment.

If the discrete experiment satisfied \(\nu\)-GDP, [Dong, Roth and Su, Theorem 2.10](https://arxiv.org/pdf/1905.02383#page=12) would supply a common randomized transformation from the Gaussian experiment to the discrete one.

Equality of the second moments forces the Gaussian likelihood ratio to be determined by the discrete output.

For \(\nu>0\), that likelihood ratio has a continuous lognormal distribution. A function of a countable output has countable range. This is impossible.

The adaptive composition rule is established in [Dong, Roth and Su, Theorem 3.2 and Corollary 3.3](https://arxiv.org/pdf/1905.02383#page=17).

The prose issue is at line 492. It describes every result in the table as lacking Lean verification. The revised row includes G6.

**Proposed sentence**

> This section collects results proved on paper. The single-release vector bound in the following table was also verified in Lean on 24 December 2026.

## 7. Novelty and prior work

### 7.1. G6

**`docs/离散高斯、解码、抽样率与审计.md:45, 497, 519`**

**`Vector.lean:28–29`**

The qualified novelty claim agrees with `reviews/codex_scan4_dgauss_check.md:8, 491–533, 966–994`.

The earlier report distinguishes the known composition step from the particular constant \(\Delta\mu_*\).

My search found no external source stating the vector GDP guarantee with

\[
\Delta\mu_*
=
2\Delta\Phi^{-1}\left(\frac{1+p_0}{2}\right).
\]

The closest sources establish different results.

* [Dong, Roth and Su, Corollary 3.3](https://arxiv.org/pdf/1905.02383#page=17) establish the GDP composition rule.
* [Canonne, Kamath and Steinke](https://arxiv.org/pdf/2004.00010#page=15) establish multivariate discrete Gaussian results using concentrated DP and privacy-loss calculations.
* [Chen, Pandey and Awan, Section 4](https://arxiv.org/pdf/2611.01218#page=11) identify direct GDP analysis of the discrete Gaussian as a research direction.
* [Guo et al., Theorem 5.4 and Appendix A.4](https://arxiv.org/html/2507.19116v3) state a GDP bound for a graph-learning mechanism using discrete Gaussian noise.

The description at line 519 of Guo et al. is too general.

Their Lemma 4 displays the scalar grid bound \((\Delta+2t)/\sigma\). Their Theorem 5.4 concerns a particular covariance mechanism. The earlier audit also identifies defects in the justification.

**Proposed sentence**

> Guo et al. state a scalar discrete Gaussian GDP bound in Appendix A.4 and a bound for a graph-learning mechanism in Theorem 5.4. Their constants differ from \(\Delta\mu_*\). The earlier audit identifies gaps in their proof.

The qualified claim about the particular G6 constant remains supported.

### 7.2. H6

**`docs/离散高斯、解码、抽样率与审计.md:45, 321, 525`**

**`Nucleus.lean:32–35`**

The earlier report classifies the threshold as “NOT FOUND” at `reviews/codex_scan4_decode_check.md:18, 1375–1433`.

My search found no external source stating the exact nucleus threshold

\[
\frac{e^b}{1+e^b}
\]

together with the neighboring-score interpretation or the matching equal-halves construction.

The ingredients have prior art.

[Durfee and Rogers, Definition 4.2](https://arxiv.org/pdf/1905.04273#page=12) introduce the bounded-range likelihood-ratio property. The event odds inequality follows by summing the corresponding inequalities over pairs of outcomes.

[SubMix, page 10](https://arxiv.org/pdf/2201.00971#page=10) discusses possible additional privacy leakage from top-k and nucleus decoding.

[Zhao, Li and Wang, Appendix B.2](https://arxiv.org/html/2402.05864v3) discuss instability of both methods.

There is a numerical problem in the last source.

Their stated logits are \((0,-1,-2)\) and \((0,-2,-1)\). At unit temperature the first softmax vector is

\[
(0.665240956,\ 0.244728471,\ 0.090030573).
\]

The two largest probabilities sum to \(0.909969427\).

At their stated target \(0.95\), all three candidates survive on both inputs. Their displayed logits therefore fail to demonstrate the claimed support change at that target.

The same logits demonstrate instability at \(\pi=0.9\).

The instability claim is correct. The earlier report overstates the reliability of the published numerical example.

**Proposed sentence for line 525 and `Nucleus.lean:32–33`**

> Zhao, Li and Wang discuss the instability of top-p sampling in Appendix B.2. Their displayed logits give a support-change example at target mass \(0.9\).

The H6 novelty wording remains defensible. The search provides evidence for a qualified absence claim. It cannot establish publication priority.

### 7.3. H7

**`docs/离散高斯、解码、抽样率与审计.md:35, 294, 321, 526`**

**`README.md:5, 233`**

**`Nucleus.lean:32–33`**

The earlier report classifies H7 as following easily from known results. See `reviews/codex_scan4_decode_check.md:17, 1351–1373`.

[InvisibleInk, Section 4](https://arxiv.org/html/2507.02974v3) explicitly discusses a token losing positive probability under private top-k support selection. This gives infinite privacy loss for that token.

[Zhao, Li and Wang, Appendix B.2](https://arxiv.org/html/2402.05864v3) give a valid top-2 example with three candidates. Their two retained supports overlap.

The complete disjointness result for every \(1\le k\le V/2\) is an immediate extension of the support-loss argument.

Section 7 already uses the accurate classification.

The other passages could distinguish the established phenomenon from the precise H7 statement.

**Proposed sentence**

> Support loss under private top-k truncation is known. The complete-failure construction for \(1\le k\le V/2\) follows directly from that observation.

## 8. Module documentation and remaining passages

### 8.1. `DPLean/DiscreteGaussian/Vector.lean:4–30`

The overview correctly identifies the model, the composition theorem, the exact single-coordinate result and the limits of the formalization.

The distinction between the strict inequality for `dgMuVec` and the separate paper proof concerning the true parameter is correct.

The module gives no general exact formula for multiple changed coordinates. It makes no claim about sums of independent discrete Gaussian noises, modular aggregation or sampling.

I found no substantive overstatement in this module documentation.

### 8.2. `DPLean/Selection/Nucleus.lean:3–39`

The threshold, the weak bound and the equal-halves construction are correct.

The qualifications concerning target mass, score range, vocabulary size, tie orders and top-k cardinality are covered in Sections 2 and 5 of this report.

Line 30 identifies \(b=\log9\) with the ordinary privacy bound \(2b\). These quantities differ by a factor of two. The ordinary bound concerns the original softmax sampling mechanism.

**Proposed sentence**

> For \(\pi=0.9\), the threshold is \(b=\log9\approx2.1972\). At this value, the usual pure DP bound for untruncated softmax sampling is \(2b\approx4.3944\) per token.

Lines 37–38 accurately describe the coverage of the file.

### 8.3. Section 9

**`docs/离散高斯、解码、抽样率与审计.md:555, 561, 574–575`**

Every listed theorem name exists. The G6, H6 and H7 assignments are correct.

The vector model note accurately describes `dgVec` and `dgVecShift`.

The nucleus model note accurately states all three conditions of `IsNucleus`.

The normalization qualification from Section 2.2 applies to `truncLaw`.

**Proposed sentence for line 574**

> For nonnegative weights and positive retained mass, `truncLaw` is the probability distribution obtained by restricting the original weights to the retained set and normalizing them again.

### 8.4. Markdown rendering

**`docs/离散高斯、解码、抽样率与审计.md:28`**

**`docs/文献对照.md:227`**

Both rows contain unescaped vertical bars inside the inline formula `μ(|D_i|)`.

I parsed the documents with `markdown-it-py` with table support enabled.

The G6 row in the first document ends its second cell immediately after `μ(`. Its third cell becomes `D_i`. The remainder of the intended row disappears.

The literature comparison row similarly loses the remainder of its final cell.

This affects the rendered mathematical statements.

**Proposed formula for both table rows**

`μ_vec(D) = √(∑_i μ(abs(D_i))²) ≤ ‖D‖₂ · μ*`

## 9. Verification performed

Both individual Lean checks completed successfully.

* `lake env lean DPLean/DiscreteGaussian/Vector.lean`
* `lake env lean DPLean/Selection/Nucleus.lean`

The independent scratch file `scratch/night6/codex_lean_a/Check.lean` also passed Lean verification. It checks the one-coordinate counterexample to the English README, empty retained sets, removal of the redundant target hypothesis, normalization, and the maximum event difference for disjoint nucleus and top-k distributions.

The numerical checks in `scratch/night6/codex_lean_a/check.py` passed. They cover the four correction factors, all five threshold rows, the cited instability example, Markdown table parsing, finite rational-weight enumeration and the odd-vocabulary constructions.

I did not run `lake build` or repeat the full axiom audit. The full-build and axiom counts are those supplied in the request.

All files I created are under `scratch/night6/codex_lean_a/`. I made no changes elsewhere in the project and saved no downloaded files.