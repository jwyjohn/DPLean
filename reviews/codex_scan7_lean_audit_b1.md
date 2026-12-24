# codex review (lean audit b1: audits L7 to L10), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the document and of the Lean files at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| L7 printed formula | OK | Correct binomial reference, index range, subtraction convention and factor \(2m\delta\). |
| L7 counterexamples | OK | Both mechanisms satisfy DP. Both violations are genuine. |
| L7 validity and failure criterion | OK | The three strict inequalities and the existential quantifier are correct. |
| L7 published-paper wording | PROBLEM | The claim about published audit numbers exceeds the evidence. The description of the proof error needs precision. |
| L8 definitions and upper bound | OK | The transport set is nonempty and bounded below. Its infimum is attained. |
| L8 attainment and three families | OK | The hypotheses, coefficients and capped maxima are correct. |
| L8 numerical table | PROBLEM | All arithmetic is correct. The general-\(\delta\) column omits the cap at one. |
| L8 four-bit numerical claim | PROBLEM | The upper bound can strictly exceed the true maximum, even before reaching one. |
| L9 statements and numerical table | OK | The product law, threshold ranges, attainment and all five examples are correct. |
| L9 proof and independence wording | PROBLEM | The proof outline is accurate. The module docstring draws a stronger conclusion about independent channels than the cited theorem proves. |
| L10 statements and product mechanisms | OK | The product theorem covers arbitrary separate probability channels and every measurable joint guess map. |
| L10 numerical table | OK | Every fraction and decimal agrees with independent calculation. |
| L10 interpretation | PROBLEM | At \(\varepsilon=0\), the factor is exactly two. Convergence to one requires a qualification. |
| Novelty and Section 1.10 | PROBLEM | The priority claim for L9 exceeds the earlier search. L8 remains partly known. |
| Lean integrity | OK | All 27 inspected theorem dependencies use only the standard Lean axioms. Both scratch Lean checks passed. |

## 1. Audit scope and verification

The document references below refer to `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`.

The reference report is `reviews/codex_scan6_audit_check.md`.

I inspected the four Lean files and their relevant imported definitions. I checked the published statements against the reference report and the corresponding paper passages.

I also ran independent exact rational calculations. These covered the counterexamples, the transport coefficients, every requested numerical table and the additional four-bit counterexample below.

I checked two scratch Lean files using both specified strict elaboration options. They passed. The inspected declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

All my files are under `scratch/night7/codex_b1/`. I did not run `lake build` or modify any audited file.

## 2. Section 1.1. Background

### Document lines 19 to 23. Canary inclusion

The description of placing \(m\) examples into training is ambiguous. The inclusion indicators themselves are random in the membership example.

The conference algorithm samples independent inclusion bits for the candidate examples. See the [conference paper, Algorithm 1](https://proceedings.neurips.cc/paper_files/paper/2023/file/9a6f6e0d6781d1cb8689192408946d73-Paper-Conference.pdf).

**Replacement**

> Choose \(m\) candidate examples called canaries. Independently include each canary in the training set with probability \(1/2\). Its inclusion indicator is its secret bit.

### Document line 25. Statistical rejection

A large observed \(W\) does not establish a privacy violation with certainty. The test has a controlled false rejection probability.

**Replacement**

> Under the claimed privacy guarantee, an upper bound on \(\Pr[W\ge v]\) controls the probability of falsely rejecting that guarantee. The auditor rejects when the observed count reaches a threshold with a sufficiently small upper bound.

### Document line 29. Domain of the exact formula

The formula agrees with `OneRun.lean`, lines 56 to 59, 637 to 641 and 1083 to 1088.

It requires \(1\le v\le r\le m\). At \(v=0\), the mathematical expression contains division by zero. At \(v>r\), the point probability vanishes.

**Replacement**

> For \(\varepsilon,\delta\ge0\) and \(1\le v\le r\le m\), the exact record-level maximum is \(\min\{1,B+(m\delta/v)B(1-B)/b\}\).

### Document line 32. Novelty

“Eight new results” is ambiguous given the partly known results identified in the reference report.

**Replacement**

> This group contains eight results newly formalized in the library.

## 3. L7. `DPLean/Auditing/PrintedBound.lean`

### 3.1. Printed formula

**Verdict: OK.**

Relevant lines are 64 to 74, 135 to 176 and 575 to 587.

`guessProb ε 2` in `OneRun.lean`, line 32, equals

\[
p=\frac{e^\varepsilon}{1+e^\varepsilon}.
\]

`printedSlope` uses `Fin m`, with each index increased by one. Its mathematical index set is exactly \(1,\ldots,m\).

Natural subtraction gives zero when \(i>v\). Consequently, the shifted tail is \(f(0)=1\). This agrees with the real-valued negative threshold in the paper.

The denominator remains \(i\). The implementation takes the maximum over all \(m\) indices.

`printedBound` is exactly

\[
P=B+2m\delta A,\qquad
A=\max_{1\le i\le m}\frac{f(v-i)-f(v)}i.
\]

There is no cap at one.

This agrees with [Corollary 5.4 of the full paper](https://arxiv.org/pdf/2305.08846) and equations (2) and (3) of [conference Theorem 3.1](https://proceedings.neurips.cc/paper_files/paper/2023/file/9a6f6e0d6781d1cb8689192408946d73-Paper-Conference.pdf). The conference version puts the factor two inside its definition of \(\alpha\).

Reference report lines 38 to 94 and 243 to 249 agree.

The Lean threshold is natural. This suffices for the ternary statistic. For a real threshold, taking its ceiling preserves every relevant event and shifted tail. Nonpositive thresholds are immediate.

### 3.2. Two-canary counterexample

**Verdict: OK.**

Relevant lines are 184 to 215 and 219 to 298.

`tableLaw` constructs a finite sum of weighted Dirac measures. Its probability lemma requires nonnegative weights summing to one.

`twoMass` assigns mass per guess vector. The two distinct vectors with exactly one correct guess each receive \(61/320\).

`twoWeight` counts the two coordinate agreements correctly. `twoMech` uses those weights. `guessAll` returns `some` at every coordinate.

The resulting correctness-pattern distribution is

\[
\frac1{320}(15,61,61,183).
\]

Its masses sum to one.

I checked all eight ordered neighboring input pairs. The largest sum of positive differences \(P(g)-3Q(g)\) is \(1/20\). This establishes the required event inequality.

The independent calculations give

| Quantity | Exact value |
|---|---:|
| \(f(1)\) | \(15/16\) |
| Printed slope | \(1/16\) |
| Printed bound | \(19/20\) |
| Actual probability | \(61/64\) |
| Exact record-level maximum | \(61/64\) |
| Violation | \(1/320\) |

Document lines 44 and 52 are correct.

This example refutes the printed full-paper statements. Its positive and negative guess counts vary. The conference restriction requires separate treatment.

### 3.3. Six-canary counterexample

**Verdict: OK.**

Relevant lines are 302 to 361 and 398 to 452.

`sixBalanced` contains the twenty vectors of weight three.

`sixOpposite` complements every input bit.

`sixWeight` gives the uniform distribution on the balanced vectors after removing the complement of the input. The support has nineteen elements for balanced inputs and twenty otherwise.

`sixMech_counts` proves the required counts almost surely for every secret. All outputs with positive probability have exactly three positive and three negative guesses.

The removed complement is the unique vector with no correct guesses.

I checked all 384 ordered neighboring pairs. The greatest event probability difference is exactly \(1/20\).

| Quantity | Exact value |
|---|---:|
| \(f(1)\) | \(63/64\) |
| Printed slope | \(1/64\) |
| Printed bound | \(159/160\) |
| Actual probability | \(1\) |
| Violation | \(1/160\) |

Document lines 45 and 55 correctly distinguish the formalized channel from the separate argument implementing it through conference Algorithm 1.

Reference report lines 243 to 297 support that argument.

### 3.4. Valid range

**Verdict: OK.**

Relevant lines are 497 to 587 and 591 to 662.

`printedBound_valid` quantifies over arbitrary probability mechanisms and measurable ternary guess maps. Its guess budget is an almost-sure upper bound for every input.

The sufficient condition is exactly \(B\le p\).

The proof establishes

\[
(1-B)^2\le 2AD,\qquad
DB\le (1-p)vb,
\]

where \(D=\mathbb E[(v-X)_+]\).

These imply

\[
\frac{B(1-B)}{vb}\le 2A
\]

under the stated condition.

The treatment of thresholds outside the ordinary range is correct.

* At \(v=0\), the hypothesis \(B\le p\) is impossible.
* At \(v>r\), the event has probability zero.

`printedBound_valid_of_le_half` uses

\[
B\le P\le\frac12\le p
\]

for nonnegative privacy parameters. Its conclusion covers the conventional small printed values, including \(0.05\).

`printedBound_valid_pure` establishes the pure-DP statement throughout \(1\le v\le r\).

These results agree with reference report lines 434 to 535.

### 3.5. Exact failure criterion

**Verdict: OK.**

Relevant lines are 673 to 712.

Write

\[
H=\frac{B(1-B)}{vb}.
\]

The exact maximum is

\[
V=\min\{1,B+m\delta H\}.
\]

Failure means \(P<V\). Since \(m>0\), this is equivalent to

\[
\boxed{
2A<H,\qquad
0<\delta,\qquad
2m\delta A<1-B.
}
\]

All three inequalities in `printedBound_fails_iff` are correct. Their strictness is necessary.

The last condition handles saturation of the exact maximum. A comparison of slopes alone would be insufficient.

The existential witness is a probability mechanism with output type `ι → Option Bool`, equipped with the discrete measurable structure. Its guess map is `id`.

This is the intended class. A general measurable ternary auditor can be absorbed into the mechanism by postprocessing. Conversely, the direct-output witness is itself an admissible audit.

The criterion characterizes failure for the general ternary model. The fixed positive and negative counts of conference Algorithm 1 define a smaller class. The theorem makes no necessity claim for that smaller class.

Document line 47 and reference report lines 348 to 409 agree.

### 3.6. Prose and module docstring problems

**Document line 40. Widespread direct use**

Part A documents the paper's own use and several related investigations. It establishes no count of later studies directly using this formula.

**Replacement**

> The original paper uses this ternary formula in its experiments. We compared it with the exact record-level bound already formalized in the library.

**Document lines 51 and 57. Published numerical results**

The statement that published audit numbers are unaffected is too broad.

The theorem covers the specified ternary model and its binomial reference law. It establishes no universal conclusion about all published experiments, weighted scores, adaptive choices or implementations.

Reference report lines 529 to 535 explicitly limit the scope.

**Replacement**

> For ternary guesses with a fixed upper bound \(r\), the printed inequality is valid whenever its right-hand side is at most \(1/2\). This covers the usual small significance levels, including \(0.05\). The result gives no corresponding guarantee for arbitrary real-valued scores or reference distributions.

**Document line 54 and `PrintedBound.lean` lines 40 to 42. Dependence in Proposition 5.7**

The phrase “earlier guesses” obscures the relevant dependence.

Conditional on \(T=t\), the guesses are already fixed. The failure events can depend on earlier secret bits. Those bits determine earlier correctness indicators.

The problematic inference is the passage from conditional stochastic domination to an independent convolution. See [the full paper, page 21](https://arxiv.org/pdf/2305.08846) and reference report lines 299 to 346.

**Replacement**

> The proof of Proposition 5.7 uses an independent convolution after establishing conditional domination of a truncated score. Even for fixed output \(t\), the failure count can depend on earlier secret bits and hence on earlier correctness indicators. The required joint domination is unjustified. This diagnosis comes from the referee report.

**`PrintedBound.lean` lines 37 to 38 and 580. Exact maximum**

The expression called the exact bound is the uncapped upper bound.

For example, \(m=3,r=v=1,E=1,\delta=1/2\) gives \(B=p=1/2\). The uncapped expression is \(5/4\). The exact maximum is one.

**Replacement**

> The uncapped upper bound \(B+m\delta B(1-B)/(vb)\) is at most the printed bound. The exact maximum is the minimum of this expression and one.

**`PrintedBound.lean` lines 44 to 56. Scope and prior work**

The remaining limitations and prior-work descriptions agree with Part A. The report checked the listed sources and found no corresponding correction. Its wording appropriately describes a search result.

## 4. L8. `DPLean/Auditing/UserLevelApprox.lean`

### 4.1. Definitions and quantifiers

**Verdict: OK.**

Relevant lines are 68 to 111 and 125 to 202.

`UserSecretADP` quantifies over every secret assignment, user, replacement vector and measurable event. The replacement may change any subset of that user's bits. This is the intended whole-user adjacency.

The main theorems separately require probability measures.

`userSuccesses` counts precisely the users with at least \(t\) correct guesses. `successSet` contains precisely the successful correctness patterns.

`userSuccessProb` is

\[
p_t=\frac{Em}{Em+N-m},\qquad N=2^k.
\]

The cardinality and positivity results ensure

\[
0<m<N,\qquad 0<p_t<1
\]

under \(1\le t\le k\).

`flipBits` implements coordinatewise XOR.

`IsSuccessTransport` imposes nonnegativity and the correct row and column sums. The zero rows and columns force all transported mass to cross from success to failure.

`transportCost` takes the maximum over all source patterns for each displacement. Every inadmissible entry is zero. Including the zero displacement therefore contributes zero.

`crossCount`, line 472, counts exactly

\[
|\{z\in T:z\oplus d\notin T\}|.
\]

`userAuditBound` is the affine expression before the cap. The main theorems apply the cap explicitly.

### 4.2. The real infimum

**Verdict: OK. The infimum causes no weakening.**

Relevant lines are 93 to 103, 231 to 234, 405 to 417, 421 to 467 and 846 to 883.

The feasible set is nonempty. `exists_transport` constructs

\[
\pi(z,y)=\mathbf1_{\{z\in T,\ y\notin T\}}.
\]

Each successful row sums to \(N-m\). Each unsuccessful column sums to \(m\).

Every transport cost is nonnegative. This is proved by `transportCost_nonneg`.

The main upper-bound proof explicitly obtains a feasible witness. When the coefficient of the transport cost is positive, it invokes `le_csInf` with a nonemptiness witness and a proved lower bound.

I independently proved three additional statements in scratch Lean.

* The cost set is nonempty and bounded below for every \(k,t\).
* `minTransportCost` is its genuine greatest lower bound.
* For \(1\le t\le k\), `minTransportCost` is strictly positive.

I also proved generic attainment of the infimum in `scratch/night7/codex_b1/Minimum.lean`, lines 6 to 39.

The feasible transports form a closed subset of a finite-dimensional compact box. The cost is continuous because it is a finite sum of finite maxima of coordinate functions. Consequently, a minimizing transport exists.

The module's use of “smallest cost” is justified.

### 4.3. Upper bound and attainment

**Verdict: OK.**

Relevant lines are 333 to 403, 421 to 467, 633 to 683 and 815 to 840.

The upper theorem gives precisely

\[
\Pr[W_t\ge v]\le
\min\left\{
1,\,
B+\frac{Us\delta}{(N-m)v}\frac{B(1-B)}b
\right\}.
\]

The statistic is evaluated through `auditMean`, defined in `UserLevel.lean`, lines 48 to 52. The indicator inside that expectation gives the intended probability under uniform independent secrets.

The general attainment theorem has the important additional coefficient condition

\[
c\ge0,\qquad
c\,\operatorname{crossCount}(k,t,d)\le m
\quad\text{for every }d.
\]

It constructs a mechanism attaining the capped expression with coefficient \(c\).

Writing \(\tau=\max_d\operatorname{crossCount}(k,t,d)\), the largest available coefficient from that construction is \(m/\tau\).

The upper-bound coefficient is \(s/(N-m)\). Equality of the two coefficients holds in the three specified families.

This matches reference report lines 612 to 754.

### 4.4. Recalculation of both tables

**Verdict: The arithmetic is correct.**

Relevant Lean lines are 962 to 1045, 1048 to 1115 and 1133 to 1158.

Document lines 76 to 80 give the following values.

| Family | \(m\) | \(s\) | \(p_t\) | \(s/(N-m)\) |
|---|---:|---:|---|---:|
| At least one correct | \(N-1\) | \(N-1\) | \(E(N-1)/(E(N-1)+1)\) | \(N-1\) |
| All correct | \(1\) | \(N-1\) | \(E/(E+N-1)\) | \(1\) |
| Odd strict majority | \(N/2\) | \(N/2\) | \(E/(E+1)\) | \(1\) |

All entries agree.

For \(U=k=v=2\) and \(E=3\), we have \(B=b=p_t^2\). The uncapped expression simplifies to

\[
B+c\delta(1-B).
\]

The recalculation of document lines 84 to 87 gives

| Event | \(p_t\) | \(\delta=0\) | Exact general maximum | \(\delta=1/100\) |
|---|---:|---:|---|---:|
| Both users completely correct | \(1/2\) | \(1/4\) | \(\min\{1,1/4+3\delta/4\}\) | \(103/400\) |
| Both users have a correct bit | \(9/10\) | \(81/100\) | \(\min\{1,81/100+57\delta/100\}\) | \(8157/10000\) |

The second row reaches one at \(\delta=1/3\).

At \(\delta=1/2\), the displayed uncapped expression is \(219/200\). I also checked the strict excess over one in Lean.

**Replacement for the introduction to the table, document line 82**

> The general-\(\delta\) column gives the expressions before applying the cap. The exact maximum in each row is the minimum of the displayed expression and one.

### 4.5. Four-bit numerical claim

**Verdict: PROBLEM.**

Document line 91 says that for one user, \(k=4\) and \(t=2,3\), numerical calculations show that the upper bound is the true maximum, although the proposed mechanism cannot attain it.

This needs parameter restrictions. There is a direct counterexample to the general reading.

Take

\[
U=v=1,\quad k=4,\quad t=3,\quad
E=3,\quad\delta=\frac45.
\]

Here \(N=16\) and \(m=5\).

The exact transport cost is \(s=25/2\). I independently verified this value.

The ten unsuccessful patterns of weights one and two require total incoming mass \(50\). For a fixed displacement, at most four successful patterns can reach those ten targets. Hence \(4s\ge50\).

An attaining transport sends one unit from each successful pattern to the zero vector. It sends \(5/2\) units along every remaining success-to-failure pair at Hamming distance at least three. Every row and column has the required sum. The cost is \(25/2\).

The L8 upper bound is therefore

\[
\frac{5E+s\delta}{5E+11}
=\frac{25}{26}.
\]

Now compare a secret \(u\) with its bitwise complement \(\bar u\). Their corresponding successful guess sets are disjoint. Whole-user DP gives, after averaging,

\[
P\le E(1-P)+\delta.
\]

Consequently,

\[
P\le\frac{E+\delta}{E+1}
=\frac{19}{20}
<\frac{25}{26}.
\]

The transport upper bound is strictly loose here. It is already below one.

The module docstring, lines 43 to 46, makes the narrower claim that the coefficients differ. That claim is correct. For both \(t=2\) and \(t=3\), the transport numerator is \(25/2\), while the conditioning construction gives \(m(N-m)/\tau=11\).

**Replacement for document line 91**

> For \(k=4\) and \(t=2,3\), the transport upper bound and the conditioning construction have different coefficients. The file proves no general exactness result for these levels. For one user with \(t=3\), the transport upper bound can strictly exceed the true maximum.

### 4.6. Other wording problems

**Document line 61. Gaussian noise**

The sentence generalizes across all practical training procedures. Gaussian noise alone also does not establish a privacy guarantee.

**Replacement**

> Many differentially private training procedures use calibrated Gaussian noise and provide an approximate-DP guarantee \((\varepsilon,\delta)\).

**Document line 67 and module lines 14 to 15. Displacements**

The operation \(z+d\) needs a definition for an undergraduate audience.

**Replacement**

> For each displacement \(d\in\{0,1\}^k\), take the largest mass transported from \(z\) to \(z\oplus d\), where \(\oplus\) denotes coordinatewise addition modulo two. Sum these maxima over all \(d\).

**Module lines 22 to 23 and 815 to 816. Zero coefficient**

The wording \(m/c\) excludes the ordinary mathematical interpretation at \(c=0\). The Lean theorem expressly permits zero.

**Replacement**

> For every \(c\ge0\) satisfying \(c\,\mathrm{crossCount}(k,t,d)\le m\) for all displacements \(d\), a mechanism attains the capped expression with coefficient \(c\).

**Module lines 40 to 41. Independence**

Conditioning on a joint event generally introduces dependence between users. Independence describes the initial law.

**Replacement**

> The construction starts with independent threshold channels for the users. It mixes their joint law with the conditional law given at least \(v\) successful users, using conditioning weight \(\lambda\).

**Document line 89. Record-level equivalence**

The correspondence is correct for the full-guess setting. `userAuditBound_eq_auditBound`, lines 1127 to 1131, explicitly uses \(U\) secrets and \(U\) guesses.

**Replacement**

> For \(k=1\), the formula agrees with the binary record-level theorem with all secrets guessed. For \(t=k\), it agrees with that theorem for \(U\) secrets, \(U\) guesses and alphabet size \(2^k\).

## 5. L9. `DPLean/Auditing/ManyUsersTwo.lean`

### 5.1. Product law and exact maximum

**Verdict: OK.**

Relevant lines are 825 to 839, 865 to 893, 1015 to 1040 and 1077 to 1157.

`pairLaw` is the probability distribution

\[
\Pr[C=0,1,2]=\frac{(1,2,E)}{3+E}.
\]

`prodTwoTail` sums the product probabilities over all count vectors satisfying the threshold.

`pairChannel` gives the true two-bit output weight \(E\). Every other output receives weight one. The normalization is \(3+E\).

`pairMech` takes the product across users. Its singleton probability theorem explicitly proves the factorization.

The mechanism satisfies whole-user pure DP. Replacing one user changes only one factor.

`manyUsersTwo_tail_le` covers arbitrary output spaces, probability mechanisms and measurable joint guess maps.

`manyUsersTwo_tail_isGreatest` takes its maximum over mechanisms directly outputting guesses. The preceding general upper theorem and `pairMech_tail` justify the unrestricted maximum in the prose.

The same reasoning applies to `manyUsersTwo_tail_succ_isGreatest`.

The two proved ranges are exactly

\[
v\ge U+2,\quad E\ge1,
\]

and

\[
v=U+1,\quad U\ge3,\quad E\ge3.
\]

For \(v>2U\), the probability is necessarily zero. The first range therefore includes trivial cases, including every covered threshold when \(U=0,1\). Its substantive range is \(U\ge2\) and \(U+2\le v\le2U\).

Reference report lines 1226 to 1242 agree.

### 5.2. Numerical table

**Verdict: OK.**

For \(E=3\), the generating polynomial is

\[
\frac{(1+2x+3x^2)^U}{6^U}.
\]

I independently enumerated both count vectors and individual correctness patterns.

| Document line | \(U\) | \(v\) | Computed probability | Printed value |
|---|---:|---:|---:|---:|
| 111 | 2 | 4 | \(9/36=1/4\) | \(1/4\) |
| 112 | 3 | 5 | \(81/216=3/8\) | \(3/8\) |
| 113 | 3 | 6 | \(27/216=1/8\) | \(1/8\) |
| 114 | 4 | 6 | \(621/1296=23/48\) | \(23/48\) |
| 115 | 4 | 8 | \(81/1296=1/16\) | \(1/16\) |

All five rows are exact.

### 5.3. The two-user exception

Relevant lines are 883 to 887 and 1161 to 1174. The previous closed form appears in `TwoUsersExact.lean`, lines 559 to 575.

For two users and threshold three, the specified product value is

\[
\frac{E^2+4E}{(E+3)^2}.
\]

The unrestricted maximum is

\[
\frac{5E^2}{5E^2+10E+1}.
\]

The difference is strictly positive for \(E>1\). At \(E=3\), the values are \(7/12\) and \(45/76\).

The equality at \(E=1\) is also formalized.

**Document line 105. Necessity of the conditions**

The example establishes failure of the unrestricted extension to \(v=U+1\). It does not establish the necessity of every numerical hypothesis in the sufficient condition.

**Replacement**

> The extension to \(v=U+1\) fails in general. For \(U=2\), \(v=3\) and every \(\varepsilon>0\), the specified product mechanism falls strictly below the exact maximum.

**Module lines 21 to 23. Independent users**

The cited theorem compares one specified product law with the unrestricted optimum. It contains no universal quantifier over all independent user channels.

The conclusion about the entire class of independent channels requires an additional argument.

**Replacement**

> For two users, threshold three and \(\varepsilon>0\), the mechanism `pairMech` gives a strictly smaller probability than the unrestricted maximum. At \(\varepsilon=0\), the two values agree.

### 5.4. Proof idea

**Verdict: The description is mathematically sound, with an omitted second step.**

Relevant lines are 260 to 264, 388 to 397, 494 to 541, 614 to 645, 680 to 696, 748 to 821 and 901 to 962.

The Lean argument divides the likelihood by \(E\) for each user having two correct guesses. The resulting weight satisfies `HighLow`.

The induction operates on the recursively computed profile values.

`top2` averages the two largest low values. `low3` selects the remaining low value. The two-point Chebyshev argument combines that value with the two-correct value using weights \(1\) and \(E\).

The resulting profile is nonincreasing in the number of users with zero or two correct guesses.

The prefix comparison then uses the paired-average argument. Abel summation converts that comparison into the final likelihood inequality.

This agrees with the module's proof description. The reference report uses the down-set reduction in lines 1246 to 1353 and the paired averages in lines 1355 to 1477.

**More precise replacement for document line 119**

> The proof uses induction on the number of users. At each step, a rearrangement assigns the two largest low profile values to the one-correct patterns. A two-point Chebyshev inequality averages the remaining low value and the two-correct value with weights \(1\) and \(E\). A comparison of weighted prefix averages and Abel summation complete the proof. The induction replaces the down-set and block argument in the referee report.

The module's lines 31 to 33 could use the same weighted-average wording.

### 5.5. Interpretation of the exact p-value

Document line 117 is correct for the stated statistic and threshold range. The final clause can otherwise suggest a universal optimality claim about statistical tests.

**Replacement**

> In the proved threshold ranges, convolution gives the exact worst-case upper-tail probability. No smaller uniform upper bound is possible for this statistic under the stated privacy assumptions.

## 6. L10. `DPLean/Auditing/TwoSided.lean`

### 6.1. Event, probability and closed form

**Verdict: OK.**

Relevant lines are 71 to 105, 189 to 201, 424 to 480 and 515 to 582.

`correctBits` counts agreements without abstention.

`TwoSidedEvent` uses

\[
v\le W\ \lor\ W+v\le n.
\]

This is exactly the intended event. The addition-based second condition also handles \(v>n\) correctly. Natural subtraction in \(W\le n-v\) would otherwise create a spurious event at \(W=0\).

`twoSidedPower` averages the event probability over all secret vectors.

`upperHalf` computes

\[
D_n=\Pr[B>n/2]+\frac12\Pr[B=n/2].
\]

The central term is present exactly when \(n\) is even.

The denominator is positive for \(n\ge1\).

`twoSidedMax` divides the one-sided binomial tail by \(D_n\).

`majorityWeight` is \(E^{\max(W,n-W)}\). `majorityMass` includes the correct binomial multiplicities. `majorityMech` normalizes these weights over guess vectors.

A single bit replacement changes the exponent by at most one. The normalizing constant is independent of the secret.

`twoSided_audit_isGreatest` explicitly quantifies over output spaces, mechanisms and measurable guess maps. The separate upper theorem is universe-polymorphic.

The formalized statement agrees with reference report lines 1504 to 1567.

There are genuine degenerate cases.

* For \(v>n\), both sides are zero.
* For odd \(n\) and \(v=(n+1)/2\), the event is certain.
* For \(n=1,v=1\), the event is certain.
* At \(\varepsilon=0\), the uniform product mechanism attains the maximum.

The module records the important qualifications in lines 44 to 50.

### 6.2. Does `twoSided_product_upper` cover every joint guess map?

**Yes.**

Relevant lines are 626 to 632, 677 to 736 and 814 to 824.

The theorem quantifies over arbitrary measurable spaces \(\Omega_1,\Omega_2\) and arbitrary probability channels

\[
K_1:\{0,1\}\to\mathcal P(\Omega_1),\qquad
K_2:\{0,1\}\to\mathcal P(\Omega_2).
\]

The raw output law is

\[
K_1(u_0)\otimes K_2(u_1).
\]

The privacy hypothesis applies to this product mechanism.

The guess map has type

```lean
G : Ω₁ × Ω₂ → Fin 2 → Bool
```

Each guessed bit may use both outputs.

The hypothesis `hG` requires measurability of every guess-vector fiber. For this finite discrete codomain, that is equivalent to measurability of the joint guess map.

I independently checked in Lean that an ordinary `Measurable G` hypothesis supplies the required argument.

Lines 688 to 696 derive the individual channel privacy inequalities from the DP hypothesis on the product mechanism. No additional individual privacy assumption is imposed.

The proof permits different channels, arbitrary output spaces and arbitrary measurable joint decoding. Independent auditor randomness can also be incorporated into a channel output.

A shared random seed that induces dependence between the two channel outputs lies outside the product model.

The upper bound is

\[
\frac{E^2+1}{(E+1)^2}.
\]

`rrBit`, lines 630 to 632, implements ordinary binary randomized response. `rrProduct_secretDP` and `twoSided_product_attained`, lines 765 to 812, establish admissibility and attainment.

The joint product optimum is therefore exact.

For \(E>1\), the unrestricted advantage is

\[
\frac{E}{E+1}-\frac{E^2+1}{(E+1)^2}
=\frac{E-1}{(E+1)^2}>0.
\]

### 6.3. Numerical table

**Verdict: OK.**

I computed the binomial probabilities directly. I separately enumerated the Hamming layers with weights \(3^{\max(j,n-j)}\).

| Document line | \(n\) | \(v\) | Two-sided maximum | One-sided maximum |
|---|---:|---:|---:|---:|
| 139 | 2 | 2 | \(3/4\) | \(9/16\) |
| 140 | 3 | 3 | \(1/2\) | \(27/64\) |
| 141 | 4 | 3 | \(7/8\) | \(189/256\) |
| 142 | 10 | 9 | \(0.2565789474\) | \(0.2440252304\) |
| 143 | 20 | 16 | \(0.4185681315\) | \(0.4148415025\) |

The exact larger-case fractions are

\[
\begin{aligned}
n=10,\ v=9:\quad&
\frac{39}{152},\quad
\frac{255879}{1048576},\\
n=20,\ v=16:\quad&
\frac{1931121}{4613636},\quad
\frac{114030763929}{274877906944}.
\end{aligned}
\]

The printed four-decimal approximations all round correctly.

For the two-bit product mechanism,

\[
(3/4)^2+(1/4)^2=5/8.
\]

The value in parentheses on line 139 is correct.

### 6.4. The factor relative to the one-sided bound

**Verdict: PROBLEM.**

Document line 145 requires three qualifications.

For \(n/2<v\le n\), the ratio of the two maxima is exactly

\[
R_n=\frac1{D_n}.
\]

For \(v>n\), both maxima vanish. Their ratio is undefined.

At \(\varepsilon=0\), binomial symmetry gives

\[
D_n=\frac12,\qquad R_n=2.
\]

Thus doubling is exact in this case.

For every fixed \(\varepsilon>0\) and finite \(n\ge1\),

\[
\frac12<D_n<1,\qquad 1<R_n<2.
\]

For fixed positive \(\varepsilon\), the law of large numbers gives \(D_n\to1\). If \(\varepsilon\) varies with \(n\), this conclusion requires additional hypotheses.

The statement that a two-sided test has almost no cost also needs a specified meaning. The formula compares worst-case rejection probabilities. It establishes no general equivalence of statistical power.

**Replacement**

> For \(n/2<v\le n\), the two-sided maximum equals the one-sided maximum multiplied by \(1/(\Pr[B>n/2]+\tfrac12\Pr[B=n/2])\). This factor equals two when \(\varepsilon=0\). For fixed \(\varepsilon>0\), it lies strictly between one and two and tends to one as \(n\) grows. In this regime, doubling the one-sided bound is conservative.

### 6.5. Other prose and module docstring problems

**Document lines 133 and 149. Product optimality**

The opening assertion about the attaining mechanism is too general. The strict product gap is proved for \(n=v=2\) and \(\varepsilon>0\).

At \(\varepsilon=0\), `majorityMech` itself is uniform and factorizes.

**Replacement**

> The mechanism `majorityMech` attains the maximum. For \(n=v=2\) and \(\varepsilon>0\), every product mechanism with an arbitrary measurable joint guess map has probability at most \((E^2+1)/(E+1)^2\), strictly below \(E/(1+E)\).

**Module lines 12 to 14. One-sided tests and the union bound**

A known sign helps the power of a directional test. It is unnecessary for the validity of that test.

The union bound adds the two tail probabilities. Their individual probabilities for a given mechanism need not agree. Each is bounded by the same one-sided maximum.

**Replacement**

> A one-sided audit can lose power when the score orientation is unknown. A two-sided audit rejects for either extreme count. Applying the same worst-case one-sided bound to each tail gives a union bound of \(2\Pr[B\ge v]\).

**Module lines 37 to 39. Equality of the weights**

The sentence about binomial weights having equality is ambiguous.

The folded per-pattern masses of `majorityMech` satisfy equality in the adjacent-layer inequality. Folding an ordinary binomial law produces terms proportional to \(E^j+E^{n-j}\), which generally do not satisfy that equality.

See the actual attainment calculation in lines 261 to 291.

**Replacement**

> For `majorityMech`, the folded per-pattern masses on the upper half are proportional to \(E^j\), so the adjacent-layer inequality is an equality. Including the layer multiplicities gives the upper-half binomial weights, with half weight at the central layer.

**Module line 624. Product-mechanism heading**

The heading omits the positive-\(\varepsilon\) condition.

**Replacement**

> Two bits and positive \(\varepsilon\). Every product mechanism falls strictly below the maximum at \(v=2\).

## 7. Novelty and Section 1.10

### 7.1. L7

The reference report gives **NOT FOUND** for the counterexamples and the sufficient condition \(B\le p\). See lines 3 to 4 and 564 to 588.

The novelty wording in `PrintedBound.lean`, lines 52 to 56, is consistent with that verdict.

Document line 57 appropriately attributes the absence of an identified erratum to the search. Its mathematical scope needs the qualification given in Section 3.6 above.

Document line 239 repeats the unsupported claim of widespread use.

**Replacement for line 239**

> L7 identifies low-threshold counterexamples to the printed approximate-DP audit inequality and proves its validity for ternary audits at the usual small significance levels.

### 7.2. L8

The reference verdict is **PARTLY KNOWN**. See lines 5 and 756 to 760.

[Theorem 9 of Mahloujifar, Melis and Chaudhuri](https://arxiv.org/pdf/2410.22235) gives inequalities for arbitrary subsets of successful-guess counts. Under approximate DP, their combination supplies the record-level Stein inequality identified in the reference report.

The \(t=k\) case is already covered by the record-level theorem with alphabet size \(2^k\).

The search found no corresponding general transport formula for partial correctness within a user.

Document line 89 and `UserLevelApprox.lean`, lines 48 to 53, accurately describe this relationship. Document line 240 contains no explicit worldwide priority claim.

### 7.3. L9

The reference verdict is **NOT FOUND**, with low collision risk. See lines 9 and 1502.

`ManyUsersTwo.lean`, lines 45 to 49, uses appropriately qualified search language.

Document line 241 claims the first exact tail family for multiple users. This is too broad. Earlier one-bit product results already cover multiple users. The search also cannot establish worldwide priority for the more specific two-bit result.

**Replacement for the L9 part of line 241**

> L9 gives an exact upper-tail family for arbitrarily many users with two canaries each. The literature search found no earlier statement of this product optimum and its proved threshold ranges.

### 7.4. L10

The reference verdict is **NOT FOUND**, with medium collision risk. See lines 10 and 1580.

`TwoSided.lean`, lines 52 to 59, accurately acknowledges the relationship with established distance-based weights and likelihood-ratio arguments.

Section 1.5 makes no explicit priority claim. Its mathematical problems concern the product qualification and the factor at zero privacy budget.

**Replacement for the L10 part of line 241**

> L10 gives the exact two-sided rejection probability for a one-run audit with independent fair secret bits. The search found no earlier statement of this formula. Its proof uses ideas closely related to established distance-based optimality arguments.

### 7.5. Common limitations

Document line 244 correctly identifies the uniform independent secret assumption and the distinction between approximate and pure DP.

The common description could identify the different statistics explicitly, particularly because L8 counts successful users and L10 uses both tails.

**Replacement**

> All four results assume independent fair secret bits. They bound worst-case rejection probabilities over mechanisms satisfying the specified privacy guarantee. L7 and L8 allow approximate DP. L9 and L10 assume pure DP. The rejection probability of a particular training procedure can be much smaller than the worst-case value.