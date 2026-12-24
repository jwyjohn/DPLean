# codex review (lean audit b2: auditing), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan6_*.md`, `scan5_*.md`, `scan4_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the documents, of `README.md` and of the Lean files at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| L4 Lean statements | OK | The exact maximum and attainment hold for every stated parameter. |
| L4 level table | OK | All six entries agree with `twoUserLevel`. |
| L4 proof sketch | OK | The sketch accurately describes the Lean proof. Both proof routes establish the same optimum. |
| L4 numerical table | OK | All 20 entries round correctly. |
| L4 percentage comparison | PROBLEM | The largest relative gap is 9.1482%. The stated range needs a rounding qualification. |
| L5 Lean statements and closed forms | OK | Both branches, all four thresholds and the equality conditions are correct. |
| L5 general paper classification | PROBLEM | Section 5.7 omits the assumptions on \(E\) and \(v\). |
| L6 privacy model | OK | `ColSecretDP` correctly expresses simultaneous replacement of one hospital’s two bits. |
| L6 five maxima | OK | All five formulas have matching upper bounds and attainable witnesses. |
| L6 numerical table | OK | All 25 entries round correctly. |
| L6 numerical interpretation | PROBLEM | The approximately 10% reduction describes the equal-budget examples. |
| L6 middle tails | OK | The hospital guarantee leaves both maxima unchanged whenever \(\varepsilon_2\geq\varepsilon_1\). |
| L6 outside the stated range | PROBLEM | The blanket claim of nonsharpness is false. The symmetry extension needs clearer attribution. |
| Section 0, rows L4, L5, L6 | OK | The principal statements and parameter restrictions agree with Lean. |
| Section 5.9 | PROBLEM | The exactness and many-user algorithm statements need qualifications. |
| Section 7, novelty | PROBLEM | The overall novelty assessment agrees with the previous review. Some descriptions of prior results need greater precision. |
| Section 8, items 5 and 6 | PROBLEM | Existing partial solutions narrow these open questions. |
| Section 9 | OK | All listed theorem names and the hospital replacement explanation are correct. |
| README English summary | PROBLEM | The recursion result and the grid result need their parameter restrictions. |
| README Section 3.7, items 4 to 6 | PROBLEM | Item 4 needs the percentage qualification. Items 5 and 6 are mathematically correct. |
| Lean documentation | PROBLEM | One mathematical heading is incorrect. The grid module overstates nonsharpness outside its main range. |

## 1. Lean statements

### 1.1 Common model

`DPLean/Auditing/UserLevel.lean`, lines 42 to 64, 390 to 392 and 412 to 415.

`userCorrect` counts precisely the matching bits of one user.

`UserSecretDP` quantifies over every secret, user, replacement vector and measurable event. The replacement vector is arbitrary. It can preserve some of the original bits.

`auditMean` averages over all secrets with equal weights. This is exactly the independent uniform bit model.

The probability measure assumptions occur separately in the main theorems. The measurability hypothesis on every guess fibre is sufficient because the guess space is finite.

`thresholdMax` and `auditRec` agree with Sections 5.2 and 5.4.

I found no vacuous principal theorem. The attainment statements explicitly establish that the relevant feasible classes contain probability mechanisms.

### 1.2 L4

`DPLean/Auditing/TwoUsersExact.lean`, lines 37 to 57.

Writing \(s_{ij}=\mathbf1[i+j\geq v]\), the Lean definition is

\[
\ell_t(i,j)=
\begin{cases}
s_{ij} & i,j<t,\\
1 & \text{exactly one of }i,j\geq t,\\
1+s_{ij} & i,j\geq t.
\end{cases}
\]

This matches `docs/离散高斯、解码、抽样率与审计.md`, lines 585 to 593, including the mixed case.

`twoUserVal` uses the stated binomial multiplicities. `twoUserMax` takes the maximum over `range (k + 2)`, namely \(0,\ldots,k+1\).

The normalization is strictly positive by lines 374 to 378.

The quantifiers are correct.

| Theorem | Lines | Scope |
|---|---:|---|
| `twoUserAudit_tail_le` | 403 to 436 | Arbitrary measurable output space and measurable guess map |
| `twoUserAudit_tail_attained` | 461 to 518 | Every natural threshold \(t\), including thresholds beyond \(k+1\) |
| `twoUserAudit_tail_max_attained` | 521 to 527 | An actual maximizing mechanism |
| `twoUserAudit_tail_isGreatest` | 531 to 537 | Mechanisms whose output is the guess vector |
| `twoUserMax_two_two` | 542 to 556 | Exact formula for \(k=v=2\) |
| `twoUserMax_two_three` | 559 to 573 | Exact formula for \(k=2,v=3\) |

The distinction concerning `IsGreatest` is important. Its set contains direct guess mechanisms. The unrestricted upper bound and the direct guess witness together establish the maximum over arbitrary output spaces.

The prose at lines 595 to 600 accurately combines those results.

The cases \(k=0\), \(v=0\), \(v>2k\) and \(\varepsilon=0\) are covered. The corresponding constant events and uniform distributions give the expected values.

### 1.3 L5

`DPLean/Auditing/RecursionTwo.lean`, lines 116 to 153, 158 to 232 and 237 to 276.

`recTwoTwo` implements exactly the two rational functions printed in Section 5.7. The first branch includes \(E=5\). Both branches give \(15/16\) there.

`recTwoThree` implements the stated single rational function.

The exactness classification for two canaries per user is

| \(v\) | Equality between recursion and exact maximum |
|---:|---|
| 1 | Every \(\varepsilon\geq0\) |
| 2 | \(E=1\) or \(E=5\) |
| 3 | \(E=1\) |
| 4 | Every \(\varepsilon\geq0\) |

The factorization in lines 198 to 210 proves the second row. The positive difference in lines 270 to 276 proves the third.

The exact maxima are established separately in `TwoUsersExact.lean` and `OverlappingUnits.lean`. I checked their connection to the recursion with additional scratch Lean proofs.

`auditRec_three_canaries_log_two`, lines 321 to 333, establishes the recursion value \(2/9\). Its statement alone makes no optimality claim. The module documentation correctly explains this distinction.

### 1.4 L6

`DPLean/Auditing/OverlappingUnits.lean`, lines 52 to 80.

`ColSecretDP` is the correct formalization.

For any hospital \(h\), it replaces

\[
s(u,h)\longmapsto a(u)
\]

for every user \(u\), using an arbitrary function \(a\). Every other column remains unchanged. Quantification over all original secrets and replacement vectors supplies both directions of the privacy inequality.

`UserSecretDP.colSecretDP`, lines 60 to 70, correctly composes two row replacements. It proves the hospital guarantee with parameter \(2\varepsilon_1\).

`gridCorrect` counts all four correct guesses. `gridMean` and `gridTail1` through `gridTail4`, lines 82 to 96, agree exactly with the displayed formulas at document lines 645 to 649.

| Statistic | Upper bound lines | Attainment lines |
|---|---:|---:|
| Mean | 285 to 312 | 510 to 545 |
| \(P[W\geq1]\) | 315 to 335 | 547 to 582 |
| \(P[W\geq2]\) | 338 to 354 | 586 to 606 |
| \(P[W\geq3]\) | 357 to 373 | 610 to 630 |
| \(P[W\geq4]\) | 376 to 395 | 632 to 667 |

The attainment theorems establish each maximum separately. The mean and the fourth tail use the same weight construction. The text makes no claim that a single mechanism simultaneously maximizes all five objectives.

The proof sketch at document line 669 is accurate. `GridIneq`, lines 194 to 208, contains exactly eleven inequalities between seven orbit sums. The subsequent proofs provide explicit nonnegative multipliers.

## 2. L4 proof sketch and the paper proof

Document line 602 accurately describes the Lean argument.

The proof proceeds through the following steps.

1. Lines 305 to 369 identify secrets with the two correctness patterns and recover the binomial multiplicities.
2. Lines 237 to 271 establish the bounds using row minima, column minima and the global minimum \(m\).
3. Lines 105 to 153 establish the layer-cake inequality.
4. Lines 155 to 196 prove that the gain from selecting a row is nondecreasing in its number of correct guesses.
5. Lines 198 to 223 prove the exchange inequality and reduce two thresholds to a common threshold.
6. Lines 225 to 235 connect that inequality to the proposed levels.
7. Lines 403 to 436 sum the resulting likelihood inequalities over all guesses.

For the linearized objective with candidate value \(\lambda\), the success coefficient is \(E(1-\lambda)\). The failure coefficient is \(-\lambda\). Subtracting the global minimum leaves functions with values in \([0,(E-1)m]\). These are the functions integrated by the layer-cake argument.

The exchange inequality has the form

\[
2F(t,t')\leq F(t,t)+F(t',t').
\]

It establishes that one common threshold performs at least as well as the two different thresholds.

The paper proof in `reviews/codex_scan5_audit_check.md`, lines 142 to 268 and 270 to 401, first reduces feasible likelihoods to integer levels. It then optimizes the rectangular level construction.

**Both routes prove the same maximum and the same attaining threshold family.** The Lean upper bound avoids the integer-level reduction. Its treatment of \(E=1\) is explicit at lines 276 to 284.

There is a minor precision issue in the previous paper proof at review line 342. Taking the pointwise maximum with the transpose produces a symmetric optimum. Cells lying between the two thresholds can still require the cellwise optimization of lines 304 to 316.

**Replacement sentence**

> Take the pointwise maximum with its transpose, then optimize the allowed level of each cell again using the union of the two high sets.

The exchange inequality in Lean handles this step directly.

## 3. Numerical verification

I independently evaluated the threshold maximum, the recursion and both binomial tails. The relative gap is \(100(R/T-1)\).

### 3.1 Section 5.6

Document lines 606 to 612.

| \(k\) | \(\varepsilon\) | \(v\) | Random | Exact | Recursion | Record bound | Gap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | \(\ln3\) | 3 | 0.312500 | 0.592105 | 0.616667 | 0.738281 | 4.1481% |
| 4 | 1 | 6 | 0.144531 | 0.359405 | 0.376506 | 0.630860 | 4.7581% |
| 8 | 1 | 12 | 0.038406 | 0.129603 | 0.141459 | 0.561405 | 9.1482% |
| 8 | 1 | 14 | 0.002090 | 0.010504 | 0.011459 | 0.153936 | 9.0901% |
| 16 | 1 | 24 | 0.003500 | 0.016986 | 0.018341 | 0.495629 | 7.9782% |

Every printed probability is correct.

The maximizing thresholds are respectively \(1,3,6,6,11\).

The record bound uses \(\operatorname{Bin}(2k,E/(1+E))\). Random guessing uses \(\operatorname{Bin}(2k,1/2)\).

**Problem at document line 614 and README line 247.** Two gaps exceed 9%. The comparison is accurate to the nearest whole percentage point.

**Replacement sentence**

> In the five examples in Section 5.6, the recursion exceeds the exact maximum by approximately 4.15% to 9.15%.

Specifying the five examples also matters for the README. Its preceding \(39/44\) example has a relative gap of only 0.4103%.

### 3.2 Section 5.7

Document lines 622 to 629.

All four exact formulas and all recursion formulas are correct.

I independently checked them by maximizing the weighted one-user expectations at both recursion steps. Exact rational arithmetic confirmed both branches and the transition at \(E=5\).

I also reproduced all four exceptional triples from the paper classification.

| \(k\) | \(v\) | \(E\) | Attaining \(t\) | Common value |
|---:|---:|---:|---:|---:|
| 2 | 2 | 5 | 2 | \(15/16\) |
| 3 | 5 | 2 | 2 | \(2/9\) |
| 4 | 7 | \(121/9\) | 3 | \(121/256\) |
| 5 | 9 | 169 | 4 | \(169/200\) |

**Problem at document line 631.** The general classification omits the domain of the paper theorem. Review lines 6 and 838 require \(E>1\) and \(1\leq v\leq2k\).

For example, \(k=2,v=3,E=1\) gives equality at \(5/16\). It is absent from the stated classification.

**Replacement sentence**

> For two users, \(k\geq1\), \(1\leq v\leq2k\) and \(\varepsilon>0\), the paper proof establishes equality exactly when \(k=1\), \(v=1\), \(v=2k\), or \((k,v,E)\) is one of \((2,2,5)\), \((3,5,2)\), \((4,7,121/9)\) and \((5,9,169)\). At \(\varepsilon=0\), and for constant events, equality always holds.

### 3.3 Section 5.8

Document lines 659 to 665.

| \(\varepsilon_1\) | \(\varepsilon_2\) | Mean | Tail 1 | Tail 2 | Tail 3 | Tail 4 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2.600978 | 0.988068 | 0.873648 | 0.567271 | 0.225974 |
| 1 | 1.5 | 2.578042 | 0.987179 | 0.873648 | 0.567271 | 0.217350 |
| 1 | 1 | 2.543824 | 0.986572 | 0.873648 | 0.567271 | 0.204483 |
| 2 | 4 | 3.229959 | 0.998137 | 0.962544 | 0.784724 | 0.505855 |
| 2 | 2 | 3.099759 | 0.997739 | 0.962544 | 0.784724 | 0.452306 |

All printed entries round correctly.

The relative reductions from the corresponding user guarantee alone are

| Budgets | Mean reduction | Tail 1 reduction | Tail 4 reduction |
|---|---:|---:|---:|
| \(1,1.5\) | 0.882% | 0.090% | 3.816% |
| \(1,1\) | 2.197% | 0.151% | 9.510% |
| \(2,2\) | 4.031% | 0.040% | 10.586% |

**Problem at document line 667.** The interpretation needs to identify which comparisons give approximately 10%.

**Replacement sentence**

> In the two equal-budget examples, the hospital guarantee reduces the maximum mean by 2.20% and 4.03%, and the maximum probability of four correct guesses by 9.51% and 10.59%. At budgets \(1\) and \(1.5\), the respective reductions are 0.88% and 3.82%. Both middle tails remain unchanged.

## 4. Grid conclusions and parameter ranges

### 4.1 The two middle tails

Document line 655 is correct.

`grid_tail2_le` and `grid_tail3_le` require only user privacy. Their attaining mechanisms also satisfy hospital privacy at \(\varepsilon_1\).

`ColSecretDP.mono`, lines 74 to 77, extends both witnesses to every \(\varepsilon_2\geq\varepsilon_1\).

This conclusion follows directly from the Lean theorems. It remains valid above \(2\varepsilon_1\).

### 4.2 Strict improvement inside the main range

Document lines 651 and 654, Section 0 line 48, and README line 249.

The strict comparisons in `OverlappingUnits.lean`, lines 118 to 135, establish the claims.

Within \(1\leq A\leq B\leq A^2\), the condition \(B<A^2\) already implies \(A>1\).

The clause about \(A>1\) at document line 654 and README line 249 could be read independently of \(B<A^2\). That reading would incorrectly include the boundary \(B=A^2\).

**Replacement sentence**

> Within the stated range, the hospital guarantee strictly reduces the maximum mean and the maximum probabilities for \(v=1\) and \(v=4\) exactly when \(\varepsilon_2<2\varepsilon_1\).

### 4.3 Above twice the user budget

**Problem at document line 673 and `OverlappingUnits.lean`, lines 29 to 30.**

The upper bounds remain valid. The claim that they all lose sharpness is false.

For \(B>A^2\), the situation is

| Expression evaluated at the original \(B\) | Sharpness |
|---|---|
| `gridMean A B` | Loose when \(A>1\). Exact when \(A=1\). |
| `gridTail1 A B` | Loose |
| `gridTail2 A` | Exact |
| `gridTail3 A` | Exact |
| `gridTail4 A B` | Loose |

For example, when \(\varepsilon_1=0\), the mean is exactly 2 for every \(\varepsilon_2\geq0\).

The original Lean file establishes redundancy of the hospital constraint and the user-only optima. The reverse strict comparisons follow algebraically from the formulas. I additionally checked them in scratch Lean.

**Replacement sentence**

> When \(\varepsilon_2>2\varepsilon_1\), hospital privacy follows from user privacy. The exact maxima are obtained by setting \(B=A^2\). Using the original larger \(B\) gives strictly larger bounds for tails 1 and 4, and for the mean when \(A>1\). Tails 2 and 3 remain exact.

### 4.4 Hospital privacy stronger than user privacy

**Problem at document line 673 and `OverlappingUnits.lean`, lines 32 to 33.**

The mathematical statement is correct. The original module contains no transposition theorem. The extension is proved on paper in review lines 791 to 830.

Transposition preserves the uniform secret law, the number of correct guesses and measurable guessing. It exchanges row and column replacement.

I independently formalized these facts in scratch Lean.

The larger parameter must also be capped after exchanging roles.

**Replacement sentence**

> A paper argument covers \(\varepsilon_2<\varepsilon_1\) by transposing the grid. For arbitrary nonnegative budgets, evaluate the five formulas at \(c=\min(A,B)\) and \(d=\min(\max(A,B),c^2)\), using \(c,d\) in place of \(A,B\).

## 5. Novelty and prior work

### 5.1 Xu and Zhao

Document line 733, `TwoUsersExact.lean` lines 29 to 30, and `OverlappingUnits.lean` lines 39 to 40.

The attribution is substantively correct. The precise result concerns extreme feasible posteriors on a finite connected graph. Lemma 3 characterizes them through binding constraints on a spanning tree. Theorem 1 supplies their level structure. See [Privacy Structure and Blackwell Frontier](https://arxiv.org/pdf/2511.10226).

Review lines 1250 to 1284 correctly explain the normalization step.

**Precision problem.** Unnormalized feasible likelihoods form a cone under the homogeneous privacy inequalities. The relevant objects are its extreme rays, or the extreme points after normalization.

**Replacement sentence**

> Xu and Zhao, Lemma 3 and Theorem 1, characterize extreme feasible posteriors under pure DP. With a uniform prior, this gives the integer-level structure of normalized likelihood vectors. The first paper proof uses that structure. The Lean proof uses row and column minima.

The previous review supports the search finding for the general single-threshold formula. It also identifies earlier results for the endpoints and \(k=1\).

### 5.2 Alvim and coauthors

Document lines 48, 674 and 735. `OverlappingUnits.lean`, lines 38 to 39.

The endpoint attribution is justified. [Alvim et al., Theorem 4](https://arxiv.org/pdf/1109.6761) gives the exact reconstruction utility for the relevant symmetric graphs with a common privacy parameter.

The unequal-budget extension uses weighted shortest paths. The opposite endpoint follows by applying the distance inequalities around complete failure.

Review lines 1446 to 1474 make these distinctions correctly.

**Problem at document line 674.** Counting replacements alone loses the distinction between the two privacy costs. The same listed weights cannot directly yield both endpoint probabilities.

The correct expressions are

\[
P_{\max}[W\geq1]
=1-\frac1{1+6A+2B+7A^2},
\]

\[
P_{\max}[W=4]
=\frac1{1+6/A+2/B+7/A^2}.
\]

At equal budgets, the distance shells have sizes \(1,8,7\).

**Replacement sentence**

> The equal-budget reconstruction result follows from Alvim et al. The same distance argument extends to unequal budgets. The shortest multiplicative costs \(1,A,B,A^2\) have multiplicities \(1,6,2,7\). Use these costs around complete failure for \(v=1\), and their reciprocals around complete success for \(v=4\).

### 5.3 Ganesh, McKenna and McMahan

Document lines 674 and 735. `OverlappingUnits.lean`, lines 37 to 38.

The attribution is correct.

[Definition 2.1 of the cited paper](https://arxiv.org/pdf/2503.03622) fixes the attribution hypergraph. All examples incident to one vertex may change arbitrarily.

Taking users and hospitals as vertices and cells as hyperedges gives precisely the grid adjacency at equal budgets. Separate privacy parameters extend that model.

This agrees with review lines 1425 to 1435.

### 5.4 Remaining novelty claims

Document lines 733 to 735.

The L5 search finding and its very low collision-risk assessment agree with review lines 6 and 1490 to 1504.

The record-level comparison is supported by [Steinke, Nasr and Jagielski, Proposition 5.1](https://arxiv.org/pdf/2305.08846), together with randomized response attainment.

The L6 joint five-objective search finding agrees with review line 1488. The previous review does not separately certify an exhaustive search for the middle-tail observation.

**Replacement sentence for document line 674 and `OverlappingUnits.lean` lines 40 to 41**

> Our search found no earlier statement of the five maxima together, including the invariance of the two middle tails under a hospital guarantee with \(\varepsilon_2\geq\varepsilon_1\).

These are literature search findings. Review lines 1665 to 1679 explicitly limit the evidence for priority.

## 6. Limitations and open questions

### 6.1 Recursion exactness

Document line 683.

The categorical wording about the recursion conflicts with the equality cases established by L5.

**Replacement sentence**

> The L2 recursion is an upper bound that can be strict. L3 gives a concrete gap, and L5 characterizes equality for two users with two canaries each.

### 6.2 Many-user algorithms

Document lines 683 and 747.

The finite linear programming statement is correct.

The unrestricted statement about efficient computation overlooks the paper algorithm in review lines 1071 to 1121 and 1203 to 1219.

For fixed \(k\), the histogram reduction has

\[
\binom{U+k}{k}
\]

states. The minimum-cut decision procedure and rational reconstruction give an exact algorithm polynomial in \(U\) and the rational parameter bit lengths.

**Replacement sentence for line 683**

> For three or more users, the exact tail is the solution of a finite linear program. Section A.7 of the paper review also gives an exact polynomial-time algorithm for fixed \(k\) and rational \(E\).

**Replacement sentence for Section 8, item 5, line 747**

> Open questions include a general closed formula for three or more users, efficient exact computation when both \(U\) and \(k\) vary, and the general multiple-canary problem with approximate privacy or abstention.

The last qualification matters because `DPLean/Auditing/OneRun.lean`, lines 637 to 641 and 1083 to 1088, already covers approximate privacy and abstention for the single-symbol guessing model.

### 6.3 What L4 generalizes

Document line 685.

L3 contains an unrestricted maximum, a product-channel maximum and a recursion value. L4 generalizes the unrestricted maximum.

**Replacement sentence**

> L4 generalizes the unrestricted tail maximum in L3 to every common canary count and every threshold for two users. L6 covers a \(2\times2\) grid.

### 6.4 Larger grids

Document lines 672 and 748.

The statement that larger grids have only numerical results is too broad.

The existing `scan6_grid_general.md` research note, lines 75 to 95, contains analytical endpoint formulas. Lines 152 to 187 contain further proposed formulas for a \(2\times3\) grid and a \(2\times2\times2\) box. The note explicitly identifies its proofs as unreviewed.

The endpoint extension already follows directly from the distance argument. For example, at equal budgets a \(2\times3\) grid has distance shell sizes \(1,17,46\). Thus its exact all-correct probability is

\[
\frac1{1+17/A+46/A^2}.
\]

**Replacement sentence for line 672**

> The Lean result covers a \(2\times2\) grid with one canary per cell. Separate paper calculations give analytical results for some larger grids.

**Replacement sentence for Section 8, item 6, line 748**

> Open questions include general exact formulas for the mean and intermediate tails on larger grids, for three overlapping privacy units, and for multiple canaries per cell.

## 7. README

### English summary, line 5

The auditing clause places the unrestricted two-user result beside the recursion classification without specifying the restriction \(k=2\).

The grid clause also omits the ordering of the budgets. When hospital privacy is stronger, it can improve both middle tails.

**Replacement text for the auditing clause**

> For pure user-level one-run auditing with two users, Lean establishes the exact largest tail probability for every common canary count \(k\), every threshold and every \(\varepsilon\geq0\). For \(k=2\), it gives closed forms for the recursion and characterizes equality. For a \(2\times2\) grid with \(0\leq\varepsilon_1\leq\varepsilon_2\leq2\varepsilon_1\), it establishes five exact maxima. The hospital guarantee leaves the two middle tail maxima unchanged whenever \(\varepsilon_2\geq\varepsilon_1\).

### Section 3.7, lines 247 to 249

Item 4 correctly states L4 and the \(39/44\) specialization. Its numerical sentence needs the replacement in Section 3.1 of this report.

Item 5 correctly includes the equality case \(\varepsilon=0\). That case follows immediately from the closed forms.

Item 6 is correct under its stated budget restriction. The joint strict-improvement condition can be expressed more clearly using the replacement in Section 4.2.

## 8. Lean module documentation

### `TwoUsersExact.lean`

Lines 6 to 27 accurately describe the main theorems and proof.

**Problem at line 59.** The heading calls `minMaxForm` a bilinear form. Its definition at lines 66 to 67 contains minima and maxima.

For one successful cell with coefficient 1, it reduces to \(F(f,g)=\min(f,g)\). Then \(F(1,1)=F(2,1)=1\), which violates linearity in the first argument.

**Replacement heading**

> A sum of weighted minima and maxima

The prior-work wording at lines 29 to 30 needs the normalization qualification in Section 5.1.

### `RecursionTwo.lean`

Lines 6 to 29 are accurate.

The module distinguishes the recursion calculations from the separately established exact maxima. It correctly limits the three-canary theorem to its numerical recursion value.

I found no additional documentation problem.

### `OverlappingUnits.lean`

Lines 6 to 28 correctly describe the model, the five maxima and the principal parameter region.

Lines 29 to 33 need the replacements in Sections 4.3 and 4.4. Lines 38 to 41 need the prior-work qualifications in Section 5.

The individual definition comments at lines 82 to 96 inherit the module’s parameter assumptions. Their formulas represent exact maxima in the stated range.

## 9. File references and verification

Document lines 778 to 780 list valid theorem names. Line 792 correctly describes the secret type, the index order and hospital replacement.

I ran three scratch Lean files importing `DPLean`. All three passed.

The additional proofs checked the connection between L4 and L5, the zero-budget equality cases, the three-canary exceptional value, the general middle-tail witnesses, the strict comparisons above the budget boundary and grid transposition.

Independent numerical checks used 65-digit decimal arithmetic and exact rational arithmetic. I also checked the privacy inequalities for the grid witnesses by enumerating replacements at representative rational budgets.

I did not run the full build or repeat the axiom audit. All files I created are under `scratch/night6/codex_lean_b2/`. The reviewed Lean files and documentation remain unchanged.