# codex review (lean audit b2: grids and the box, L11 to L14), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the document and of the Lean files at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| L11 Lean statements | OK | The critical budget and both equivalences are correct. |
| L11 mathematics | OK | The one-user mean, integer exception and numerical examples agree with Part D. |
| L11 prose | PROBLEM | Some statements omit hypotheses. The description of the affected budget range is imprecise. |
| L12 Lean statements | OK | The redundancy criterion handles ties correctly. Every use of `sSup` is justified. |
| L12 mathematics | OK | Both threshold tables are correct. The transition at \(a=14\) is exact. |
| L12 prose | PROBLEM | The explanation of the middle threshold overstates its special role. Some budget restrictions are missing. |
| L13 Lean statements | OK | All seven formulas have the required upper bounds and attaining mechanisms. |
| L13 mathematics | OK | Independent exact enumeration and rational linear programming reproduce every formula. |
| L13 prose | PROBLEM | The mean comparison misses equality at \(a=1\). The module description gives incorrect weights for unequal budgets. |
| L14 encoding | OK | Each privacy unit permits replacement of four arbitrary bits. The annotator is the column. |
| L14 Lean statements | OK | All nine bounds and their separate attainment results are correct. |
| L14 mathematics | OK | All coefficients, multiplicities, mean regimes and numerical checks agree. |
| L14 simultaneous attainment | PROBLEM | Section 1.9 claims one mechanism attains both extreme bounds. This is false. I proved a counterexample in Lean. |
| L14 interpretation | PROBLEM | The strict comparison requires a strict budget reduction. The description of the 193 patterns is too strong. |
| Novelty | PROBLEM | The main verdicts agree with Part D. Two sentences make stronger claims than the search established. |
| Kernel verification | OK | All four files passed individual Lean checks. All 112 public theorems use only the three standard axioms. |

## 1. Scope and verification

I reviewed the four specified Lean files and the requested passages of `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`. I refer to this document as **the manuscript** below.

The mathematical reference was `reviews/codex_scan6_audit_check.md`, Part D, lines 1806 to 2514.

I ran individual Lean checks with both implicit declaration options disabled. I also wrote independent verification programs and Lean proofs under `scratch/night7/codex_b2/`.

I made no changes outside that directory. I did not run `lake build`.

### Common definitions

`UserLevel.lean`, lines 41 to 64, and `OverlappingUnits.lean`, lines 55 to 83, give the common definitions.

* `userCorrect` counts actual agreements between secrets and guesses.
* `gridCorrect` sums those counts over the rows.
* `auditMean` averages over every secret table with equal probability.
* `UserSecretDP` permits an arbitrary replacement vector for one row.
* `ColSecretDP` permits an arbitrary replacement bit in each row of one fixed column.

The upper bounds quantify over probability measures on arbitrary measurable output spaces. They require measurable fibres of the guess map. The guess space is finite and discrete. This condition is equivalent to measurability of the guess map.

Every public attainment theorem I inspected uses the full table of guesses as its output space and `id` as the guess map. Each supplies `IsProbabilityMeasure` for every secret.

The theorems concern auditors who guess every bit. They do not cover abstentions.

## 2. L11. The critical hospital budget

### Lean statements

`GridMean.lean`, lines 62 to 64, 142 to 178 and 195 to 218.

`gridUserMean ε k` is the maximum of the one-user threshold values for the score \(j\). The underlying `thresholdMax` ranges over all \(k+2\) thresholds.

The characterization in `gridUserMean_eq_iff` is exactly equation D1 of the reference report.

\[
a\sum_{j=0}^{L}\binom Lj(j-\mu)_+
=
\sum_{j=0}^{L}\binom Lj(\mu-j)_+.
\]

For positive user budget and \(L\ge1\), Lean proves \(L/2<\mu<L\).

`gridBitCost` tests whether \(\mu\) equals a natural number. This is equivalent to testing integrality here because \(\mu\) is nonnegative.

`gridCritical` multiplies the result by \(K\). Thus

\[
\varepsilon_2^*=
\begin{cases}
K\varepsilon_1/2&\mu\in\mathbb Z,\\
K\varepsilon_1&\mu\notin\mathbb Z.
\end{cases}
\]

The exponentiation lemmas use the real square root in the integer case. They handle odd \(K\) correctly.

**Upper bounds and attainment.** Lines 439 to 442, 509 to 556, 656 to 728 and 734 to 757 establish the following.

* The user-only optimum is \(K\mu\).
* At or above the critical budget, one mechanism satisfies both guarantees and attains \(K\mu\).
* Below the critical budget, a single constant \(c<K\mu\) bounds every admissible mechanism and auditor.
* Both directions of the claimed equivalence are proved.

`grid_mean_strict_iff` uses the same universe for the user index type and the output space. The underlying `grid_mean_strict` permits an independent output universe. There is no substantive restriction on output spaces.

The gap is uniform. Lines 460 to 475 construct it explicitly. This excludes a sequence of admissible mechanisms approaching \(K\mu\) from below.

### Independent mathematics

The one-user threshold calculation gives

\[
\mu_2(a)=\frac{2(1+a)}{3+a},
\]

and

\[
\mu_3(a)=
\begin{cases}
\dfrac{3(1+3a)}{4(1+a)}&1\le a\le5,\\[4pt]
\dfrac{3(a+3)}{a+7}&a\ge5.
\end{cases}
\]

I checked these expressions against every threshold by exact polynomial comparison.

The necessity argument agrees with Part D, lines 1833 to 1918. At the user optimum, every strict low-to-high pattern comparison saturates its likelihood ratio \(a\).

For nonintegral \(\mu\), one hospital replacement can make all \(K\) rows cross that boundary. This forces \(b\ge a^K\).

For integral \(\mu=m\), the corresponding transition from \(m-1\) to \(m+1\) requires two hospital replacements. This forces \(b^2\ge a^K\).

The attaining mechanism uses relative weights \(1,\sqrt a,a\) below, at and above the mean. See lines 611 to 635.

Independent rational LP results are as follows.

| Grid | \(a\) | \(b\) | Both guarantees | User guarantee alone |
|---|---:|---:|---:|---:|
| \(2\times2\) | 3 | 3 | \(13/5\) | \(8/3\) |
| \(2\times2\) | 3 | 9 | \(8/3\) | \(8/3\) |
| \(2\times3\) | 2 | 3 | \(170/49\) | \(7/2\) |
| \(2\times3\) | 2 | 4 | \(7/2\) | \(7/2\) |
| \(2\times3\) | 5 | 4 | \(4158/1049\) | \(4\) |
| \(2\times3\) | 5 | 5 | \(4\) | \(4\) |

These confirm the manuscript examples at lines 219 to 222.

The implication at manuscript line 205 also holds. A hospital replacement is a chain of at most \(K\) user replacements. `GridMean.lean`, lines 368 to 375, contains the corresponding product inequality. The public `UserSecretDP.colSecretDP` theorem in `OverlappingUnits.lean`, lines 63 to 73, covers two users specifically.

### Prose problems

**Manuscript lines 29, 198 and 215.** The introductory statements omit some hypotheses. The main theorem at line 207 supplies the important ones.

There is also a small distinction about the word “maximum.” Lean proves attainment at the user optimum and a uniform strict gap below the critical budget. Existence of a maximizing mechanism below that budget follows from compactness of the finite feasible polytope. Part D supplies this argument.

**Replacement**

> For \(\varepsilon_1>0\), \(\varepsilon_2\ge0\) and \(L\ge1\), the supremum of the mean is strictly below \(K\mu\) exactly when \(\varepsilon_2<\varepsilon_2^*\).

**Manuscript line 224.** The phrase “almost all” is ambiguous. For a fixed integer tie, precisely half of the interval \(0\le\varepsilon_2<K\varepsilon_1\) gives a strict decrease.

The two optimal threshold choices alone also do not explain the attaining mechanism at the lower critical budget. The intermediate weight matters.

**Replacement**

> The hospital guarantee lowers the optimum throughout \(0\le\varepsilon_2<K\varepsilon_1\) when \(\mu\) is nonintegral. At an integer tie, the affected interval is \(0\le\varepsilon_2<K\varepsilon_1/2\). The attaining mechanism assigns relative weight \(\sqrt a\) to patterns with exactly \(\mu\) correct guesses.

**`GridMean.lean`, lines 24 to 26, 220 to 222 and 778 to 779.** The positive-budget assumption is essential. At \(a=1\), two hospitals give \(\mu=1\), an integer. Equal zero budgets cannot give a strict decrease.

**Replacement**

> Assume \(\varepsilon_1>0\) and \(k\ge1\). Equal user and hospital budgets strictly lower the mean whenever \(K\ge3\). For \(k=2\), the one-user mean is nonintegral.

**`GridMean.lean`, lines 195 to 196.** The description of `gridBitCost` can be read as a universal privacy cost for every user-private mechanism. The half-budget cost concerns the optimal construction and the critical mean problem.

**Replacement**

> The per-user contribution to the critical hospital budget for attaining the optimal mean is \(\varepsilon/2\) at an integer tie and \(\varepsilon\) otherwise.

## 3. L12. Redundancy for two-user tails

### Lean statements and the supremum

`GridTwoRows.lean`, lines 60 to 66.

`HospitalRedundant ε L v` means precisely

\[
\exists t\in\{0,\ldots,L+1\},
\quad t\ne\lceil v/2\rceil,\quad T_t=\max_s T_s.
\]

Natural-number division in `(v + 1) / 2` implements the ceiling correctly.

The definition admits a tie involving the middle threshold. It also admits several optimal thresholds away from the middle.

`TwoUsersExact.lean`, lines 37 to 53, defines the intended likelihood levels and normalized threshold values.

`GridTwoRows.lean`, lines 114 to 123 and 183 to 190, provides mechanisms with both guarantees. The latter theorem obtains its witness at hospital budget \(\varepsilon_1\) and uses `ColSecretDP.mono` to reach the requested \(\varepsilon_2\).

**The `sSup` is sound.** Lines 193 to 208 and 719 to 741 define and use `twoRowsValues` and `twoRowsSup`.

The set contains exactly the probabilities realized by admissible mechanisms that output guess tables.

* `twoRowsValues_le` supplies an upper bound.
* Lines 730 to 731 and 740 to 741 explicitly construct a member using \(t=0\).
* In those proofs, \(v\ge1\) ensures that zero differs from the middle threshold.
* The redundant case supplies an `IsGreatest` witness directly.

The specializations at lines 843 to 850 inherit these hypotheses.

I additionally proved `validSup` in scratch `Interpretation.lean`, lines 6 to 10. It establishes nonemptiness and boundedness for every \(L,v\) whenever \(0\le\varepsilon_1\le\varepsilon_2\).

I proved `pushGuess` at lines 14 to 26 of the same file. It maps every admissible mechanism with an arbitrary measurable output space through its guess map. The resulting guess-table mechanism belongs to `twoRowsValues` and has exactly the original objective.

Thus the restricted representation loses no attainable values.

### Strict decrease

`GridTwoRows.lean`, lines 545 to 551, proves uniqueness of the optimal likelihood up to a scalar when the middle threshold is the only optimal threshold.

The zero likelihood is permitted in this auxiliary statement. It corresponds to scalar zero. The normalized compactness argument at lines 588 to 621 ensures a positive scalar for the likelihoods used in the strict-decrease proof.

Lines 622 to 651 construct the hospital replacement taking both counts from \(t-1\) to \(t\). Its required ratio is \(a^2\).

Lines 681 to 715 give a uniform strict upper bound for arbitrary output spaces and measurable guess maps.

This is the required necessity argument from Part D, lines 2183 to 2268. It does not assume symmetry of an arbitrary optimal mechanism.

### Independent threshold calculation

I enumerated all \(L+2\) thresholds for every relevant \(v\). I compared their rational functions using exact polynomial arithmetic for all \(a>1\).

| Grid | Values of \(v\) with an optimal nonmiddle threshold |
|---|---|
| \(2\times2\) | \(2,3\) |
| \(2\times3\) | \(2,5\), together with \(3\) exactly when \(a\ge14\) |

For \(L=3,v=3\), the relevant candidates are

\[
T_2=\frac{16a^2+26a}{16a^2+32a+16},
\qquad
T_3=\frac{a^2+41a}{a^2+41a+22}.
\]

The numerator of their difference after clearing denominators is

\[
6a(a-1)(14-a).
\]

At \(a=14\), both equal \(35/36\). At \(a=3\), they equal \(111/128\) and \(6/7\), respectively.

This independently verifies lines 763 to 764, 797 to 839 and the manuscript table at lines 242 to 247.

### Prose problems

**Manuscript lines 30, 232 and 240.** The criterion should state the range of \(v\) explicitly.

**Replacement**

> For two users, \(1\le v\le2L\) and \(0<\varepsilon_1\le\varepsilon_2<2\varepsilon_1\), the supremum with both guarantees equals the user-only maximum exactly when some optimal threshold differs from \(\lceil v/2\rceil\).

**Manuscript line 230.** The statement about L6 omits \(\varepsilon_2\ge\varepsilon_1\).

For example, on the \(2\times2\) grid with \(a=3,b=1\), the hospital guarantee forces independence from the secret. The two probabilities become \(11/16\) and \(5/16\). The user-only maxima are \(39/44\) and \(45/76\).

**Replacement**

> On the \(2\times2\) grid, L6 shows that a hospital guarantee with \(\varepsilon_2\ge\varepsilon_1\) leaves the maxima for \(W\ge2\) and \(W\ge3\) unchanged.

**Manuscript line 238.** The statement about the attaining mechanism should be explicitly existential.

At \(L=3,v=3,a=14,b=196\), thresholds two and three are both optimal. The threshold-two mechanism has hospital ratio \(196\). It fails hospital privacy at ratio \(14\).

**Replacement**

> At least one maximizing mechanism already satisfies hospital privacy with budget \(\varepsilon_1\).

**Manuscript line 249.** Every canonical threshold mechanism treats the two users symmetrically. The distinctive property of the middle threshold is its possible two-level jump. Its violation also requires \(\varepsilon_2<2\varepsilon_1\).

**Replacement**

> Each threshold construction is symmetric in the two users. For \(1\le v\le2L\), only \(t=\lceil v/2\rceil\) permits a hospital replacement from level zero to level two. Its likelihood ratio is \(a^2\). Every other threshold has hospital ratio at most \(a\).

**`GridTwoRows.lean`, lines 27 to 30, 761 to 763 and 796 to 798.** The table descriptions omit the positive-budget and threshold-range conditions. At \(a=1\), all threshold values coincide.

**Replacement**

> For \(\varepsilon_1>0\) and \(1\le v\le2L\), the following lists give exactly the values of \(v\) satisfying `HospitalRedundant`.

## 4. L13. The \(2\times3\) grid

### Independent exact computation

I constructed the 64 correctness patterns and every allowed row and column replacement. Permutations of the two users and three hospitals give 13 orbits.

For equal budgets, the constraint graph has diameter two. A normalized extreme likelihood can be rescaled to levels \(1,a,a^2\). A level-zero orbit and a level-two orbit cannot be adjacent.

I enumerated feasible choices of extreme levels for each score split. I compared the resulting ratios of quadratic polynomials using exact real arithmetic. I also solved the rational LP directly at \(a=1,2,3,5,6,14\).

The computation uses no generated Lean certificate or supplied multiplier.

The resulting six equal-budget maxima are as follows.

| \(v\) | Exact maximum | Value at \(a=3\) |
|---:|---|---:|
| 1 | \(1-1/(46a^2+17a+1)\) | \(465/466\) |
| 2 | \((16a^2+41a)/(16a^2+41a+7)\) | \(267/274\) |
| 3 | \((a^2+41a)/(a^2+41a+22)\) | \(6/7\) |
| 4 | \(22a^2/(22a^2+41a+1)\) | \(99/161\) |
| 5 | \(7a^2/(7a^2+41a+16)\) | \(63/202\) |
| 6 | \(a^2/(a^2+17a+46)\) | \(9/106\) |

The exact mean is

\[
\begin{cases}
\dfrac{12(3a^2+11a+2)}{7a^2+41a+16}&1\le a\le5,\\[5pt]
\dfrac{6(a^2+12a+19)}{a^2+17a+46}&a\ge5.
\end{cases}
\]

At \(a=3\), the mean is \(372/101\). The two branches agree at \(a=5\), with value four.

The user-only mean is

\[
\begin{cases}
\dfrac{3(1+3a)}{2(1+a)}&1\le a\le5,\\[5pt]
\dfrac{6(a+3)}{a+7}&a\ge5.
\end{cases}
\]

These match `GridTwoThree.lean`, lines 64 to 89 and 116 to 134.

### Unequal budgets

Enumeration gives one empty pattern, 14 patterns contained in one row, three additional patterns contained in one column, and 46 remaining patterns.

For \(1\le a\le b\le a^2\), the respective multiplicative costs are \(1,a,b,a^2\). The exact maxima are therefore

\[
P[W=6]=\frac1{1+14/a+3/b+46/a^2},
\]

\[
P[W\ge1]=1-\frac1{1+14a+3b+46a^2}.
\]

Independent rational LP results confirm both formulas.

| \((a,b)\) | \(P[W=6]\) | \(P[W\ge1]\) |
|---|---:|---:|
| \((2,3)\) | \(2/41\) | \(221/222\) |
| \((3,5)\) | \(45/512\) | \(471/472\) |
| \((5,25)\) | \(25/144\) | \(1295/1296\) |

### Lean coverage

| Result | Upper bound lines | Attainment lines |
|---|---|---|
| Tail 1 | 587 to 614 | 1150 to 1165 |
| Tail 2 | 805 to 809 | 972 to 983 |
| Tail 3 | 672 to 719, 819 to 823 | 985 to 996 |
| Tail 4 | 721 to 751 | 998 to 1009 |
| Tail 5 | 812 to 816 | 1012 to 1024 |
| Tail 6 | 556 to 585 | 1167 to 1181 |
| Mean | 617 to 669 | 1183 to 1201 |
| User-only mean | 1301 to 1318 | 1359 to 1378 |

Each upper bound has the required probability and measurability assumptions.

The bounds for tails two and five use only user privacy. Their witnesses also satisfy hospital privacy at the same budget. Monotonicity establishes the manuscript's full range \(\varepsilon_2\ge\varepsilon_1\).

For tail three, lines 788 to 803 and 819 to 823 establish the additional range \(a\ge14\). The equal-budget witness extends to every larger hospital budget.

The manuscript table at lines 259 to 267 is correct in every entry.

### Prose problems

**Manuscript line 271 and `GridTwoThree.lean`, lines 1026 to 1027.** The 46 residual patterns require at least two replacements. Two user replacements always suffice. Some also admit other covers of size two.

**Replacement**

> The remaining 46 patterns cannot be covered by one row or one column. Two row replacements cover every such pattern.

**Manuscript line 274.** The strict comparison omits \(a=1\). Both means equal three there. The Lean theorem at line 124 explicitly assumes \(a>1\).

**Replacement**

> At equal budgets, the hospital guarantee strictly lowers the maximum mean for \(a>1\) with \(a\ne5\). The two maxima equal three at \(a=1\) and four at \(a=5\).

**Manuscript line 276 and `GridTwoThree.lean`, lines 46 to 49.** The limitations should distinguish the unresolved intermediate range from budgets already covered by implication or the mean tie.

**Replacement**

> The file gives no general formula for the mean or tail four throughout \(\varepsilon_1<\varepsilon_2<2\varepsilon_1\). The same limitation applies to tail three when \(a<14\). At \(\varepsilon_2\ge2\varepsilon_1\), the user-only values apply.

**`GridTwoThree.lean`, lines 41 to 44.** The assertion that all pattern weights are powers of \(a\) with exponents zero, one or two is false for unequal budgets.

`upW` and `downW`, lines 1059 to 1071, explicitly use \(b\). The scaled weights for the all-correct mechanism are \(a^2b,ab,a^2,b\).

**Replacement**

> At equal budgets the mechanisms use relative weights \(1,a,a^2\). For the unequal-budget extreme tails, the mechanism for at least one correct guess uses weights \(1,a,b,a^2\) on correctness patterns. The all-correct mechanism uses reciprocal weights on error patterns.

**`GridTwoThree.lean`, lines 64 to 68.** The definition comments call the two expressions maxima without stating their attainment range.

**Replacement**

> This expression is an upper bound for arbitrary privacy budgets and is the exact maximum when \(1\le a\le b\le a^2\).

## 5. L14. The \(2\times2\times2\) box

### Encoding and privacy relations

`BoxTwoTwoTwo.lean`, lines 64 to 99.

The type is

```lean
Fin 2 × Fin 2 → Fin 2 → Bool
```

Its first argument is a patient-hospital pair. Its second argument is an annotator.

`GroupSecretDP f ε M` quantifies over an arbitrary replacement table `r`. Every row satisfying `f u = i` is replaced by the corresponding row of `r`. All other rows remain unchanged.

Consequently:

| Definition | Fixed index | Arbitrarily replaceable bits |
|---|---|---:|
| `PatientDP` | `Prod.fst` | 4 |
| `HospitalDP` | `Prod.snd` | 4 |
| `AnnotatorDP` | Column index | 4 |

The replacements can change any subset of the four bits. The replacement values are independent.

`groupSecretDP_id_iff`, lines 70 to 85, correctly specializes the group definition to individual rows.

Lines 103 to 116 encode a cell by \(4i+2j+l\). The masks at lines 174 to 179 are correct.

| Unit | Two masks |
|---|---|
| Patient | 15, 240 |
| Hospital | 51, 204 |
| Annotator | 85, 170 |

I reconstructed the orbit partition from the coordinate symmetries. It has 22 orbits. Every one of the 256 entries agrees with `orbTable` at line 738. The representatives, multiplicities and scores agree with lines 744 to 751.

### Pattern multiplicities

`BoxTwoTwoTwo.lean`, lines 419 to 446.

I independently enumerated all 256 subsets of the eight cells.

| Class | Count | Calculation |
|---|---:|---|
| Empty | 1 | One empty subset |
| Contained in one patient | 30 | \(2(2^4-1)\) |
| Additional subsets contained in one hospital | 18 | \(2(15-6)\) |
| Additional subsets contained in one annotator | 14 | \(2(15-8)\) |
| Outside every single face | 193 | \(255-30-18-14\) |

The counts sum to 256.

Every one of the 193 residual patterns intersects both patients, both hospitals and both annotators. No single replacement covers such a pattern.

Two patient replacements always suffice. Two hospital replacements also suffice. Two annotator replacements also suffice.

For the stated budget ordering, two patient replacements have minimum cost. At equal budgets, several minimum-cost covers can coexist.

### Three-budget formulas

`BoxTwoTwoTwo.lean`, lines 487 to 492, 511 to 560 and 634 to 665.

The distance calculation gives exactly

\[
\operatorname{boxAll}(a,b,c)
=\frac1{1+30/a+18/b+14/c+193/a^2},
\]

\[
\operatorname{boxSome}(a,b,c)
=1-\frac1{1+30a+18b+14c+193a^2}.
\]

The two upper bounds are valid without the ordering assumptions. The separate attainment theorems require

\[
1\le a\le b\le c\le a^2.
\]

Both witnesses satisfy all three privacy guarantees. Both output `BoxSecret` with the identity guess map.

I checked these values by enumerating all subsets of the six faces. I also solved the rational LP with 46 orbits under coordinate flips, preserving the three distinct budget labels.

| \((a,b,c)\) | `boxAll` | `boxSome` |
|---|---:|---:|
| \((2,3,4)\) | \(4/295\) | \(942/943\) |
| \((3,4,5)\) | \(90/3577\) | \(1969/1970\) |
| \((3,5,7)\) | \(45/1712\) | \(2015/2016\) |
| \((3,9,9)\) | \(1/36\) | \(2115/2116\) |

### Equal-budget tails

Lines 981 to 996 and 2863 to 2869 give the correct formulas.

I independently recovered the following complete list.

| \(v\) | Exact maximum |
|---:|---|
| 1 | \(1-1/(193a^2+62a+1)\) |
| 2 | \(1-9/(77a^2+170a+9)\) |
| 3 | \(1-37/(13a^2+206a+37)\) |
| 4 | \(1-93/(a^2+162a+93)\) |
| 5 | \(93a^2/(93a^2+162a+1)\) |
| 6 | \(37a^2/(37a^2+206a+13)\) |
| 7 | \(9a^2/(9a^2+170a+77)\) |
| 8 | \(a^2/(a^2+62a+193)\) |

The middle-tail upper bounds and attainment statements occur at the following lines.

| Tail | Upper bound | Attainment |
|---|---:|---:|
| 2 | 1060 | 1068 |
| 3 | 1197 | 1205 |
| 4 | 1457 | 1465 |
| 5 | 1555 | 1563 |
| 6 | 1643 | 1651 |
| 7 | 1726 | 1734 |

All twelve statements have the intended score. All six witnesses satisfy patient, hospital and annotator privacy at the specified budget.

### The five mean regimes

Lines 1751 to 1764 define the five functions. Independent enumeration gives

\[
M_1=\frac{8(49a^2+77a+2)}{69a^2+174a+13},
\]

\[
M_2=\frac{8(a^2+66a+61)}{a^2+98a+157},
\]

\[
M_3=\frac{8(11a^2+93a+24)}{13a^2+166a+77},
\]

\[
M_4=\frac{8(a^2+46a+81)}{(a+3)(a+63)},
\]

\[
M_5=\frac{8(a^2+43a+84)}{a^2+62a+193}.
\]

All five agree exactly with Lean.

`boxMean`, lines 2695 to 2698, is their maximum. Every candidate is attainable at every nonnegative equal budget. The candidate attainment theorems start at lines 1926, 2088, 2416, 2573 and 2680.

The upper bounds at lines 2705 to 2746 establish optimality in the appropriate regimes. Lines 2748 to 2794 prove coverage and the overall upper bound. Lines 2799 to 2814 select an attaining mechanism for the maximum.

Define

\[
\begin{aligned}
p_1&=20a^3-131a^2+334a-479,\\
p_2&=2a^3-145a^2+816a-929,\\
p_3&=2a^3-53a^2+472a-1701,\\
p_4&=a^2-14a-243.
\end{aligned}
\]

The conditions in `boxMean_eq_one` through `boxMean_eq_five`, lines 2827 to 2859, are correct.

| Regime | Lean conditions on \(a\ge1\) | Effective interval |
|---|---|---|
| 1 | \(p_1\le0\) | \([1,r_1]\) |
| 2 | \(p_1\ge0,\ a\le5,\ p_2\ge0\) | \([r_1,r_2]\) |
| 3 | \(a\ge4,\ p_2\le0,\ p_3\le0\) | \([r_2,r_3]\) |
| 4 | \(p_3\ge0,\ p_4\le0\) | \([r_3,r_4]\) |
| 5 | \(p_4\ge0\) | \([r_4,\infty)\) |

Independent exact root isolation gives

| Breakpoint | Value |
|---|---:|
| \(r_1\) | \(3.81935314568248\ldots\) |
| \(r_2\) | \(4.46977453741466\ldots\) |
| \(r_3\) | \(13.9569680187521\ldots\) |
| \(r_4\) | \(7+2\sqrt{73}=24.0880074906351\ldots\) |

The second cubic has two additional positive roots above one, approximately \(1.5634923762\) and \(66.4667330863\). The auxiliary inequalities in regimes two and three select the correct root.

After clearing the positive denominators, the four consecutive differences \(M_i-M_{i+1}\) have numerators

\[
-8(a-1)p_1,\quad
8(a-1)p_2,\quad
-8(a-1)p_3,\quad
-8(a-1)p_4.
\]

The adjacent formulas agree at every transition. Exact polynomial comparisons against the independently enumerated candidates confirm optimality throughout all five intervals.

### Independent numerical checks

The following are rational LP optima. Each column uses a separate optimization.

| \(a\) | Mean | Tail 1 | Tail 2 | Tail 3 | Tail 4 |
|---:|---:|---:|---:|---:|---:|
| 2 | \(2816/637\) | \(896/897\) | \(72/73\) | \(464/501\) | \(328/421\) |
| 3 | \(1348/289\) | \(1923/1924\) | \(401/404\) | \(735/772\) | \(165/196\) |
| 4 | \(2728/565\) | \(3336/3337\) | \(1912/1921\) | \(1032/1069\) | \(664/757\) |
| 5 | \(382/77\) | \(5135/5136\) | \(925/928\) | \(1355/1392\) | \(835/928\) |
| 15 | \(664/117\) | \(44355/44356\) | \(6625/6628\) | \(6015/6052\) | \(885/916\) |
| 25 | \(223/37\) | \(122175/122176\) | \(52375/52384\) | \(13275/13312\) | \(4675/4768\) |

| \(a\) | Tail 5 | Tail 6 | Tail 7 | Tail 8 |
|---:|---:|---:|---:|---:|
| 2 | \(372/697\) | \(148/573\) | \(12/151\) | \(4/321\) |
| 3 | \(837/1324\) | \(333/964\) | \(81/668\) | \(9/388\) |
| 4 | \(1488/2137\) | \(592/1429\) | \(144/901\) | \(16/457\) |
| 5 | \(2325/3136\) | \(925/1968\) | \(25/128\) | \(25/528\) |
| 15 | \(20925/23356\) | \(8325/11428\) | \(2025/4652\) | \(225/1348\) |
| 25 | \(58125/62176\) | \(23125/28288\) | \(5625/9952\) | \(625/2368\) |

The additional check at \(a=1\) gives mean four and the ordinary \(\operatorname{Bin}(8,1/2)\) tails.

The values at \(a=3\) agree with `boxAll_three` and `boxMean_three`, lines 2873 to 2881.

## 6. L14 prose problems

### Simultaneous attainment

**Manuscript line 288.**

This is the most consequential error in the reviewed text.

The sentence claims that one mechanism attains both extreme bounds. `box_all_attained` and `box_some_attained`, lines 634 to 665, contain separate existential quantifiers.

Simultaneous attainment is mathematically impossible at \(a=b=c=3\).

Let \(G\) and \(H\) be any two measurable guess maps for the same mechanism. Two patient replacements connect any two secret tables. Patient privacy therefore implies

\[
M_s(S)\le9M_t(S)
\]

for every pair of secrets and every measurable event.

Apply this inequality on each joint guess event \(\{G=g,H=h\}\). Choose the first secret as \(g\) and the second as the bitwise complement of \(h\). Sum over \(g,h\) and average over the uniform secrets.

This gives

\[
P[W_G=8]\le9P[W_H=0].
\]

Attaining the all-correct optimum would require

\[
P[W_H=0]\ge\frac1{388}.
\]

Attaining the at-least-one-correct optimum would require

\[
P[W_H=0]=\frac1{1924}.
\]

These conditions contradict each other.

I proved this result as `noJointWitness` in scratch `Interpretation.lean`, lines 38 to 86. The proof permits different auditors and arbitrary measurable output spaces. It uses only patient privacy.

**Replacement**

> If \(0\le\varepsilon_1\le\varepsilon_2\le\varepsilon_3\le2\varepsilon_1\), each bound is attained by a mechanism satisfying all three guarantees. The attaining mechanisms can differ.

### Interpretation of the multiplicities

**Manuscript line 305 and `BoxTwoTwoTwo.lean`, lines 36 to 38.**

The numbers count patterns. They do not count distinct cheapest paths. A pattern can admit several cheapest covers and several orders of the same replacements.

The statement that 193 patterns need two patients is correct when it means that both patient faces are necessary for a patient-only cover. It is too strong as a statement about arbitrary permitted replacements.

**Replacement**

> Classify the 256 patterns by a cheapest cover, giving priority to patients, then hospitals, then annotators when costs tie. The class sizes are \(1,30,18,14,193\). The final 193 patterns require at least two replacements. Two patient replacements always attain the minimum cost in the stated budget range.

### Strict comparison with patient privacy alone

**Manuscript line 306.**

The numerical comparison is correct.

`PatientDP.hospitalDP` and `PatientDP.annotatorDP`, lines 703 to 730, establish the implied budgets \(2\varepsilon_1\).

`boxAll_sq`, line 671, gives

\[
\operatorname{boxAll}(a,a^2,a^2)
=\left(\frac{a}{a+15}\right)^2.
\]

At \(a=3\),

\[
\frac1{36}=0.027777\ldots,\qquad
\frac9{388}=0.023195\ldots.
\]

The difference is \(4/873>0\). Both rounded decimals in the manuscript are correct.

The unconditional strict-decrease sentence is false. Adding guarantees at the budgets already implied by patient privacy leaves the optimum unchanged.

`boxAll_lt`, lines 682 to 693, explicitly requires at least one strict inequality.

**Replacement**

> Within the stated range, the all-correct maximum is strictly smaller than the patient-only maximum exactly when \(b<a^2\) or \(c<a^2\). At \(a=3\), the patient-only maximum is \(1/36\), and the equal-budget maximum is \(9/388\).

### Attainment range

**Manuscript line 309 and `BoxTwoTwoTwo.lean`, lines 44 to 46.**

The Lean file proves attainment under the displayed ordering. It contains no converse theorem establishing that ordering as necessary. It also contains no general theorem permuting the three axes.

The ordering has a mathematical explanation. Cheaper hospital or annotator faces can invalidate the assigned costs of overlapping patterns. A budget exceeding \(2\varepsilon_1\) can also be replaced by the implied budget.

**Replacement**

> For three budgets, this file proves attainment under \(0\le\varepsilon_1\le\varepsilon_2\le\varepsilon_3\le2\varepsilon_1\). The upper bounds remain valid outside this range. Permuting the privacy units is not formalized here.

### Additional module comments

**`BoxTwoTwoTwo.lean`, lines 38 to 41.** `cls_card` checks five classes, including the empty pattern. The weight description applies to the equal-budget constructions.

**Replacement**

> The kernel checks all five class sizes, including the empty pattern. For equal budgets, the 22 orbit classes give the linear inequalities used in the certificates. The attaining mechanisms use relative weights \(1,a,a^2\).

**`BoxTwoTwoTwo.lean`, lines 487 to 492 and 681.** The definition comments and monotonicity comment omit the range in which the expressions represent attained maxima.

**Replacement**

> The functions `boxAll` and `boxSome` give upper bounds for the extreme probabilities. They are attained maxima in the range \(1\le a\le b\le c\le a^2\). Within this range, decreasing either additional budget strictly decreases the corresponding optimum when the other budget is fixed.

The description of approximately 1700 generated lines is reasonable. The certificate and witness section occupies lines 976 to 2693.

## 7. Novelty and contribution wording

The relevant reference verdicts are at lines 14 to 19, 1983, 2140 to 2144, 2270, 2454 and 2512 to 2514 of `reviews/codex_scan6_audit_check.md`.

| Result | Part D verdict | Manuscript assessment |
|---|---|---|
| L11, D1 | NOT FOUND | Correct |
| L12, D3 | NOT FOUND | Correct |
| L13, D5 | NOT FOUND for the seven formulas together | Needs slightly narrower wording |
| L14, D6 | NOT FOUND for the complete finite optimization | Correct in substance |
| Extreme tails, D2 | PARTLY KNOWN | Correct attribution of the distance argument |

The descriptions in Section 0, lines 29 to 32, correctly acknowledge the known distance argument for L13 and L14.

Section 1.10, lines 318 to 321, correctly identifies the contributions and the common restrictions. The statement that the mechanisms are arbitrary is consistent with the theorem hypotheses, subject to probability normalization and measurable guesses.

Section 6, line 634, correctly explains the limited meaning of “not found.”

### Prose problems

**Manuscript line 307.** The claim that the middle tails and mean “need new certificates” asserts necessity. Part D, lines 2353 to 2418, independently establishes the formulas by enumeration. That method demonstrates another way to verify them.

**Replacement**

> The Lean proofs of the six middle tails and the mean use explicit certificates. Each certificate combines privacy inequalities between adjacent classes of the 22 pattern orbits.

**Manuscript line 644.** The reference verdict for D5 concerns the seven formulas together. The wording can be read as a separate novelty verdict for every individual middle-tail formula.

**Replacement**

> The distance argument of Alvim et al. gives the two extreme tails, with weighted distances for unequal budgets and reversed inequalities for the at-least-one-correct event. The review did not find the complete seven-formula grid result or the complete nine-formula box result.

**`GridTwoThree.lean`, lines 51 to 55, and `BoxTwoTwoTwo.lean`, lines 48 to 53.** The novelty statements are consistent with Part D. The attribution can distinguish the published reconstruction result from its extension to the opposite extreme.

**Replacement**

> Alvim et al., Theorems 3 and 4 of arXiv 1109.6761, give the equal-budget exact-reconstruction result on suitable symmetric graphs. Weighted distances extend the argument to unequal budgets. Reversing the distance inequalities gives the opposite extreme tail.

I assessed novelty against the supplied report. I did not conduct a new literature search.

## 8. Kernel verification

I ran the requested single-file Lean command on each audited source file.

| File | Exit status | Public theorems checked | `decide +kernel` occurrences |
|---|---:|---:|---:|
| `GridMean.lean` | 0 | 20 | 0 |
| `GridTwoRows.lean` | 0 | 15 | 0 |
| `GridTwoThree.lean` | 0 | 33 | 10 |
| `BoxTwoTwoTwo.lean` | 0 | 44 | 20 |

I inspected the source for `native_decide`, `sorry`, `admit`, new axioms and unsafe proof shortcuts. None occurs in the four files.

`GridTwoThree.lean`, lines 976 to 1016, 1044 to 1057 and 1190, uses `decide +kernel` for finite feasibility checks.

`BoxTwoTwoTwo.lean`, lines 438 to 439, 494 to 496, 765 to 819 and the individual attainment proofs, uses it for finite counts, adjacency properties and witness feasibility.

The orbit hash is also sound. Lines 774 to 815 prove uniqueness of the base-64 digit representation. Each neighbour count is bounded by 62. There is no ambiguity from carries.

The only heartbeat adjustment occurs in `BoxTwoTwoTwo.lean`, line 2103.

```lean
set_option maxHeartbeats 400000 in
```

Its scope is the private lemma `cert_mean3`. It changes the elaboration resource allowance. Kernel proof checking remains active.

I ran `#print axioms` on all 112 public theorems using scratch `Axioms.lean`, lines 8 to 122.

Every result reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

The three additional scratch theorems `validSup`, `pushGuess` and `noJointWitness` reported the same dependencies.

## 9. Independent verification record

All verification files are under `scratch/night7/codex_b2/`.

| File | Lines | Verification |
|---|---|---|
| `Axioms.lean` | 8 to 122 | Axiom dependencies of all 112 public theorems |
| `Interpretation.lean` | 6 to 26 | Nonempty bounded supremum sets and preservation under measurable guess maps |
| `Interpretation.lean` | 31 to 90 | Formal impossibility of simultaneous extreme-tail attainment at \(a=3\) |
| `enumerate_scores.py` | 22 to 120 | Independent pattern graphs, symmetries, rational LP and cover enumeration |
| `enumerate_scores.py` | 121 to 205 | Exact polynomial comparisons, mean regimes and numerical checks |
| `thresholds.py` | 7 to 114 | One-user means, two-user threshold tables, critical budgets and polynomial roots |
| `patterns.py` | 6 to 36 | Face masks, all orbit labels, multiplicities and hospital-level jumps |

All five verification files completed successfully. The independent numerical calculations use exact rational arithmetic. Decimal approximations are used only to display roots and numerical comparisons.