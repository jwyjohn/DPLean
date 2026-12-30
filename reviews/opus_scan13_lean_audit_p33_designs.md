# Audit of AuditDesignComparison.lean (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

**Verdict: PASS WITH TEXT FIXES.** No theorem is wrong and none is vacuous. No statement must change. I found no false sentence in the docstring. Four points are unclear or incomplete.

| # | Problem | Severity |
|:--|:--|:--|
| 1 | The add/remove rule reads as if it rests on the converted bound. That bound is only sufficient, so it cannot justify the rule. `bits_every_prior` with `uniformBits_upper` does justify it, for ε ≥ 0 and 0 ≤ δ ≤ 1. The docstring does not say so. | moderate (text) |
| 2 | The docstring never says that a smaller ceiling is a stronger test. | minor (text) |
| 3 | "takes 23 candidates" does not say what is computed (smallest design with bound at most 5%). The 62 pairs come from a bound that uses only exchanges inside a pair. If the claim covers all exchanges, 61 pairs suffice (numerical). | minor (text) |
| 4 | Prior work: the uniform prior in Theorems 6.1 and 6.2 is not named; arXiv 1103.5188 and the half splits used in practice are missing. | minor (text) |
| 5 | Some hypotheses are stronger than needed (question 2). Harmless. | remark |

## 1. Compilation and axioms

The file compiles alone with empty output. All nine public theorems use only `propext`, `Classical.choice`, `Quot.sound`. The word `sorry` and new axioms do not occur.

## 2. The two inequalities

Argument order: `splitBound n h r v ε δ` is (candidates, included, guesses, threshold). `auditBound m r K v ε δ` is (secrets, guesses, values per secret, threshold). The file uses both correctly.

Put S(z) = Σ_t C(h,t) C(n−h,t) z^t.

* `splitBound_le_pairs`: δ + (1−δ)/S(e^{−ε}) ≤ δ + (1−δ)/(1+e^{−ε})^h, for 0 < h, 2h ≤ n, 0 ≤ δ ≤ 1.
* `bits_le_converted`: δ + (1−δ)/(1+e^{−ε})^n ≤ δ' + (1−δ')/S(e^{−2ε}), with δ' = (1+e^ε)δ ≤ 1, 0 < h < n, δ ≥ 0.

I evaluated the library definitions (not only the closed forms) with 60 digits. The closed forms agree with the definitions for n ≤ 17 (largest error 5e−61). Grid: n in {2,…,8,11,17,24,40,60,80}, selected h up to n−1, ε from −2 to 6 in steps of 0.5. The boundary cases δ = 0, δ = 1, (1+e^ε)δ = 1, 2h = n, h = 1 and h = n−1 are included.

| Inequality | Cases | Failures | Equality |
|:--|:--|:--|:--|
| pairs | 5814 | 0 | only δ = 1, or n = 2 with h = 1 |
| converted | 5508 | 0 | never; the difference is always positive |

Reason for the equality cases. In the pair inequality, equality for δ < 1 needs C(n−h,t) = 1 for t = 1,…,h, so h = 1 and n = 2. In the second, S(x²) < (1+x)^n for each x > 0, and the hypotheses force δ < 1.

Hypotheses.
* `splitBound_le_pairs`: 0 ≤ δ is not used. The inequality holds for every real δ. I proved the cases δ ≤ 1 and δ ≥ 1 in Lean in my folder. The condition 2h ≤ n is needed for this formula: it fails for n = 8, h = 7. With 2h > n there are no h disjoint pairs anyway.
* `bits_le_converted`: (1+e^ε)δ ≤ 1 can be weakened to δ ≤ 1. Above the old limit the split bound is 1 because of the cap. No failure on a grid with 0 ≤ δ ≤ 1. The condition δ ≥ 0 is needed for the formula (failures for δ < 0).
* In the audit statements, `SecretDP` or `ExchangeDP` with at least one neighbour pair already gives δ ≥ 0 (take the empty event).

No hypothesis is missing.

## 3. Meaning of the pair comparison

The right objects are compared. A change of the choice in one pair removes one member and adds the other. This is one exchange, so (ε, δ) stays the same. There are h secrets with two values each, and all h must be right: `auditBound h h 2 h ε δ`. Both designs include h patients. For n = 2h they also use the same number of candidates.

A smaller ceiling is a stronger test. The docstring does not say this (Replacement 1).

One subtle point. The pair bound is attained by a release that is private only for exchanges inside pairs. An exchange claim usually covers every exchange. Then the pair design has a slightly smaller true ceiling. Linear programs over all channels, exchange privacy on all subsets of size h of 2h patients:

| h | e^ε | δ | split | true pair ceiling | `auditBound` |
|:--|:--|:--|:--|:--|:--|
| 2 | 2 | 0 | 0.3077 | 0.4375 | 0.4444 |
| 2 | 4 | 0 | 0.4848 | 0.6250 | 0.6400 |
| 3 | 2 | 0 | 0.1270 | 0.2917 | 0.2963 |
| 3 | e³ | 0 | 0.6800 | 0.8484 | 0.8644 |
| 3 | 4 | 0.02 | 0.2760 | 0.5120 | 0.5218 |

The conclusion survives. A uniform split is an average over random matchings of pair designs: draw 2h candidates and a random matching, then choose one member of each pair. So for some matching the pair auditor succeeds at least as often. This argument is not in Lean. The file's theorem and sentence are correct for the bounds.

## 4. `exchange_of_secretDP`

Correct. `membershipBits S` is the indicator vector of S. Removing i and then adding l gives P(A) ≤ e^ε (e^ε Q(A) + δ) + δ = e^{2ε} Q(A) + (1+e^ε)δ. The constant is right for this order of steps. The other order gives the same constant. The proof uses only e^ε ≥ 0, so negative ε is allowed.

For negative ε and probability laws, the full event gives 1 ≤ e^ε + δ. So the hypothesis needs δ ≥ 1−e^ε. It is not vacuous above that limit, and it is harmless.

## 5. Audit statements

They say what the docstring says: every measurable output space, every family of probability laws with the stated inequality, measurable fibres. For the split, at most h names are allowed almost surely on inputs of size h, and success needs h correct names. So success is equality of the sets. For the bits, `none` is never correct, so an abstention prevents success.

`splitAudit_converted` is the right form of "an add/remove claim, audited with a fixed count": the mechanism is defined and private on all 2^n vectors, and the audit uses only the vectors with h ones.

Linear programs over all channels (all 2^n inputs; the outputs are the guess sets of size h, which loses nothing for perfect recovery), n ≤ 5, all h, e^ε in {1.5, 2, e, 4, e³}, δ in {0, 0.02}:

| n, h | e^ε | δ | fair bits | true split ceiling | converted | converted / true |
|:--|:--|:--|:--|:--|:--|:--|
| 2, 1 | 2 | 0 | 0.4444 | 0.7500 | 0.8000 | 1.067 |
| 3, 1 | 2 | 0 | 0.2963 | 0.6667 | 0.6667 | 1.000 |
| 4, 2 | 2 | 0 | 0.1975 | 0.4762 | 0.4848 | 1.018 |
| 4, 2 | e³ | 0.02 | 0.8269 | 0.9598 | 0.9943 | 1.036 |
| 5, 1 | 2 | 0.02 | 0.1491 | 0.4200 | 0.5300 | 1.262 (largest) |
| 5, 2 | 2 | 0 | 0.1317 | 0.3500 | 0.3721 | 1.063 |

The converted bound is loose in general, by 0 to 26% here. In two cases with h = 1 it is attained. The true split ceiling is 1.07 to 3.86 times the fair bit bound, so the ranking of the two designs does not come from the conversion. A symmetric linear program for larger n (checked against the full program for small n) gives at e^ε = e³, δ = 10⁻⁶, h = n/2: ratio 1.034 at n = 10, 1.009 at n = 62 and 1.006 at n = 96. The docstring should give these facts as numerical (Replacement 3).

## 6. `splitBound_growth`

468 cases were tested at the exact endpoints. They include α − δ = 10⁻³ and 10⁻¹², and α = 1 − 10⁻³ and 1 − 10⁻¹². No failure. The statement is never vacuous: A > 1, so both D/(A−1) and D/log A are finite and positive, and each condition holds for some real ε.

Exact consequence. For δ < α < 1 the bound increases strictly in ε, from δ to 1. So there is a unique ε\* with bound equal to α, and

log(h(n−h)) − log(A−1) ≤ ε\* ≤ log(h(n−h)) − log log A.

The width does not depend on n or h. So for fixed α and δ, ε\* = log(h(n−h)) + O(1). This supports the growth sentence. The strict monotonicity and ε\* itself are not in Lean; the two implications are. ε\* can be negative for small designs. Numbers for α = 0.05, δ = 10⁻⁶ (the width is 1.847):

| n, h | lower | ε\* | upper |
|:--|:--|:--|:--|
| 4, 2 | −1.558 | −1.028 | 0.289 |
| 23, 11 | 1.938 | 3.054 | 3.786 |
| 100, 50 | 4.880 | 6.103 | 6.727 |
| 1000, 500 | 9.485 | 10.737 | 11.332 |

## 7. `bits_every_prior`

(a) Yes: one mechanism, `SecretDP ε δ`, success exactly B = `auditBound n n 2 n ε δ` on every vector. (b) Yes: under each prior the auditor that reports the output has success B. This auditor need not be the Bayes-optimal one, so the best success under a prior is at least B. That is the direction that is needed.

With `uniformBits_upper`: ceiling(uniform) ≤ B ≤ ceiling(π) for every π. This justifies the sentence for ε ≥ 0 and 0 ≤ δ ≤ 1. Nothing is missing. A prior on one vector has ceiling 1, which is consistent. For n = 0 both sides are 1; this case is harmless.

The theorem gives more than the docstring uses. The uniform law on the vectors with h ones is a prior. So the fixed count has ceiling at least B under add/remove privacy, with no conversion. I proved this in Lean in the form of `splitPower` in my folder (`split_ge_bits`, about 25 lines, standard axioms only). It would be a useful optional addition to the file.

Enumeration with rational numbers, e^ε in {1, 3/2, 20}, δ in {0, 1/7, 1}: for n ≤ 3 every neighbour pair and every event, for n = 4 every neighbour pair and its worst event. Privacy and success on each vector are confirmed.

## 8. Planning numbers

Smallest design with bound at most 5%, ε = 3, δ = 10⁻⁶. I scanned all h for the split.

| Design | Size | Bound | Bound one step smaller |
|:--|:--|:--|:--|
| uniform split, exchange | n = 23, h = 11 | 0.04510 | 0.05371 (n = 22, best h) |
| pairs, exchange | 62 pairs, 124 candidates | 0.04917 | 0.05162 |
| fair bits, add/remove | 62 | 0.04917 | 0.05162 |
| uniform split, converted | n = 96, h = 48 | 0.04804 | 0.05016 (n = 95, best h) |

All numbers of the docstring are confirmed. The choices of h are optimal. For n = 23, h = 11 and h = 12 give the same value, and h from 9 to 14 also passes. For n = 96, h from 42 to 54 passes.

Without the relaxations (linear programs, numerical):
* Split under a true add/remove claim: n = 95, h = 47 suffices (0.04985). For n = 94 the ceiling is above 0.052 for each h tested (40, 44, 46, 47). So the conversion costs one candidate here.
* Pairs, if the claim covers all exchanges: 61 pairs suffice (0.04950, δ = 0) and 60 do not (0.05196).

I confirmed the values below 5% with dual certificates evaluated in double precision.

"Level 5%" is used in the usual sense: reject the claim if all guesses are correct; the error probability is at most the ceiling. The docstring does not explain it (Replacement 4).

## 9. The practical rule

* Exchange: justified by `splitBound_le_pairs` against h pairs. The file does not compare with other designs.
* Add/remove: justified for perfect guesses, for ε ≥ 0 and 0 ≤ δ ≤ 1. The reason is `bits_every_prior` with `uniformBits_upper`, not `bits_le_converted`. So the rule is stronger than "the library has no better bound": at equal n, the true ceiling of the fixed count is at least that of the bits.
* The limits "perfect guesses" and "not the power of a real attack" are stated.

The docstring does not overstate the add/remove side. It gives an incomplete reason (Replacements 2 and 3).

## 10. Edge cases

| Theorem | Result |
|:--|:--|
| `splitBound_le_pairs` | h = 0 excluded; 2h ≤ n gives h < n; true for every ε |
| `bits_le_converted` | h = 0 and h = n excluded; very negative ε is allowed, and then δ up to nearly 1 |
| `exchange_of_secretDP` | h = 0 or h = n: no exchange exists, so the conclusion is empty and true |
| `splitAudit_le_pairs` | not vacuous for ε ≥ 0, 0 ≤ δ ≤ 1 (for example a constant release) |
| `splitAudit_converted` | all real ε, δ; if (1+e^ε)δ ≥ 1 the bound is 1, true and trivial; for δ < 0 no mechanism exists |
| `uniformBits_upper` | n = 0 gives 1 ≤ 1; for δ > 1 the bound can exceed 1, true and trivial |
| `bitAudit_converted` | as above; the condition (1+e^ε)δ ≤ 1 only excludes trivial cases |
| `splitBound_growth` | never vacuous |
| `bits_every_prior` | n = 0, ε = 0 and δ = 1 are allowed and correct |

Lean examples with concrete parameters compile for `splitBound_le_pairs`, `bits_le_converted`, `splitBound_growth` and `bits_every_prior`.

## 11. Sentences and sources

The sentences on theorems agree with the theorems. The proof sketch is correct; the grid tests cover its named inequalities. The Interpretation section and the numbers are marked as not in Lean.

| Source (HTML) | Docstring | Check |
|:--|:--|:--|
| 2305.08846v1, Appendix A | pair design and conversion | yes; the conversion (2ε, (e^ε+1)δ) is in a footnote of the appendix |
| 2410.22235v1, Theorem 9 | uniform product secrets | yes; uniform on [k]^m, for f-DP |
| 1109.6761v1, Theorems 6.1 and 6.2 | pure privacy formula on distance regular graphs | yes; for a uniform secret, also for a second class of symmetric graphs (VT+) |
| 2501.13278v1, Definition 1 | exchanges for subset retrieval | yes; secret subsets of known size |

I read these pages through a page tool that answers questions about the page. The sentence on the search names its date. No sentence says "first" or "new", and none says that a paper is wrong.

## 12. Prior art

| Statement | Status |
|:--|:--|
| Both closed forms at δ = 0 | KNOWN (1109.6761v1, Theorems 6.1 and 6.2, on the graph of the h-subsets and on the cube) |
| Conversion add/remove to exchange | KNOWN (2305.08846v1, Appendix A) |
| Split at most h pairs | FOLLOWS EASILY; the comparison itself NOT FOUND |
| Bits at most converted split | FOLLOWS EASILY; NOT FOUND |
| Growth like log(h(n−h)) | FOLLOWS EASILY; NOT FOUND |
| Uniform prior least favourable for naming the vector | PARTLY KNOWN |

On the last line. The bit-wise randomized response and its value for the uniform prior are known for δ = 0. Theorem 1 of 1103.5188 bounds the leakage (a ratio to the prior success) for all priors, with equality for the uniform prior. In that ratio the uniform prior is the largest case. For the success probability it is the smallest case. I did not find this second statement written down. 2011.03396 shows that for its own measure the uniform prior is not extremal in general.

Practice: 2507.15836v1 (Section 4) and 2506.15349v1 use random half splits. 2305.08846v1 describes pairs and says only that they need more examples. 2507.15836v1 and 2506.15349v1 do not compare the designs by adjacency. 2605.27292 uses independent inclusion with add/remove adjacency (the end of the page was not read). 2507.08158v1 treats independent, not uniform priors; I found no least favourable prior there (the end was not read). For 2606.12733 only the abstract was read.

## 13. Importance

This is a short corollary file with one useful observation. The two required inequalities take a few lines from the library's closed forms. The growth statement is elementary. `bits_every_prior` is the strongest part: it settles, for perfect guesses, that no way to choose the included patients beats fair coins under an add/remove claim. The people who would use the file are those who plan a one-run audit and must match the sampling design to the adjacency. For them the message is practical: 23 against 124 candidates, and 62 against 96. The condition that every guess is correct limits this use, because real attacks make errors. I would cite it as a remark or a short proposition, not as a main result.

## Replacements

All replacements change docstrings only. Each old text occurs exactly once (checked by a script). I applied all six to a copy. The code outside comments is identical, and the copy compiles with empty output.

### Replacement 1

Old text:
```text
The two comparisons use the closed forms `fixedCount_perfect` and `auditBound_all` of
the library. Both hold for every real ε.
```
New text:
```text
The two comparisons use the closed forms `fixedCount_perfect` and `auditBound_all` of
the library. Both hold for every real ε. Each bound is a ceiling for the probability that
all guesses are correct when the privacy claim holds. A smaller ceiling is a stronger test.
```

### Replacement 2

Old text:
```text
  prior of total mass one. Together with `uniformBits_upper` this shows that no prior
  gives a smaller ceiling for perfect guesses under add/remove privacy.
```
New text:
```text
  prior of total mass one. Together with `uniformBits_upper` this shows that no prior
  gives a smaller ceiling for perfect guesses under add/remove privacy. The uniform law on
  the vectors with h ones is one of these priors. So a uniform split of the same n patients
  has at least the ceiling of the fair bits, without any conversion.
```

### Replacement 3

Old text:
```text
The planning rule for perfect guesses selects a uniform split of fixed size for an
exchange claim and independent inclusion for an add/remove claim. These comparisons
say nothing about the power of a real attack or about imperfect guesses. The
conversion gives a sufficient bound. Attainment under add/remove privacy for a
fixed count is not proved here.
```
New text:
```text
The planning rule for perfect guesses selects a uniform split of fixed size for an
exchange claim and independent inclusion for an add/remove claim. The exchange part rests
on `splitBound_le_pairs`. It compares a split with h pairs, not with every design. The
add/remove part rests on `bits_every_prior` and `uniformBits_upper`, for ε ≥ 0 and
0 ≤ δ ≤ 1. The inequality `bits_le_converted` alone would not justify it, because the
converted bound is only sufficient. Its attainment is not proved here. These comparisons
say nothing about the power of a real attack or about imperfect guesses.

Numerical, not in Lean. Linear programs over all channels for n ≤ 5, exp ε between 1.5
and exp 3, and δ = 0 or 0.02 give the exact ceiling of a uniform split under add/remove
privacy. The converted bound is between 1 and 1.27 times this ceiling. The ceiling is
between 1.07 and 3.86 times the fair bit bound.
```

### Replacement 4

Old text:
```text
Numerical, not in Lean. At ε = 3, δ = 10⁻⁶ and level 5%, an exchange claim takes
23 candidates with 11 included by a uniform split, or 124 candidates in 62 pairs.
For an add/remove claim the counts are 62 independent fair bits and 96 candidates
with 48 included by a uniform split after conversion.
```
New text:
```text
Numerical, not in Lean. These are the smallest designs whose bound for perfect guesses is
at most 5%, at ε = 3 and δ = 10⁻⁶. With fewer candidates even perfect guesses do not
reject the claim at level 5% by this bound. For an exchange claim they are 23 candidates
with 11 included by a uniform split, and 124 candidates in 62 pairs. The pair bound uses
only exchanges inside a pair. If the claim covers every exchange on the subsets of size h
of the 2h candidates, a linear program with δ = 0 gives 61 pairs. For an add/remove claim
they are 62 independent fair bits, and 96 candidates with 48 included by a uniform split
after conversion. A linear program without the conversion gives 95 candidates with 47
included, among splits into two nearly equal parts.
```

### Replacement 5

Old text:
```text
Theorem 9 of arXiv 2410.22235v1 studies uniform product secrets. Theorems 6.1
and 6.2 of arXiv 1109.6761v1 give the pure privacy formula on distance regular
graphs. Definition 1 of arXiv 2501.13278v1 uses exchanges for subset retrieval.
```
New text:
```text
Section 4 of arXiv 2507.15836v1 uses a random half split in its experiments.
Theorem 9 of arXiv 2410.22235v1 studies uniform product secrets. Theorems 6.1
and 6.2 of arXiv 1109.6761v1 give the pure privacy formula for a uniform secret on
distance regular graphs. The cube of the n bits is one of them. Theorem 1 of arXiv
1103.5188 bounds the pure privacy leakage about the whole vector for every prior, as a
ratio of success probabilities. It does not state which prior has the smallest success.
Definition 1 of arXiv 2501.13278v1 uses exchanges for subset retrieval.
```

### Replacement 6

Old text:
```text
/-- The bound for fair inclusion bits is at most the split bound after conversion to exchange. -/
```
New text:
```text
/-- The bound for fair inclusion bits is at most the split bound after conversion to exchange.
This compares two formulas. The converted bound need not be attained under add/remove privacy. -/
```

## Not checked

* OpenReview, ePrint, Google Scholar and Project Euclid.
* arXiv listings: only part of the cs.CR recent page (29 and 30 December 2026, not complete). No other listing page was read.
* The ends of 2605.27292, 2507.08158v1, 2011.03396 and 1103.5188; the full text of 2606.12733.
* Exact ceilings with errors allowed (threshold below the number of guesses).
* The linear programs use floating point numbers. They are not proofs.
* The 61 pairs were computed for δ = 0 only.
* The proofs in `FixedCountAudit.lean` and `OneRun.lean` were not audited again. I read the definitions and the statements that this file uses, and the module docstring of the former.
* The full project build was not run.
