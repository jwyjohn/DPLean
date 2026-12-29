# Independent audit of a Lean file, round 13, part p11_leaderboard (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 14; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict |
|---|---|
| `DPLean/PostTraining/ComparisonGraphLaplace.lean` (897 lines, SHA-1 `26dfb83e051025a43e03e74682cbee14eab03e4f`) | PASS WITH TEXT FIXES |

No theorem has a problem of meaning. All problems are in the module docstring.

| No. | Lines | Severity | Problem |
|---|---|---|---|
| 1 | 76 | moderate | A source is missing. arXiv 0908.1397, Proposition 2.1, has the identity behind `scores_sensitivity`. |
| 2 | 69 | minor | The text does not say that the source has at most one comparison for each pair, and that it leaves the user level to future work. |
| 3 | 60-62 | minor | "a common translation bound" is not clear. The number is correct. |
| 4 | 72 | minor | The sentence about "the experiments" is not clear and has no use. |
| 5 | 76 | minor | The Gaussian version in this library is not named. |
| 6 | 25 | minor | The text does not say that a comparison with equal endpoints counts zero. |

## Exact replacements

**1 and 5 (line 76).** Old: `The shift argument is standard in objective perturbation. For a fixed budget, the`
New:
```
The shift argument is standard in objective perturbation. `ObjectivePerturbationLabels` has
the Gaussian version with the same recovery step. The identity behind `scores_sensitivity` is
KNOWN: arXiv 0908.1397, Proposition 2.1 with `p = 1`, gives `2 * maxcut` for the norm of the
incidence matrix from sup norm to L1, and the transposed matrix has the same norm.
For a fixed budget, the
```

**2 (line 69).** Old: `arXiv 2611.13485v1, mechanism (3.1), uses the full ridge estimator.`
New:
```
arXiv 2611.13485v1, mechanism (3.1), uses the full ridge estimator with at most one comparison
for each pair. It names privacy at user level as future work.
```

**3 (lines 61-62).** Old:
```
For a star with 3 comparisons on 4 vertices, the numerical L1 calculation gives
`6 / l` for the full vector and a common translation bound of `4 / l` after centring.
```
New:
```
For a star with 3 comparisons on 4 vertices, the cost of the full vector is `6 / l`. After
centring it is at most `4 / l`, the least L1 norm of the shift plus a constant vector, over `l`
(numerical, largest value over all label changes).
```

**4 (line 72).** Old: `The parameters here range over positive scales and penalties independently of the experiments.`
New: `The theorems here hold for every scale `l > 0` and every penalty `γ > 0`.`

**6 (line 25).** Old: `` `maxCut` counts comparisons across the largest cut of the unit, with multiplicity.``
New:
```
  `maxCut` counts comparisons across the largest cut of the unit, with multiplicity.
  A comparison with equal endpoints counts zero.
```

## Compile and axioms

* The single-file check gives no output and exit code 0 (about 7 seconds here).
* No `sorry`, `axiom`, `native_decide` or `admit`. The one text match is the word "admit" in the docstring.
* `#print axioms` for 14 theorems, with all main theorems: only `propext`, `Classical.choice`, `Quot.sound`.

## Definitions

* `crossing i j S` is 0 if both ends are on the same side, else 1. `cutSize` sums over `e ∈ I`, so each copy counts. `maxCut` is the maximum over all `S : Finset V`. This is the intended object. It is well defined for empty `V`.
* Equal endpoints: the comparison never crosses, and its incidence vector is 0. The label then has no effect on the statistic. So the pure theorems are true without `a e ≠ b e`.
* `lapVec l` has the density `exp(-Σ|z v|/l) / (2l)^n`. This is the product of the one-dimensional densities. For `l > 0`, `lapVec_eq_pi` proves equality with the product of `laplaceMeasure l`, and `lapVec_probability` proves total mass 1.
* `statistic` is the law of `W - S(y)`, `statisticPlus` the law of `S(y) + W`, `S(y) = Σ y_e (e_a - e_b)` with `y_e ∈ {0,1}`.
* `ridgeLaw` is the law of the minimiser over the whole Euclidean space of `Σ_e log(1 + exp(-s_e(θ_a - θ_b))) + (γ/2)‖θ‖² + Σ_v w_v θ_v`, `s_e = ±1`. A Lean `example` proves this expanded form of the objective. It agrees with (3.1) of the source: domain, logistic loss, factor `γ/2`, sign of the noise term, scale parameter. `true` means that `a e` wins. The minimiser exists, is unique and is measurable in the noise, so the law is not a junk value.
* `lapProfile l ε d = ∫ (p(x) - e^ε p(x-d))₊ dx`. `profile_eq_hockeyStick` identifies it with the hockey-stick value of `W` against `W + d`, for `l > 0`. The direction does not matter for DP, because the relation is symmetric.
* `rankedShift` adds `+1` at the end with the larger rank and `-1` at the other end.
* `DP (LabelAdj I) c` tests all ordered pairs of label vectors that agree outside `I`. The relation contains equal pairs and is symmetric.

## Theorems in plain mathematics

1. `scores_sensitivity`: `max ‖S(y) - S(z)‖₁ = 2 maxCut` over adjacent pairs, and it is attained. No hypothesis.
2. `statistic_pure_iff`, `statisticPlus_pure_iff`, `ridgeLaw_pure_iff`: for `l > 0` and all real `ε` (and `γ > 0` for the last), pure `ε`-DP holds if and only if `2 maxCut / l ≤ ε`. For `ε < 0` both sides are false: the left side of the inequality is not negative, and an equal pair with the full event gives `1 ≤ e^ε`. A Lean `example` confirms it.
3. `statistic_pure_all_cross`: if one set cuts every owned comparison, the threshold is `2|I|/l`.
4. `statistic_half_cost`: with distinct endpoints on `I`, pure `ε`-DP gives `|I|/l ≤ ε`.
5. `exists_rank_dominating`: for `l > 0`, distinct endpoints on `I` and one coefficient pattern in `{-1,0,1}`, there is one injective ranking whose shift has a profile at least as large for every real `ε`.
6. `statistic_approx_iff`, `statisticPlus_approx_iff`, `ridgeLaw_approx_iff`: for `l > 0`, distinct endpoints on `I`, all real `ε` and all `δ ∈ [0,∞]`, `(ε,δ)`-DP holds if and only if `lapProfile l ε (rankedShift r) ≤ δ` for every injective ranking `r`.
7. `maxCut_allPairs`: if each unordered pair of distinct vertices occurs exactly once in `I`, then `maxCut = ⌊n²/4⌋`. `AllPairs` permits additional comparisons with equal endpoints; they count zero.

The hypothesis `a e ≠ b e` in item 6 is sufficient but not necessary: a comparison with equal endpoints has a zero shift on both sides. The file does not claim that it is necessary. No change is needed.

**The report's sentence** "one ranking dominates each label change simultaneously at every budget": item 5 proves it in this order of quantifiers: for each label change there is a ranking that is good for all `ε`. The ranking can depend on the label change and on `l`. There is no single ranking for all label changes. The docstring states this correctly ("for that pattern at all budgets").

## Lean tests (scratch folder, all pass)

Triangle: `maxCut = 2`; the statistic with `l = 1` is 4-pure DP; the ridge law with `γ = 1` is not 3.9-pure DP; `AllPairs` holds. Two comparisons with equal endpoints: `maxCut = 0` and 0-pure DP. One pair three times: `maxCut = 3`. Empty vertex type: 0-pure DP. The ranking theorem at `δ = 0` gives `4 ≤ ε` for the triangle, the same as the pure theorem. So the theorems are not vacuous.

## Own numerical tests

* L1 maximum over all patterns against `2 maxCut`: 1525 multigraphs with 1 to 4 vertices, equal endpoints and repeated pairs included, up to 5 comparisons (4 for four vertices): 0 failures. `|I|/2 ≤ maxCut ≤ |I|` holds in each case with distinct endpoints.
* All pairs for `n = 0..8`: 0, 0, 1, 2, 4, 6, 9, 12, 16. Equal to `⌊n²/4⌋`.
* Ranking reduction: 1743 cases (multigraph and scale `l ∈ {1,4,8}`, 2 to 4 vertices, up to 6 comparisons, repeated pairs), 87309 shifts, ten budgets with one negative. Question: does one ranking dominate at all ten budgets? Bracketed profiles, widest bracket 0.0028: no violation outside the brackets. A comparison of the bracket midpoints shows 115 excesses above 1e-9 at grid 1/100, the largest 1.2e-7. The largest falls to 2.9e-8 at grid 1/200 and 7.3e-9 at grid 1/400. This is the rate of a rounding error of second order. The largest case is an exact tie: at a very negative budget both values are `1 - e^ε`.
* Second method for the profiles: Monte Carlo, 4 million draws, three shifts, three budgets, all in or within two standard errors of the brackets. One dimension: closed form `1 - exp((ε-1)/2)`, in the bracket.
* The referee's four-vertex example (all pairs but one, `l = 8`) is reproduced: shift (3,2,2,1) is worse at `ε = 0` and `0.625`, shift (3,3,0,0) at `ε = 0.3125`. So the worst ranking can change with the budget. The docstring does not say this and does not contradict it.
* Minimiser: 500 random instances with an own Newton solver for the ±1 loss: the fit for `(y, w)` equals the fit for `(0, w - S(y))` up to 8e-15.
* Star with 3 comparisons: 6 for the full vector, 4 for the centred bound. A grid search over the exact density ratio of the centred vector reaches 4.000 (`l = 1` and `l = 4`). So `4/l` is numerically also the exact centred cost.

## Docstring against theorems

* Each sentence of the result list has a theorem. `lapVec_eq_pi`, `features_inner`, `fit_isMin`, `maxCut_eq_card` and `profile_eq_hockeyStick` say what the text says.
* The proof sketch agrees with the Lean proof. Direct test of `profile_exchange`: 1176 integer shifts and transfers on three vertices, ten budgets, no failure above the grid error (1.2e-7). Without the condition `d j ≤ d i` it fails in 434 cases, so the condition in the text ("from a smaller to a larger coordinate") is needed.
* The limits of the brief are present: labels only and public schedule; full vector with its mean; ranks have only the upper bound; no effect of `γ`; no adaptive schedules; different adjacency, and the proposition stays valid.
* Nothing is said about Algorithm 3 of arXiv 2507.09388. No "first", "new" or "novel". No local path.

## Against the brief

All five targets are complete, the wanted and the optional ones included. The file proves more: all real `ε` in place of `ε ≥ 0`, both signs of the statistic, and one ranking for all budgets. It proves nothing less than the brief asks.

## The papers (HTML pages)

* arXiv 2611.13485v1: (3.1), Definition 2 and Proposition 1 (`λ > 8/ε`, `γ > 1/ε`, pure edge DP) agree with the docstring. The adjacency changes one `Z_ij`, presence included. The proof of Proposition 1 is not on the page.
* arXiv 2507.09388v1: Proposition 3.1 has `λ ≥ 8Lκ₁/ε` and `γ ≥ 8Lκ₂/ε`, as the docstring says. I found no graph-dependent privacy constant in the text of the page.
* arXiv 2111.12422: it states the bijection of the vertices of the graphical zonotope with the acyclic orientations, and cites Stanley for it. The docstring is correct.

I read these pages through a page tool that answers questions about the text. I did not read them line by line.

## Prior art

| Part | Status |
|---|---|
| `max ‖Σ ±(e_a - e_b)‖₁ = 2 maxCut` | KNOWN. arXiv 0908.1397, Proposition 2.1: the maximum of `‖M x‖_p` over the unit cube is `2 maxcut^(1/p)` for the incidence matrix `M`. Take `p = 1` and the transposed matrix. |
| Reduction of the minimiser to a shifted noise vector | KNOWN (objective perturbation; Gaussian version in this library) |
| Pure threshold `2 maxCut / l` for this mechanism | FOLLOWS EASILY from the two lines above; the statement was NOT FOUND |
| Ranking test for each fixed budget | FOLLOWS EASILY from log-concavity and the vertices of the graphical zonotope; NOT FOUND |
| One ranking for one label change at all budgets | NOT FOUND |

Depth: a small exact answer. The status line "PARTLY KNOWN" in the file is correct.

## Not checked

* The supplement of arXiv 2611.13485 (not on the HTML page) and the proof of Proposition 3.1 of arXiv 2507.09388 (not found in the parts that I read).
* Five or more vertices for the ranking reduction in my own program.
* The effect of the proposed text on the line length limit or on a build. I did not edit the file.
* Zenodo and GitHub. The prior-art search was five web searches.
