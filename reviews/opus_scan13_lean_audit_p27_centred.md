# Independent audit of a Lean file, round 13, part p27_centred (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/PostTraining/CentredComparisonScores.lean` | **PASS WITH TEXT FIXES** | No statement problem. Two moderate and four minor text problems (T1 to T6). |

| Problem | Severity | Place |
|---|---|---|
| T1. The text names only the unconstrained fit (3.1) of arXiv 2611.13485v1. The source also defines the sum-zero fit (3.3), gets it by centring, and states that the guarantee is kept. This is the object of this file. The shift is the noise mean divided by `γ`, not the noise mean. | moderate | Scope, second paragraph |
| T2. A close source is missing: arXiv 2410.17468, Proposition 32. The line on Corollary 17 does not say that the guarantee is only sufficient and uses the full L1 sensitivity. | moderate | Scope, first paragraph |
| T3. "Most sparse units" is not supported by a theorem or a number. A precise condition exists. | minor | Scope, third paragraph |
| T4. "theorem D2" is an internal label; my search found it in no other Lean file that I may open. For even `n` the number is a known graph quantity (maximum bisection); the text should say so. | minor | Scope, first paragraph |
| T5. The docstring of `ranking_isLUB` omits the hypothesis `hne`. (The module docstring has it.) | minor | `ranking_isLUB` |
| T6. The docstring of `uniformRanking` omits the condition of distinct endpoints on the whole schedule, and the empty case. | minor | `uniformRanking` |

## 1. Compile and axioms

The file compiles alone with no output (13 s). No `sorry`, `axiom`, `admit`, `native_decide`, `set_option`.
`#print axioms` for 13 main theorems: only `propext`, `Classical.choice`, `Quot.sound`.
SHA-256 of the audited file: `7fc143c6…edb0e`.
A copy with all six replacements also compiles with no output. Each old text occurs exactly once.

## 2. Definitions in plain mathematics

`V` is the finite set of all public models, `n = |V|`. `ι` is the finite set of comparisons, `a e`, `b e` are the endpoints, `I` is the owned set.

* **`balancedCut`.** Take disjoint `S, T ⊆ V` with `|S| = |T|` (any common size). Set `s = 1` on `S`, `−1` on `T`, `0` elsewhere. The value is the maximum of `Σ_{e∈I} |s(a e) − s(b e)|`. All models of `V` count, also untouched ones. The definition allows more than one zero.
  `exists_full_balancedCut` proves that `|S| = |T| = ⌊n/2⌋` attains the maximum: half and half for even `n`, one zero for odd `n`. So the two readings agree. Code uses `cutSize S + cutSize T`; `cutWeight_eq_sum` proves equality with the sum for disjoint sides.
* **`maxCut`.** Largest number of owned comparisons with exactly one endpoint in `S`, over all `S ⊆ V`. Copies count, loops count zero.
* **`centre x`** is `x − (Σ_j x_j)/n`. The mean is over ALL models.
* **`centredStatistic`** is the law of `centre(W − S(y))`. `W` has independent Laplace coordinates of scale `l`. `S(y) = Σ_e y_e(1_{a e} − 1_{b e})` with `y_e ∈ {0,1}`.
* **`centredLaw`** is the law of `centre(θ̂)`. `θ̂` is the unique minimiser over all of `ℝ^V` of `Σ_e [log(1 + e^{u_e}) − y_e u_e] + (γ/2)‖θ‖² + ⟨W,θ⟩`, `u_e = θ(a e) − θ(b e)`. This is `ridgeLaw` of `ComparisonGraphLaplace`, the same objective, followed by `centre`.
* **`orderBits x`** is the table of all truth values `x_j < x_i`. **`orderLaw`** is its law for the centred fit. It equals the order of the uncentred fit.
* **`uniformRanking l ε`.** For every finite schedule on the same `V` that has no loops and contains the unit by an injection with equal endpoints, `orderLaw` is pure `ε`-DP when only the labels of the unit change. The schedule and the public labels are both quantified. Pairs may repeat.
* **`orderLosses`**: all `log(P_z(U)/P_y(U))` for adjacent `y, z` and events `U` with positive probability under both. **`backgroundLosses`**: the union over all schedules as above.

Junk values: for empty `V` the mean is `0/0`, but there is no coordinate, and `ι` is then empty. For one model all values are 0. `/ l` is used only with `l > 0`. In `2*(n²/4)` the division is natural; this is `2⌊n²/4⌋`, not `⌊n²/2⌋` (`n = 5`: 12; `n = 3`: 4). `Fintype.card V − 1` occurs only with `n ≥ 2`. Real logarithms are used only on positive finite probabilities.

## 3. Main theorems

| Theorem | Statement with every hypothesis | Vacuous? |
|---|---|---|
| `centredStatistic_pure_iff` | finite `V, ι`; any `a, b, I`; `l > 0`; real `ε`. Pure `ε`-DP iff `B/l ≤ ε`. | No. Lean: star with two edges on three models, `l = 1`: iff `3 ≤ ε`. The full statistic: iff `4 ≤ ε`. Not DP at `2.9`. |
| `centredLaw_dp_iff` | `γ > 0`, any real `l`, any curve. The two releases satisfy the same curves. | No. |
| `centredLaw_pure_iff` | `γ > 0`, `l > 0`, real `ε`. Same threshold for the fit. | No. Lean: `γ = 2`, `l = 1/2`, same star: iff `6 ≤ ε`. |
| `balancedCut_le_twice_maxCut`, `maxCut_lt_balancedCut` | no hypothesis; `maxCut > 0`. | No. |
| `balancedCut_of_room` | `S, T` disjoint, both `≤ ⌊n/2⌋`, cover every owned endpoint, `S` gives a largest cut. Then `B = 2·maxCut`. | No: 303 graphs of the search satisfy it. |
| `balancedCut_star` | `r ∉ L`, one comparison of `r` with each leaf. `B = min(2|L|, n)`, `maxCut = |L|`. | No. |
| `balancedCut_allPairs` | each unordered pair of distinct models exactly once in `I` (loops may be present). `B = 2⌊n²/4⌋`. | No. Lean: four models, value 8. |
| `uniformRanking_iff` | `γ, l > 0`, `a e ≠ b e` on `I`, real `ε`. Uniform privacy of the order iff `B/l ≤ ε`. | No. Lean instance on the star. |
| `ranking_isLUB` | the same. `B/l` is the least upper bound of `backgroundLosses`, and a sequence in the set tends to it. | No. The set is not empty (Lean). |
| `orderLaw_strict` | `γ, l > 0`, `B > 0`, one fixed finite schedule, loops allowed. Some `ε < B/l` suffices for the order. | No. Lean: star, some `ε < 3`. |

**Transfer to the fit.** Yes, an injection with a measurable inverse on its range. The centred fit is `g(centre(W − S(y)))` with one map `g` that does not depend on the labels. `g` is injective and measurable; `exists_recover` gives the inverse. So the iff transfers in both directions, for every curve.

**Hypothesis `hne`.** It is needed. If an owned comparison has equal endpoints, no loop-free schedule contains the unit. Then `uniformRanking` holds for every `ε`, also negative. Lean example: it holds at `ε = −5`, while `B/l ≤ −5` is false. The module docstring states the hypothesis; the theorem docstring does not (T5).

**Not attained.** The file does not state this for the set of all backgrounds, but it follows from `orderLaw_strict`. I proved it in Lean in my folder: if `B > 0`, each element of `backgroundLosses` is strictly below `B/l`. `orderLaw_strict` says exactly that for each fixed finite schedule the order is strictly cheaper. It gives no uniform gap, and the docstring does not claim one.

## 4. Own numbers

* All 1,099 labelled simple graphs on 1 to 5 models. The Lean definition equals the "half and half, one zero" form: 0 mismatches. `B ≤ 2·maxCut`, `maxCut < B` if positive, the room condition: 0 violations. Second method for graphs with at most 7 edges (largest median cost over all label changes): equal. 492 graphs have a gain.
* 400 random multigraphs with loops and copies: three methods agree.
* Stars, `n = 1..8`, all `0 ≤ k ≤ n − 1`: `B = min(2k, n)`, `maxCut = k`. All pairs, `n = 1..5`: `2⌊n²/4⌋`.
* Largest factor `2·maxCut/B` over simple graphs: 1, 4/3, 3/2, 8/5 for `n = 2, 3, 4, 5`. Always below 2.
* Density of the centred Laplace vector: integral over the common shift, exact by pieces, against numerical integration: difference 2e-15. Largest log density ratio times `l`, for `l = 0.7, 1, 2.3`:

| Models, unit | Computed | `B` | `2·maxCut` |
|---|---|---|---|
| 2, one edge | 1.990 on the grid; 1.9998 at margin 10⁴ | 2 | 2 |
| 2, one pair twice | 3.980 on the grid | 4 | 4 |
| 3, one edge | 2.0000 | 2 | 2 |
| 3, star with two edges | 3.0000 | 3 | 4 |
| 3, all pairs | 4.0000 | 4 | 4 |
| 3, edges 01, 01, 02 | 5.0000 | 5 | 6 |
| 4, star with three edges | 4.0000 | 4 | 6 |

  For two models the ratio approaches the value slowly (polynomial factor), so the grid value is lower.
* 300 true logistic fits, random schedules: centred fit = fit of the centred coefficient (error 2e-8); mean of the fit = `−mean(W)/γ` (error 1e-15).
* 300 fits on schedules with equal multiplicities: order of the fit = order of the noisy counts, 0 mismatches. On general schedules 133 of 300 differ, so the symmetric background in the proof is necessary for that step.
* Order, three models, star, `l = 1`, `m` repeated copies, event "reference above one leaf", closed form `(2+t)e^{−t}/4`: loss 2.084, 2.530, 2.910, 2.990, 2.9999 for `m = 0, 1, 10, 100, 10⁴`. Limit 3, always below.
* The star alone (`γ = l = 1`, 2,000 draws of the noise, simulation error not small): largest estimated loss 2.34, below 3.
* Random units with few pairs, 100 each: (models, pairs) = (6,2), (6,3), (7,3): no gain. (6,8): 8. (7,7): 34.

## 5. Module docstring, sentence by sentence

* Table: correct. The mean is over all public models; the fit is on the full space.
* First paragraph and the three bullets on scores and graphs: each sentence has its theorem. "same curves for every real scale" is right (`centredLaw_dp_iff` has no condition on `l`). "A gain requires more than half of all vertices as leaves" follows from `min(2k, n) < 2k`.
* Bullet on the order: correct, with all hypotheses. "even allowing loops" is right.
* Proof section: matches the proof. The tilt step needs a rate strictly below `1/l`; the text says "between". The larger scale is `(1/l − t)⁻¹`. The symmetric background contains both orientations of each pair for each copy of the unit.
* "Nothing printed is contradicted": correct. The rest of that paragraph needs T1.
* Proposition 1 of 2611.13485v1: `λ > 8/ε`, `γ > 1/ε`, pure edge privacy for the unconstrained fit and the derived intervals and rank sets. Definition 2: exactly one pair differs, by addition, removal or changed outcome. The docstring agrees. It stays valid: the file treats label changes of a unit, not presence.
* "at most one outcome per pair", "finitely many schedules", "Repeated pairs are needed": correct for fixed `V`, `γ`, `l`; the last follows from `orderLaw_strict` and finiteness.
* Limits. Gain only for a large star: present. Factor below two: present. Gaussian: present and correct, marked "not in Lean". Pure privacy only: present ("approximate privacy thresholds" excluded). No gain with untouched models: present, but the word "Most" has no support (T3).
* No software product is named. No "first" or "new" as a claim.

## 6. Comparison with the brief and the other reports

All targets are proved. More than the brief: the star with any number of leaves, the room lemma, the strict factor, the transfer for every curve, the sequence in `ranking_isLUB`. The lower bound uses exponential moments directly and not half spaces; this is shorter and correct.
The brief asked the words "most units gain nothing"; the exact condition is better. The referee report agrees with my numbers. It names arXiv 2410.17468, but the Lean docstring omits it (T2).
`ComparisonGraphLaplace.lean` still says that the star on four models costs at most `4/l` after centring "(numerical)". This is now a theorem here, with equality. That file can point to this one; I give no replacement because it is not my file.

## 7. Prior art

* KNOWN: translation of the fit and centring as postprocessing (2611.13485v1, Lemma 1 and the text after it); subtracting a median; maximum bisection as a graph quantity.
* arXiv 2108.11527, Corollary 17: the number is correct. Projected Laplace noise, from Theorem 10 (projection of a private mechanism). Same `ε`, full L1 sensitivity, sufficient only.
* arXiv 2410.17468, Proposition 32: projecting additive noise onto the span of the sensitivity space keeps the guarantee. No smaller or exact cost for Laplace noise seen in the passages I read.
* arXiv 2507.09388v1, Proposition 3.1: `λ ≥ 8Lκ₁/ε`, `γ ≥ 8Lκ₂/ε` give pure privacy for an individual with `L` comparisons, under conditions (A0) to (A2). Sufficient only. The docstring is correct.
* Exact threshold with the balanced cut, and the supremum for the order: NOT FOUND in my searches (centred or projected Laplace noise, quotient norm, shift invariance, bisection, Bradley-Terry, individual privacy). arXiv 2601.02855 (linear queries) uses another privacy measure.

Status: PARTLY KNOWN. The step from the quotient norm to the threshold FOLLOWS EASILY for an expert. Depth: **a small exact answer**. It is more than a remark, because the threshold is exact in both directions and the star gives a useful design rule. It is not a result that people in the field would cite alone.

## 8. Exact replacements

### T1 (moderate)

Old text:
```text
Nothing printed is contradicted. In arXiv 2611.13485v1, mechanism (3.1) fits
the unconstrained scores. Lemma 1 gives the translation by the noise mean.
```
New text:
```text
Nothing printed is contradicted. In arXiv 2611.13485v1, mechanism (3.1) fits
the unconstrained scores and (3.3) the scores with sum zero. By its Lemma 1 the
two fits differ by a common shift, the noise mean divided by `γ`. It obtains the
centred fit by postprocessing with the same guarantee and states no smaller cost.
```

### T2 (moderate)

Old text:
```text
Subspace Differential Privacy, arXiv 2108.11527, Corollary 17, gives a projected
Laplace guarantee by postprocessing. Optimal
```
New text:
```text
Subspace Differential Privacy, arXiv 2108.11527, Corollary 17, gives a sufficient
guarantee for projected Laplace noise with the scale of the full L1 sensitivity.
Formal Privacy Guarantees with Invariant Statistics, arXiv 2410.17468,
Proposition 32, shows that projecting additive noise onto the span of the query
changes keeps the guarantee. We did not find an exact cost there. Optimal
```

### T3 (minor)

Old text:
```text
Most sparse units gain nothing when there is room to balance a largest cut.
```
New text:
```text
A unit gains nothing when a largest cut can be balanced with vertices that it does
not touch. This holds for each unit that touches at most `⌊n/2⌋` vertices.
```

### T4 (minor)

Old text:
```text
This is a small completion of an existing file, theorem D2 for the centred release.
PARTLY KNOWN. The
```
New text:
```text
This is a small completion of `ComparisonGraphLaplace` for the centred release.
PARTLY KNOWN. For even `n`, `B` is twice the maximum bisection of the owned
comparisons, a standard graph quantity. The
```

### T5 (minor)

Old text:
```text
/-- The supremum over finite public backgrounds with repeated pairs, and an
approaching sequence of log ratios for positive scale and penalty. -/
```
New text:
```text
/-- The supremum over finite public backgrounds with repeated pairs, and an
approaching sequence of log ratios, for positive scale and penalty and distinct
endpoints on the unit. -/
```

### T6 (minor)

Old text:
```text
/-- All schedules containing the unit via an embedding. Every other label stays fixed
within each adjacent pair. The public comparisons may repeat. -/
```
New text:
```text
/-- All schedules of distinct endpoints on the same vertices that contain the unit via
an embedding. Every other label stays fixed within each adjacent pair. The public
comparisons may repeat. If the unit has a comparison with equal endpoints, no such
schedule exists and the condition holds trivially. -/
```

On T3: I proved the new sentence in Lean in my folder from `balancedCut_of_room` (cut the touched set by a largest cut; both parts have at most `⌊n/2⌋` vertices).

## 9. Not checked

* The supplement of 2611.13485v1, so the proof of its Proposition 1. PDF files, and sources behind a login.
* The full text of the cited papers: I read the relevant passages of the HTML pages and searched by keyword.
* The Gaussian sentence by a formal proof; I checked it by hand (the label shift has sum zero, so its norm does not change under centring).
* The proof text of the imported files. I read the definitions and main statements that this file uses.
* Name collisions in the whole library, and a build of the library.
