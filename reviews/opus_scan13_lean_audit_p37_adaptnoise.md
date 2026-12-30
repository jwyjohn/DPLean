# Independent audit of a Lean file, round 13, part p37_adaptnoise (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict |
| --- | --- |
| `DPLean/Unlearning/AdaptiveReleaseNoise.lean` | **PASS WITH TEXT FIXES** |

No theorem statement and no proof must change. All problems are in the module docstring.

## Problems by severity

Serious: none.

Moderate:
1. **Mean scale against marginal variance** (lines 45-47, 81). The text does not say how the mean of the squared scale under `Q` relates to the source's marginal variance. They are different quantities. Fix 4.

Minor:
2. **Negative μ** (lines 34, 46). Two bounds are stated "for real μ". For `μ < 0` and `T > 0` the structure is empty, so the bounds say nothing there. I proved this in Lean in my folder. Fix 2.
3. **`requestRelease`** (lines 48-51). The text says "gives transcript GDP". The theorem gives one direction. The text also does not say that only the means adapt. Fix 5.
4. **Adjacency row** (line 16). "Fixed data and requests" is not true for `requestRelease`. Fix 1.
5. **Scope of Proposition 4.5** (lines 71-73). The exact optimum for both kinds of bounds is for `U₀` only. The sentence does not name the class. The open question itself is not stated. Fix 6.
6. **"other answers can appear"** (line 78) suggests that this file is an answer. The brief forbids this. Fix 7.
7. **Adaptive gain** (line 83). The source has it on some data sequences and with set-based bounds. Vector releases are missing from the list "Not in Lean". Fix 8.
8. **Cap without predictability** (line 36). The sentence is exact. One more sentence should say that the cap is then not a conditional variance. Fix 3.

## 1. Compile, axioms, counts
- The single-file check printed nothing, exit code 0.
- `#print axioms` for `adaptiveReleaseLower`, `independentRelease`, `adaptiveReleaseCap_iff`, `predictableReleaseLower`, `meanScaleReleaseLower`, `requestRelease`: only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `native_decide`, `admit`, added axiom.
- Public: 13 (6 definitions, 1 structure, 6 theorems). Also one `attribute [instance]` line. Private: 25 (23 theorems, 2 definitions).

## 2. The model `SignedReleases b r μ`
Definitions: `releaseSign` is +1 or -1. `toggleRelease t s` flips coordinate t of s only. `releaseInnovation` is `ξ_t = (y_t - b_t - d_t(s,y) - sg(s_t) r_t) / a_t(s,y)`.

Fields: probability laws `P_s` (one for each s in {±1}^T) and `Q` on R^T; `d_t(s,·)` and `a_t(s,·)` measurable; `a > 0`; `d_t(flip_t s, y) = d_t(s, y)`; `ξ` under `P_s` is N(0,I_T); `Q(S) ≤ gdp_μ(P_s(S))` for all measurable S and all s.

**(a) Predictable rules: `innov` is exactly the conditional Gaussian statement.**
- T = 1. d and a are constants, and m = b + d + sg·r. `(y - m)/a ~ N(0,1)` iff `y ~ N(m, a²)`. Both directions hold.
- T = 2. The map `(y₁,y₂) -> ((y₁-m₁)/a₁, (y₂-m₂(y₁))/a₂(y₁))` is a triangular bijection with measurable inverse.
  - If the conditional laws are N(m₁,a₁²) and N(m₂(y₁),a₂(y₁)²), then ξ₁ ~ N(0,1), and ξ₂ given y₁ is N(0,1) for each y₁. So ξ₂ is independent of ξ₁.
  - If ξ ~ N(0,I₂), then `y₁ = m₁ + a₁ξ₁`. ξ₂ is independent of y₁, so `y₂ = m₂(y₁) + a₂(y₁)ξ₂` given y₁ is N(m₂(y₁),a₂(y₁)²).
- The same recursion works for each T. The file uses it in `recoverReleases`.

**(b) Rules that are not predictable.**
- The lower bound is true there. The proof uses only (i) the joint law of ξ under each `P_s`, (ii) the certificate, (iii) a sign cancellation at each fixed y. None of these uses the order of time.
- Example 1 (Lean, my folder): T = 1, `d(y) = y/2`, `a = 1`, release `2(sg·r + Z)`. All fields hold and `ReleasePredictable` is false. No order-respecting rule with scale 1 gives this law: its release variance is 4 and its cap is 1. The mean gap is also doubled, so nothing is violated. The example is an invertible recoding of an ordinary mechanism.
- Example 2: T = 2, release 2 is drawn before release 1, and `a₁` depends on `y₂`. This is a mechanism in the wrong order of time.
- Example 3: T = 1, `a(y) = 1 - c·exp(-y²/4)`, which reads the current release. See the numbers in question 3.
- The class is larger, so the lower bound is stronger. The theorem is not misleading. But the cap `a² ≤ V` is not a cap on a variance of the release there. "Neither rule needs to be predictable in the transcript here" is exact.
- The equivalence is not changed by the larger class. Its witness is independent noise, which is predictable. So the same equivalence holds for predictable families.

**(c) Signs of other times.** `d_t` may read `s_j` for all j ≠ t, also later ones. A real mechanism cannot do this. The class is larger, so the lower bound is stronger. Reading past signs is needed: with correlated noise the conditional mean depends on the past noise, `y_j - b_j - sg(s_j) r_j`.

**(d) Certificate.** `Indist c P Q` means `Q(S) ≤ c(P(S))` for measurable S. `gdp μ p` is `Φ(Φ⁻¹(p) + μ)` for 0 < p < 1, capped by `max p 1`. So `cert` is `Q(S) ≤ Φ(Φ⁻¹(P_s(S)) + μ)`. For μ ≥ 0 this is equivalent to the reverse direction (complements), so one direction loses nothing.
- `Q` is the right reference. In the source D is fixed and the residual assignment varies. The retraining transcript is centred at the retrained values b, so it does not depend on the residual. One Q for all s is the faithful model.
- It is also necessary. If Q could depend on s, then `Q_s = P_s` gives μ = 0.
- In the source Q uses the same noise rule. Lean allows every Q. This makes the lower bound stronger.
- The rule must work for all residual assignments without seeing the current one. The source does the same: its covariance is fixed while the assignment varies.

**(e) Corners.** The guarantee must hold for every residual path with `|u_t| ≤ r_t`. The 2^T corners are such paths, so a necessary condition from the corners is necessary for all. The upper bound `independentRelease` covers every path in the box. Together they are complete.

## 3. `adaptiveReleaseLower`
**Statement.** T ∈ N; b, r ∈ R^T arbitrary (r can be negative); μ real; V > 0. F is a `SignedReleases b r μ`. `a_t(flip_t s, y) = a_t(s,y)` and `a_t(s,y)² ≤ V` for all t, s, y. Then `Σ r_t² ≤ μ² V`.

**My derivation.** Let R = Σ r_t² > 0 and `F_s = -Σ sg(s_t) r_t ξ_t`. Then `F_s/√R ~ N(0,1)` under P_s (`releaseUnit`). The certificate gives `E_Q F_s ≤ μ√R` (`releaseScore`). At fixed y, `F_s = Σ_t [-sg(s_t) r_t (y_t-b_t-d_t)/a_t + r_t²/a_t]`. The first part is odd in s_t and cancels in the sum over s (`releaseCancellation`). The rest is at least `R/√V`. So `R/√V ≤ μ√R`.

**The mean step is correct.** It is `releaseParts` and `releaseMean`. For S = {f > x}: `P(S) = Φ(-x)`, so `Q(S) ≤ Φ(μ-x)`, the tail of N(μ,1). For x > 0 this bounds `E_Q f⁺`. The file applies the two tail bounds (`h` and `gdp_neg_le`) to -f also. This gives `E_Q f⁻ ≥ E(N(μ,1))⁻`. The bound for -f also gives integrability. The difference is `E_Q f ≤ μ`.

**Numbers.** My program computes the exact μ of each family from Neyman-Pearson regions (y₂ in closed form, y₁ on 3001 points, 49 thresholds, all four signs). There are 60 random rules for each cell. The table gives the least μ found.

| (r₁,r₂,V) | √(R/V) | independent | scale reads past | shift reads past | both | scale reads past and all signs |
| --- | --- | --- | --- | --- | --- | --- |
| (1,2,5) | 1.0000 | 1.0000 | 1.1430 | 1.0102 | 1.2811 | 1.5511 |
| (1,1,2) | 1.0000 | 1.0000 | 1.0696 | 1.1219 | 1.4377 | 1.6081 |
| (2,1,5) | 1.0000 | 1.0000 | 1.0474 | 1.1448 | 1.2309 | 1.6077 |
| (1,1,1) | 1.4142 | 1.4142 | 1.5871 | 1.5802 | 1.7153 | 1.8971 |
| (0.5,1.5,3) | 0.9129 | 0.9129 | 0.9982 | 0.9451 | 1.1026 | 1.5461 |

No violation. This is a random search, not an optimiser.

T = 1, scale `1 - c·exp(-y²/4)` that reads the current release, V = 1, Q the same rule with r = 0. The bound is μ ≥ r.

| c | μ for r = 0.5 | μ for r = 1 |
| --- | --- | --- |
| 0 | 0.5000 | 1.0000 |
| 0.1 | 0.5556 | 1.1111 |
| 0.2 | 0.6250 | 1.2500 |
| 0.3 | 0.7143 | 1.4286 |
| 0.4 | 0.8333 | 1.6667 |

## 4. Vacuity and `adaptiveReleaseCap_iff`
**Statement.** For b, r with every r_t ≥ 0, μ ≥ 0, V > 0: a family with flip-invariant scales and `a² ≤ V` exists iff `Σ r_t² ≤ μ² V`. The direction from the inequality to existence constructs the family (`P_s = N(b+sg·r, V I)`, `Q = N(b, V I)`, d = 0, a = √V). The other direction is the lower bound.

Lean examples in my folder, all compiled:
- T = 2, r = (1,2), μ = 1: a family exists for V = 5. None exists for V = 4.
- r = 0, μ = 0, T = 3, each V > 0: a family exists.
- T = 0: a family exists for every real μ, also μ < 0. The bound is 0 ≤ μ² V.
- μ < 0 and T ≥ 1: no family exists (`audit_empty`). Reason: ξ₁ and -ξ₁ both have Q-mean at most μ.

For μ ≥ 0 and each b, r, V = R/μ² (or each V if R = 0) gives a family. For μ = 0 and R > 0 no family with a finite cap and flip-invariant scales exists.

First paragraph of the docstring: each sentence is correct. "Independent noise attains equality when R > 0 and μ > 0" is `independentRelease` at V = R/μ². "With all radii zero every positive cap works, including at μ = 0" is the r = 0 case.

## 5. `independentLaw`, `independentRelease`
`independentLaw m V` is the product of N(m_t, V). For V < 0 `toNNReal` gives variance 0; the theorems need V > 0. The theorem: μ ≥ 0, V > 0, `|u_t| ≤ r_t`, `Σ r_t² ≤ μ² V`. Then `SymIndist (gdp μ)` holds between N(b+u, V I) and N(b, V I). Both directions are in it. The exact parameter is ‖u‖/√V. My program gives 1.00000, 1.41421, 0.91287 for the "independent" column, equal to √(R/V).

## 6. `ReleasePredictable`, `predictableReleaseLower`
Predictable means: for fixed s, `d_t` and `a_t` take equal values on transcripts that agree before t. This is the usual definition for fixed signs. The theorem: F predictable, μ ≥ 0, V > 0, `a² ≤ V`. Then `Σ r_t² ≤ μ² V`. The scale may read all signs.

**T = 1 on paper.** `P_± = N(d ± r, a_±²)`. Take W ~ N(0,1) independent. With k = a_s/√V the variable `kξ + √(1-k²) W` is N(0,1) under P_s. The certificate stays valid for `P_s × N` and `Q × N`. The Q-mean of the variable is `(E_Q y - d - s r)/√V`. So `-s(E_Q y - d)/√V + r/√V ≤ μ` for both s. The average gives `r ≤ μ√V`. The bound is right.

Numbers: T = 1, r = V = 1, a₊ and a₋ in {0.6,0.8,0.9,1}, reference scale in {0.7,...,1.1}: least μ is 1.0000, at a₊ = a₋ = reference = 1. T = 2: last column of the table in question 3.

Remark: for T = 1 the bound also holds for sign-dependent scales that are not predictable. Use the event `{y-b-d(y) ≥ 0}`: it has P₋ probability at most Φ(-r/√V), and its complement has P₊ probability at most Φ(-r/√V). For T ≥ 2 I do not know this. The file does not claim it.

## 7. `meanScaleReleaseLower`
Hypotheses: V > 0, flip-invariant scales, `a_t(s,·)²` is Q-integrable with Q-mean at most V for each t and s. No pointwise cap, no predictability, μ real. Conclusion: `Σ r_t² ≤ μ² V`.

Tangent step: `1/a ≥ 1/√V - (a²-V)/(2 V^{3/2})`. It is the tangent of the convex function x^{-1/2} at V. The file's identity is right: with c = √V the difference is `(a-c)²(a+2c)/(2ac³) ≥ 0`.

Numbers: 150 random T = 2 rules with scales on both sides of the cap, V = max(a₁², E_Q a₂²): least μ/√(R/V) = 1.1556, no violation.

Relation to the source: the source measures `λ_max(Cov(Z_t | D))`, the marginal variance. If release t under Q has conditional variance a_t², then `Var_Q(y_t) = E_Q a_t² + Var_Q(conditional mean) ≥ E_Q a_t²`. So a marginal cap under Q implies the hypothesis. Lean does not assume a conditional law for Q. The docstring says nothing about this: moderate text problem, fix 4.

## 8. `requestLaw`, `requestRelease`
`requestLaw V m`: start at 0; for t = 0,...,T-1 write `m_t(state) + N(0,V)` in coordinate t. The mean rule reads the transcript, with zeros in unused places. The theorem: m, n measurable, `|m_t(y) - n_t(y)| ≤ r_t` for all t and all y, μ ≥ 0, V > 0, `Σ r_t² ≤ μ² V`. Then `Indist (gdp μ) (requestLaw V m) (requestLaw V n)`.
- Adaptive: the choice of request, through the means. Not adaptive: the noise variance and the radii (they depend on the count t only).
- One direction only, and the text does not say so. The hypotheses are symmetric. I proved `SymIndist` in Lean with two calls of the theorem.
- The hypothesis is for all y in R^T, also states that no run reaches. "At every common state" is a natural reading, but "at every state" is exact. Fix 5.
- Number: the second residual changes sign with the first release. The exact μ is 1.0000, 2.2361, 0.8165 for (1,2,5), (2,1,1), (1,1,3), equal to √(R/V).

## 9. The docstring and the source
Source checked on the HTML page (main text, S.6.8, S.6.9):
- Title: correct. One version, 8 October 2026.
- Section 6: the authors leave open the optimal variance when covariances "can adapt to deleted records and preceding releases". The docstring agrees in substance.
- `U₀` is the class with `‖ζ(S)‖ ≤ r(S)`. Correct.
- Proposition 3.5: variances measurable in the history, under the sufficient budget. Correct.
- Proposition 4.5: covariance fixed before release, singleton paths, Assumptions 3.1-3.3, `M = o(n/polylog n)`, D in a good event. For `U₀` the optimum is R/μ². The proof in S.6.9 averages the quadratic form over all 2^M signs and then uses a Schur complement. So "sign averaging argument" and "quadratic form" are correct. For other classes the exact value is proved only for increments with count bounds, so the sentence must name `U₀` (fix 6).
- The gain `(log M)²` is for `U_Δ` and `U₀ ∩ U_Δ`, with set-based bounds, on some data sequences. Correct class; fix 8 adds the condition.
- The docstring does not say or suggest that the paper is wrong.

Numbers, μ = 1, `r(m) = m²`:

| Number | Value of which problem |
| --- | --- |
| 82 = 1² + 9² | least common variance for level bounds on the known path 1, 3 |
| 97 = 4² + 9² | the same on the path 2, 3 |
| 81 = 9² | the same for one joint release |
| 98 = 1 + 16 + 81 | the same on the path 1, 2, 3 |
| 81 = (1+3+5)² | least final variance `Σσ_t²` with `Σ d_t²/σ_t² ≤ 1` (random walk), d = 2m-1 |
| 25,333 = Σ_{m≤10} m⁴ | level bounds, 10 single requests |
| 10,000 = (Σ_{m≤10}(2m-1))² | random walk, 10 single requests |

A numerical minimiser gave 81.0 and 10,000.0 for the random walk. All numbers agree. The random walk is certified here by the increment bounds only: with level bounds only, the corner value of `uᵀK⁻¹u` is 4.79 > 1 for 3 requests. The text says "with increment bounds", so it is right.

Sentences that say more than Lean proves, or not enough: see problems 1 to 8. No other sentence.

## 10. Brief and referee report
- Targets 1 to 3: complete. Target 4 (scale reads the current sign): complete, with the added hypothesis of predictability and μ ≥ 0. The referee's paper version uses a Kullback-Leibler chain rule; the file uses an independent Gaussian augmentation. Target 5 (request policies): complete for radii that depend on the count only.
- Extension: `meanScaleReleaseLower`, which the referee calls worthwhile. The file is a little more general: the scale may depend on the signs of other times.
- More than the brief: arbitrary real r and μ in the lower bound; no predictability.
- Less than the source: scalar releases, one path of radii, no maximum over paths of different radii. The text says "we take the radii as given".
- Docstring requirements: residual bounds only (yes), increments open (yes), gain in the open part (yes), "a case of the question" (yes), "medium at most" (yes), conditional variance (yes). The contrast of conditional and marginal variance is only partly there (fix 4).

## 11. Prior art
Searches of 30 December 2026: web searches on adaptive covariance, minimax Gaussian mechanisms, sequential unlearning, adaptive noise under GDP; arXiv abstract search "unlearning Gaussian" (6 papers of October to December 2026, only the source fits); arXiv abstract search on Gaussian privacy, adaptive noise, lower bound (3 papers of the period: 2611.12419, 2612.28307, 2612.32043; none states the result, 2612.28307 treats fixed factorisations). A public open-problem page lists the title of a related problem and shows no answer.

| Item | Status | Depth |
| --- | --- | --- |
| (i) lower bound, adaptive rules | exact statement NOT FOUND; FOLLOWS EASILY from the sign average of Proposition 4.5 | small exact answer |
| (ii) equivalence | PARTLY KNOWN: fixed covariance is Proposition 4.5; the upper part is KNOWN | small exact answer |
| (iii) predictable extension | NOT FOUND; short argument | remark, with a neat proof |
| (iv) mean scale | NOT FOUND; FOLLOWS EASILY (tangent inequality) | remark; useful because it links to marginal variance |

Fully adaptive composition for GDP (2210.17520) is related to the upper direction. I saw it in search results only. I expect no field-wide citations. "Medium at most" is fair.

## 12. Wording rules
No "first" or "new" for the results, no product or site name, no local path. "A public page of open problems" names no site. All sentences on the paper are neutral. The page's list shows a title on adaptive covariance for deleted records, not the full Section 6 question, so fix 7 is more exact.

## Replacements
All eight were applied by script to a copy in my folder. **The copy compiles with no output, exit code 0.** Each old text occurs exactly once.

Old text:

```text
| Adjacency | Fixed data and requests. Compare approximate updates with retraining on the same retained records. |
```

New text:

```text
| Adjacency | Fixed data. Compare approximate updates with retraining on the same retained records. The requests are fixed, except in `requestRelease`, where both runs use the same request policy. |
```

Old text:

```text
The certificate is `Q S ≤ Curve.gdp μ (P s S)` for every measurable event.
```

New text:

```text
The certificate is `Q S ≤ Curve.gdp μ (P s S)` for every measurable event.
Not in Lean: for `μ < 0` and `T > 0` no such family exists, so the bounds for
real `μ` have content for `μ ≥ 0` only.
```

Old text:

```text
  `V`. Neither rule needs to be predictable in the transcript here.
```

New text:

```text
  `V`. Neither rule needs to be predictable in the transcript here. Without
  predictability the cap bounds a normalizing factor, not a conditional variance.
```

Old text:

```text
  `Q` with mean at most `V`. It needs no pointwise cap.
```

New text:

```text
  `Q` with mean at most `V`. It needs no pointwise cap. This mean is not the marginal
  variance of a release. Not in Lean: if the squared scale is also the conditional
  variance of release `t` under `Q` given the past, then the marginal variance under
  `Q` is this mean plus the variance of the conditional mean. In that case a cap on
  the marginal variance under `Q` implies the hypothesis.
```

Old text:

```text
* `requestRelease` gives transcript GDP for two measurable mean rules whose gap at
  every common state is bounded by `r t` at request count `t`, with `μ ≥ 0`,
  `R ≤ μ ^ 2 * V` and independent Gaussian noise of variance `V`. Each run starts
  from zero and records its outputs in order.
```

New text:

```text
* `requestRelease` gives one GDP direction, `Indist (Curve.gdp μ)`, between the
  transcripts of two measurable mean rules whose gap at every state is bounded by
  `r t` at request count `t`, with `μ ≥ 0`, `R ≤ μ ^ 2 * V` and independent Gaussian
  noise of variance `V`. The hypotheses are symmetric, so exchanging the two rules
  gives the other direction. The means can depend on earlier outputs. The noise
  variance and the radii cannot. Each run starts from zero and records its outputs
  in order.
```

Old text:

```text
This is a case of the question in Section 6 of *Minimax Gaussian Mechanisms for
Continual Machine Unlearning*, arXiv:2610.11628v1. It treats only the residual
class `U₀`. Proposition 3.5 includes variances chosen from past outputs under
the sufficient path budget. For singleton deletions Proposition 4.5 gives the
fixed covariance optimum for marginal variance under the paper's assumptions
on the data and deletion cap. We take the radii as given.
```

New text:

```text
This is a case of the question in Section 6 of *Minimax Gaussian Mechanisms for
Continual Machine Unlearning*, arXiv:2610.11628v1. The question asks for the optimal
variance when the covariance can adapt to deleted records and earlier releases.
This file treats only the residual class `U₀`, for scalar releases. Proposition 3.5
includes variances chosen from past outputs under the sufficient path budget. For
singleton deletions and the class `U₀`, Proposition 4.5 gives the fixed covariance
optimum for marginal variance under the paper's assumptions on the data and deletion
cap. We take the radii as given.
```

Old text:

```text
30 December 2026. A public page of open problems lists the question, so
other answers can appear.
```

New text:

```text
30 December 2026. A public page of open problems lists a question on adaptive
covariance for this paper, so an answer can appear elsewhere.
```

Old text:

```text
Not in Lean: the paper's general marginal variance criterion, bounds for residual
increments, their intersection with level bounds, and verification of any fitting
algorithm. The increment cases stay open here. The paper's adaptive gain of order
`(log M)²` for `M` singleton requests belongs to those cases.
```

New text:

```text
Not in Lean: the paper's general marginal variance criterion, vector releases, bounds
for residual increments, their intersection with level bounds, and verification of any
fitting algorithm. The increment cases stay open here. The paper's adaptive gain of
order `(log M)²` for `M` singleton requests, on some data sequences with set based
bounds, belongs to those cases.
```

## Not checked
- PDF files, OpenReview, Google Scholar. The citation index refused my query (code 429), so I have no own count of citing papers.
- Full texts of the related papers; day listings of arXiv.
- The source's proof of the `(log M)²` example in detail, and its Assumptions 3.1-3.3.
- An optimised search over adaptive rules (only random rules); T ≥ 3 by computation.
- Sign-dependent scales without predictability for T ≥ 2.
- The proofs of the library lemmas in other files.
