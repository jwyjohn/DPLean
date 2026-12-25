# Independent audit of the Lean files, round 11, part e9 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Second audit of two files. Their theorems became stronger after the audits e6 and e5.

| File | Verdict |
|---|---|
| `DPLean/Sampling/MergedLocalModels.lean` (sha256 `3f373bee…`) | **PASS WITH TEXT FIXES**. No statement problem. 5 minor text points |
| `DPLean/Prediction/SpeculativeDecoding.lean` (sha256 `4c629e9e…`) | **PASS WITH TEXT FIXES**. No statement problem. 1 moderate text point, 6 minor ones |

No serious problem. All points of the first audits about these two files are solved (Section 5).

| # | File, line | Severity | Problem |
|---|---|---|---|
| S1 | Spec, 119–124 | **moderate** | The proof sketch for `ε < ε₀` does not work in case (i) with the conditions that it lists. Case (i) uses `l = Z / Z' ≤ 1`, but the conditions on `b` are given only for `1 ≤ l ≤ E`. The Lean proof has one more condition (`hb1`). The theorem is not affected |
| S2 | Spec, 63–93 | minor | The number of tokens is missing in several bullets (`isGreatest_bitView_adaptive`, `isGreatest_draftView`, `isLUB_draftView_pos`, `isGreatest_draftView_adaptive`, `isLeast_repairCost`, `dampedDraftView_not_pure`) |
| S3 | Spec, 155–156 | minor | k-Seq: the input line of Algorithm 2 permits only `ρ ∈ [1, k]`, so only `ρ = 1` for one draft. The case `ρ = 1/β > 1` is covered by Theorem 1, not by the printed range of the algorithm |
| S4 | Spec, 151–153 | minor | Proposition 3.2 of 2610.38126: the divergence is infinite only if the private target law is different from the draft law. The text has no such condition, and it does not say what the reference is |
| S5 | Spec, 27–28 | minor | "sees the accept bits and not the tokens" is too strong for real systems (token lengths are a known second side channel). "The bit alone" is a statement for one token |
| S6 | Spec, 139–140 | minor | The numerical statement for two and three tokens is weaker than what is true or seen |
| S7 | Spec, 138 | minor | `0.7706` has a closed form and explicit laws. Say so, because then the sentence is not only numerical |
| M1 | Merged, 22 | minor | "The noise of the other hospitals helps only in the last local step" has no "worst case" |
| M2 | Merged, 1231–1232 | minor | The docstring of `clockRec` describes the behaviour without the condition "for fixed noises and all large `r`". For small `r` it is false |
| M3 | Merged, 115–116 | minor | "No pair of finite data sets reaches it" is right, but the reason does not cover the limit of very small test levels |
| M4 | Merged, 110–112 | minor | The text leaves open if a smooth steady loss has the same value. The same proof gives it |
| M5 | Merged, 138–140 | minor | arXiv 1812.03224 divides by the number of honest parties, not by the number of clients |

## 1. Exact replacement text

**S1.** Lines 119–124, from "Let `L = e^ε`" to "gives the bound `W(ε)`.":

> *View B, upper bound for `0 ≤ ε < ε₀`.* Let `L = e^ε`, let `G` be the accepted part of the divergence, `g = c G / (E - L)`, `d = a + Z' - Z`, and `b(l) = ∑ ((p - q)₊ - l (p' - q)₊)₊`. The divergence is
> at most `G + a + b(l) - a b(l) / Z` for each `l ≥ 0` with `l Z' ≤ L Z`. The ratio bounds of the tokens and a sum over the tokens give: `a ≤ t`, `g ≤ d`, `a + E g ≤ c (1 - Z)`; `b(l) + d ≤ t` for `l ≥ 1`;
> `(l - 1) (a + b(l) + E g - c (1 - Z)) ≤ (E - l) (t - b(l) - d)` for `1 ≤ l ≤ E`; and `b(l) ≤ l b(1) + (1 - l) Z` for `0 ≤ l ≤ 1`. There are three cases.
> (i) `Z' ≥ Z`, with `l = Z / Z' ≤ 1` and the last condition, and (ii) `(L / E) Z ≤ Z' ≤ Z`, with `l = L Z / Z'`: a combination of the conditions with nonnegative multipliers gives the bound `W(ε)`.

In case (iii) add "for fixed `a`, `b`, `g`, `Z`" after "the bound and `W` are affine in `L`".

**S2.** Add after line 57 (before "*View A.*"):

> The exact values of view A and of the repair need at least two tokens in the vocabulary. Those of view B need at least four tokens, and three for `ε = 0`. The upper bounds hold for each finite vocabulary.

**S3.** Lines 155–156:

> * The acceptance test `min(1, β p / q)` with its residual law is the rule of k-Seq for one draft with `ρ = 1 / β` (arXiv 2310.15141; Algorithm 2 prints the range `1 ≤ ρ ≤ k` for `k` drafts, and Theorem 1 permits each `ρ ≥ ρ*`,
>   with `ρ* = 1` for one draft). There it is a tool for speed with several drafts.

**S4.** Lines 151–153:

> Proposition 3.2: for a public draft and a private target law that is different from the draft law, the joint view of draft and answer has an infinite Rényi divergence from the reference (the run with the target law equal to the draft law),
> and an additive bound with total variation distances stays valid.

**S5.** Lines 27–28:

> An observer of encrypted packets can see the accept bits without the text (the length of the tokens can be one more side channel; it is not in this file). For one token, the bit alone has the same worst-case value as view A (`isGreatest_acceptBit`).

**S6.** Lines 139–140:

> * For fewer than four tokens, `max(V, W(ε))` is an upper bound in view B. For two tokens view B is view A, because the rejected draft is always the other token; so the value is `tanh (ε₀ / 2)` for each `ε ≥ 0` (not in Lean).
>   Numerical: for three tokens the largest value is `max(tanh (ε₀ / 2), W(ε))`.

**S7.** Line 138, second sentence:

> Not in Lean: for `T = 2` and `ε = ε₀`, use the three-token example for the first token. Then use the four-token example after an accepted draft 1, and the three-token example after an accepted draft 2. The value is
> `(V + E - 1 / E) / (E + 1)`. For `ε₀ = 1` this is `0.7706`, and `1 - (1 - V)² = 0.7647`. A numerical search found no larger value.

**M1.** Line 22: "In the worst case the noise of the other hospitals helps only in the last local step."

**M2.** Lines 1231–1232: "For fixed noises and all large `r`, `r` such records push the state by `r e` in each step before the last one, and in the last step they copy the state relative to the public point `(T - 1) r e` (`localModel_clock`,
`clockData_eventually`)."

**M3.** Line 115, after "cannot leave the released sum completely": add "; and in the limit of the test level `0` the parameter of a finite pair is at most the printed value `√(T/N)/σ`, because all `N T` noises count there".

**M4.** Lines 111–112, in place of "A version with a smooth loss …":

> A smooth transition in the zone `(T - 7/4) r < ⟪e, x⟫ < (T - 5/4) r` gives a smooth loss that is the same in all steps. For fixed noises and all large `r` no state before a step is in this zone, so the same proof gives the same least valid parameter
> (a written argument, not in Lean).

**M5.** Line 138: "… by the number of clients (in 1812.03224: by the number of honest parties)".

Optional: `DPLean.lean`, line 350–351, says only "what the accept bits … show". The file now also has the exact curve for a visible rejected draft.

## 2. `MergedLocalModels.lean`: the new statements

**Meaning, read before the old reports.**
- `GradRecord.Steady`: `∀ t, grad t = grad 0`. This is "the field does not depend on the step". Right.
- `clockRec`, `clockData`: the field is a function of `x` only. `clockData_steady` proves it for all records of all hospitals and both data sets. The parameter `r` is in the data, not in the mechanism. Right.
- `clockData_not_gdp`: for each `μ₀ < exactParam` and all large `r`, both orders (`b` and `!b`) fail. Hypotheses `0 < T`, `0 < σ`, `‖e‖ = 1`. No upper condition is hidden. `N ≥ 1` follows from `i₀ : Fin N`.
- `clockData_eventually`: for each fixed noise. The constant `n r e` is the same for `b = true` and `b = false`, so it is public. `gain_limit` subtracts it with a measurable map. Right.
- `mergedSum_steady_iff`: the class is "all pairs of adjacent finite data sets with steady fields". It has pairs for each `N, T` (so it is not vacuous), and `Nontrivial E` gives the unit vector. The quantifier is right: a number that is valid for all pairs.
- `steadyCopy_two`: equality of the two local models of one hospital, for each noise and each `κ`, `r`. It is not a lower bound by itself. The docstring says only "the same local model". Right.
- The jump: at the switch the field goes from `-e` to `κ/2 e` (plus a part orthogonal to `e`). So it jumps for each `N, T ≥ 1`, also for `N = 1`. Right.
- Compiled examples in my folder: `N = 3`, `T = 3`, `σ = 1` on the real line gives `√(7/3)`; hospital `i₀` has `r + 1` records; the field has the values `-1` and `1/2` on the two sides of the switch; the convex data are steady too (as the table at line 99 says).

**Simulation of all hospitals** (`clock.py`, one dimension, `σ = 1`). *Path by path:* share of the noise outcomes for which the release is not `(T - 1) r e` plus the limit read-out (2000 noises, both data sets):

| `N, T` | `r = 3` | `r = 10` | `r = 30` | `r = 1000` |
|---|---|---|---|---|
| 2, 1 | 0 | 0 | 0 | 0 |
| 2, 2 | 0.048 | 0 | 0 | 0 |
| 3, 3 | 0.481 | 0.007 | 0 | 0 |
| 2, 4 | 0.512 | 0.008 | 0 | 0 |
| 10, 4 | 0.911 | 0.694 | 0.244 | 0 |

*Least GDP parameter of the pair of clock data sets*, from the densities on a grid (both orders, all likelihood-ratio tests with errors between `10⁻⁵` and `1 - 10⁻⁵`):

| `N, T` | printed | `r = 1` | 2 | 4 | 8 | 16 | 32 | 64 | `exactParam` |
|---|---|---|---|---|---|---|---|---|---|
| 2, 1 | 0.7071 | 0.7071 | 0.7071 | 0.7071 | 0.7071 | 0.7071 | 0.7071 | 0.7071 | 0.7071 |
| 4, 1 | 0.5000 | 0.5000 | 0.5000 | 0.5000 | 0.5000 | 0.5000 | 0.5000 | 0.5000 | 0.5000 |
| 2, 2 | 1.0000 | 1.1639 | 1.2135 | 1.2246 | 1.2247 | 1.2247 | 1.2247 | 1.2247 | 1.2247 |
| 4, 2 | 0.7071 | 0.9046 | 1.0081 | 1.0992 | 1.1180 | 1.1180 | 1.1180 | 1.1180 | 1.1180 |
| 2, 3 | 1.2247 | 1.4598 | 1.4100 | 1.3726 | 1.5772 | 1.5811 | 1.5811 | 1.5811 | 1.5811 |
| 3, 3 | 1.0000 | 1.2984 | 1.3148 | 1.2381 | 1.5242 | 1.5275 | 1.5275 | 1.5275 | 1.5275 |
| 2, 4 | 1.4142 | 1.7082 | 1.7694 | 1.4320 | 1.7069 | 1.8708 | 1.8708 | 1.8708 | 1.8708 |
| 4, 4 | 1.0000 | 1.4147 | 1.5208 | 1.4090 | 1.6852 | 1.8027 | 1.8028 | 1.8028 | 1.8028 |

No value is above `exactParam`, also when the clock fails (small `r`). The value goes to `exactParam`. For `N, T ≥ 2` it is above the printed value for each `r` in the table.

**M3, details.** The least valid parameter of a pair is a supremum over the test levels. The argument in the text (and the short proof in the report e6) excludes equality at one level. It does not exclude a supremum that is reached only in the limit of
level `0`. I computed the parameter `m(α)` for finite data with small `r` down to `α = 10⁻¹²⁰` (`tail.py`). It goes to a value of at most the printed one: `1.000` for `N = T = 2`, `1.000` for `N = T = 3`, `0.817` for `N = 3`, `T = 2`. Reason (by hand): far in the tail
the most probable way to a large sum uses all `N T` noises equally, and the added record moves the sum by at most `T`; this gives `T/(σ √(N T)) = √(T/N)/σ`. This is smaller than `exactParam`, so the sentence of the file is right.

**Numbers.** `δ(1)` for the ten hospitals, new computation: `1.0173·10⁻⁵`, `5.0521·10⁻⁴`, `2.3856·10⁻²`. The docstring is right.

## 3. `SpeculativeDecoding.lean`: the new statements

**Meaning.**
- The divergence is `∑ (P - e^ε P')₊` with `P` for `p` and `P'` for `p'`. The class is symmetric in `p, p'`, so both directions are covered.
- `isGreatest_draftView_all`: `4 ≤ card`, `ε₀ ≥ 0`, each `ε ≥ 0`. For `ε ≥ ε₀` the second term is at most `tanh (ε₀/2) ≤ V`, so the maximum is `V`. For `ε₀ = 0` the value is `0`. No junk value. The set contains only laws, one `q` for both data sets.
- `draftView_le_max`: `0 ≤ ε ≤ ε₀`, each finite vocabulary. `exists_draftView_ge_three`: the laws are chosen before `ε`, so one triple works for each real `ε`. The three laws in the docstring have the sum `1` and exact ratios `e^(±ε₀)`.
- `draftCost_le_iff`: "`V ≤ W(ε)` if and only if `e^(ε - ε₀) ≤ (1 + 2r)/(1 + r)²`". The direction is right. The form with `log` in the file docstring is equivalent (compiled example in my folder). `ε* ≥ 0` follows from `isGreatest_draftView_zero`.
- `isGreatest_draftView_zero`: `finHockeyStick 1` of two laws is the total variation distance. Three tokens are sufficient. With two tokens the value is `tanh (ε₀/2)`, so three are necessary for `ε₀ > 0`.
- `isGreatest_acceptBit`: the law of the bit is the image of view A. For `q = p'` a rejection has the mass `∑ (p - p')₊` against `0`. Right.
- `isGreatest_draftView_adaptive_plain`: after each history both data sets use the same kind of step (a pair from the union). `T ε₀ ≤ ε` is in the statement. It is a value for a free choice of the steps, not for a given block length. The docstring says this.
- `private_draft_reveals`: `p = (1, 0)`, `q = (1, 0)`, `q' = (0, 1)`; acceptance `1` against `0`, the same `p`. Right.
- `repair_accept_le_damped`: `β ∑ min(p, q) ≤ ∑ min(β p, q)`. That the right side is the acceptance probability of the damped rule is not a named theorem; I compiled it in three lines (optional addition).

**Search for a larger value.** `pattern_search.py`: for each order pattern of `(p, q)` and `(p', q)` the masses are smooth, so I run sequential linear programs in the polytope of the pattern (all patterns up to a permutation of the tokens, 30 random starts each). A
second program without patterns (`slp_search.py`, 500 random starts, 2 to 6 tokens) is weaker: it often stops below the value. Its largest excess is `2·10⁻⁸`, which is below the tolerance `10⁻⁷` of its solver.

| `ε₀` | `ε` in the search | best value, 4, 5, 6 tokens | `max(V, W(ε))` |
|---|---|---|---|
| 0.3 | 0; 0.06; 0.15 | 0.259182; 0.239687; 0.208162 | the same |
| 0.3 | 0.1792 (`ε*`); 0.24; 0.3; 0.45; 0.6 | 0.197316 | the same |
| 1 | 0; 0.2; 0.5 | 0.632121; 0.610215; 0.567937 | the same |
| 1 | 0.7816 (`ε*`); 0.8; 0.89; 1; 1.5; 2 | 0.514877 | the same |
| 3 | 0; 0.6; 1.5; 2.4 | 0.950213; 0.948272; 0.941992; 0.926546 | the same |
| 3 | 2.7207 (`ε*`); 2.86; 3; 4.5; 6 | 0.916704 | the same |

All 135 cases are complete (2 to 6 tokens, three values of `ε₀`, nine values of `ε`). The largest excess is `2·10⁻¹⁶`. For 4, 5 and 6 tokens the search reaches the value up to `10⁻¹³` in all 81 cases.
Three tokens: the best value is `max(tanh (ε₀/2), W(ε))` in all 27 cases. Two tokens: `tanh (ε₀/2)` in all 27 cases (S6).

**Numbers.** `ε* = 0.0428, 0.7816, 1.7358` for `ε₀ = 0.1, 1, 2`; `W(ε*) = V` up to `10⁻¹⁶`. The complete table, `0.5975`, `0.5318`, `0.4010`, `0.5481`, `0.1909`, `0.3727` are right.

**`0.7706`.** Two independent computations. (1) Explicit laws (three-token example first, then a choice that depends on the first token), with the law of the complete transcript: `0.7705922`. (2) A search over the first pair, with the exact one-token formula for the second token:
`0.7705922` with 3, 4 and 5 tokens. `1 - (1 - V)² = 0.7646552`. For `ε = 1.5` and `ε = 2` the search gives `0.7646552`. So `ε ≥ ε₀` is not sufficient (right), and `ε ≥ T ε₀` is probably not necessary (numerical). The file does not claim that it is necessary.

**The proof sketch.** `ineq.py`: 60000 random and structured pairs with 2 to 6 tokens, both orders, and 24000 points near the two optimal examples.

| Inequality | Largest violation |
|---|---|
| `a ≤ t`; `g ≤ d`; `a + E g ≤ c (1 - Z)` | none; `2·10⁻¹³`; `2·10⁻¹⁴` (rounding) |
| `b + d ≤ t` and the mixed one, `1 ≤ l ≤ E` | none; `3·10⁻¹²` (rounding) |
| divergence `≤ G + a + b - a b / Z`; the bounds in cases (i), (ii), (iii) | `6·10⁻¹⁶`; none |
| for `ε ≥ ε₀`: steps (1) to (5) | `8·10⁻¹⁵` (rounding) |
| `b(Z/Z') + d ≤ t` in case (i), not claimed | **`0.05`** |

The last line is the reason for S1. The conditions in the text say nothing about `b(l)` for `l < 1`. With these conditions only, the numbers `ε₀ = 1`, `a = g = 0`, `Z = 0.9`, `Z' = 0.901`, `b(l) = 0` for `l ≥ 1` and `b(Z/Z') = 0.9` are permitted, and the bound of case (i) is
`0.9 > W(ε)`. The condition `b(l) ≤ l b(1) + (1 - l) Z` (in Lean: `hb1` in `draftView_le_max`) excludes them.

## 4. The papers (HTML pages, raw text of the page)

- **2407.19286v2** (24 March 2025). Theorem 4.6, Example 4.3, Lemmas 4.4 and 4.5, Algorithm 2 (gradient at `θ_{s-1}` of the client, Poisson sampling, sum without divisor), footnote 6 ("state after the previous step" is in the proof itself), add/remove relation in the experiments, Skellam noise,
  footnote 2 with the remark of Malekzadeh et al.: all as in the file. `√(S/N)/σ` is the Gaussian parameter of `S` steps with the variance `N σ²`. The file names its reading before the verdict. Fair.
- **2101.11693**, Section 2, "Single vs. Multiple Local Updates": the input of a local step is the output of the previous local step, so the sequential property "may be violated". No lower bound and no exact value. As in the file.
- **2604.20985v3** (18 December 2026): Section 6.2, the bound `2 ∑ λᵢ ηᵢ Cᵢ` for arbitrary hidden states (Appendix C.6), replacement of one record, per-example clipping in Section 2 and per-sample clipping in Appendix D.2. As in the file.
- **1812.03224** (Algorithm 4), **2003.13761** (Theorem 1, Section V), **2111.09278** (Theorem 4.1): as in the file, except M5.
- **2211.17192v2** (Section 2.3, Algorithm 1, Appendix A.5) and **2302.01318v1** (Algorithm 2, Theorem 1, letters exchanged): the same rule. As in the file.
- **2610.38126v1** (28 October 2026): Propositions 3.1 and 3.2 as in the file, except S4. The paper says "instead of a neighbouring-context differential privacy guarantee".
- **2310.15141**: Algorithm 2 and Theorem 1, except S3. **2411.01076**: packet sizes, attacks, padding; the words "differential priv…" do not occur. It cites an attack on token lengths (S5). **2410.17175**, **2612.26615**, **2401.10774**: as in the file.
- Three short web searches (accept bits with differential privacy; hidden local states with secure aggregation): no earlier source of the exact values. "NOT FOUND" is right.

## 5. The points of the first audits

- **e6, P1 to P12: solved.** P3 is now a theorem for all `T` (`mergedSum_steady_iff`). P12 is in `LocalStepsAggregation.lean`, line 180.
- **e5, P1 to P11: solved.** P4 is now a theorem (`isGreatest_draftView_all`). P3 and P8 also have theorems. P9 has the small rest S3.
- No path, scratch name, "novel", "first" or "wrong" in the two files.

## 6. Compile and axioms

Each file alone: no output (11 s and 22 s). No `sorry`, `axiom`, `native_decide`, `admit`. Copies with `#print axioms` (`Merged.lean`, `Spec.lean`): the new theorems, and the main old ones, use only `propext`, `Classical.choice`, `Quot.sound`. `GradRecord.Steady` uses no axiom.

## 7. What I did not check

- The proofs line by line. I read all statements, all definitions, and the lemmas behind the proof sketch.
- The weights (`weightParam`), the repair bound for view B, and `AdaptiveTruncation.lean` beyond its definitions and main statements: these were in the first audits and did not change.
- The simulation of the clock data is in one dimension. Higher dimensions are only in Lean.
- 2405.14457, 2407.06496 and 1311.0776: not opened again. Published versions and code of the papers: not opened. No PDF.
- M3, M4 and the case of two tokens in S6 are written arguments, not in Lean. The three-token value in S6 is numerical.
