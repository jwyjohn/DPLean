# Independent audit of the Lean files, round 12, part a4 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Serious | Moderate | Minor |
|---|---|---|---|---|
| `DPLean/Sampling/PrivateSamplingRate.lean` (SHA-256 starts with `78255832216d0cd9`) | **PASS WITH TEXT FIXES** | 0 | 3 | 5 |

No theorem statement needs a change. All problems are in the text.

## 1. Problems and replacement text

**M1 (moderate), lines 90 to 91. "the ratio rule is far safer than the loader rule at a jump".** No theorem compares the two rules, and the sentence has no mark "numerical". It has two gaps.
- For `B = 1` the two rules are the same rule: `1/⌈N/1⌉ = 1/N` (checked in Lean). So the sentence is false there.
- For a rate near 1 the ratio rule is not safe either. The pattern term `B N/((N+1)² (N-B))` is about 1 per step for `N = B + 1`. My exact law of the count for `N = B` (rate 1 against `B/(B+1)`), others `e`, `x` with `-e`:
  `N = B = 200`, `T = 100`, `σ = 40`: the usual account (rate 1) gives `ε = 0.926` at `δ = 10⁻⁵`. The true value is `ε = 1.99`. The true `δ` at `0.926` is about 930 times the target. For `N = B = 1000`, `T = 25`, `σ = 20` it is `2.01`, and about 990 times.

Replace the second sentence of the bullet ("If this cannot be avoided, ... at a jump.") by:

> If this cannot be avoided, the ratio rule changes the rates much less than the loader rule at a jump, if `B` is large and `B / N` is not near 1. It still needs its own account (`dominates_ruleRun`): the
> usual account does not cover it. (For `B = 1` the two rules are equal. Numerical, not in Lean: for `N = B = 200`, `T = 100`, `σ = 40` the usual account gives `ε = 0.93` at `δ = 10⁻⁵`, and the true value is at least `1.98`.)

**M2 (moderate), lines 93 to 94. The value "about 5 times a target of `10⁻⁵`" cannot be reproduced from the text.** The value is right (I get 5.33) only for data that the text does not name: `x` has a contribution of norm 1 that is
orthogonal to the mean of the others, the rest of the others is spread over very many directions, and the direction is `D'` against `D`. The other direction gives 0.26 times the target. With the data of this file (`x` has contribution `0`)
the value is 0.003 times the target, so there is no violation. The text also does not give the `ε`. Replace from "Numerical, not in Lean, with a Gaussian approximation" to the end of the bullet by:

> Numerical, not in Lean, with a Gaussian approximation for the others: let the mean clipped gradient have the norm `0.003`, let the rest be spread over very many directions, and let `x` have a contribution of norm 1 that is
> orthogonal to this mean. For `N = 50000`, `B = 500`, `T = 100`, `σ = 1` and `ε = 0.718` the `δ` of `D'` against `D` is about 5 times the target `10⁻⁵`. If `x` has the contribution `0`, there is no violation for this norm.

**M3 (moderate), line 15. "The usual account stays valid if the rate is a public number".** This is too strong without the other three quantities. Line 37 has the correct list, but this summary is what a reader takes away. Replace by:

> * The usual account stays valid if the rate is a public number (`ruleRun_public`), and the number of steps, the noise and each divisor are also public.

The same gap is in the docstring of `ruleRun_public` (line 1327). Replace by:

> /-- **The repair: a public rate.** If the rate does not depend on the data set, the usual curve bounds both directions, for `ε ≥ 0`. The number of steps `T`, the noise `σ` and the rule `g` are the same in both runs by the type of `ruleRun`.
> A divisor is not in the model; it must also be public. -/

**m1 (minor), line 45. "For small values of `T B` this number is negative".** The size of `T B` alone does not decide. In the example of line 95 `T B = 50000`, and the bound is `-0.37`. Replace by:

> If `T B² ≤ 4 e^ε (m+1)² (B + σ²)`, this number is at most 0 and says nothing.

**m2 (minor), lines 64 to 68. Moment of the pattern against an account.** Each statement is correct and says "pattern". The text does not say that this is not an `(ε, δ)` statement for the run. Add after line 68:

>   These three statements are about the sampling pattern alone. The file has no closed `(ε, δ)` bound for the ratio rule; the valid account is the pair of `dominates_ruleRun`, which also contains the noisy value of `x`.

**m3 (minor), lines 46 to 47 and 563. The direction is missing.** `exists_batch_forall_gt` and `no_valid_account` are for `D \ {x}` against `D'`. (The other direction is also true. I proved it in the scratch folder from `loader_jump_ge`.) In line 46 replace "the divergence is larger than `d`" by:

> the divergence of `D` against `D'` is larger than `d`

**m4 (minor), line 102. Prior art.** Figure 8 of 2602.17454v1 prints the loader rule itself (`sample_rate = 1 / len(data_loader)`), but the body (Section 4.3.7) discusses only the expected batch size. The remark in 2405.20769v2 is about the rate. Replace the first sentences by:

> PARTLY KNOWN. arXiv 2602.17454v1 (Section 4.3.7, Figure 8) shows a program with the loader rule. The caption says that this rate comes from the size of the data set, which is private under add/remove. The text of the section treats the expected
> batch size (a divisor). It gives no size of the effect and does not name the jump. arXiv 2405.20769v2 (discussion) says in one remark that a rate computed from the batch size uses the private size of the data set, without a number.

**m5 (minor), line 97.** The values are those of the direction `D'` against `D` (the larger one). Add "(the larger of the two directions)" after "gives `ε = 1.35`".

## 2. Compile and axioms
The file compiles with no output. The 18 main theorems use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `admit`. No local path and no name of a scratch file in the text.

## 3. Definitions
- `ruleRun ρ σ g hg T D` is `dpsgd` with the rate `ρ D.card`, where `D.card` is the real size. The mask has one independent bit for each unit, with this rate; bits of units outside `D` have no effect. This is the model of the task. `T`, `σ`, `g` cannot depend on `D`.
- The output is all `T` noisy SUMS. There is no divisor. The table of the docstring names the divisor, the number of steps for a fixed number of epochs, and the noise as "not modelled". This is correct and complete.
- `loaderRate B N = (⌈N/B⌉)⁻¹`. Junk value `∞` for `N = 0` or `B = 0`. No theorem reaches it: `m, B > 0` in the loader theorems, and `dominates_ruleRun` assumes rates at most 1.
- `jumpGrad e x` is legal: norm at most 1, measurable (constant), the same function for `D` and `D'`. It depends on the pair (name `x`), which is allowed for a worst-case pair.
- `patternMoment` is a real sum of quotients. With `0 < q < 1` no denominator is 0.

## 4. Statements
**`loader_jump_ge`.** My derivation: `S` = sum of the coordinate along `e`. Means `T B` and `T B m/(m+1)`, so `2h = T B/(m+1)`. Variances `T B (1 - 1/m) + T σ²` and `T B m²/(m+1)² + T σ²`, both at most `v = T (B + σ²)`. Cantelli at the middle gives error at most
`v/(v+h²)` on each side, and `h²/v = T B²/(4 (m+1)² (B+σ²))`. This is the formula of the file. The argument is symmetric, and it does not use `σ > 0`.
- Exact law of the count plus noise on 1160 parameter sets (`m ≤ 5`, `B ≤ 60`, `T ≤ 5`, `σ ∈ {0, 0.5, 1, 4}`, five `ε`, both directions): no value below the bound. The bound is positive for 200 of them.
- Simulation with one bit for each record, the record `x` included, and noise in dimension 2 (`m = 1`, `B = 20`, `T = 5`, 100000 runs):

| `σ`, `ε` | bound | simulated, `D` against `D'` | simulated, `D'` against `D` |
|---|---|---|---|
| 0, 0 | 0.724 | 1.000 | 1.000 |
| 0, 1 | 0.487 | 1.000 | 1.000 |
| 1, 0 | 0.712 | 1.000 | 1.000 |
| 1, 1 | 0.465 | 1.000 | 1.000 |

Means 100.0 and 50.0; variances 4.98 and 30.2 for `σ = 1`, below `v = 105`. So the bound is true and far from tight here. The file does not say that it is tight.

**`no_valid_account`.** `acc` is any function of (rate, `σ`, `T`, `ε`), with no regularity. `E` is fixed before `acc`, so `acc` can also depend on the dimension and on the norm bound 1. The only hypothesis is that the value at one point is below 1, which every
useful account fulfils. The batch size depends on `acc`; this is the correct order of quantifiers, because `acc` does not see `B`. The reason is not trivial: a divergence is at most 1, and the witness has a legal gradient field and the stated rate.
I instantiated the theorem in Lean with the usual curve `removeCurve` itself (`m = 100`, `T = 1000`, `ε = 3`, dimension 1). The sentence in the docstring is what the theorem says. An account that also sees `B` or `N` is not excluded; the docstring does not claim it.

**Examples.** `jumpBound 100 10000 1 1000 3 = 0.9143`. `jumpBound 1 1000 1 1 1 = 0.9414`. Order-2 account `0.01478`. All agree with the text.

**Upper bound.** `dominates_rateStep_remove/add`, `dominates_rateRun`, `dominates_ruleRun` hold for each real `ε`, with a norm bound only for `x`. Rates fixed before the run, `g` a function of the released sums and the record: this agrees with the text.
**Moment.** `patternMoment_eq` is the law with `q'` against the law with `q`, as the text says. `ratio_rule_term` and `ratio_rule_epochs` are algebra; `patternMoment_ratio_rule` is the moment of the pattern of `N` records. See m2.
**Repair.** `ruleRun_public` needs `σ ≠ 0`, `ε ≥ 0`, `q ≤ 1`. See M3.

**Numerical values of the docstring, computed again** (my own FFT program):

| Quantity | Text | Mine |
|---|---|---|
| usual `ε`, `q = 1/100`, `σ = 1`, 100 steps | 0.718 | 0.7181 |
| `δ` of the example at this `ε`, exact law | ≥ 0.63 | 0.6313 and 0.6310 |
| ratio rule, `N = 500` | 1.35 / 1.00 | 1.351 / 1.000 (other direction 1.332 / 0.960) |
| ratio rule, `N = 20000` | 3.69 / 3.68 | 3.687 / 3.680 (other direction 3.374 / 3.366) |
| norm 0.003 | about 5 times | 5.33 times, see M2 |

## 5. Papers and programs (HTML pages)
- **2602.17454v1.** The caption of Figure 8 says that `sample_rate` comes from the length of the data set, private under add/remove, and calls the result a parameter instability bug. The printed code has `1 / len(data_loader)`. The body of Section 4.3.7 treats
  `expected_batch_size`. No size, no `ceil`, no jump. The line "Figure 8 says that the sampling rate is private" is right. See m4.
- **2405.20769v2.** The discussion says that an analyst can compute the rate from a desired batch size, that this uses the actual size of the data set, and that this violates the add/remove definition. No number. The file is right.
- **2605.15648v1.** The sampling ratio is fixed for both data sets (Theorems A.2 and A.3 say "fixed sampling ratio"); the divisor changes. The file is right. Issue 819 of the public repository is about the divisor only.
- **Public code.** The file has no line references and names no program, and it does not say that a program has an error. I read the public source: `sample_rate = 1 / len(data_loader)` is at lines 440 and 573 of the engine file and at line 349 of the loader file. So "a rule that public code uses" is right.
- **Search.** Two web searches for an earlier source of the jump or of the impossibility statement: nothing found.

## 6. Not checked
I did not run the public code. I did not read the three papers completely. I did not check the library theorems that the file imports, except their definitions. I did not search for the worst data for the ratio rule; the values in M1 are lower bounds from one example.
