# Independent audit of a Lean file, round 13, part p8_whitening (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/PostTraining/WhiteningPatientUnit.lean` | **PASS WITH TEXT FIXES** | No statement problem. Moderate: T1, T2. Minor: T3 to T7. |

## 1. Compile, axioms, non-vacuity
- The single-file check prints nothing. No `sorry`, `axiom`, `native_decide`, `admit`.
- `#print axioms` for 11 main theorems: only `propext`, `Classical.choice`, `Quot.sound`.
- Test file `scratch/night13/audit_p8_whitening/copy_p8.lean` (a copy of the file plus tests) compiles. It proves:
  - For 128 prompts, `P = fun a b => a = 124 ∧ b = 4`, `G = 4`, `C = 1`, dimension 2: the release is `μ`-GDP iff `(1/4) signBound 496 16 / σ ≤ μ`. A suitable pair `S, U` exists.
  - The relation `whiteAdj` has a pair (two prompts, `G = 1`).
  - For `m = r = 1` some binary reward vector has `change 0 x = 2`, which is `signBound 1 1`.

## 2. Definitions
| Definition | Meaning | Finding |
|---|---|---|
| `rewardSD` | divisor `n`, not `n-1` | population form; stated |
| `white c` | `(x_i - mean)/(sd + c)` | zero deviation: numerator is zero, so the coefficient is zero for each `c`; stated |
| `whiteDiff`, `change` | full coefficients minus recomputed coefficients; deleted block has 0 in the smaller batch | right: an absent rollout adds nothing to the sum |
| `clipThenWhiten` | sum over prompts of `(1/G)` times the rollout sum | the only divisor is the public `G`; same mean and deviation as `white 0` (proved in the file) |
| `signBound` | maximum over `Fin (m+1) × Fin (r+1)`, `s = 2k-m`, `t = 2l-r` | exactly the sums of `m` and `r` signs, so the parity is right; the set is not empty. For `m ≥ 1` both radicands are nonnegative at these points |
| `binaryBound`, `onesTarget` | `⌊(m+r)/2⌋` is the intended natural division | right |
| `allowedPair`, `whiteAdj` | `S, U` nonempty and disjoint, `P #S #U`; rewards of the larger batch in `[0,1]`; retained data equal; both orders | right. Ownership is not a field: each set `U` that `P` allows can be the patient |

**Private divisor.** A real program often divides by the number of rollouts in the batch, or takes a mean. Then the two updates have the divisors `n` and `m`, both private. The theorem does not
cover this, and the docstring says so. At my near-maximal data for `(496,16)` the change is `1.189 C` with the private divisors, against the trivial bound `2C`. It does not decrease as `1/n`.

## 3. Main theorems in plain mathematics
1. `change_le_sqrt`, `change_le_sign`: `m, r ≥ 1`, all real rewards, `c ≥ 0`. Bounds `√(n(n+m))` and `signBound m r`.
2. `sign_isLUB`, `sign_sequence`, `exists_sign_near`: `c = 0`, rewards in `[0,1]`. `signBound m r` is the supremum.
3. `exists_even_near`: `m, r` even and positive. Values above `m + √(nr) - η`.
4. `change_le_binary`, `exists_binary_eq`: `m ≥ 1`, `r ≥ 0`, `c ≥ 0`. The exact maximum for binary rewards. For `r = 0` it is 0.
5. `update_le`, `exists_update_eq`: norm of the update change `≤ (C/G) change`; equality for scores `±e`, `‖e‖ = C`.
6. `patient_gdp_iff`: `G ≥ 1`, `C, σ > 0`, `c = 0`, positive finite dimension. One noisy update is `μ`-GDP for add **and** remove, on the allowed pairs, iff `(C/G) signBound(#S G, #U G)/σ ≤ μ`
   for each allowed pair. The supremum need not be attained. "GDP implies bound" has no gap: each sequence member gives an adjacent pair with distinct means and distance `(C/G) change(x_k)`;
   the lower theorem gives `distance/σ ≤ μ`; the limit keeps `≤`. If no allowed pair exists in the index type, both sides are true for each `μ`. This is trivial, not wrong.

## 4. Numerical checks (own programs)
| Check | Result |
|---|---|
| `signBound` against all sign vectors, `m ≤ 5`, `r ≤ 4` | equal |
| `change 0` maximised over real rewards in `[0,1]`, same sizes | reaches the bound to about `1e-6`; see the note |
| Binary: all vectors, all splits, `2 ≤ n ≤ 14`, `c ∈ {0, 0.01, 0.3, 1, 5}` (455 cases) | equal to `2q/(√q+nc)` |
| `(496,16)`, `G = 4` | binary `44.542115`, real `148.255157`, maximiser `s = ∓88`, `t = ±16` |
| `n = 3` | `(2,1)`: `3.414214`; `(1,2)`: `2.828427` |
| Monotone in `m` (to 70) and in `r` (to 40) | yes |
| Even `m ≤ 70`, `r ≤ 40`: `n ≤ value ≤ √2 n` | yes. For all even sizes it follows from items 1 and 3 with `√(nr) ≥ r` |
| Inner product nonnegative; squared change `≤ r` if deletion raises the deviation (100000 samples) | yes |

**Note: my double-precision search gave values above the proved bound.** The first run gave, for example, `6.0955` against `6.0944` at `(3,2)`. I did not save those reward vectors. I repeated the search for
eight size pairs and computed each final reward vector again with 80 digits. The excess came back in double precision (for example `9.1137` against `9.0596` at `(5,2)`), but the same vector has the value
`9.0558` with 80 digits. No 80-digit value is above the bound. The cause is rounding: at these points the retained rewards have a spread of about `1e-9` to `1e-14`.
There is no contradiction with Lean. The docstring sequence has the gap `4e-8` at `(3,2)` and `2e-5` at `(496,16)` for `t = 1e-8` (80 digits).

**Attainment.** For `m = 1` the supremum is attained for each `r`: the retained block has zero coefficients and the value is the binary maximum. For `m ≥ 2` it is not attained. Hand argument: equality in the
first Cauchy-Schwarz step needs a constant sign on the retained block, and those signs give at most `n`; signs with `s = 0` or `±1` give more than `n`. The other case of the proof gives at most `√(nr) < n`.
A program confirms the two strict inequalities for `2 ≤ m ≤ 150`, `r ≤ 80`. "Does not decide attainment" is right for the Lean file, but the answer is known (T3).

## 5. Text problems
| No. | Line | Severity | Problem |
|---|---|---|---|
| T1 | 64-65 | moderate | The comparison uses one deleted prompt for centring and a patient with several prompts for whitening. Units are stated, but the reader gets no like-for-like number. |
| T2 | 61-63 | moderate | The headline needs its worst-case nature: near-constant retained rewards, free score vectors, `c = 0`. |
| T3 | 72 | minor | Attainment is known by hand. |
| T4 | 28 | minor | "The sequence converges to the bound in coefficient change" is not clear. |
| T5 | 47-48 | minor | The sketch omits `√(nr) ≤ signBound m r`, which the first case needs. |
| T6 | 14 | minor | The retained batch must be nonempty; a batch with one patient only is not covered. |
| T7 | 78-83 | minor | The earlier example gives more than `G = r = 1`; the 2403.13041 result is for one scaled record; the warning gives no number. |

Exact replacements:

- **T1.** Old: `deleting one prompt from `N ≥ 2` prompts. Here `N` counts prompts and `n` counts rollouts.`
  New: `deleting one prompt from `N ≥ 2` prompts. Here `N` counts prompts and `n` counts rollouts. Numerical only: for a patient with 4 of 128 prompts, `G = 4` and rewards in `[0,1]`, centring alone changes the update by at most `7.75 C`, against the supremum `148.2552 C` with whitening.`
- **T2.** Old: `With `G ≥ 1` and a vector of norm `C`, the supremum lies between `n C/G` and `√2 n C/G`.`
  New: `With `G ≥ 1` and a vector of norm `C`, the supremum lies between `n C/G` and `√2 n C/G`. This is a worst case: the score vectors are free, and the approaching rewards are almost constant on the retained block. A positive stabiliser can make the change much smaller for such rewards.`
- **T3.** Old: `Not in Lean. This file does not decide attainment for real rewards, give a sharp real`
  New: `Not in Lean. By hand, the supremum for real rewards is attained for `m = 1` and is not attained for `m ≥ 2`. This file does not prove that, give a sharp real`
- **T4.** Old: `The sequence in `sign_sequence` converges to the bound in coefficient change.`
  New: `Along the reward sequence of `sign_sequence`, `change 0` converges to this bound.`
- **T5.** Old: `deviation, the squared change sums to at most `r`. Otherwise,`
  New: `deviation, the squares of the changes sum to at most `r`, so the change is at most `√(nr) ≤ signBound m r`. Otherwise,`
- **T6.** Old: `| Adjacency | Add or remove all prompts of one patient, with all their rollouts |`
  New: `| Adjacency | Add or remove all prompts of one patient, with all their rollouts; at least one prompt remains |`
- **T7.** Old: `includes the case `G = r = 1`. Proposition 6 of arXiv 2403.13041v4 bounds standard scaling for a single replacement using a minimum deviation.`
  New: `attains the binary maximum for one deleted prompt (`r = G`, `c = 0`). Proposition 6 of arXiv 2403.13041v4 bounds the change of one scaled record after a single replacement, using a minimum deviation.`
  Old: `warns about whitening across prompts.` New: `warns about whitening across prompts, without a number.`

The other sentences agree with the theorems or are marked as numerical or not in Lean. The file does not say that a named program or paper is wrong.

## 6. Sources (HTML pages, read through a page-reading tool)
- arXiv 2403.13041v4, Proposition 6: `Δ₂ = 2/(σ_min³ n) + 2/(n σ_min)` for points in the unit ball; the count of changed points is `n`. The proof uses a mean sensitivity of `2/n`, so replacement with fixed `n`. I infer
  this; the proposition does not state the relation. No result for add/remove or groups was found.
- arXiv 2610.07212v1, Section III-D: advantages from the group of one prompt; whitening across prompts "would break it", where "it" is the isolation of records. No number. The docstring is right.

## 7. Brief against file
All five target items are proved, with the full sign maximum. More than the brief: the GDP characterisation for a family of size pairs. Not proved: monotonicity and non-attainment; the brief marks the first as numerical.

## 8. Prior art
Searches: the four topics of the task and three variants. I also looked at arXiv 2310.16960v2, 2603.03054v1 and 2501.19080v1 (private policy optimisation): in the parts read, no analysis of normalised advantages.
- That batch statistics break per-record sensitivity: **KNOWN**.
- One prompt, order `√n`: **PARTLY KNOWN** (`RewardBaselines`).
- Binary formula: formula **NOT FOUND**, but it **FOLLOWS EASILY**. A remark.
- Real supremum and the GDP characterisation: **NOT FOUND**. A small exact answer. The useful message is the order `n C/G`; people in the field would cite the message more than the formula.

## 9. Not checked
Zenodo and GitHub searches (the docstring names them). The code of named training libraries. The library lemma `gaussian_mechanism_gdp_lower` beyond its statement. The last parts of some HTML pages.
My record of the statements was made before I read the brief and the referee report, but the task text already named the main claims.
