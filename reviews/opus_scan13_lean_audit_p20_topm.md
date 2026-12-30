# Independent audit of a Lean file, round 13, part p20_topm (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
| --- | --- | --- |
| `DPLean/Sampling/FixedBatchGroupPure.lean` | **PASS WITH TEXT FIXES** | No statement problem. Two moderate text problems (T1, T5), five minor ones (T2, T3, T4, T6, T7). |

Order of work: I read the Lean file, then the brief, the referee report and the prover's report, then I wrote my programs. So I knew the referee's numbers before I computed mine.

## 1. Compile and axioms

- The single-file check prints nothing (45 seconds). No `sorry`, `axiom`, `native_decide`, `admit` or `set_option`.
- `#print axioms` for 14 public theorems (all main theorems and the corollaries): only `propext`, `Classical.choice`, `Quot.sound`.

## 2. Definitions

- `batchSum b P`: the sum over all subsets of `U` with exactly `b` elements. `groupMean`: the hypergeometric mean; `groupMean_eq` proves that it is the batch average of `R(|B ∩ A|)`.
- Subtraction: `b - j` is used only for `j ≤ b`, and `N - k` only for `A ⊆ U`. Both are safe. The division by `choose N b` is safe for `b ≤ N`, which each bound assumes.
- `Admissible A b R P Q`: for batches of size `b` only, `P, Q ≥ 0`, `P(B) ≤ R(|B∩A|) Q(B)`, and a swap of a shared row for an absent patient row does not increase `Q`. Batches of other sizes are not restricted and do not enter `batchSum`.
  It is a correct sufficient hypothesis. It is NOT automatic for the mixture of a real mechanism.
- `GroupBound`: `P(B) ≤ R(|B∩A|) Q(C)` when `C∩A ⊆ B∩A` and `B\A ⊆ C\A`. For `|B| = |C| = b` the two batches then differ in exactly `|B∩A|` places. So it follows from the usual group ratio "j replaced rows cost at most R(j)". This is the natural hypothesis. `Admissible` implies it.
- `setProb z v S`: the standard Gaussian product measure of the event that each score in `S` is strictly larger than each score outside `S`. This is the law of the noisy top-m set, up to ties, which have measure zero. The file does not prove the total mass 1 and says so. Numerically the sum over all sets of size `m` is 1 (three cases, error below 1e-12).
- `transcriptMass`: `reuse = true` is the batch average of the product over rounds, `reuse = false` the product of batch averages. Both are right: the released prefix is fixed, and the noise is fresh in each round.
- `setLogLosses`: log-ratios for ALL pairs of rules with entries in `[0,1]` that agree outside `A` at every history, and ALL sequences of outputs of size `m`. Both directions of the replacement are inside (Lean `example`). With `fixed = true` both rules are constant; this is a subset of the adaptive case (Lean `example`).
- `gumbelSetH`: the sum of the successive-sampling law over ordered tuples with values in `S`. I proved in Lean that it is the total mass of the tuples whose image is `S`. That this law is the law of Gumbel top-m is not in Lean (the text says so); quadrature with real Gumbel noise agrees (section 4).
- Pure log-loss is the right notion here. The noise is unbounded, but the output space is finite and the score sums are in `[0,b]`. So each set has a probability with a positive lower bound.

## 3. Main theorems

`N = |U|`, `k = |A|`, `J` hypergeometric `(N,k,b)`, `H(d)` = `setH S d`, `R(j) = H((2j-b)/z)/H(-b/z)`.

| Theorem | Plain statement with all hypotheses | Can it be vacuous? |
| --- | --- | --- |
| `sum_le_groupMean_of_groupBound` | `b ≤ N`, `R ≥ 0` nondecreasing, `GroupBound`: `ΣP ≤ E[R(J)] ΣQ`. No sign condition on `P, Q` is needed. | No. Used by the top-m instance. |
| `sum_le_groupMean` | The same with `Admissible` in place of `GroupBound`. | No. Instantiated at `N=4, k=2, b=2, R(j)=j+1`; the mean is 2. |
| `sum_le_groupMean_pow` | `b ≤ N`, `R ≥ 0` nondecreasing, any `T`, `Admissible` with `R^T`: the bound with `E[R(J)^T]`. It is the previous theorem for `R^T`. | No. |
| `groupMean_isGreatest` | `b ≤ N`, `R ≥ 0` nondecreasing: `E[R(J)]` is the maximum of `ΣP/ΣQ` over admissible pairs with `ΣQ > 0`. | No. Attained by `P = R(J), Q = 1`. The pairs are abstract; they need not come from a normalized mechanism. |
| `groupMean_pow_lt` | `b ≤ N`, `R ≥ 0` strictly increasing, `T ≥ 2`, two batches with different counts: `E[R(J)]^T < E[R(J)^T]`. | No. |
| `setProb_supermodular` | `z > 0`, any `S`, any real `v, w`: `P(v)P(w) ≤ P(v∧w)P(v∨w)`. | No. |
| `setProb_ratio_le` | `z > 0`, `j ≤ b`, `w ∈ [0,b-j]^K`: `P(w + j·1_S)/P(w + j·1_{S^c}) ≤ R(j)`. | No. It is a bound in the statement, and it is attained at `w = (b-j)·1_{S^c}` (Lean `example`). |
| `setLogLosses_isGreatest` | `b ≤ N`, `z > 0`, `1 ≤ |S| < K`, any `A`, any `T`, both flags: the greatest log-loss is `T log E[R(J)]` (fresh) or `log E[R(J)^T]` (reused). | No. Instantiated at `N=5, k=2, b=3, K=4, m=2, z=2, T=3`, all four flag pairs. |
| `fresh_lt_reused` | `0 < k < N`, `0 < b < N`, `z > 0`, `1 ≤ |S| < K`, `T ≥ 2`: the fresh value is strictly smaller. | No. Instantiated at the same parameters, `T=2`. |
| `gumbelSetH_eq` | Any `S`, any real `d`: `H(d) = ∏_{h=1}^m h/(h+(K-m)e^{-d})`. | No. Checked in Lean at `K=3, m=2`. |

Edge cases: `T = 0`, `b = 0` and `A = ∅` are allowed. For `A = ∅` I derived in Lean that the greatest loss is 0, as it must be. No hypothesis is equivalent to a conclusion.

**Against the brief.** All three targets are complete. The file proves MORE: the `GroupBound` lemma, general `m`, adaptive tables, real scores in `[0,1]`. The proof of the ratio uses a four functions inequality and not the cut-off argument of the plan. The Gumbel part is only the closed form. The docstring omits the log-concavity remark that the brief asks for (T5).

## 4. Numbers (own programs)

Two formulas for `H`: condition on the smallest score inside `S` (25-digit quadrature) and on the largest score outside `S` (adaptive quadrature). They agree to at least 12 digits.

| (N,k,b,K,m,z,T) | fresh exact / simple | reused exact / simple |
| --- | --- | --- |
| (200,5,10,6,2,10,3) | 0.5324836 / 0.5432924 | 0.8921551 / 0.9627771 |
| (60,4,6,5,2,3,4) | 6.7436465 / 8.6002227 | 14.6547793 / 24.3022196 |
| (30,7,5,7,3,2,2) | 17.9560733 / 45.7730072 | 20.6369837 / 57.8660118 |

"Simple" is `kT log(1+(b/N)(R(1)-1))` and `k log(1+(b/N)(R(1)^T-1))`. The four numbers of the docstring are correct. `R(0..5)` for the first row: 1, 1.737668, 2.902052, 4.662498, 7.213450, 10.758401.

- Gaussian set ratio at two other parameter sets: `(K,m,b,z,j) = (5,2,6,3,3)` gives 157.35489, `(7,3,5,2,2)` gives 6060.4802. Monte Carlo of the literal K-dimensional event (4 million draws): 158.2 (relative error 2 %) and 5814 (relative error 45 %, so weak evidence).
- Ratio bound: random and optimised real `w` for three parameter sets: largest ratio divided by `R(j)` is 1.0000000000. Supermodularity, 900 random pairs: no violation.
- All binary tables, one round and two rounds with a repeated table (largest value, not logarithm): `(N,k,b,K,m,z) = (4,2,2,3,1,1)`: 16.0563168 and 374.185171; `(4,2,2,3,2,1)`: the same; `(5,2,3,3,2,0.8)`: 708.65686 and 1139530.2385. Each agrees with the formula. 400,000 random pairs of rounds with different tables: nothing larger.
- `GroupBound` lemma: 6,000 random instances with the largest possible `P`: `ΣP/(E[R]ΣQ)` is at most 1.
- Gumbel: closed form, quadrature with real Gumbel noise and successive sampling agree for `(K,m,d)` = (6,2,-1), (5,3,0.7), (4,1,2).
- Cauchy noise, `(6,2,3,3,1)`, one round: `z=0.5` enumeration 4.830479 against formula 4.464784; `z=0.2`: 12.28027 against 10.18271. The formula fails there.

## 5. Text problems

For T1 the Lean counterexample is `U = Fin 2`, `A = {0}`, `b = 1`, `R(j) = j+1`, `Q = (1,0)`, `P = (2,0)`: the sum of `P` is 2 and the bound would be 1.5.
Each old text occurs exactly once. I applied all replacements to a copy in my scratch folder; the copy compiles with no output.

### T1 (moderate, lines 23 to 28)

The bound `P(B) ≤ R(J(B)) Q(B)` alone is not sufficient (Lean counterexample, section 5). The swap condition is a real restriction: real tables need not satisfy it. The top-m instance does not use `Admissible`; it uses `GroupBound`. The docstring does not say this, so a reader can apply the wrong lemma.

Old text:
```
for an absent patient row cannot increase `Q`. For every natural `T`,
```
New text:
```
for an absent patient row cannot increase `Q`. The bound for each batch alone is not
sufficient, and `Q` of a general pair of tables need not satisfy the swap condition.
The selection theorems below use `GroupBound` instead. For every natural `T`,
```

### T2 (minor, line 54)

The flag `reuse` is not explained, but `setLogLosses_isGreatest` has it as an argument. The set also contains both directions of the replacement; the docstring does not say so.

Old text:
```
depend on the round and the released prefix. `fresh_isGreatest` gives
```
New text:
```
depend on the round and the released prefix. `reuse = true` keeps one hidden batch for
all rounds, and `reuse = false` draws a fresh batch in each round. The adjacency is
symmetric, so the set contains both directions. `fresh_isGreatest` gives
```

### T3 (minor, line 59)

No theorem states this sentence. It is a fact about the proof (the witness in `setLogLosses_isGreatest`).

Old text:
```
The same binary tables attain all the factors at once.
```
New text:
```
In the proof, one pair of constant binary tables attains the value in all these cases.
```

### T4 (minor, line 63)

The file has no ratio bound and no batch theorem for Gumbel noise. The place of the paragraph, after the batch results, can suggest one.

Old text:
```
for `h` from `1` to `m`.
```
New text:
```
for `h` from `1` to `m`. Here `d` is the score gap divided by the noise scale. The file
has no ratio bound and no batch theorem for Gumbel noise.
```

### T5 (moderate, lines 71 and 72)

The brief asks for the log-concavity hypothesis and the failure for Cauchy noise. The text has neither. Without it a reader can think that the formula holds for all noise.

Old text:
```
The independent noise representation of that law and a general extension to
log-concave noise are outside these proofs.
```
New text:
```
The independent noise representation of that law and a general extension to
log-concave noise are outside these proofs. Log-concavity matters (numerical, not in
Lean): for standard Cauchy noise and `(N,k,b,K,m,z) = (6,2,3,3,1,0.5)`, one round, some
binary tables have the ratio `4.830`, and the formula gives `4.465`.
```

### T6 (minor, lines 76 to 78)

Theorem 3.3 is for the release of a noisy vector, with the addition or removal of up to `k` records. Proposition H.7 is a Rényi bound, for substitution without replacement, and that paper credits it to arXiv 2111.15521.

Old text:
```
fixed batch Gaussian DP-SGD (arXiv 2401.10294, Theorem 3.3). A related divergence
bound for group substitution appears in arXiv 2403.04867, Proposition H.7.
```
New text:
```
fixed batch Gaussian DP-SGD with addition or removal of a group (arXiv 2401.10294,
Theorem 3.3). A Rényi bound with hypergeometric weights for group substitution appears
in arXiv 2403.04867, Proposition H.7, which credits arXiv 2111.15521.
```

### T7 (minor, lines 80 and 81)

The theorem number for the single winner is missing (Theorem 8 in v2, repeated as Theorem 12). "Block reuse also appears" hides the closest source for fresh against reused: Proposition 4.1 (one batch for a block) and Proposition C.1 (a new batch in each step), for one record. The pure bound for the one-shot top-k set with Laplace noise is not named.

Old text:
```
Theorem 9). The bounded Gaussian single winner ratio is KNOWN (arXiv 2402.06137).
Block reuse also appears in arXiv 2610.27710. This is a small exact answer.
```
New text:
```
Theorem 9). The bounded Gaussian single winner ratio is KNOWN (arXiv 2402.06137v2,
Theorem 8). A pure bound for a one-shot top-k set with Laplace noise is KNOWN
(arXiv 2105.08233, Theorem 2.1). For one record, arXiv 2610.27710 accounts for one
batch reused over a block (Proposition 4.1) and for a new batch in each step
(Proposition C.1). This is a small exact answer.
```

**Sentences that I checked and that need no change.** The table; `groupMean_eq`; the paragraph on `GroupBound` and its proof sketch (regular counting, both orders, strict convexity); the proof sketch of the ratio (two uses of the inequality and a common shift);
"Equal cardinalities give equal factors" (`setRatio_congr`); the range `1 ≤ m < K`; `oneRound`, `fresh`, `reused`; the Gumbel formula; the scope paragraph; the numbers. The text does not say that a published paper uses this mechanism or that an accounting fails, names no software product, and does not use "first" or "new" as a claim.

## 6. Prior art (own search, HTML pages)

| Source | What it has | Status |
| --- | --- | --- |
| arXiv 2401.10294v2, Theorem 3.3 and Section 3.3 | hypergeometric mixture for a group, fixed batch, Gaussian vector release, add or remove up to `k`; stated as tight | KNOWN |
| arXiv 2403.04867v3, Proposition H.7 (credited to arXiv 2111.15521) | Rényi bound with hypergeometric weights, substitution of `K` records, without replacement, any mechanism | KNOWN; not the pure mean |
| arXiv 1807.01647v2, Theorem 9 | one row, without replacement, `log(1+(m/n)(e^ε-1))`, attained by a matching example | KNOWN |
| arXiv 2402.06137v2, Theorem 8 | pure ratio of the bounded Gaussian single winner; no sets, sampling or groups | KNOWN |
| arXiv 2610.27710v3, Propositions 4.1 and C.1 | one batch for a block against a new batch in each step; one record, trade-off functions | PARTLY KNOWN (reuse against fresh) |
| arXiv 2105.08233, Theorem 2.1 | pure bound for a one-shot top-k set, Laplace noise, noise level `2k s/ε`, stated for unbounded scores | KNOWN |

- The sampling lemma: FOLLOWS EASILY. I found no source that prints this pure form.
- `R(j)` for a set of `m` winners with bounded scores and Gaussian noise: NOT FOUND. The exact transcript value: NOT FOUND.

**Depth.** The file is a small exact answer. The sampling lemma alone is a remark: joint convexity gives the easy part, and the only extra step is the ordering of the `Q` averages with a Chebyshev-type sum. It is useful as a library lemma, but people would not cite it. The part with some content is `setProb_ratio_le`, and it is a short use of a known four functions inequality.
In the main example the simple bound is within 2 % (fresh) and 8 % (reused).

## 7. Not checked

- Normalization and ties for general sets in Lean (the file says that they are not proved).
- Adaptive tables by exhaustive search: only different tables per round, sampled at random. The Lean theorem covers all of them.
- Addition or removal of rows, `(ε, δ)` values, and the referee's Laplace numbers.
- PDF-only sources, and the text of arXiv 2111.15521 (I checked only its title and the credit in arXiv 2403.04867).
