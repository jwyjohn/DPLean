# Independent audit of a Lean file, round 13, part p26_fixedaudit (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Auditing/FixedCountAudit.lean` | **PASS WITH TEXT FIXES** | no serious problem; 2 moderate (P1 prior art, P2 adjacency relation); 4 minor (P3 to P6). All are text of the module docstring |

The theorems are correct in meaning and not vacuous. The two main theorems together give a maximum.

## 1. Compilation

- The single-file check prints nothing (exit 0). No `sorry`, `axiom`, `native_decide`, `admit`.
- `#print axioms` for the five main theorems: `propext`, `Classical.choice`, `Quot.sound` only.
- The file with all replacements of section 7 also compiles with no output (`Fixed.lean` in the scratch folder).

## 2. Definitions

- **`ExchangeDP h ε δ M`**: for every set `S` with `|S| = h`, every `i ∈ S`, every `l ∉ S` and every measurable `A`, `M_S(A) ≤ e^ε M_{S-i+l}(A) + δ`. One inequality is written, but `S-i+l` also has size `h`, and the exchange of `l` with `i` gives `S` again. So both directions hold (proved as a Lean `example`). It says nothing about sets of another size.
- **Relation to add/remove.** Add/remove `(ε, δ)` on all subsets gives `ExchangeDP h (2ε) ((1+e^ε)δ)` for every `h` (proved as a Lean `example`; it is not in the file). The file uses the correct pair, but only inside a numerical paragraph (P2).
- **`splitPower h M G V`**: `C(n,h)⁻¹ Σ_{|S|=h} M_S{ V(|G|) ≤ |S ∩ G| }`. This is the success probability for a uniform `S`. If fewer than `v` patients are named, the overlap is below `v`, and the run counts as a failure.
- **`overlapTail`** is `B = Σ_{j=v}^{r} P(j)`, `P(j) ∝ C(h,j) C(n-h,r-j) e^{εj}`: the tail of Fisher's noncentral hypergeometric law. **`downCount`** is `α(j) = j(n-h-(r-j))`. **`cutCost`** is `K = B(1-B)/(α(v)P(v))`.
- **`splitBound`** is `min(1, B + δ h(n-h) K)`. This is the referee's formula.
- **`InteriorCut`**: `max(0, h+r-n) < v ≤ min(h,r)`. With `h, r ≤ n` it forces `1 ≤ h < n` and `1 ≤ r < n`, and `α(v)P(v) > 0`, so there is no division by zero. At the excluded thresholds the natural subtraction and `x/0 = 0` still give correct values: the formula is `1` for `v ≤ h+r-n` and `0` for `v > min(h,r)` (both proved as Lean `example`s). The docstring does not mention these cases (P3).

## 3. Main theorems

**`fixedCount_upper`.** Let `h, r ≤ n` and `InteriorCut`. Let each `M_S` with `|S| = h` be a probability measure on any measurable space, with `ExchangeDP h ε δ`. Let `G` have measurable fibres and `|G| ≤ r` almost surely under each such `M_S`. Then `splitPower ≤ splitBound`. `ε` and `δ` are any real numbers. For `δ < 0` the hypothesis cannot hold (take `A = ∅`), so the statement is empty there; this does no harm.

**`fixedCount_attained`.** For the same counts, `ε ≥ 0`, `δ ≥ 0`, there is a channel to `Finset ι` (all sets measurable) with the same `ExchangeDP h ε δ`, with exactly `r` names almost surely, and `splitPower = splitBound`. The channel depends on `v`; the docstring says so.

**Together.** I proved in Lean that `splitBound` is `IsGreatest` for the set of all success probabilities over all channels to `Finset ι` and all auditors with at most `r` names (same `ε`, `δ`, `splitPower`). For `n=4, h=2, r=v=1, ε = log 2, δ = 1/20` the maximum is `7/10` (Lean `example`). So the hypotheses can hold and the word "maximum" is justified.

**`fixedCount_variable`.** `R` is a nonempty set of sizes `≤ n`, `V` is fixed, `|G| ∈ R` almost surely, `0 ≤ h ≤ n`. Then `splitPower ≤ max_R B(k) + δ h(n-h) max_R K(k)`. All thresholds are allowed, also trivial ones. It is only an upper bound, and it is not capped at 1 (P5). Lean `example`: `547/780` for the case in the docstring. It is not trivial: `n=100, h=50, R={5,...,15}, V(k)=k, δ=10⁻⁶` gives `0.0282`, `0.1199`, `0.3062` for `e^ε = 1, 2, 4`.

**`fixedCount_perfect`.** For `0 < h < n`, `δ ≤ 1`: `splitBound n h h h = δ + (1-δ)/Σ_t C(h,t)C(n-h,t)e^{-εt}`. Checked with `e^ε = 2, δ = 1/20`: `(n,h) = (2,1), (3,1), (4,2), (5,2)` give `0.68333, 0.525, 0.34231, 0.25` from both sides.

**`twoPatient_gap`.** For `ε > 0` there is a family of probability laws on `Fin 2`, one for each of the four subsets of `Fin 2`. Both add/remove directions hold with pure `ε`, for the empty set and the full set too. For one included patient the named patient is included with probability `1 - e^{-ε}/2`. `guessProb ε 2` is `e^ε/(e^ε+2-1) = e^ε/(1+e^ε)` (Lean `example`), and the inequality is strict. My linear program gives the same number as the maximum for this problem (`e^ε = 1.5, 2, 4`: `2/3, 3/4, 7/8`). The file does not claim that it is a maximum. The value is below the exchange bound with `2ε`, as it must be. The docstring says "outside its hypotheses", which is not an overstatement.

## 4. Own programs

- `lp.py`: linear program over all channels from `h`-subsets to guess sets, no symmetry, the formula not used inside. `n = 2..5`, all `h, r, v` in the interior range, `e^ε ∈ {1, 3/2, 4}`, `δ ∈ {0, 1/40, 3/20}`. Outputs: all sets of at most `r` names for `n ≤ 4`; sizes `r` and `r-1` for `n = 5`. **315 cases, largest difference 4.4·10⁻¹⁵.**
- `var.py`: 3,632 cases of the variable-size bound (`n ≤ 4`, sampled thresholds, trivial ones included). No violation. In 2,493 cases the bound is at least 1 (mostly trivial thresholds). In 3,622 cases `min(1, bound)` is equal to the linear program. Largest gap 0.0297. So the bound is not exact in general.
- `subset_retrieval.py`: see section 6.

## 5. Docstring numbers

| Number in the file | My value |
|---|---|
| 547/780 and 7/10 (`n=4, h=2`) | linear program 0.7; bound 0.7012821 = 547/780; the factor 26/27 gives `D K = 2/3` |
| 6.103 | 6.10302 |
| 3.051 | 3.05141 |
| 3.493 | 3.49296 |

**The number 3.051.** The referee's table has 3.052. This is half of the exchange ceiling, `6.10302/2 = 3.05151`, with `δ = 10⁻⁶` not changed. The conversion also changes `δ` to `(1+e^ε)·10⁻⁶ ≈ 2.21·10⁻⁵`. Solving again gives `3.05141`, so 3.051. **The text of the file is right**, and the referee's 3.052 is the approximation.

For `r = h` and 100 candidates I computed all `h = 1..99`: `h = 50` has the largest ceiling.

## 6. Sources and prior art (HTML pages, read through a page tool that summarises)

- **2305.08846v1**: Theorem 5.2 and Corollary 5.4 have `S` uniform on `{-1,1}^m`. Appendix A has `m` pairs, one of each pair is included, replacement privacy; a footnote has the conversion `(2ε, (e^ε+1)δ)`. The file agrees, but one phrase is unclear (P4).
- **2410.22235v1**: Theorem 9 has the secret uniform on `[k]^m`. The file agrees.
- **2506.15349v1**: "exactly half of the canaries are randomly sampled" (its description of Algorithm 1). The file agrees.
- **2507.15836v1**: Algorithm 2 splits into two equal sets, and Section 4 says that this replaces sampling with probability one half. The file agrees.
- **1109.6761v1**: Theorem 6.1 gives `1/Σ_d n_d e^{-εd}` for distance-regular graphs, and Theorem 6.2 gives the mechanism. With `n_d = C(h,d)C(n-h,d)` this is `fixedCount_perfect` at `δ = 0`. The file agrees.

**Sources that the file does not name (P1).**
- **2501.13278v1** (subset retrieval with privacy). Definition 1: a secret `d`-subset of `n` elements, exchange privacy `(ε, δ)`, accuracy by the distance of the subsets. Theorem 1: a lower bound for `δ` and a scheme, with a gap; no formula for the success probability. When the output has size `d`, its accuracy event is `J ≥ v` with `r = h = d`, so it is the nearest printed setting. Consistency test at `ε = 0` and success probability 1: the least `δ` from `splitBound` is between their lower bound and the `δ` of their scheme in all 3,616 cases with `n ≤ 40`.
- **1607.08025** (the subset mechanism of local privacy). For `h = 1`, `δ = 0` the tilted law is this mechanism, with success probability `r e^ε/(r e^ε + n - r)`.

| Part | Status |
|---|---|
| Tilted law, `δ = 0` | KNOWN law (Fisher noncentral hypergeometric); the bound FOLLOWS EASILY |
| Perfect recovery, `δ = 0` | KNOWN (1109.6761v1) |
| `h = 1`, `δ = 0` | KNOWN mechanism (1607.08025) |
| Exact value for all `h, r, v` and `δ > 0` | NOT FOUND; the setting is PARTLY KNOWN (2501.13278v1), the method is that of `OneRun.lean` |
| Two-patient example | NOT FOUND; elementary |

**Depth: a small exact answer.** The two-patient example is a remark, but a useful one. I agree with the last sentence of the docstring.

**Comparison with the brief.** All five targets are complete. The file proves more than the brief asks: `fixedCount_variable` allows trivial thresholds and `h = 0, n`, and `fixedCount_upper` allows all real `ε`. It proves nothing less. The brief names 2606.10481v1 as an example of a fixed split; the file names two other papers, which is enough.

**Other rules.** No software product is named. "First" and "new" are not used as claims. All numbers are marked "Numerical, not in Lean". The other sentences of the sections "Statements" and "Proof" agree with the theorems and the proof.

## 7. Exact replacements

Each old text occurs exactly once in the file.

### P1 (moderate, line 87)

The closest printed setting is missing. arXiv 2501.13278v1 has the same secret (a subset of fixed size), the same exchange privacy with (ε, δ), and accuracy by overlap. The case h = 1 is the known subset mechanism of local privacy.

Old text:
```text
on the distance regular Johnson graph. The δ term uses the method of the library's
one run audit. We did not find
```
New text:
```text
on the distance regular Johnson graph. For h = 1 and δ = 0 the attaining channel is the
subset mechanism of local privacy (arXiv 1607.08025), with success probability
`r E / (r E + n - r)`. Definition 1 and Theorem 1 of arXiv 2501.13278v1 study the same
exchange privacy for a secret subset of fixed size, with accuracy measured by the
distance between the subsets. They bound δ from both sides, with a gap, and give no
formula for the largest success probability. The δ term uses the method of the library's
one run audit. We did not find
```

### P2 (moderate, line 58)

The relation of the two adjacencies stands only inside a numerical paragraph. It must be a plain statement.

Old text:
```text
The construction specifies a channel. It gives no training algorithm or power guarantee.
```
New text:
```text
The construction specifies a channel. It gives no training algorithm or power guarantee.
An exchange can be reversed, so the exchange inequality holds in both directions. An
exchange is one removal and one addition. Thus add/remove (ε, δ) privacy on subsets of
every size implies exchange privacy with parameters `(2ε, (1+exp(ε))δ)`.
Only names of patients guessed present are scored. Guesses of absence are not covered.
```

### P3 (minor, line 31)

The text does not say what happens at the thresholds that `InteriorCut` excludes, or that r and v are fixed before the release.

Old text:
```text
  `1 ≤ h < n` and `1 ≤ r < n`. The upper bound only needs
```
New text:
```text
  `1 ≤ h < n` and `1 ≤ r < n`. The numbers r and v are fixed before the release. The
  excluded thresholds are trivial. For `v ≤ max(0,h+r-n)` every set of r names succeeds,
  and for `v > min(h,r)` no set of at most r names succeeds. The upper bound only needs
```

### P4 (minor, line 82)

"Independent choices within pairs" is not clear. The choices are independent across the pairs.

Old text:
```text
It uses independent choices within pairs and replacement privacy.
```
New text:
```text
It includes one example of each pair, with independent choices across the pairs, and
uses replacement privacy.
```

### P5 (minor, line 39)

The bound of `fixedCount_variable` has no cap at 1, and it is only an upper bound. The list of statements does not say this.

Old text:
```text
  K(k) = 0. For δ = 0 only the largest tail remains.
```
New text:
```text
  K(k) = 0. For δ = 0 only the largest tail remains. This is only an upper bound. It has
  no cap at 1 and need not be attained.
```

### P6 (minor, line 71)

The meaning of 3.493 is not given, and "the calculation favoring h near n/2" refers to a calculation that the text does not contain.

Old text:
```text
using exchange parameters `(2ε, (1+exp(ε))δ)` gives 3.051, below 3.493 for independent
bits. The calculation favoring h near n/2 concerns only perfect guesses with r = h.
It does not compare the power of training procedures.
```
New text:
```text
using exchange parameters `(2ε, (1+exp(ε))δ)` gives 3.051. This is below 3.493, the
ceiling for 100 independent fair bits that are all guessed correctly. Among the designs
with 100 candidates and perfect guesses with r = h, the exchange ceiling is largest at
h = 50. These numbers do not compare the power of training procedures.
```

## 8. Not checked

- The linear program for `n ≥ 6`; the sizes below `r-1` at `n = 5`.
- The source pages word by word; the theorem numbers come from a page tool that summarises.
- 2606.10481v1; 2606.12733 (the HTML page gave 404); the second half of 2503.07199v3; OpenReview, ePrint, Google Scholar and citation lists.
- The power of real training procedures, and the referee's simulations.
