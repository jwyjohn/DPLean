# Independent audit of a Lean file, round 13, part p19_duels (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
| --- | --- | --- |
| `DPLean/Selection/TwoAdaptiveDuels.lean` | **PASS WITH TEXT FIXES** | No statement problem. One moderate text problem (T1), four minor ones (T2 to T5). |

Order of work: I read the Lean file, then the brief and the referee report. The brief contains the referee report, so I saw both before I wrote my programs.

## 1. Compile and axioms

- The single-file check prints nothing. No `sorry`, `axiom`, `native_decide` or `admit`.
- `#print axioms` for `leaf_isGreatest`, `mem_strategyGains`, `fixedDuels_subset`, `adaptiveDuels_isGreatest`, `fixed_lt_adaptive`, `adaptive_eq_fixed`, `fixedDuels_isGreatest`, `no_single_strategy`, `panelPairs_eq_duelPairs`: only `propext`, `Classical.choice`, `Quot.sound`.

## 2. Definitions

- `duelPairs s C`: all pairs `(Φ(x+a), Φ(x+b))` with `|x| ≤ C`, `|a|, |b| ≤ s/2`. The set is closed under exchange of the two coordinates (checked with a Lean `example`). So both directions of adjacency are inside `adaptiveDuels` and `fixedDuels`, although no theorem of the file says it.
- `strategyGains w r c`: one tree (root pair `r`, second pair `c true` or `c false`), one pair of data sets, all events. `mem_strategyGains` proves that these are exactly the sums over the 16 subsets of `Bool × Bool`. The definition is right.
- `adaptiveDuels`: union over all trees. `fixedDuels`: the same with `c` constant. Both are the right sets.
- The product of the two bit laws is the definition of a tree. It is right for fresh noise. The file does not derive it from a noise measure over both rounds.
- `panelPairs N k z`: `N-k` shared rows and two choices of `k` rows; each row has two utilities in `[0,1]`; sums are divided by `N`; the noise of each mean has standard deviation `z/N`. This is replacement of `k` rows, the real row model. The natural subtraction `N-k` is safe, because `k < N` is a hypothesis.
- The theorem on `panelPairs` is about one node. A tree needs all three pairs from ONE pair of data sets. This is true, because each candidate has its own utility column. The file does not state it. I proved it as an `example` for any family of nodes (`joint.lean`). See T2.
- No junk values: the divisions are by `s`, `z`, `v`, or by values of `Φ`, all positive under the hypotheses. Each `sSup` is over a continuous image of a compact, non-empty interval, and the theorems also prove that it is attained.

## 3. Main theorems

Write `p(x) = Φ(x+s/2)`, `q(x) = Φ(x-s/2)`, `R = p(-C)/q(-C)`.

| Theorem | Statement in plain mathematics | Can it be vacuous? |
| --- | --- | --- |
| `leaf_isGreatest` | For `s, C, u, v > 0`: the maximum of `u·a₁ - v·a₂`, over all pairs in `duelPairs` and the four events of one bit, is `max(0, u-v, u·p(y) - v·q(y))` with `y = clip(log(u/v)/s, [-C,C])`. | No. Instantiated at `s = C = u = 1`, `v = 2`. |
| `adaptiveDuels_isGreatest` | For `s, C, w > 0`: the greatest adaptive gain is `max over x in [-C,C]` of `leaf(p, wq) + leaf(1-p, w(1-q))`, and some `x` attains it. | No. Instantiated at `1, 1, 1`. |
| `fixed_lt_adaptive` | For `s, C > 0`: at `w = 1` one adaptive gain is strictly larger than every fixed gain. | No. Instantiated at the row model `(20, 5, 10)`, with both sets written with `panelPairs`. |
| `adaptive_eq_fixed` | For `s, C > 0` and `w ≥ R`: each adaptive gain is at most some fixed gain. | No. `w = R` is allowed. With `fixedDuels_subset` I derived in Lean that the two greatest values are equal at `s = C = 1`, `w = R`. |
| `fixedDuels_isGreatest` | For `s, C, w > 0`: the greatest fixed gain is `max over t in [-C,C]` of `max(0, 1-w, p-wq, p²-wq², 1-q²-w(1-p²))`, attained. | No. Instantiated at `1, 1, 1`. |
| `no_single_strategy` | For `s, C > 0` and each fixed tree with one fixed pair of data sets (`r`, `d` admissible): there are a weight `w ≥ 1` and an adaptive gain at `w` that is larger than all 16 event gains of that tree at `w`. The event may depend on `w`; the tree may not. | No. Instantiated at a concrete tree. |
| `panelPairs_eq_duelPairs` | For `0 < k < N`, `z > 0`: the row-model pairs of one node are exactly `duelPairs(√2k/z, (N-k)/(√2z))`. | No. Instantiated at `(20, 5, 10)`. |

No hypothesis is equivalent to a conclusion. The Lean tests are in `check.lean` and `joint.lean` in my scratch folder; both compile.

**Against the brief.** All four targets are complete, with the optional ones. The file proves the profiles for all `w > 0`, more than the minimum `w ≥ 1`. Nothing is weaker than the brief.

## 4. My own numbers

Method A: grid over all triples `(R, d, d')` in row units at each node and all 16 events, then bounded local optimisation of all leads and patient parts from many starts. Method A does not use a formula of the file. Method B: the formulas of the file.

| `(N,k,z)` | ε | adaptive | fixed | relative gap |
| --- | --- | --- | --- | --- |
| (20,5,10) | 0 | 0.354728887 | 0.333747092 | 6.29 % |
| (20,5,10) | 0.5 | 0.204024083 | 0.192317684 | 6.09 % |
| (20,5,10) | 1 | 0.093790144 | 0.093790144 | 0 |
| (200,5,100) | 0 | 0.036728057 | 0.034417720 | 6.71 % |
| (1000,5,20) | 0 | 0.182081809 | 0.170796818 | 6.61 % |
| (1000,5,20) | 0.5 | 0.041426266 | 0.038428518 | 7.80 % |
| (1000,5,20) | 1 | 0.004312734 | 0.004152334 | 3.86 % |
| (6,2,1.5) | 0 | 0.779563532 | 0.748642021 | 4.13 % |

Methods A and B agree to 3e-15 in each row, and also at `w = 0.7` for `(20,5,10)` (0.471797 and 0.460268). My search with a coarser grid stopped too low in one row (`(1000,5,20)`, ε = 0.5, fixed); the finer grid removed the difference. No search value was above a formula.

ε at `δ = 1e-5`, difference adaptive minus fixed: `(20,5,10)` 0; `(1000,5,10)` 3.6e-5; `(1000,5,20)` 7.3e-5; `(1000,5,50)` 9.5e-5; `(1000,1,5)` 8.2e-5; `(200,5,100)` 0. The bound `1e-4` in the docstring is right. (These values use method B; I confirmed `(20,5,10)` and `(1000,5,50)` with method A.)

Relative gap at ε = 0 in the six cases of the docstring: 6.29, 6.29, 6.61, 6.70, 6.65, 6.71 per cent. Outside these cases it can be far smaller: `(6,5,20)` 0.002 %, `(20,18,10)` 0.03 %, `(20,5,100)` 0.04 %, `(1000,5,1)` 0.002 %.

Proof sketches: on 3000 random `(s, C, trees)` I found no violation of the common-lead inequality, the decrease of `p/q`, the peak of `p-q` at 0, the case `t = C`, or `no_single_strategy` at the two weights of the docstring (weight one, or `M·R < R²`). Accounting for both scores gives a larger δ at ε = 0 than the adaptive value in all six cases (for example 0.382925 against 0.354729).

## 5. Docstring against theorems

- The table, the event paragraph, and the paragraphs for `leaf_isGreatest`, `adaptiveDuels_isGreatest`, `fixedDuels_isGreatest`, `fixed_lt_adaptive`, `adaptive_eq_fixed`, `no_single_strategy`: each sentence agrees with a theorem or with a step of its proof. All hypotheses are stated.
- "Rows and limits": correct for one node; see T2.
- "Not in Lean" and "Numerical" sentences are marked. The numbers 0.354729 and 0.333747 are right. See T1.
- Theorem 8 of arXiv 2402.06137v2: the docstring says that the ratio is the pure privacy factor and that its logarithm is ε. **This is worded correctly.** At `d = 2`, range 1, `Δ = k/N`, `σ = z/N` the ratio is `Φ(-(N-2k)/(√2z))/Φ(-N/(√2z)) = R`. For `(20,5,10)` both are 3.0483315, with logarithm 1.1146. The page displays `ε =` ratio, while the proof bounds a likelihood ratio; the docstring avoids a claim about this.
- No claim that a paper uses the mechanism or that a published accounting fails. No software product. No "first" or "new". No local path or scratch file.

### Text fixes

**T1 (moderate).** "About 5 to 7 per cent in the cases checked" does not match the cases that the text lists (6.2 to 6.8), and a reader can take it as a general size. The gap can be almost zero.

Old:
```
Numerical, not in Lean. With `w = exp ε`, the increase in δ at ε zero is about
5 to 7 per cent of the fixed value in the cases checked. For `(N,k,z) = (20,5,10)`
the values are 0.354729 adaptive and 0.333747 fixed. At `δ = 1e-5` the difference
in ε is at most about `1e-4` in that case and in all the other cases checked,
`(1000,5,10)`, `(1000,5,20)`, `(1000,5,50)`, `(1000,1,5)` and `(200,5,100)`.
```
New:
```
Numerical, not in Lean. With `w = exp ε`, take the six cases `(N,k,z) = (20,5,10)`,
`(1000,5,10)`, `(1000,5,20)`, `(1000,5,50)`, `(1000,1,5)` and `(200,5,100)`. The
increase in δ at ε zero is between 6.2 and 6.8 per cent of the fixed value. For
`(20,5,10)` the values are 0.354729 adaptive and 0.333747 fixed. At `δ = 1e-5` the
difference in ε is at most about `1e-4` in all six cases. The increase is not of
this size for all parameters: for `(20,5,100)` it is about 0.04 per cent.
```

**T2 (minor).** The identification is for one node. Say what is a definition.

Old:
```
and `s = √2 k/z`. Constant rows realize every allowed lead.
```
New:
```
and `s = √2 k/z`. Constant rows realize every allowed lead.
The product of the two rounds is the definition of a tree. Not in Lean: with
distinct candidates at the three nodes, one pair of data sets realizes any three
allowed pairs, since each candidate has its own utility column.
```

**T3 (minor).** "Which treats two rounds" can be read as a statement about Theorem 4. Theorem 4 gives a strict gap for `ε_g` in `[0,(k-3)ε]` and equality for `ε_g ≥ (k-1)ε`; only Lemma 6.4 is the strict gap for two rounds (`|ε_g| < ε/2`).

Old:
```
for bounded range mechanisms. The nearest source is arXiv 1909.13830v2,
Theorem 4 and Lemma 6.4, which treats two rounds. The papers arXiv 2602.15815
```
New:
```
for bounded range mechanisms. The nearest source is arXiv 1909.13830v2.
Lemma 3.2 gives the recursion, Theorem 4 treats `k` rounds, and Lemma 6.4 gives
a strict gap for two rounds near ε zero. The papers arXiv 2602.15815
```

**T4 (minor).** arXiv 2602.15815 orders privacy loss distributions; arXiv 2602.06756 uses trade-off functions.

Old:
```
and 2602.06756 treat adaptive composition with trade-off functions that are
not totally ordered. The ratio in arXiv 2402.06137v2, Theorem 8, gives the
```
New:
```
and 2602.06756 treat adaptive composition with privacy loss distributions or
trade-off functions that are not totally ordered. The ratio in
arXiv 2402.06137v2, Theorem 8, gives the
```

**T5 (minor).** The docstring does not say that both directions of adjacency are covered.

Old:
```
with all finite events of the two bits. The gain is `P(E) - w Q(E)`.
```
New:
```
with all finite events of the two bits. The gain is `P(E) - w Q(E)`.
The bounds on `a` and `b` are the same, so exchange of the two data sets is included.
```

## 6. Prior art and depth

| Part | Status |
| --- | --- |
| Recursion for the adaptive value | KNOWN (1909.13830v2, Lemma 3.2 and Lemma 6.1) |
| Strict gap for two rounds, equality at large ε | KNOWN for bounded range mechanisms (same paper, Lemma 6.4; Theorem 4 for `k` rounds) |
| One-round factor `R` | KNOWN (2402.06137v2, Theorem 8, `d = 2`) |
| Adaptive choice is not free without a total order | KNOWN (2602.15815, Theorem 16; 2602.06756, Theorems 3.2 and 3.6) |
| Gaussian bounded-panel formulas, strict gap for all `s, C > 0`, `no_single_strategy` | NOT FOUND in my searches; FOLLOWS EASILY from the recursion, the monotone likelihood ratio and the common threshold inequality |

My searches (adaptive against non-adaptive composition, bounded range, Gaussian winner releases, duels and tournaments, two-sensor detection networks) gave no closer source. Two-sensor tandem against parallel networks have a similar shape; I saw only search results, so I do not ask for a citation.

**Depth: a small exact answer.** It is more than a remark, because both profiles are exact for every weight. It is not a result that people in the field would cite.

## 7. Not checked

- The source pages were read through a tool that summarises HTML; formulas and conditions are paraphrases. I did not read the full proofs of Theorem 4 of 1909.13830, or the last parts of 2602.15815 and 2602.06756.
- No citation list of 1909.13830, no OpenReview, no ePrint.
- The ε values at `δ = 1e-5` for four of the six cases use only the formulas.
- I did not compile the file with the proposed texts (they change only comments).
