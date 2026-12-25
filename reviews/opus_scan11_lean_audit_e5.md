# Independent audit of the Lean files, round 11, part e5 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

## 1. Verdict

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Prediction/SpeculativeDecoding.lean` (sha1 `abb57034…`) | **PASS WITH TEXT FIXES** | No statement problem. 4 moderate text problems, 7 minor ones |

The file compiles with the flags of the rules and prints nothing. All 75 public definitions and theorems use at most `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`,
`native_decide`, `admit`.

| # | Lines | Severity | Problem |
|---|---|---|---|
| P1 | 114-115 | moderate | The text gives one content to "Propositions 3.1 and 3.2" of 2610.38126. That content is Proposition 3.2 only. Proposition 3.1 is about a **private draft**. Also, the case `q = p'` of `bitView_eq_gap` is the computation of Proposition 3.2, and the text does not say so |
| P2 | 9-11, 29, 110-117 | moderate | No source for the algorithm. "The standard rule" has no citation |
| P3 | 30 | moderate | The limit "public draft" is stated, but not its main consequence: in the usual deployment the draft model reads **the same prompt**. If the private data is in the prompt or in retrieved text, `q` is private and no theorem applies |
| P4 | 102-104 | moderate | The numbers `0.5916` and `0.5164` are valid lower bounds but not the best ones. "We know no formula" is out of date: a three-token example gives a closed form, and my search agrees with it |
| P5 | 28 | minor | The usual algorithm also returns one additional token after an accepted block. The text does not say what happens with blocks |
| P6 | 13-20 | minor | A network observer of encrypted packets sees the bit, not the token. The value is the same for the bit alone |
| P7 | 13-14 | minor | The text does not say directly that the pure guarantee stays valid if only the text is released |
| P8 | 61-70 | minor | For view A alone, the rule `min(1, β p / q)` accepts at least as often as the repair, with the same pure bound. The text presents only the repair as the remedy |
| P9 | 68-70, 110-117 | minor | The acceptance test `min(1, β p / q)` has a known source (k-Seq, arXiv 2310.15141) |
| P10 | 106 | minor | "We do not say": the numerical answer for two and three tokens is `tanh (ε₀ / 2)` |
| P11 | 112-113 | minor | Two sources are missing: arXiv 2410.17175 (timing) and arXiv 2612.26615 (acceptance counters) |

## 2. Exact replacement text

**P1, lines 114-115.**

> * arXiv 2610.38126v1 (28 October 2026) compares with a **public reference** instead of neighbouring data sets. Proposition 3.1: a private draft can reveal the private data in the rejected drafts,
>   although the answer does not depend on them. Proposition 3.2: for a public draft and a private target law, the joint view of draft and answer has an infinite Rényi divergence from the reference, and an
>   additive bound with total variation distances stays valid. This joint view is our view B, and the case `q = p'` of `bitView_eq_gap` is the same computation. The paper has no exact value for
>   neighbouring laws.

**P2.** Add after line 11, and as the first item of "Earlier work":

> The step is the one of Leviathan, Kalman and Matias, *Fast Inference from Transformers via Speculative Decoding* (arXiv 2211.17192v2, Section 2.3 and Algorithm 1), and of Chen et al., *Accelerating
> Large Language Model Decoding with Speculative Sampling* (arXiv 2302.01318v1, Algorithm 2 and Theorem 1; there `q` is the target law and `p` is the draft law).

**P3, line 30, third column.**

> The results do not apply if the draft model uses the private data. This includes a draft model that reads the same private prompt or private retrieved text as the target model. Then the accept bit alone can
> reveal the data completely, also for `p = p'` (not in Lean).

**P4, lines 102-104.**

> * For `0 ≤ ε < ε₀` the value `V` is only a lower bound in view B (`exists_draftView_ge`). Not in Lean: with `E = e^ε₀` the laws `p = (1, 1, E - 1) / (E + 1)`, `p' = (E, 1 / E, 1 - 1 / E) / (E + 1)`,
>   `q = (E, 1, 0) / (E + 1)` have a divergence of at least `W = tanh (ε₀ / 2) + (1 - e^(ε - ε₀)) / (E + 1)`. For `ε₀ = 1` this is `0.6321` at `ε = 0`, `0.5975` at `ε = 0.3` and `0.5318` at `ε = 0.7`, and
>   `V = 0.5149`. Numerical: in a search the largest value was `max(V, W)`. We have no proof of the upper bound.

(If the main author adds the theorem of Section 5, replace "Not in Lean" by its name.)

**P5, line 28, third column.**

> A deployed sampler drafts a block of tokens, and it returns one additional token from `p` if it accepts the complete block. Blocks and this additional token are not in Lean.

**P6 and P7.** Add after line 20:

> If only the text is released, the pure guarantee does not change: `ε₀` for one token (`tokenLaw_eq`), and `T ε₀` for `T` tokens (basic
> composition, not in this file). The loss in this file comes from the additional view. An observer of encrypted
> packets sees the accept bits and not the tokens. The bits alone have the same worst-case value `tanh (ε₀ / 2)`: for `q = p'` a rejection has the probability `∑ (p - p')₊` for `p` and `0` for `p'`.

**P8.** Add to line 70:

> For view A alone this rule accepts at least as often as the repair, because `min(β p, q) ≥ β min(p, q)` (not in Lean). The repair is for view B.

**P9.** Add to "Earlier work":

> * The acceptance test `min(1, β p / q)` with its residual law is the case of one draft and `ρ = 1 / β` of k-Seq (arXiv 2310.15141, Algorithm 2 and Theorem 1), where it is a tool for speed with several
>   drafts. The lenience of arXiv 2211.17192, Appendix A.5, and the typical acceptance of Medusa (arXiv 2401.10774) are different: they change the output law.

**P10, line 106.**

> * For fewer than four tokens, `V` is an upper bound in view B. Numerical: for two and three tokens the largest value for `ε ≥ ε₀` is `tanh (ε₀ / 2)`.

**P11.** Add to lines 112-113:

> arXiv 2410.17175 uses the time of the packets. arXiv 2612.26615 uses acceptance counters that the server returns, with a private draft source.

## 3. Answers to the special questions

**(a) The model.** Yes, it is the usual step for one draft token. I read the HTML pages of both papers.
2211.17192v2: Section 2.3, Algorithm 1 and Appendix A.1 have the test `min(1, p/q)`, the replacement `norm(max(0, p - q))` and the normaliser `1 - β` with `β = ∑ min(p, q)`. 2302.01318v1: Algorithm 2 and
Theorem 1 have the same rule, with the letters exchanged. The two numbers and titles that the main author remembers are correct.
Junk values, checked by hand:
- `p = q`: `gap = 0`, so `replaceLaw = 0`. It is not a law, but a rejection has mass `0`. `isFinLaw_draftView` covers this case.
- `q x = 0`: Lean gives `acceptProb = min 1 0 = 0`. The mass `q x * …` is `0`. `mul_acceptProb` proves the right value `min(p, q)`.
- `p x = 0`: the draft is always rejected, with mass `q x`. Correct.
- Repair and damped rule: the normaliser is positive for `β < 1`. For `β = 0` both bounds give `ε₀`, as they must.
Difference from the papers: with one draft (`γ = 1`) Algorithm 1 returns a second token after an accepted draft. The file has no such token. This does not break the values. I proved in my scratch file that
the class of view B with additional plain steps (`p` against `p'`, no test) has the same greatest value `1 - (1 - V)^T` for `ε ≥ T ε₀` (`blocks_view_B`). The drafts after the first rejected one are public
draws, so they add nothing (by hand). For a fixed block length the values are therefore upper bounds. They need not be attained, because the additional token has no test.

**(b) The class.** `RatioAdj` is the pure `ε₀` guarantee of the next-token law, in both directions. It is correct for discrete laws and it permits common zeros. The same `q` is used for both data sets. The text says
"public" and "the same `q`". It does not name the frequent case of a common private prompt (P3). The size of the effect:
- `q` arbitrary and private: the value can be `1`, also for `p = p'` (`p = q = (1,0)`, `q' = (0,1)`: the accept bit is always different; checked in Lean).
- `q` and `q'` also in the class `RatioAdj ε₀`: view A can have the value `1 - e^(-ε₀)` for each `ε ≥ 0`, which is larger than `tanh (ε₀ / 2)`. Example: `p' = q' = (1/2, 1/2)`, `p = (1 - a, a)`,
  `q = (a, 1 - a)`, `a = e^(-ε₀) / 2`. For `ε₀ = 1`: `0.632` against `0.462`. I do not claim that this is the largest value.

**(c) The value `V`.** My optimiser (`slp.py`) is a sequence of linear programs over `(p, p', q)`, with exact linear constraints and auxiliary variables for the positive parts. 150 random starts for each case.
I wrote it before I looked at the numeric scripts of the file or of the referee.

| `ε₀` | `ε` | best, 4 tokens | 5 tokens | 6 tokens | `V` |
|---|---|---|---|---|---|
| 0.5 | 0.5 and 0.75 | 0.301018 | 0.301018 | 0.301018 | 0.301018 |
| 1 | 1 and 1.5 | 0.514877 | 0.514877 | 0.514877 | 0.514877 |
| 2 | 2 and 3 | 0.789268 | 0.789268 | 0.789268 | 0.789268 |

No value is above `V` by more than the tolerance of the solver (`3·10⁻⁷`). With two and three tokens the best value is `tanh (ε₀ / 2)`. For two tokens this is clear: the rejected draft is always the other token, so
view B is view A.

*Below `ε₀`, for `ε₀ = 1`:*

| `ε` | docstring | referee | my search (4, 5, 6 tokens) | `W` |
|---|---|---|---|---|
| 0 | 0.6321 | 0.632 | 0.632121 | 0.632121 |
| 0.3 | 0.5916 | 0.595 | 0.597506 | 0.597506 |
| 0.7 | 0.5164 | 0.531 | 0.531822 | 0.531822 |

All printed numbers are valid lower bounds. Those of the referee are the better ones, and `W` is better than both. `W` belongs to an explicit three-token example (P4) with exact ratios `e^(±ε₀)`. I proved the lower
bound `W` in Lean for all `ε ≤ ε₀` (`three_tokens`, standard axioms). In 88 cases (`ε₀ = 0.1, 0.5, 1, 2`, eleven values of `ε` in `[0, ε₀]`, 4 and 5 tokens) the search gives `max(V, W)` up to `3·10⁻⁷`. So the
conjecture is: for `0 ≤ ε ≤ ε₀` the exact value is `max(V, W)`. At `ε = 0` it is `1 - e^(-ε₀)`. The upper bound is **only numerical**.

**(d) `T` tokens.** `adaptiveValues` is the usual adaptive class: after each history (the same history for both data sets) a new pair of conditional laws from the class. The adversary is deterministic. A random one
cannot do better, because the value is linear in the mixture. `T` is fixed and the vocabulary is the same at each step. The condition `T ε₀ ≤ ε` is in the theorem, in its docstring, in the header and in
"Limits". It is a sufficient condition. Some condition is necessary: for `T = 1`, `ε₀ = 1` the value at `ε = 0.7` is above `V`. For `T = 2`, `ε₀ = 1`, `ε = 1` an adaptive choice reaches `0.7706`, and
`1 - (1 - V)² = 0.7647`. So `ε ≥ ε₀` is not enough for two tokens. View A needs no condition, and the theorem has none.

**(e) The repair and earlier work.**
- It is not the lenience of 2211.17192, Appendix A.5. That rule multiplies `q` by `l ≤ 1`, accepts more often and changes the output law. It is not the typical acceptance of Medusa (2401.10774), a threshold rule
  that also changes the output law.
- The damped rule `min(1, β p / q)` is the acceptance test of k-Seq (2310.15141, Algorithm 2) with one draft and `ρ = 1/β`. Its algorithm box takes `ρ` in `[1, k]`; its Theorem 1 says that each `ρ ≥ ρ*` is valid, and
  `ρ* = 1` for `k = 1`. The aim there is speed.
- The repair with the factor `β`: NOT FOUND, neither as a sampler nor as a privacy measure. For view A its law is a simple mixture: with probability `β` do the usual step, with probability `1 - β` draw from `p` and
  report "rejected". For view B this mixture is not the same law as the repair.
- 2610.38126 has only version v1 (28 October 2026); the page of a version v2 does not exist. It has no exact values and no neighbouring data sets (its Section 2 says this directly). Its Theorem 4.4(ii) bounds the
  total variation distance for two private contexts by `√(2β)`, for its own protocol. The setting of Proposition 3.2 (public draft `D`, private target law, the cloud sees `D` and the answer) is view B of this file, because
  for the standard rule a run is accepted exactly if the output is `D`.
- 2411.01076v4: packet sizes and tokens per iteration, padding and aggregation as countermeasures. The word "differential" does not occur. The sentence of the file is correct.
- Search (arXiv search pages and web; "speculative decoding" with privacy, side channel, differential privacy, timing, packet size, random rejection): the arXiv search for "speculative decoding" and "differential
  privacy" has 0 hits. New and relevant: 2612.26615 (16 December 2026, acceptance counters show the private history of another user; no formal notion). 2610.10929 (rejection attacks) has no privacy
  statement. Exact values for neighbouring laws: NOT FOUND.

**(f) Meaning for practice.** Correct, but short. The header says that the packets show the accept bit and that a server with the draft model sees the rejected token. It says that "the output token alone satisfies
pure `ε₀`-DP". It does not say that nothing is lost if only the text is released (P7), and it does not separate the network observer (bits only) from the reader of the stream (tokens and bits) (P6). For
bits only I checked in Lean that the value `tanh (ε₀ / 2)` is attained (`bit_alone`).

## 4. Other statements that I checked

- Each bullet of "The results" agrees with a theorem. `isLeast_repairCost`, `repairDraftView_le`, `damped_bitView_le` and `dampedDraftView_not_pure` say what the text says. "No finite pure parameter" is a worst case over
  `p, p', q`, and the docstring of the theorem says "some".
- Hypotheses are satisfiable, and none is equivalent to the conclusion. `ε₀ = 0` gives `0` in both views.
- Numbers: table, `0.4010`, `0.5481`, `0.1909`, `0.3727` are correct. A random test of the two bounds of the repair (up to `2·10⁵` triples) has no violation; the largest quotients are `0.995` (view A) and `0.986` (view B).
- The proof sketch agrees with the private lemmas. The four-token example has sums `1`, and three runs with mass `V` and `0`.
- No local paths, scratch names, or words such as "novel".

## 5. Optional addition

`scratch/night11/audit_e5/Extra.lean` has short proofs of `three_tokens` (the lower bound `W`), `bit_alone` and `blocks_view_B`. They compile after the text of the audited file (`ExtraFull.lean`), with standard axioms.

## 6. What I did not check

I did not prove the upper bound `max(V, W)` for `ε < ε₀`. I did not test the upper bound for `T ≥ 2` numerically; I read the generic theorem in `AdaptiveTruncation.lean` but did not audit that file again. I read
2410.17175 only as an abstract, and 2612.26615, 2610.10929, 2310.15141 and 2401.10774 only in the parts named above. No PDF was opened.

## 7. Summary

**PASS WITH TEXT FIXES.** No statement problem. The file compiles without output, with standard axioms only.
- The model is the usual speculative sampling step (2211.17192, 2302.01318; both numbers are correct). Junk values are harmless.
- My own optimiser gives `V` to six decimals for `ε₀ = 0.5, 1, 2`, at `ε₀` and `1.5 ε₀`, with 4, 5 and 6 tokens.
- Moderate text problems: (P1) Proposition 3.1 of 2610.38126 is about private drafts, not about the reference divergence; the case `q = p'` is the computation of its Proposition 3.2. (P2) The algorithm has no
  citation. (P3) The text must say that a draft model with the same private prompt is not covered; then the accept bit can reveal everything. (P4) `0.5916` and `0.5164` are valid but weak lower bounds; the
  referee's `0.595` and `0.531` are also valid and better. A three-token example gives `tanh(ε₀/2) + (1 - e^(ε-ε₀))/(e^ε₀ + 1)`: `0.5975` and `0.5318`. The search agrees with the maximum of this
  formula and `V`. Lower bound proved in my scratch file, upper bound numerical.
- `T ε₀ ≤ ε` is stated. It is sufficient; for two tokens `ε ≥ ε₀` is not enough.
- The repair with `β`: not found elsewhere. The other damped rule has the acceptance test of k-Seq (2310.15141).
- 2610.38126 has only v1, without the exact values.
