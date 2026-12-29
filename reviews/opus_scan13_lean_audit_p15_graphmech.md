# Independent audit of a Lean file, round 13, part p15_graphmech (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 14; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/MultiAttribution/FrequencyClippingMechanism.lean` | **PASS WITH TEXT FIXES** | T1, T2 moderate; T3, T4, T5 minor. No problem in a definition or a theorem. |

The Lean statements are correct, not vacuous, and model the printed algorithms fairly. The open points are about the degree cap (T1, T2), one number (T3) and small text points.

## 1. Compile, axioms

- The single-file check prints nothing (25 s). No `sorry`, `axiom`, `native_decide`, `admit`.
- All 15 public theorems use only `propext`, `Classical.choice`, `Quot.sound`.

## 2. Text problems

**T1 (moderate, lines 8-11 and the table row "Graph", line 24).** The headline says that the inequality fails at K = 5. This needs a reading of the degree cap: a graph with all degrees at most K is not changed.
Algorithm 3 supports this reading ("so that maximal node degree is capped"). But the same line cites Algorithm 1 of arXiv 2111.15521, and Section 4.2 says "same as" that algorithm. That algorithm can drop edges of a graph within the limit.
The headline does not name this reading. It also does not say which graph has which rate.

Old (lines 9-11):

    For one released update with σ = 1/2, K = 5, k_neg = 4 and sampling rates 1 and 10000/10005, the inequality as
    printed fails at order 2, when the tuple frequencies are computed in the sampled batch. Theorem 4.2 assumes a
    sensitivity bound and is not affected. We have no violation at the sampling rate of the experiments.

New:

    For one released update with σ = 1/2, K = 5, k_neg = 4 and sampling rates 1 (smaller graph) and 10000/10005
    (larger graph), the inequality as printed fails at order 2. This is for two readings: the tuple frequencies are
    computed in the sampled batch, and the degree cap does not change a graph with all degrees at most K. Theorem 4.2
    assumes a sensitivity bound and is not affected. We have no violation at the sampling rate of the experiments.

Old (line 24, last cell): `The cap leaves graphs within the degree limit unchanged.`
New: `Reading: the cap leaves graphs within the degree limit unchanged. For the literal sampler of the cited work see the numerical paragraph.`

**T2 (moderate, lines 80-82).** "The unchanged graph calculation then needs K = 10" is true, but a reader will conclude that nothing exceeds the bound at K = 5. My calculation does not support that conclusion (Section 5).
With the literal sampler at K = 5, the *other* direction (larger graph to smaller graph) has the usual order-2 divergence of about 6.0 at 10⁷ nodes, and 7.12 when the number of nodes grows. The printed bound is 4 with the usual factor.
With the factor of Definition 3.3 the values are about 3.0 and 3.56. So there is no violation from this example in that convention.
Also, the cited sampler acts on *incoming* edges. If the edges point away from the centre, all in-degrees are at most 1 and no edge is lost at K = 5.

Old:

    **Numerical, not in Lean.** Reading the incoming edge sampler of Algorithm 1 of arXiv 2111.15521
    literally, with probabilities capped at one, the centre can lose edges at K = 5. The unchanged
    graph calculation then needs K = 10.

New:

    **Numerical, not in Lean.** Algorithm 1 of arXiv 2111.15521 keeps an incoming edge with probability
    K/(2 · in-degree). We cap this probability at one and count all edges of the centre as incoming. Then the
    centre can lose edges at K = 5, and the theorems of this file do not apply. The unchanged graph calculation
    then needs K = 10. At K = 5 with this sampler, the usual order-two divergence from the larger to the smaller
    graph is about 6.0 for the node numbers of `printedRates` (approximate treatment of the negative nodes). This
    is above 4. With the factor of Definition 3.3 it is about 3.0, which is below 4.

If the authors of the file prefer not to add my numbers, the minimum fix is to add after "K = 10": `We make no statement about K = 5 under this sampler.`

**T3 (minor, lines 82-84).** The number 5.009786e-8 is correct, but it does not follow from the bound that the file proves. The bound `−5/2 + s/3` gives 5.198921e-8, and then 9.0391 and 4.5196.
The printed numbers use the sharper bound of the referee, `L(s) = s/(2 max(s+1,3)) − s/4 − (5−s)/2`.

Old: `For the separate rates the Gaussian tail test below −3.5 gives approximate probability bounds 0.0209306 and 5.009786e-8.`
New: `For the separate rates, the unchanged graph and the lower bound s/(2 max(s+1,3)) − s/4 − (5−s)/2 for the larger graph (sharper than −5/2 + s/3), the Gaussian tail test below −3.5 gives approximate probability bounds 0.0209306 and 5.009786e-8.`

**T4 (minor, line 27).** The file does not state that the gradient is the *same* function of the tuple in both graphs. It is true, and the proof is `rfl` by cases (my copy has it as an `example`). A reader needs this, because one loss must serve both graphs.
Old: `The loss is an input. No restriction to the experimental loss is assumed.`
New: `The loss is an input. No restriction to the experimental loss is assumed. Both gradient functions agree under the inclusion of the nodes (by definition, not stated as a theorem).`

**T5 (minor, lines 88-93, prior art).** OpenAlex is readable and lists 0 citing works. The paper is also in the NeurIPS 2025 proceedings; that version was not compared.
Old: `OpenReview and the citation APIs were not readable.`
New: `OpenAlex lists no citing work. OpenReview and Semantic Scholar were not readable, and the NeurIPS 2025 proceedings version was not compared.`
Old: `studies a different algorithm.`
New: `studies a different algorithm. *Learning Privately from Graphs: Privacy Amplification via Structured Subsampling* (arXiv 2611.37840) uses a fixed clip threshold. We found no mention of the source in either paper.`

The docstring never says that the paper is wrong. It has no "first", "new" or "novel".

## 3. The model against the printed algorithms

| Point | Judgement | Details |
|---|---|---|
| Adjacency | as printed | Definition 3.1: one node and all its edges, removal or insertion. `starAdjacency` proves that removal of the centre leaves the matching edges with the same end points. |
| Direction | as printed | Definition 3.3 is for all neighbouring pairs, so P = smaller graph and Q = larger graph is one of the required pairs. |
| Graph sizes | as printed for the instance | Smaller: 10000 edges, 9 999 999 nodes. Larger: 10005 edges, 10⁷ nodes. Checked in Lean by `Fintype.card`. |
| Degree cap | **a reading** | A fair reader accepts it from the words of Algorithm 3. The cited algorithm is different. It can change the conclusion (T1, T2). |
| Positive sampling | as printed | Each edge independently with rate `b/|Ē|`. For b = 10000 the rates are 1 and 10000/10005. Rate 1 (full batch) is not excluded. `starWeight` is the product law with one rate on all 10005 edges (Lean `example` for a small case). |
| Common rate 1 | a reading | It is the one γ of Appendix B. The docstring says correctly that the printed rule cannot give it to both graphs. |
| Negative sampling | as printed | Algorithm 2 draws `b·k_neg` nodes without replacement from **all** nodes. The model draws for all slots and ignores the unsampled ones. `uniformRestriction` shows that the used slots have the uniform law. |
| Negative = own end point | as printed | Possible in the paper's sampler and in the model. Both count the tuple once for this node. |
| Pairing with a random end | abstraction | It cannot change the frequencies. The gradients do not depend on it. No effect. |
| Frequency, clip norm | as printed | Count of tuples of the *sampled* batch that contain the node; norm `C/(2 max-freq)`. Algorithm 1 has no other input. |
| Gradients +1, −1, 0 | abstraction | Corollary 4.1 has no condition on the loss. The hinge loss with a scalar linear encoder gives the same clipped values without special negatives (I checked: gradients −8, 8, 0 up to the common sign). No effect. |
| Noise | as printed | Variance σ²C² = 1/4. |
| Release | as printed, one update | `θ − η·(sum + noise)/10000` with the same b in both graphs. By the printed indices, T = 2 releases exactly one update. The docstring explains this. |

Defaults of Section 5.1 (K = 5, k_neg = 4, C = 1, σ = 0.5, rate 10⁻⁵) and the date of v3 (3 February 2026): correct.

## 4. Theorems in plain mathematics

- **`renyiTwo_exp_test`.** μ, ν probability laws with bounded support, v > 0. If `∫(dP/dQ)² dQ ≤ e^ε` for P = μ∗N(0,v), Q = ν∗N(0,v), then `(E_μ e^{−ta})² ≤ e^ε e^{vt²} E_ν e^{−2tb}` for each real t. Not vacuous: instantiated in Lean with equal laws.
- **`starSum_lower`.** For each edge sample and each injection, the clipped sum of the larger graph is at least `−5/2 + s/3`. `Draw` may be empty for few nodes; then the statement is empty. At the sizes used, `Draw` is nonempty (Lean `example`).
- **`matchingSum_mass`.** If all slots fit, the clipped sum of the smaller graph is `−(number of sampled special edges)/2` with probability at least `1 − (2rk(r+d) + 2rkd)/N'`. For small N' the bound is negative and says nothing. At the printed size it is 0.92002 (Lean `example`: at least 0.92). No natural-number subtraction occurs.
- **`commonRateOne`, `printedRates`, `printedUpdate`.** For each ε ≤ 8 the order-2 moment from the smaller to the larger graph exceeds e^ε (or absolute continuity fails; here both laws are Gaussian mixtures, so it is the moment). `printedUpdate` is the same for the released parameter.
- **Both conventions.** `RenyiLE 2 ε` means `log Ψ₂ ≤ ε`. Eq. (3) at order 2 is at most 4. Usual factor: the printed claim gives `RenyiLE 2 4`. Definition 3.3, factor 1/α: `½ log Ψ₂ ≤ 4`, so `RenyiLE 2 8`. Both are refuted; I instantiated both in Lean. So this is the negation of a *consequence* of the printed inequality in each convention, which is enough.
- **`printedFactor`, `effectiveRate_mem`, `printedAverage`.** Agree with Eq. (3): `1 + Γ²(e^{1/σ²} − 1)`, `Γ_ℓ = 1 − (1−γ)^K (1 − ℓk/n)`. I combined them in Lean with the true binomial weights and got `≤ 4` for `m k ≤ n`. The Gaussian integral for the closed form is not in Lean, and the docstring says so. I checked it by quadrature (5.823834 at Γ = 0.3, both methods).
- **`anyCommonRate`.** For each common rate in (0,1], variance v > 0, k and ε there are r ≥ 2 and n with enough nodes such that `RenyiLE 2 ε` fails. The two size conditions in the conclusion exclude the empty case. The gap identity holds at 1000 rates.

Against the brief: all five targets are complete, and the four verdicts on the readings are present. More than the brief: `printedUpdate`, any variance in `anyCommonRate` and `printedGeneralAverage`.

## 5. My numbers (own programs)

| Quantity | Value |
|---|---|
| Exponential test on 4 tiny instances, exact laws, both rates | holds; smallest gap 0.0088 |
| Mass bound on the same instances | holds (the bound is negative there, so this is a weak test) |
| `starSum ≥ −5/2 + s/3`, 60 000 random and collision-heavy batches | no violation; equality occurs |
| Full sampler at the printed size, 150 runs each | smaller graph: −2.5 in 138 runs; larger graph: −0.75 in 146 runs, never below −1 |
| `log(p² e^{−9} (1−γ+γe^{−4})^{−5})`, printed rates | 10.7011 with p = 0.92002; 10.4215 with p = 4/5; needed: more than 8 |
| The same, common rate, 1000 nodes | 10.5537 |
| Rational step in Lean, `3¹⁷/50⁵` | 0.4132 < 0.64 |
| Order-2 divergence without collisions (quadrature) | 12.25 (rate 1), 12.17 (printed rates) |
| Eq. (3) at order 2 for both graphs | 4.000; at the default parameters of Section 5.1: 3.39e-6 |
| Tail test below −3.5 | 0.02093058; 5.009786e-8 with L(s); 5.198921e-8 with −5/2 + s/3 |

**Literal degree cap at K = 5** (each centre edge kept with probability 1/2, then rate 10000/(number of kept edges)):

| Direction | Usual order-2 divergence | Factor of Def. 3.3 |
|---|---|---|
| smaller to larger graph | 1.96 | 0.98 |
| larger to smaller graph, no collisions | 7.12 (exponential test: 7.10) | 3.56 |
| the same, 10⁷ nodes, collisions in the smaller graph | 6.02 | 3.01 |

The last row uses a binomial model for the collisions in the smaller graph (compared with a simulation) and ignores collisions in the larger graph. It is numerical, not a proof.
So the statement in the brief and in the referee report that the example "does not survive" at K = 5 is too strong for the usual factor.

## 6. Prior art

**NOT FOUND** in public. Depth: a remark with a complete example.
- v3 is the latest version (v4: 404). No withdrawal or erratum on the abstract page. OpenAlex: 0 citing works.
- arXiv 2611.38585: no mention of the source; it uses Kashin representations and a degree-bounded projection. arXiv 2611.37840: no mention in the parts that I could read; fixed clip threshold.
- Web searches for errata, criticism and frequency-based clipping: nothing on this point. The search also showed SaGD (WWW 2026), node-level training without gradient clipping by its summary; I did not open it.
- Code repository: no open issue and no correction notice on its front page.

## 7. Not checked

- OpenReview (bot check), Semantic Scholar (rate limit), the NeurIPS proceedings version, closed issues and the code of the repository.
- The proof of Theorem 4.2 beyond reading it. Orders other than 2, several updates, converted (ε, δ) budgets.
- The literal cap at K = 5 with collisions in the larger graph.
- arXiv 1310.6391: abstract only. arXiv 2111.15521: Algorithm 1 through a page summary.
