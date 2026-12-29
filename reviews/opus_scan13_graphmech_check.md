# Referee check of round 13: a mechanism-level example for entity-level private relational learning with recomputed tuple frequencies (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 14; the file name keeps the prefix of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan14.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Source: arXiv 2506.08347v3, 3 February 2026 (HTML; main text, Appendices A and B read; start of Appendix C read).
Scripts, all mine: `scratch/night13/opus_s13_graphmech/`. No Lean file was built or changed.
Order of work: I wrote down the printed statements (`printed_statements.txt`) before I opened the scout's note. But the task message, the library file and the audit g2 already
contain the example. So this check is not blind to the example.

## 0. Verdict

**The scout's claim is correct.** For Corollary 4.1 with Eq. (3), the inequality as printed fails for these parameters and this reading.

| Statement and reading | Hypotheses met by the example? | Verdict |
|---|---|---|
| Cor. 4.1 + Eq. (3); Algorithms 1 to 3 as printed; rate `b/|Ē|` of each graph (1 and 10000/10005) | yes, it has no sensitivity hypothesis | **fails**: 9.076 > 4 |
| The same, with the factor 1/α of Def. 3.3 | yes | **fails**: 4.538 > 4 |
| The same, with one common rate for both graphs (used in the proof, Appendix B), rate 1 | yes | **fails**: 9.114 > 4, half 4.557 > 4 |
| The same, but the degree cap is literally Algorithm 1 of 2111.15521 | not at K = 5; yes at K = 10 | **fails at K = 10**, same numbers (Section 3) |
| Clip norms that are the same number in both graphs (public frequencies) | - | the example does not apply; the bound C holds |
| Frequencies computed before sampling, but from each graph's own degrees | - | **still fails** at rate 1 (Section 3) |
| Theorem 4.2 | **no**: its hypothesis "change ≤ C" is false for Algorithm 1 | not touched; stays valid as a conditional statement, as far as I checked its proof |
| Prop. 4.1 | - | separate result, already in Lean (`not_propositionFourOne`) |
| Cor. 4.1 at the paper's default rate 1e-5 with K = 5 | - | **open**; my example gives no violation there |

Two new facts from this check:
1. **A stronger and simpler test.** An exponential test replaces the event. It gives 10.754 (half: 5.377) in place of 9.076 (half: 4.538), and it needs no Gaussian tail. This makes a Lean proof short.
2. **The failure is not only near rate 1.** For each rate in (0, 1] and each σ > 0 there is a degree cap K for which the printed bound fails at order 2 (Section 4, complete proof). At small rates this K is not practical.

One correction for the project: the number 0.02184012658 in `reviews/codex_r11r12_lean_audit_g2.md`, Section 2.8, is not a lower bound (Section 2.4).

## 1. What the source prints

| Item | Printed |
|---|---|
| Def. 3.1 | Two graphs are neighbours if they differ in one node and all its edges (removal or insertion). The relation is on the input graphs, before the degree cap. |
| Def. 3.3 | (α, ε)-RDP: `(1/α) log E_Q (P/Q)^α ≤ ε`. The factor is 1/α. |
| Algorithm 1 | `freq(v)` = number of tuples **of the input batch** with v in the positive or in a negative edge. Clipped gradient: `g / max{1, 2 max-freq ‖g‖ / C}`. Output: the sum. The comment says "sensitivity C". |
| Algorithm 2 | `b k_neg` nodes, without replacement, from **all** nodes. Each is paired with a random end of the positive edge. |
| Algorithm 3 | Drop edges at random so that each degree is at most K. Rate `γ = b/|Ē|`. Each edge independently with probability γ. Batch by Algorithm 2, clipping by Algorithm 1 **on this batch**. Add `N(0, σ²C² I)`, divide by b, gradient step. Output the parameter. |
| Prop. 4.1 | Clip norm `C / max freq`. Change ≤ `(1 + |B_-(u*)|) C` for all neighbouring batches. No other hypothesis. |
| Theorem 4.2 | **Hypothesis:** `‖f(B) - f(B')‖ ≤ C` for all pairs with K insertions or removals in the first part and one replacement in the second part. Conclusion: Eq. (3) for each α ≥ 1. |
| Eq. (3) | `ε(α) = 1/(α-1) log E_{ℓ~Bin(m,γ)} Ψ_α((1-Γ_ℓ) N(0,σ²) + Γ_ℓ N(1,σ²) ‖ N(0,σ²))`, `Γ_ℓ = 1 - (1-γ)^K (1 - ℓ k_neg/n)`. The factor is 1/(α-1). |
| Corollary 4.1 | Algorithm 3 has (α, ε(α))-RDP with Eq. (3); K is the maximal node degree. **No hypothesis on the sensitivity, the rate or the loss.** The text says that Prop. 4.1 gives the hypothesis of Theorem 4.2. |

- So Theorem 4.2 is conditional and Corollary 4.1 is unconditional.
- "Recomputed" is the printed reading. The input of Algorithm 1 is the sampled batch, and nothing else is available to it.
- Eq. (3) is per iteration (the paper says this in Section 5.1). For T = 1 it is the claim for the whole algorithm.
- Small index point: the update writes Θ_{t+1} and the output line writes Θ_T. Read literally, T steps release only T - 1 updates. The example uses one released update.

**Is the example a fair instance?** Yes, in my judgement.
- `b = 10000` gives the rate 1 for the smaller graph (10000 edges) and 10000/10005 for the larger graph. These are the printed rates. A high rate is unusual, but nothing excludes it.
- K = 5, k_neg = 4, σ = 0.5, C = 1 are the paper's own defaults (Section 5.1). Only the rate and the graph are special.
- 10⁷ nodes with isolated nodes: allowed. **n = 10⁶ (the paper's default) is also enough**, with b = 1000 (Section 2.3).
- "Fixed linear tuple losses" look artificial. **They are not needed.** The paper's own hinge loss gives the same clipped gradients:
  - One real parameter Θ, start at Θ = 0. Node attribute (p, q), encoder `h = p + Θ q`, score = product `h_a h_b`, hinge margin 2.
  - u: (-1, 0). Each v_i: (0, 1). Each w_i: (1, 0). All other nodes: (0, 0).
  - The derivative of score(a,b) at Θ = 0 is `p_a q_b + q_a p_b`: -1 on (u,v_i), +1 on (v_i,w_i), 0 on padding edges. All hinge terms are active, because 2 - s⁺ + s⁻ is 1, 2 or 3.
  - Gradient of a tuple (4 negatives without special nodes): +4, -4, 0. After clipping: `+1/(2 max-freq)`, `-1/(2 max-freq)`, 0.
  - Special negatives change the gradient by at most 1 each. The sign can only be lost if all four negatives of one (u,v_i) tuple are special. This has probability below 1e-24 and changes no digit.

## 2. The example, rebuilt

Graph: u–v_i, v_i–w_i (i = 1..5), and b - 5 disjoint padding edges. P = smaller graph (u removed), Q = larger graph. X = sum before noise.

### 2.1 Smaller graph
Rate 1. If no special tuple meets a second occurrence of one of its nodes, all frequencies in special tuples are 1 and X = -5/2.
A bad event needs one of these:
- one of the 4b draws is one of the ten nodes v_i, w_i: probability ≤ 40 b/(N-1);
- one of the 20 draws of the special tuples is an end of a padding edge: probability ≤ 20 · 2(b-5)/(N-1).
For b = 10000, N = 10⁷ the sum is 0.07998. So P(X = -5/2) ≥ 0.92002. In every case X ≥ -5/2.

### 2.2 Larger graph
Let s be the number of sampled edges at u. For all negative draws, `X ≥ L(s) = s/(2 max(s+1,3)) - s/4 - (5-s)/2`.
- freq(u) ≤ s + 1. freq(v_i) ≤ 3. Other nodes: ≤ 2. So a sampled (u,v_i) tuple adds at least 1/(2 max(s+1,3)).
- If (u,v_i) is sampled, then freq(v_i) ≥ 2 in the tuple of (v_i,w_i), so this tuple costs at most 1/4. If not, at most 1/2.

| s | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| L(s) | -5/2 | -25/12 | -5/3 | -11/8 | -11/10 | -5/6 |

A simple weaker form is enough later: `L(s) ≥ -5/2 + s/3`.

### 2.3 Numbers
Event A = {noisy sum < -3.5}; `P(A) ≥ (1 - 0.07998) Φ(-2)`; `Q(A) ≤ Σ_s Bin(5,γ)(s) Φ((-3.5 - L(s))/σ)`.

| Quantity | Scout | Mine (`rebuild.py`, 30 digits) |
|---|---|---|
| P(A) ≥ | 0.0209301 | 0.02093058 (0.0209301 with the scout's rounder union bound 0.08) |
| Q(A) ≤, rate 10000/10005 | 5.00979e-8 | 5.009786e-8 |
| Q(A) ≤, rate 1 | - | 4.821303e-8 |
| log(P(A)²/Q(A)) | - | 9.0762 |
| half of it | 4.538 | 4.5381 |
| Eq. (3) at order 2 | ≤ 4 | ≤ 4 |

*Factors.* Cauchy–Schwarz gives `Ψ_2(P‖Q) ≥ P(A)²/Q(A)`. The usual order-2 divergence is `log Ψ_2`, so **it is above 9.076**. The number 4.538 is `(1/2) log Ψ_2`, the printed Def. 3.3.
The task message says "the order-2 Rényi divergence is above 4.538". This is true but it understates the result.
*Eq. (3).* `Ψ_2((1-Γ)N(0,σ²)+ΓN(1,σ²) ‖ N(0,σ²)) = 1 + Γ²(e^{1/σ²} - 1) ≤ e^{1/σ²} = e⁴` for each Γ in [0,1]. So Eq. (3) gives at most 4 for all m, n, K and rates.

**Other sizes** (rate b/(b+5); best threshold; "test" is the exponential test of Section 6):

| b | N | log(P²/Q), event | half | log, exponential test | half |
|---|---|---|---|---|---|
| 10000 | 10⁷ | 9.403 (threshold -3.95) | 4.702 | 10.754 | 5.377 |
| 1000 | 10⁶ | 8.935 | 4.467 | 9.737 | 4.869 |
| 100 | 10⁵ | 6.670 | 3.335 | 6.706 | 3.353 |
| 30 | 10⁵ | 4.542 | 2.271 | 4.463 | 2.231 |
| 20 | 10⁵ | 3.729 | 1.864 | 3.659 | 1.830 |

So b = 30 is enough for the usual factor, and b = 1000 with n = 10⁶ for the factor of Def. 3.3.

**Simulation** of the full sampler with the hinge loss (`simulate.py`, `sim_big.py`):
- b = 1000, N = 10⁶, 4000 runs: P(X = -5/2) = 0.919 (bound 0.9202, standard error 0.004). b = 10000, N = 10⁷, 1500 runs: 0.929 (standard error 0.007).
- X ≥ L(s): no violation in 4000 + 600 runs, and in 60 000 runs with b = 20, N = 300, where collisions are frequent.

### 2.4 Correction of the earlier audit
Audit g2, Section 2.8, gives 0.02184012658 as a lower bound for P(A). It counts only the first kind of collision. A negative node of a special tuple can also be an end of a padding edge; then the clip norm is 1/4 and not 1/2.
The number is in fact too large. A collision gives X ≥ -9/4, and by Bonferroni P(no collision) ≤ 0.9233. So P(A) ≤ 0.9233 Φ(-2) + 0.0767 Φ(-2.5) = 0.02148 < 0.02184.
The same applies to its value 9.16127489 as a derived bound. The conclusion of the audit does not change. The scout's union bound is the correct one.

## 3. Readings

1. **Rates.** Printed: `b/|Ē|`, different for the two graphs. Appendix B uses one γ. Both fail.
2. **Degree cap.** The degrees are at most 5, so "drop edges so that the degree is at most K" leaves the graph unchanged. This is the natural reading.
   The paper also says that the cap is the same as Algorithm 1 of 2111.15521. That algorithm keeps an edge at v with probability `K/(2 · degree)`. For u this is 1/2 at K = 5, so the graph is not left unchanged.
   Take K = 10. Then the probability is at least 1 for all nodes, no edge is lost, and all numbers stay the same, because Eq. (3) is at most 4 for every K. So the example survives, but not with K = 5.
3. **Frequencies before sampling.** This does *not* repair the bound by itself. If each graph uses its own degrees, then v_i has degree 2 in one graph and 1 in the other.
   At rate 1 the sums (without negatives) are -5/2 and -3/4, as before. The bound is right if the clip norms are the *same numbers* in both graphs (`fixedNorms_algorithmOne_le` in the library).
4. **Released quantity.** Θ after one update with known Θ_0 and η > 0. The map from the noisy sum to the parameter is a bijection, and b is the same input for both graphs. So the divergence is unchanged.
5. **Theorem 4.2.** With its hypothesis there is no conflict. I followed its coupling and convexity steps, but I did not verify every marginal formula.

**What stays valid:** Theorem 4.2 under its hypothesis; Algorithm 3 with clip norms that satisfy this hypothesis (for example constant `C/(K+2)`), or with noise for the true sensitivity. Nothing here shows that the reported budgets at small rates are wrong.

## 4. Which rates? (new)

**Numerical, K = 5, order 2** (`rates.py`, quadrature, one common rate, collisions ignored). Entry: log Ψ_2, the larger of the two directions.

| rate | σ = 0.5 | Eq. (3) | σ = 1 | Eq. (3) |
|---|---|---|---|---|
| 1 | 12.25 | 4.000 | 3.063 | 1.000 |
| 0.9 | 6.58 | 4.000 | 2.222 | 1.000 |
| 0.8 | 4.27 | 3.999 | 1.587 | 1.000 |
| 0.7 | 2.79 | 3.995 | 1.103 | 0.997 |
| 0.6 | 1.80 | 3.980 | 0.746 | 0.987 |
| 0.1 | 0.20 | 2.301 | 0.044 | 0.253 |

So for K = 5 this family violates the bound only at rates above about 0.7 to 0.8. Other graphs and other orders were not searched here.

**Proposition (every rate).** Let 0 < γ ≤ 1, σ > 0, C = 1, k_neg ≥ 0. Use one common rate γ. Then there are K and a graph with maximal degree K for which the order-2 bound of Corollary 4.1 fails, also with the factor 1/2 of Def. 3.3.

*Proof.* Take edges (u,v_i), (v_i,w_i), i = 1..K, slopes +1 and -1, and N nodes. Put `y > 0`, `x = 1 + y`, `t = 2 log x`.
1. Smaller graph: given the sampled edges, with probability ≥ 1 - c(N) no collision occurs, and c(N) → 0 for fixed K. Then X = -(number of sampled edges)/2. So `E e^{-tX} ≥ (1-c)(1-γ+γx)^K`.
2. Larger graph: tuples at u add a nonnegative amount. A sampled (v_i,w_i) costs at most 1/4 if (u,v_i) is sampled, else at most 1/2. The pairs are independent. So `E e^{-2tX} ≤ D^K`, `D = (1-γ)(1-γ+γx²) + γ(1-γ+γx)`.
3. Lemma A (Section 6): `Ψ_2(P‖Q) ≥ (1-c)² e^{-t²σ²} [(1-γ+γx)²/D]^K`.
4. `(1-γ+γx)² - D = γ y [γ + (2γ-1) y]`. This is positive for y = γ/2, because γ + (2γ-1)γ/2 = γ/2 + γ² > 0. So the bracket is a constant > 1.
5. Eq. (3) at order 2 is at most 1/σ² for every K. Let K → ∞, then N → ∞. ∎

*With the printed rates b/|Ē|:* add M padding edges and let M → ∞ with b/|Ē| → γ (b = |Ē'| if γ = 1). Both rates tend to γ and the lower bound is continuous in the rates. So the statement stays true.

Smallest K for which this test beats Eq. (3) (`anyrate.py`, c = 0.08), and the first K with a violation by quadrature:

| rate | σ = 0.5: test | quadrature | σ = 1: test | quadrature |
|---|---|---|---|---|
| 0.9 | 6 | 4 | 6 | 3 |
| 0.7 | 12 | 7 | 10 | 5 |
| 0.5 | 39 | 23 | 22 | 11 |
| 0.3 | 307 | not run | 105 | not run |
| 0.1 | 13 510 | not run | 3 827 | not run |
| 0.01 | 1.6e7 | not run | 4.6e6 | not run |

At rate 1e-5 the K of this test is far beyond real graphs. **So this says nothing about the paper's experiments.**

## 5. Prior art, importance

**Status: NOT FOUND in public.** Inside the project the example is already in audit g2, Section 2.8 (same graph, same event). The scout corrects its collision bound. Credit for the example is there, not to this round.

- Versions: v1, v2, v3 exist; v4 does not (HTTP 404 on 29 December 2026). No erratum or withdrawal note on the abstract page. The paper is in the NeurIPS 2025 proceedings (from search results).
- Citing works: OpenAlex lists 0. Semantic Scholar refused (rate limit).
- arXiv API: a query for entity-level + differentially private + relational gives only the source. I looked at the 15 results of a query for node-level DP on graphs.
- Closest new paper: 2611.38585v1 (28 November 2026, node-private gradient descent). A keyword search of its HTML finds no mention of this source.
- Code repository Graph-COM/Node_DP: last push 23 June 2025, no issues in the tracker. I did not find where the code computes the frequency ratio, so I say nothing about the code.
- Web search (3 queries), GitHub search, Zenodo, pith.science (404): no report of the failure.

**Collision risk: low to medium.** The gap is easy to see once Prop. 4.1 is tested, and node-level DP training is active.

**What it adds to the library.** The library shows that the sensitivity statement fails. A false lemma does not make the final guarantee false. This example closes that step: the released parameter itself violates the printed Rényi bound, with the paper's σ, K, k_neg and its hinge loss.
**Depth: modest.** The proof is one Cauchy–Schwarz step plus counting. Importance is medium: it is a clear warning about clip norms that depend on the batch. It is not evidence against the reported numbers at rate 1e-5.

## 6. Lean target

**Recommended: one file, about one day.** A model with 10⁷ nodes is not too heavy, because nothing is enumerated: N and b are parameters, and the proof uses only a union bound. The exponential test removes all Gaussian tails.

**Rank 1a. Lemma A (abstract, reusable).** μ, ν probability measures on ℝ with bounded support, v > 0, `P = μ ∗ N(0,v)`, `Q = ν ∗ N(0,v)`. If `RenyiLE 2 ε P Q`, then for every real t

    (∫ e^{-ta} dμ(a))² ≤ e^ε · e^{v t²} · ∫ e^{-2tb} dν(b).

*Proof.* Let r = dP/dQ and h(x) = e^{-tx}. Then ∫ h dP = ∫ h r dQ, and Cauchy–Schwarz gives (∫ h dP)² ≤ ∫ r² dQ · ∫ h² dQ ≤ e^ε ∫ h² dQ.
By independence, ∫ h dP = e^{v t²/2} ∫ e^{-ta} dμ and ∫ h² dQ = e^{2 v t²} ∫ e^{-2tb} dν. Divide by e^{v t²}. ∎

**Rank 1b. Lemma B (larger graph, every negative draw).** Edges u–v_i, v_i–w_i (i < 5) and any padding edges that do not touch u, v_i, w_i. Every node has positive degree ≤ 5. Gradient +1, -1, 0 by class of the positive edge, C = 1.
Let S be any set of sampled edges, and a_i = 1 if (u,v_i) ∈ S, else 0. For each choice of negatives in which each node is used at most once: `X ≥ Σ_i (-1/2 + a_i/3)`.
*Proof.* Each frequency is ≤ 5 + 1 = 6, so a sampled (u,v_i) tuple adds ≥ 1/12. If a_i = 1, the tuple of (v_i,w_i), if sampled, has max-freq ≥ 2 and costs ≤ 1/4. If a_i = 0, it costs ≤ 1/2.
So the pair i gives ≥ a_i/12 - (1/2 - a_i/4) = -1/2 + a_i/3. ∎

**Rank 1c. Lemma C (smaller graph, all edges sampled).** b edges, negatives = a uniform injection `Fin b × Fin 4 ↪ V'`, |V'| = N'. Then P(X = -5/2) ≥ 1 - (40 b + 40 (b-5))/N'.
*Proof.* For a uniform injection, P(draw j = x) = 1/N' (compose with a transposition). Union bound over the pairs (any draw, special node) and (draw of a special tuple, padding end). Outside this event each node of a special tuple has frequency 1, so each of the five tuples gives -1/2. ∎

**Theorem (literal instance).** σ = 1/2, C = 1, k_neg = 4, K = 5, b = 10000. Larger graph: N = 10⁷ nodes, 10005 edges, each sampled independently with γ = 10000/10005. Smaller graph: u removed, 10000 edges, rate 1. Negatives: uniform without replacement.
Let P, Q be the laws of (sum + N(0,1/4)) for the smaller and the larger graph. Then `¬ RenyiLE 2 ε P Q` for each ε ≤ 8.
In particular Eq. (3), which is ≤ 4 at order 2, fails with the factor 1/(α-1) and with the factor 1/α.

*Proof.* Take t = 6, v = 1/4, p = 0.92.
1. Lemma C: ∫ e^{-6a} dμ ≥ p e^{15}.
2. Lemma B and independence of the five edges at u: ∫ e^{-12b} dν ≤ Π_i E e^{6 - 4a_i} = e^{30} (1 - γ + γ e^{-4})⁵.
3. Lemma A: p² e^{30} ≤ e^ε e^{9} e^{30} (1 - γ + γe^{-4})⁵, so e^ε ≥ p² e^{-9} (1 - γ + γe^{-4})^{-5}.
4. 1 - γ < 0.0005 and e^{-4} < 0.0184, so the bracket is < 0.0189 and its fifth power is < 2.42e-9. Also e^{-9} > 1.23e-4 and p² > 0.846. So e^ε > 4.2e4 > e^{8} (= 2981). ∎
5. Eq. (3): `1 + Γ²(e⁴ - 1) ≤ e⁴` for 0 ≤ Γ ≤ 1, then average over ℓ. State it for the closed form 1 + Γ²(e⁴ - 1); the Gaussian integral behind it is `E_{N(0,v)} (dN(1,v)/dN(0,v))² = e^{1/v}`.

**Minimum deliverable** (if the sampler takes too long): Lemma A, Lemma B, and the theorem in the reading "common rate 1", without padding edges.
Then the graphs have 10 and 5 edges, the batch is all edges, and only the negatives are random: 20 draws in the smaller graph, P(X = -5/2) ≥ 1 - 200/N'. Lemma B with all a_i = 1 gives X ≥ -5/6 always.
With t = 6 this gives e^ε ≥ p² e^{-9} e^{20} = p² e^{11}, so every ε ≤ 8 fails for N' ≥ 1000 (p ≥ 0.8, p² e^{11} > 3.8e4).
Label it honestly: with the printed rate b/|Ē| the two graphs cannot both have rate 1 for the same b. This is the common-rate reading of Appendix B.
A *deterministic* choice of negatives is not needed, and I advise against it, because Algorithm 2 draws them at random.

**Rank 2 (optional).** The proposition of Section 4 for every rate. It reuses Lemma A. Extra work: products over i, and the limit K → ∞. About half a day more.

**Library lemmas that help.**
- `RenyiLE` in `DPLean/Renyi/Basic.lean`. Use this, not `finRenyiDiv` (it is for finite output sets). Its factor is 1/(α-1): `RenyiLE 2 ε` means Ψ_2 ≤ e^ε. So Def. 3.3 with ε = 4 is `RenyiLE 2 8`.
- `RenyiLE.measure_rpow_le` (same file) is the event form. It is a model for the proof of Lemma A, and a fallback.
- `EdgeTuple`, `algorithmOne`, `freq`, `halfMaxRule`, `clippedSum`, `freq_mono` in `FrequencyClipping.lean`; `clip` and its lemmas in `DPLean/Core/Sensitivity.lean`.
- The pattern for Gaussian exponential moments: private lemma `lintegral_exp_gaussian` in `DPLean/Sampling/RandomRoundsBound.lean` (it uses `mgf_gaussianReal`). Mathlib: `ENNReal.lintegral_mul_le_Lp_mul_Lq` for Cauchy–Schwarz, `Finset.prod_add` for the Bernoulli product. I did not compile anything.

**Suggested wording.** "Corollary 4.1 of arXiv 2506.08347v3 has no sensitivity hypothesis. For one released update with σ = 1/2, K = 5, k_neg = 4 and sampling rates 1 and 10000/10005, the inequality as printed fails at order 2, when the tuple frequencies are computed in the sampled batch.
Theorem 4.2 assumes a sensitivity bound and is not affected. We have no violation at the sampling rate of the experiments."

## 7. Not read, not checked

- OpenReview, the proceedings version, the PDF, v1 and v2 in this round, the rest of Appendix C, Appendices D to F.
- The citation list at Semantic Scholar. The code only by keyword.
- Converted (ε, δ) budgets, several steps, orders other than 2, small rates with K = 5.
