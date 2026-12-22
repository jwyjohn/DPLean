## Major findings

**1. Ganesh’s conjecture needs a precise reading.** `ThreeNorm.lean:8–17,325–355`, docs lines 281, 287, 292, 302.

[Ganesh §3.2](https://arxiv.org/pdf/2508.15089) uses one-sided indistinguishability for real ε. The conjecture prints the distributions in the opposite order from its preceding proof and Lean.

| Ordered family | ε ≥ 0 maximizer | ε ≤ 0 maximizer |
|---|---|---|
| Data first, as in Lean | (2C,C) | (0,C) |
| Zeroed first, as printed | (C,0) | (C,2C) |

- Part (1) is **false** under [Zhu, Dong, Wang, Definition 7 and Proposition 8](https://arxiv.org/pdf/2106.08567). Abstract tight dominating pairs always exist. `glue_isGreatest` supplies an explicit one.
- Part (1) is **true** when restricted to a single feasible shift pair, for \(0<q<1\). I verified the required strictness in Strict.lean (local file, not included).
- Part (2) is **true** under Lean’s ordered maximum interpretation.
- Literal “either pair suffices” is **false**. At \(q=1/2,\epsilon=\log 2,\delta=0\), `(0,C)` passes and `(C,0)` fails. Even the maximum fails for the printed order at negative ε.

**2. Truncation scope.** Docs lines 279, 332.

Ganesh’s Algorithm 1 returns the noisy sum. The dominating experiment reveals \(S_{\rm others}\ge B\), which differs from actual overflow. The improved pair applies to its second branch. Exact accounting for general truncated sampling, including public overflow, remains unresolved by these files.

**3. Numerical attainment.** Docs lines 243, 247–255, 259.

The nine-pair Bellman calculation does not establish that a concrete training achieves the displayed ε. The discretization can overestimate the restricted optimum. Label this column as a numerical estimate.

## Independent numerical verification

I recomputed all five rows using FFT in both directions and independently checked the maxima through characteristic-function inversion. The methods agree to three decimals.

| q | σ | T | (2C,−C) | Combined | Lower | Poisson |
|---|---|---|---|---|---|---|
| .01 | 1 | 100 | 6.540 | 5.076 | 5.060 | .718 |
| .01 | 1 | 1000 | 13.749 | 10.499 | 10.369 | 1.828 |
| .01 | 2 | 1000 | 2.277 | 1.273 | 1.205 | .622 |
| .05 | 2 | 1000 | 14.570 | 6.845 | 6.315 | 3.700 |
| .02 | 1.5 | 2000 | 12.604 | 7.647 | 7.271 | 2.859 |

**Minor.** Docs lines 312–316, 327–332 need numerical corrections or explicit discretization errors. The largest relative gap above the lower bound is 8.39%.

## Lean verification

All four files passed `lake env lean`. All twelve requested declarations depend exclusively on `propext`, `Classical.choice`, and `Quot.sound`.

No trust violations or substantive vacuity found. Both sampling models, adaptive transcripts, noise scaling and `nested_product_not_tight` quantifier order are correct.

## Stronger mathematics

For every finite ε and \(T\ge2\), with nondegenerate parameters,

\[
H_\epsilon(A^{\otimes T})
<
\sup_{\mathrm{adaptive}}H_\epsilon
<
H_\epsilon(G^{\otimes T}),
\]

where \(A=(2C,C)\) and \(G\) is the combined pair.

The upper gap follows from incompatible equality conditions, unbounded suffix privacy-loss tails and compactness. The lower gap follows by switching to `(0,C)` in the final step whenever accumulated privacy loss exceeds ε.

Consequently, `(2C,C)` is exact for one forward step at ε ≥ 0. Its product is strictly suboptimal throughout the finite ε range for adaptive training with \(T\ge2\).

Full referee report with sentence-level findings and fixes (local file, not included) · Axiom results (local file, not included) · FFT code (local file, not included) · Independent inversion (local file, not included)

**Final verdict: Lean passes. Major documentation revisions required.** No project files edited. No `lake build` executed.