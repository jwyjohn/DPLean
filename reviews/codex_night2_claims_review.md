> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Claim | True? | New? | Fair? | Level |
|---|---|---|---|---|
| S-A | Yes, without boundedness | Appears so | Yes | Solid lemma |
| S-B | Yes | Generalization appears new | Yes | Solid lemma |
| S-C | Yes | Partially | Yes | Short note |
| S-D | Yes | **No** | Yes | Remark |
| M-0 | Yes | No | Yes | Remark |
| M-1 | Yes, excluding empty patterns | Appears so | Yes | Solid lemma |
| M-2 | Yes | Appears so | Example (a) decisive | Short note |
| M-3 | Yes | Finite separation appears new | Yes | Workshop main theorem |

**[Full referee report with proofs, source comparisons and search limitations](codex_night2_claims_review_full.md)**

## Critical findings

1. **S-D already has a public Lean proof.** The [SOTA Project](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/99d5fe0f8f9ecbcbea3342c853abe22b1d46f9ee/problems/subsampled-gaussian-privacy) published the same theorem on December 5, 2026, using Ehrhard concavity. I checked the research note, commit history and Lean theorem declarations.

2. **M-2 genuinely refutes [Conjecture 4.7](https://arxiv.org/pdf/2506.08201#page=157).** The five-index example has feasible equalities and strictly worse optimal loss. The singleton objection and example (b) establish infeasibility only.

3. **M-3 genuinely refutes the [ICLR 2026 bandwidth conjecture](https://arxiv.org/pdf/2505.12128#page=7)** under exact optimization, including two examples satisfying \(k=n/b\). The paper's asymptotic optimality theorem survives.

## Stronger results proved in the report

- **S-C.** For arbitrary nonconstant random shifts, the exact crossing interval is
  \[
  \operatorname{dist}(0,\overline{\operatorname{conv}}\operatorname{supp}(V/s))
  <\mu<
  \operatorname{ess\,sup}\|V/s\|.
  \]
- **M-1.** The sharp universal dimension threshold for largest block size \(m\) is \(\max\{r:r(r+1)/2\le m\}\). Scalar contributions already fail for a three-element block with a suitable workload.
- **M-2.** An exact necessary and sufficient condition characterizes schemas for which equality constraints preserve every full-rank workload's optimum.
- **M-3.** For fixed \(b,k\), the squared-loss ratio satisfies
  \[
  \frac{F_b}{F_{\rm all}}\sim\frac{\pi^2n}{2bk\log^2 n}.
  \]

## Verification

All nine numerical optimization values have independently checked rational bounds of width \(10^{-9}\). All four strict bandwidth separations passed.

Exact certificates · Independent verifier · Small rational witnesses · High-precision Gaussian tests

I retrieved the original papers directly and respected the temporary-directory restriction. Novelty judgments remain qualified by the search coverage documented in the report. All review files are inside `scratch/codex_night2/`. No Lean build was run.