> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

[Referee report and complete proofs](codex_night2_audit_group_review_full.md) · Novelty review and numerical evidence

| Claim | True? | New? | Level |
|---|---|---|---|
| Theorem 1 | Yes | Likely | Workshop main theorem |
| Theorem 2 | Yes | Likely | Short note |
| Theorem 3(a) | Yes | Close to folklore | Solid lemma |
| Theorem 3(b,c) | Yes | Likely | Workshop main theorem |
| Corollary 4 | Yes | Possibly | Remark |

**Theorem 2 admits a stronger result.** For fixed positive \(r,\sigma\), the optimal bidirectional zCDP budget equals \(\rho/2\) for every sufficiently large count. This establishes a genuine factor-of-two improvement for Algorithm 1 under the repaired utility requirement. Complete additional proof.

Theorem 1 passed 116 independent linear programs and 15,380 exact ordered-neighbor checks. Theorem 3 also admits strictly better bounds below its critical order at fixed positive privacy budgets.

I screened all 184 problems in the linked Continuable Intelligence repository. No matching result appeared. Novelty remains provisional.

All files are inside `scratch/codex_night2b/`. No Lean build was run. The proofs have mathematical and numerical verification only.