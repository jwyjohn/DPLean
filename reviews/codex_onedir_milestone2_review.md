## Major findings

1. **Invalid use of single-point certificates.** `docs/单向定理与猜想12.md:144,226,228,244`, `DPSGD.lean:245,265`, `PatientSGD.lean:193,211`, `ProfileSGD.lean:448`.

   Lean requires a certified bound on the **scalar dominating pair**. A valid DP guarantee for a particular training algorithm is insufficient.

   I independently constructed a counterexample with two steps, one record, \(q=\sigma=C=1\), and contributions \(1\) and \(\mathbf1_{\{0<x<1\}}\), where \(x\) is the first output. Both directions satisfy \((2,0.03)\)-DP. Taking \(\mu=1.07\) gives:

   | Quantity | Actual | Claimed bound |
   |---|---:|---:|
   | \(H_0\) | 0.476805 | 0.407350 |
   | TPR at FPR 0.261598 | 0.738402 | 0.666974 |

   **Fix.** Require the reported point to certify `removeCurve`, `patientCurve` or `profileCurve`. Correct the model-card and audit claims accordingly.

2. **Missing multigroup assumptions.** `ProfileSGD.lean:6–22,421–433`, documentation lines 172–174, 183.

   Monotonicity of each sensitivity profile is essential. A singleton group with \(K=2,q=\sigma=1\), aggregation \(F(S)=\mathbf1_{\{A\subseteq S\}}\), and profile \((0,1,0,\ldots)\) satisfies the documented sensitivity inequality but predicts zero divergence. The actual divergence at zero is 0.382925.

   **Fix.** Require monotonicity. State attainment for one group of exactly \(K\) units, with \(s_t(0)=0\) and a unit vector. Simultaneous attainment remains unproved.

3. **Adaptive transcript mischaracterized.** `DPSGD.lean:6`, `PatientSGD.lean:7–10`, documentation lines 60–62, 164, 220.

   Adaptive outputs can be dependent. The scalar product distributions provide sharp worst-case bounds over admissible algorithms. A fixed algorithm can have larger addition divergence.

   **Fix.** Distinguish the actual transcript from its dominating pair.

4. **Verification instructions omit this milestone.** Documentation lines 265–275, `scripts/AllAxioms.lean:1–20`.

   I verified that importing `DPLean` currently imports **zero** `OneDirection` modules. The script reports aggregate counts and exceptions.

   **Fix.** Explicitly import the four terminal modules used in the audit.

5. **Unsupported Theorem 5 claim.** Documentation lines 19, 206, 215.

   No corresponding declaration exists in the reviewed modules. The referenced multigroup paper leaves this question open. Mark its status separately.

## Minor findings

* **Documentation lines 124–130, 158.** Include the zero-parameter GDP profile, require \(H_\varepsilon<1\) for general existence, and allow constant implied parameters and equality under extrapolation.
* **Lines 104–114.** The formal argument uses bounded-shift truncation, smoothing, weak payoff comparisons and a separate case for \(\varepsilon=0\).
* **Lines 200–202.** The displayed losses are first-order terms. Large sampling rates suffice. Necessity is unproved.
* **`Kahane.lean:8–18,31–33`.** The probability likelihood interpretation requires normalized nonnegative weights. The formal results establish call and put comparisons.
* **`ImpliedParameter.lean:8–9`.** The actual argument order is `impliedGDP P Q ε`.

Complete sentence-level findings, exact references and fixes (local file, not included)

## Paper faithfulness

**`not_substitution_conjecture` correctly refutes Section 8.**

The dataset domain, ordered adjacency, event supremum, independent sampling and Gaussian variance agree with Section 2. `worCurveRemove_eq` establishes the required Proposition 9 comparator over datasets of sizes \(m+1,m\), with common batch size \(b\le m\). The substitution witness uses two datasets of size \(m+1\).

For \(n=20,b=19,k=2,\sigma=1,\varepsilon=0\), my independent calculation gives:

| Quantity | Value |
|---|---:|
| Substitution witness | 0.809984954029 |
| Exact removal curve | 0.804669376895 |
| Gap | 0.005315577135 |

The substitution witness follows from the event \(x+y>0\). I computed removal by conditional Gaussian integration of the positive likelihood-ratio difference. The documentation's numerical example is correct.

**All three major Milestone 1 mathematical findings are resolved.** The project now establishes the paper-level curves, fixed attaining witnesses, the actual worst-case removal comparator, and existence and uniqueness through `gdpProfile`, including \(\mu=0\).

## Mechanisms and trust

The mechanisms correctly represent Poisson sampling of prebounded contributions, adaptive noisy transcripts, patient-level record removal and general aggregation with group deletion.

* The principal theorems enforce \(0\le q\le1\) and \(\sigma>0\).
* Raw definitions permit invalid rates and oversized batches. Scratch tests confirmed mass 2 for a one-unit mask at \(q=2\), and zero measure for an oversized batch.
* \(T=0\) produces identical empty transcripts. Empty datasets have no removable record. Empty groups produce identical laws.
* Zero-dimensional output spaces satisfy the upper bounds but cannot supply the unit vector required for attainment.

All eleven files passed individually. I also recompiled all twenty `OneDirection` modules into scratch.

**All 20 requested `#print axioms` checks returned exactly** `propext`, `Classical.choice`, `Quot.sound`. The directory-wide check covered 557 theorem declarations with no additional axioms. No proof holes, unsafe declarations, native decisions, misleading notation or unsound instances were found.

I independently reproduced all five numerical table rows at their displayed precision.

No project files were edited. No `lake build` was run.

## Final verdict

**Accept Milestone 2's formal mathematical results for positive noise. Require documentation corrections before publication**, especially the single-point certificate and multigroup claims.