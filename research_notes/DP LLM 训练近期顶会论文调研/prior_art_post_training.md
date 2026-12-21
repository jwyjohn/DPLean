# Prior art for the post-training results A1, A2, B2, B3, B4, D2, D3, F6 (adversarial novelty check, 2026-12-21)

Method: web search, then full-text download (arXiv PDFs converted with pdftotext) for the sources quoted below. Unless a line says otherwise, quotes are copied from the PDF text layer. "Read" means the relevant sections were read, not the whole paper. Items marked UNVERIFIED were not read in a primary source. Items marked "earlier notes" come from `prior_art_own_results.md`, `post_training_dp.md` or `privacy_units.md`. Absence claims ("NOT FOUND") mean only that the searches listed at the end returned nothing.

Verdict legend: KNOWN = stated in a source (or an obviously equivalent form). IMMEDIATE FROM X = a line or two from a named known theorem. NOT FOUND = no statement found.

Not rechecked here (see `docs/新结论.md`, section 0): B1, D1, the δ form 1 − Π(1 − δ_s).

Summary:

| Item | Verdict |
|---|---|
| A1 | IMMEDIATE FROM the group-privacy triangle inequality; equal-ε pure form KNOWN (partial DP, Prop. 8); label/input wording NOT FOUND |
| A2 | KNOWN as a concept (label DP is defined to give no feature protection); the explicit δ < 1 counterexample NOT FOUND, trivial |
| B2 | IMMEDIATE FROM B1, one grouping at a time; several units from one mechanism KNOWN as an idea (DPolicy) |
| B4 | IMMEDIATE FROM B1 with k = 1 and k = 2 |
| B3 | KNOWN (Kairouz–Oh–Viswanath, randomized response is the extremal mechanism) |
| D2 | IMMEDIATE FROM personalised DP + basic composition; the two-unit RLHF statement NOT FOUND |
| D3 | KNOWN (GDP composition + individual GDP accounting) |
| F6 | Standard constructions |

---

## A1. Label guarantee + input guarantee ⇒ full-record guarantee — **IMMEDIATE FROM the group-privacy triangle inequality; equal-ε pure form KNOWN; label/input wording NOT FOUND**

- **Closest source.** Ghazi, Kumar, Manurangsi, Steinke, "Algorithms with More Granular Differential Privacy Guarantees" (partial DP, ITCS 2023), arXiv 2209.04053. — https://arxiv.org/pdf/2209.04053
  - Prop. 8: if a mechanism is ε₀-DP per attribute and a record has d attributes, then "M satisfies (d · ε0 )-DP". With d = 2 (input, label) and equal parameters this is A1 in pure DP.
  - They name the proof: "an application of the group privacy property (a.k.a. the triangle inequality for Rényi divergences)". This is the same two-step chain as ours.
  - Unequal parameters: Lemma 7 allows a graph on records with edge weights; the guarantee is then the graph distance. Weight ε_L on label edges and ε_X on input edges gives ε_X + ε_L directly (my reading; they do not write this case).
  - They list label DP as a special case of partial DP. Their future work asks for a different ε_i per attribute (earlier notes).
  - §6.1 (Lemma 21) turns a learner that protects only sample coordinates into one that also protects labels, by adding randomized response on the labels. This is close in spirit. Its guarantee is per coordinate, so it is not the sum rule.
- **Arbitrary curves and Gaussian DP.** Dong, Roth, Su, arXiv 1905.02383, Lemma A.5: T(P,Q) ≥ f and T(Q,R) ≥ g give T(P,R) ≥ g(1 − f). Its proof section also gives the case with different μ: G_μ combined with G_μ′ is G_{μ+μ′}. So both "p_X * p_L" and "μ_X + μ_L" are one application of this lemma. — https://arxiv.org/pdf/1905.02383
- **(ε_X + ε_L, δ_X).** Two-line chain of the definition (pure step on the outside of the δ step). I found no source that states this mixed form. Partial DP avoids approximate DP on purpose, because of its poor group-privacy behaviour (footnote 3).
- **Related, different theorem.** "Beyond Monolithic Perturbation" (arXiv 2610.05561), Theorem 1: independent mechanisms on disjoint attribute groups, budgets ε_k; for the ℓ∞ record metric it suffices that Σ ε_k ≤ ε. This needs a product mechanism; A1 does not. — https://arxiv.org/pdf/2610.05561
- **Checked, no chain rule found (keyword search of the full text):** feature DP (arXiv 2506.19836; it proves composition of several mechanisms, Thm 3, not of several coverages); semi-sensitive features (arXiv 2401.15246 and 2406.19040); Cho and Sun (arXiv 2603.22563).
- What remains ours: the explicit label/input statement, for any grouping and any curve, with the δ-preserving order; the machine-checked proof. Do not call it a new theorem. A referee will call it group privacy over two attributes.

## A2. Perfect label DP, but no full-record guarantee with δ < 1 — **KNOWN as a concept; explicit counterexample NOT FOUND, trivial**

- Partial DP (arXiv 2209.04053) defines label DP as the case where the allowed loss is infinite when the features differ: "ε(x, x′ ) = ∞ if x and x′ differ on any attribute other than the label". That is the content of A2, by definition.
- Busa-Fekete, Muñoz Medina, Syed, Vassilvitskii (ICML 2023): earlier label-DP work has as its premise "that the features are public knowledge". — https://proceedings.mlr.press/v202/busa-fekete23a/busa-fekete23a.pdf
- Wu, Zhou, Weinberger, Guo (AISTATS 2023), arXiv 2202.12968, note the lack of protection for the feature matrix under label DP. — https://arxiv.org/pdf/2202.12968
- Semi-sensitive features (arXiv 2401.15246) and feature DP (arXiv 2506.19836) both place label DP below full DP as a weaker notion.
- "On the Pitfalls of Label Differential Privacy" (NeurIPS 2021 workshop): search snippet only, UNVERIFIED.
- What remains ours: a formal, quantified version (ε = 0 for labels; no (ε, δ) for any δ < 1). Label it "standard remark, formalised".

## B2. One label-RR mechanism, exact parameter k_j·ε for every grouping j at the same time — **IMMEDIATE FROM B1; the multi-unit idea is KNOWN**

- Once B1 holds for each grouping, B2 is the conjunction over j. No interaction between groupings is involved, so "the values do not add" has no separate mathematical content.
- **Several units from one mechanism is not a new idea.** Küchler, Viand, Lycklama, Hithnawi, "DPolicy" (IEEE S&P 2025 per search result), arXiv 2505.06747, §4.4: the system can "quantify and control the privacy guarantee associated with multiple privacy units simultaneously". Appendix A: one noise, calibrated to a main unit; the auxiliary unit's parameter comes from that unit's own sensitivity. Their units are nested in time (user-day, user-month, user). I found no crossed units (patient × annotator) and no exactness statement in the sections read. — https://arxiv.org/pdf/2505.06747
- This weakens the statement in `privacy_units.md` Q4 that nothing gives one mechanism several unit guarantees: DPolicy should be cited there too.
- Partial DP Thm 11: one Gaussian mechanism, two simultaneous guarantees (person and attribute) (earlier notes).
- **Labeler-level cost of RR.** PROPS (TMLR 2025), arXiv 2508.06783: "(ϵ, 0)-Preference DP will satisfy (kϵ, 0)-Labeler DP". Upper bound only. — https://arxiv.org/pdf/2508.06783
- LabelDP-Pro (ICLR 2024) §6 uses group privacy for RR at user level; AUP-RLHF (arXiv 2502.17515) §4.1 runs RR at ε/m for m samples per user. Neither text states exactness (keyword search).
- **Caveat that must be stated next to B1/B2/B4.** kε is exact for PURE DP only. For δ > 0 the cost of the same RR mechanism is smaller. Bun, Nelson, Stemmer, "Heavy Hitters and the Structure of Local Privacy", arXiv 1711.04740, Thm 4.2 (advanced grouposition): a group of k under pure ε-LDP costs kε²/2 + ε√(2k ln(1/δ)). RR on labels is such a mechanism. — https://arxiv.org/pdf/1711.04740
  - Our own example (500 labels, ε = 0.1, pure cost 50): with δ = 10⁻⁶ this bound gives about 14.3.
  - For 20 labels at ε = 0.5 the same bound gives about 14.3, worse than the pure value 10, so the gain appears only for large groups. The exact curve (KOV) is never worse than kε.
  - The sentence in `docs/新结论.md` B1 that no better analysis can lower the number is therefore true only for δ = 0.
- What remains ours: the "iff for all groupings at once" packaging, for crossed groupings, and the formal proof.

## B4. Annotator with 1 label, patient with 2 labels: exact parameters ε and 2ε — **IMMEDIATE FROM B1 (k = 1 and k = 2)**

- Same sources as B2. No paper found that states two different exact parameters for annotator and patient on one mechanism.
- Cho and Sun (arXiv 2603.22563) make the qualitative point that label DP suits "the preference-label annotator", while the end-user needs tuple-level privacy. They give no two-unit accounting in the text searched. — https://arxiv.org/pdf/2603.22563
- What remains ours: a clean worked example. Present it as an example, not as a theorem.

## B3. Group privacy factor k is tight for pure DP — **KNOWN (folklore; citable through Kairouz–Oh–Viswanath)**

- **Citable source.** Kairouz, Oh, Viswanath, arXiv 1311.0776, Thm 3.3 with δ = 0 and i = 0: k-fold composition of ε-DP is (kε, 0), and randomized response attains the whole region ("the privacy region under k-fold composition is exactly the region"). RR on k bits, with all k bits changed, has the same pair of output distributions as k-fold composed RR. Its likelihood ratio reaches e^{kε}. — https://arxiv.org/pdf/1311.0776
- Upper bound: Dwork and Roth, Thm 2.2 (ε-DP is kε-DP for groups of size k). They add that the gains of advanced composition "cannot" carry over to group privacy, "even when δ = 0"; no witness is given there. — https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf
- f-DP version: Dong, Roth, Su, after Thm 2.14, say that their group bound "in general cannot be improved". The appendix proof I read shows the upper bound; I did not see an explicit pure-DP witness. — https://arxiv.org/pdf/1905.02383
- zCDP version: Bun and Steinke, arXiv 1605.02065, Prop. 1.9: k²ρ, "exactly tight", attained by the Gaussian mechanism. — https://arxiv.org/pdf/1605.02065
- I did not find a textbook line that says "kε is tight for pure DP" with the RR or Laplace example written out.
- What remains ours: only the formal proof.

## D2. Reward model, then policy: annotators pay stage 1, patients pay stages 1 + 2 — **IMMEDIATE FROM personalised DP + basic composition; the two-unit RLHF statement NOT FOUND**

- **General rule.** Ebadi, Sands, Schneider (POPL 2015): a query on a subset is perfectly private for people outside it, and personal budgets add (earlier notes). D2 is this rule with two stages and two groupings. — https://ebadi.github.io/Publications/POPL2015.pdf
- **Patient side is already done in a medical RLHF paper.** Bhujel, "PrivMedChat: End-to-End Differentially Private RLHF for Medical Dialogue Systems", arXiv 2603.03054 (March 2026): "εtotal = εSFT + εRM + εPPO", because all three stages read the same dialogue corpus. Must be cited. — https://arxiv.org/pdf/2603.03054
  - Its unit is one example. Patient-level accounting is defined and left as an extension.
  - It builds preference pairs without annotators, so it has no annotator unit.
- **Wu et al. (ICLR 2024), arXiv 2310.16960.** They already name both cases: a user in at most one stage (parallel composition), or in all three (composition). "Our framework can handle both the settings"; they carry out only the first. Every person has the same role; there is no per-unit result. — https://arxiv.org/pdf/2310.16960
- Cho and Sun (arXiv 2603.22563): DP only in reward learning, policy as post-processing; they separate annotator privacy from end-user privacy in words only.
- AUP-RLHF (arXiv 2502.17515), PROPS (arXiv 2508.06783), Chowdhury et al. (arXiv 2310.19733): one unit each, on the preference labels.
- **Exact witnesses** (the two best guarantees differ): NOT FOUND for an RLHF pipeline. The witness is two independent RR stages, that is, KOV composition.
- What remains ours: the explicit two-unit statement for RLHF (annotator ε₁, patient ε₁ + ε₂ from one released policy), with strict separation when ε₂ > 0, and the formal proof. Safe label: "simple corollary, not found stated". This is the best candidate in the list for a "useful observation", not for a "new theorem".

## D3. Gaussian DP: μ² = Σ μ_s² over touched stages only — **KNOWN**

- Dong, Roth, Su, Cor. 3.3: composition of μ_i-GDP mechanisms is √(μ₁² + … + μ_n²)-GDP. A stage that does not read the group is 0-GDP for it. — https://arxiv.org/pdf/1905.02383
- Koskela, Tobaben, Honkela, "Individual Privacy Accounting with Gaussian Differential Privacy", arXiv 2209.15596: exactly this accounting per individual, and with adaptively chosen parameters (Thm 11 is the GDP form of Feldman–Zrnic Thm 3.1; Thm 12 is an individual GDP filter). Stronger than D3 in adaptivity. — https://arxiv.org/pdf/2209.15596
- Feldman and Zrnic (NeurIPS 2021): the Rényi version (earlier notes).
- What remains ours: the group (patient/annotator) phrasing and the formal proof.

## F6. Exactness witnesses — **standard constructions**

- Product of randomized responses (`coverage_chain_exact`, `pipelineN_pure_exact`): the extremal mechanism of KOV, arXiv 1311.0776. Unequal ε_s: likelihood ratios of independent RR multiply.
- Gaussian coordinates (`coverage_chain_gdp_exact`, `pipelineN_gdp_exact`): DRS Thm 2.7 and Cor. 3.3; rotation invariance of the Gaussian. Bun–Steinke Prop. 1.9 uses the Gaussian mechanism as the tight example for groups.
- Independent disclosure events (`coverage_chain_approx_exact`, `pipelineN_reveal_exact`): the "reveal with probability δ" mechanism; KOV's extremal mechanism contains the same disclosure outcome (earlier notes, C3 and C8).
- `roundRobin_load_spread_exact` and the PATE rows were outside this check (PATE: see C9 in `prior_art_own_results.md`).
- What remains ours: the formal proofs, and a witness attached to each bound.

---

## Suggested README labels

- Known, formalised here: A2, B3, D3, F6 constructions.
- Simple corollary of known results: A1, B2, B4, D2. For A1 cite partial DP and DRS; for D2 cite Ebadi et al., Wu et al. and PrivMedChat; for B2 cite DPolicy.
- "New theorem": none of these items.

## Searches and limits

- About 20 web searches: label + feature DP and sum of ε; semi-sensitive features; per-attribute to per-record DP; label DP not full DP; user-level and annotator-level label DP; exact kε for RR; multiple privacy units; two-sided or two-party DP; hospital-level plus patient-level; DP RLHF multi-stage and per-entity accounting; tight group privacy in lecture notes.
- Not reached: Vadhan's "The Complexity of Differential Privacy" (two URLs returned HTML, not the PDF), so its Lemma 2.2 and any tightness remark are UNVERIFIED. "On the Pitfalls of Label Differential Privacy" full text was not found.
- Not opened: PrivDPO (arXiv 2608.05040), Zhou–Wu–Orabona (arXiv 2505.15694), KL-regularised RLHF (arXiv 2510.13512), sparse reward estimation (NeurIPS 2026 poster), "LabelDP Leaks Privacy" (Xue et al.), Krichene et al. 2023. No citation crawl was done for partial DP or DPolicy.
