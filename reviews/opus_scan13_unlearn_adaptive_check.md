# Referee check of round 13: adaptive noise and reused checkpoints for patient withdrawals (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program. Section 2 of the review is omitted in this copy: it reviews a candidate that was not used.

Model: claude-opus-5-6, independent instance, review-only.

Scope: Sections 1 and 4 of `scan13_unlearn1.md`. Sections 2 and 3 were not read. My scripts and my notes on the sources are in `scratch/night13/opus_s13_unlearn_adaptive/`.

## 0. What the sources print (written down before the note was opened)

### 0.1 arXiv 2610.11628v1
- It exists. Title: "Minimax Gaussian Mechanisms for Continual Machine Unlearning". Authors: Qi Kuang, Yin Xia. 8 October 2026, stat.ML and cs.LG, one version.
- **Setting (2.1).** The data D are fixed. Deleted sets S_1 ⊂ S_2 ⊂ ... have at most M records in total. A policy picks the next batch from earlier deletions and earlier releases.
- **Pair compared (2.2).** P is the law of all noisy one-step Newton releases. Q is the law of all noisy exact-retraining releases. Both use the same D, the same policy and the same noise rule, each on its own history. No neighbouring data sets occur.
- **Certificate (1).** Given D, both trade-off functions T(P,Q) and T(Q,P) are at least G_μ, for each policy. "(δ_n, μ)-Gaussian certifiable" means: this holds for all D in a set of probability at least 1 − δ_n.
- **Mechanisms (2.4).** IND adds N(0, τ_t² I). RW adds a random walk with increments N(0, σ_t² I). Both variances may already depend on D, on past requests and on past releases.
- **Residuals.** e_S = Newton fit minus exact fit. Bounds: ‖e_S‖ ≤ r(S), and ‖e_B − e_A‖ ≤ d(A,B). The count bound is r(m) = r(1)·m². This form is printed (S.6.5).
- **Proposition 3.5.** Among IND variances that may depend on past releases, and under the *sufficient* budget Σ r_t²/τ_t² ≤ μ² on each path, the least worst-case variance is R/μ², with R = max over paths of Σ r_t². The proof (S.6.2) covers adaptive variances. For RW the value is D/μ², with D = max (Σ d_t)².
- **Theorem 4.4.** For a joint Gaussian noise with covariance Σ fixed before release, on paths of single deletions, certificate (1) holds for all residual assignments and all policies iff uᵀΣ⁻¹u ≤ μ² for each assignment and path.
- **Proposition 4.5.** Hypotheses: Assumptions 3.1–3.3, M = o(n/polylog n), D in the good set. The noise measure is λ_max of the *marginal* block Σ_tt. For U_0 (residual bounds only) the optimum is R/μ², attained by IND. For U_Δ (increment bounds) with count bounds it is D/μ², attained by RW. For the intersection RW is asymptotically optimal. With set bounds the U_Δ value is known only up to a (log M)² factor. The U_0 lower bound averages uᵀΣ⁻¹u over random signs and uses (Σ⁻¹)_tt ⪰ (Σ_tt)⁻¹.
- **Open question (Section 6).** Find the optimal variance when the noise covariance may depend on deleted records and on earlier releases.

### 0.2 arXiv 2504.13774v2 (source of Section 4)
- It exists. "DP2Unlearning", Al Mahmud, Jebreel, Domingo-Ferrer, Sánchez, 18 July 2025, journal Neural Networks.
- Stage A trains a base model with ε-DP (DP-MLM) or (ε,δ)-DP (DP-SGD) and keeps it. Stage B fine-tunes on all raw data *without* DP and deploys that model until the first request. Stage C, for each request, goes back to the base model and fine-tunes on the retained data.
- **Proposition 1.** Stage C satisfies ε-DP, or (ε,δ)-DP. The proof is one sentence: post-processing.
- The text does not say who chooses the request, or that the request is independent of the deployed model. It gives no neighbour relation for the forget set and no group term.

## 1. Section 1: adaptive publication noise under separate residual bounds

### 1.1 Is it a case of the open question?
Yes, a fair case. It is the case U_0: residual bounds only.
- It answers: adaptive covariance gives no gain for U_0.
- It leaves open: U_Δ and U_0 ∩ U_Δ. The authors' own adaptive gain of order (log M)² is in exactly these classes. So the difficult part of the question is untouched.
- In the source both bounds are always available, and RW then beats IND. With r(m) = m² and the idealised increments 2m − 1, the peak variances (IND against RW) are 98 / 81 at M = 3, 25,333 / 10,000 at M = 10, and 2,050,333,330 / 100,000,000 at M = 100. The last ratio is 20.5. U_0 is thus the case that the source advises against.
- I expect the authors to accept it as a remark or a corollary for U_0. I do not expect them to call it an answer to their question.

"The rule cannot see the current residual" is natural. In Proposition 4.5 the covariance is also fixed while the residual assignment varies. A publisher that knows the residual can subtract it and needs no noise. The restriction does not remove a real difficulty.

One mismatch: the scout caps the *conditional* variance at each history. The source measures the *marginal* variance. Section 1.4 repairs this.

### 1.2 Line-by-line check: the statement is correct
**Upper bound: correct.** Let R_v be the largest remaining sum below node v. The policy picks an edge to S from past data. The release costs r_S/√V. The rest costs at most √(R_S/V), a constant that does not depend on the release. Since r_S² + R_S ≤ R_v, two-stage composition with *fixed* parameters is enough. No theorem on fully adaptive budgets is needed. Policies with an independent seed follow by conditioning on the seed.

**Lower bound: correct.**
- F_s is a finite sum of measurable functions of y, because the rules are measurable. It is well defined under Q also.
- Under P_s the terms (⟨v, y_t − b_t − d_{t,s}⟩ − s_t r_t)/a_{t,s} are N(0,1) given the past. So they are i.i.d. N(0,1), also when a_{t,s} depends on the transcript. Hence F_s ~ N(0,R).
- The certificate holds for each pair (P_s, Q) and each event. So the event may depend on s. This gives Q(F_s > x) ≤ Φ(μ − x/√R) for each s, and E_Q F_s ≤ μ√R.
- Signs. At fixed y, summand t contains s_1, ..., s_t only. Flipping s_t alone does not change d_{t,s} or a_{t,s}, so the linear part cancels in pairs. Later summands do depend on s_t. This is harmless: the average is linear, and each summand uses its own flip.
- **Exact place of the restriction:** the cancellation in summand t. If d_t or a_t depends on s_t, the pair does not cancel.
- The scout's sentence on integrability is enough.

### 1.3 Attempts to break it
`ref_attack.py`: two steps, one dimension. ρ(y₁) (correlation) and a(y₁) (scale) are free piecewise-linear functions with four knots. The search has 6 starts of Nelder–Mead. For each policy I computed the smallest GDP parameter over all signs, both orders and 17 values of e, by Gauss–Hermite quadrature.

| (r₁, r₂, V) | independent noise μ | best adaptive μ, pathwise cap | best adaptive μ, marginal cap |
|---|---|---|---|
| (1,1,2) | 1.0000 | 1.0078 | 1.0046 |
| (1,2,5) | 1.0000 | 1.0184 | 1.0018 |
| (2,1,5) | 1.0000 | 1.0096 | 1.0073 |
| (1,1,1) | 1.4142 | 1.4493 | 1.4207 |

No policy beat independent noise. The search is small; the proof carries the claim.

### 1.4 A shorter proof and a stronger statement (mine)
1. μ-GDP implies KL(Q‖P) ≤ μ²/2. Reason: KL(Q‖P) = ∫₀^∞ [H_e(Q,P) + exp(−e) H_e(P,Q)] de is increasing in each hockey-stick value, and it equals μ²/2 for the Gaussian pair.
2. Chain rule under Q. Step t costs at least ½ E_Q[(δ_t − s_t r_t)² / a_{t,s}²], where δ_t = d_{t,0} − d_{t,s} (projected on v). The extra terms from unequal variances are nonnegative.
3. Average over s_t. If δ_t does not depend on s_t and a² ≤ V, then the average of (δ_t − s_t r_t)²/V is (δ_t² + r_t²)/V ≥ r_t²/V. Sum: R/V ≤ μ².

This gives two facts that the scout does not have.
- **The covariance may see the current residual, and even later ones.** Only the mean shift d_t must not see it. A one-step check (r = 1, a = 1, reference scale 0.8, 0.9, 1, 1.1) gives μ = 1.55, 1.30, 1.00, 1.20, never below 1.
- **A cap on the marginal variance is enough** when C_t depends on past requests and releases only. Then E_Q Σ r_t²/a_t² ≤ μ², and Jensen gives Σ r_t²/E_Q[a_t²] ≤ μ². Since Var_Q(Y_t) ≥ E_Q[a_t²], the bound holds for the source's own noise measure, taken in the reference experiment. The scout's F_s also gives this: E_Q Σ r_t²/a_t ≤ μ√R, then Jensen for x^(−1/2).

If the result is used, use this form.

### 1.5 More than Proposition 4.5?
A little more.
- Proposition 3.5 already treats output-dependent IND variances, but under the sufficient budget. Proposition 4.5 treats the exact certificate, but with fixed covariance. The scout joins the two. The note does not say that Proposition 3.5 already covers adaptive variances; it should.
- The sign average is the idea of the source's own proof. The new step replaces the quadratic form by a test statistic or by KL. With "GDP implies KL ≤ μ²/2" and the chain rule it is half a page.
- I did not find the statement in print. The tools are standard. Status: exact statement NOT FOUND; mathematically FOLLOWS EASILY from Proposition 4.5.

### 1.6 Numbers
Rebuilt: 1 + 81 = 82; 16 + 81 = 97; 81; 1 + 16 + 81 = 98. All agree.
- For a hospital: with this accounting, one joint release for both patients needs 81 units of noise variance, and three separate releases need 98.
- r(m) = m² is reasonable in *shape*, since the source prints r(m) = r(1) m². The scale r(1) = 1 is arbitrary. The note calls the bound "stipulated" and does not mention this support.
- 82 and 97 assume that the path is known before the first release. If it is not known, the publisher must use 98.
- The gain is small, and RW would give about 81 without joint release.

### 1.7 Prior art
- OpenAlex: 0 citing works for 2610.11628.
- The Emergent Mind page of the open problem shows no answer and no follow-up. Its links go to other problems.
- 2611.03445 (sequential Newton–CG unlearning): fixed isotropic noise, no lower bound for noise, adaptive requests left for later. It does not cite the source (first half of the page read; the reference list was reported by the page tool).
- 2610.17993, 2610.02268, 2612.20490: abstracts only. None states this result.
- Smith–Thakurta (2210.17520) and Koskela et al. (2209.15596) give the upper direction for adaptive budgets (seen in search results only).
- arXiv title search "unlearning", November and December 2026: about 100 titles, none on this subject. "Certified unlearning" and "unlearning differential privacy" lists: none.

### 1.8 Value
A publisher that has *only* level bounds can stop looking for clever output-dependent filters: the gain is 0 %. A publisher with increment bounds should use RW, which saves a factor of about M/5. **Importance: medium at most** (the scout says high). **Collision risk: high**: the question is public and the proof is short.

## 2. Section 4: a request selected from a reused checkpoint

(This section is omitted in this repository. It reviews a candidate that was not used in the library.)

## 3. Verdicts

| Claim | Correct? | Status | Importance | Collision |
|---|---|---|---|---|
| S1: optimum R/μ² for adaptive noise, U_0 | yes, both directions | exact statement NOT FOUND; FOLLOWS EASILY from Prop. 4.5; 3.5 and 4.5 are KNOWN | medium at most | high |
| S1: "answers the U_0 case of the open question" | yes, the easy case; U_Δ open | — | — | — |
| S1: 82, 97, 81, 98 | yes | arithmetic | small | — |
| S1, stronger form (1.4) | proved on paper here | NOT FOUND | medium | high |
| S4: slack 1 − (1/n − D)₊/B | yes | effect KNOWN; formula NOT FOUND; upper bound FOLLOWS EASILY | small | medium |
| S4: a printed statement is refuted | not claimed; correct not to claim | — | — | — |

## 4. Lean targets

### Rank 1 (recommended, if the project wants an unlearning result): fixed horizon, scalar, innovations instead of kernels
The transcript kernels make the scout's version expensive. They are not needed for the lower bound. State the Gaussian law through the innovations. The estimates below are judgments, not measurements: about 250 to 400 lines for L, 60 to 120 for U.

**Data.** T : ℕ; r, b : Fin T → ℝ; μ ≥ 0; V > 0. Signs s : Fin T → Bool, with sg(s t) = ±1. Rules d, a : Fin T → (Fin T → Bool) → (Fin T → ℝ) → ℝ. Probability measures P s and Q on Fin T → ℝ.

**Hypotheses.**
- (meas) For each t and s, d t s and a t s are measurable in y.
- (pos) 0 < a t s y, and (cap) (a t s y)² ≤ V.
- (blind) d t (flip t s) y = d t s y and a t (flip t s) y = a t s y. This says "the rule at step t does not see the sign of the current residual".
- (innov) The map y ↦ (t ↦ (y t − b t − d t s y − sg(s t)·r t)/a t s y) sends P s to Measure.pi (fun _ => gaussianReal 0 1).
- (cert) For each s, Indist (Curve.gdp μ) (P s) Q.

**Theorem L.** Σ_t (r t)² ≤ μ² · V.

Predictability in y is not needed for L. Its docstring must say that for predictable rules (innov) is the conditional Gaussian law. Only one direction of the certificate is used.

**Theorem U.** With d = 0 and a = √V: if Σ (r t)² ≤ μ² V, then for each u with |u t| ≤ r t the product laws N(b + u, V) and N(b, V) are SymIndist (Curve.gdp μ).

**Proof of L.**
1. Put R = Σ r_t². If R = 0 the claim is clear. Let ξ_t be the innovation and F_s = −Σ_t sg(s t) r_t ξ_t. By (innov), F_s has law N(0,R) under P s: a finite linear combination of independent normal variables.
2. For real x, P s {F_s > x} = Φ(−x/√R). By (cert) and `Curve.gdp_stdNormalCDF`, Q{F_s > x} ≤ Φ(μ − x/√R), which is the tail of Z ~ N(μ√R, R).
3. Step 2 for x ≥ 0 bounds ∫F_s⁺ dQ by ∫Z⁺ (layer cake). For x < 0 it gives Q{F_s ≤ x} ≥ Pr(Z ≤ x), so ∫F_s⁻ dQ ≥ ∫Z⁻. Apply the test bound to {−F_s > x} for ∫F_s⁻ dQ < ∞. So F_s is Q-integrable and E_Q F_s ≤ E Z = μ√R.
4. Fix y. Write F_s(y) = Σ_t [ −sg(s t) r_t (y_t − b_t − d t s y)/a t s y + r_t²/a t s y ]. Sum over s. For each t the involution flip t cancels the first part, by (blind).
5. The second part is at least r_t²/√V, by (cap). So 2^(−T) Σ_s F_s(y) ≥ R/√V for each y.
6. Integrate over Q: R/√V ≤ μ√R. So √R ≤ μ√V. Square.

**Proof of U.** A fixed path is one Gaussian shift in dimension T, of length √(Σu_t²)/√V ≤ μ. Then map to the coordinates.

**Library.** `gdp_stdNormalCDF`, `stdNormalCDF_neg`, `Curve.gdp_mono`, `Indist.gdp_symm`; the use of `lintegral_eq_lintegral_meas_lt` in `Core/Indist.lean` (`approx_lintegral_le`) as a pattern for step 3; for U `isoGaussian_isGDPNoise`, `gaussian_mechanism_gdp_iso`, `gaussianReal_prod_shift_indist` (pattern), `gaussianReal_gdp_iff`. Mathlib: `gaussianReal_add_gaussianReal_of_indepFun`, `iIndepFun.hasGaussianLaw_fun_sum`, `Finset.sum_involution`, `integral_eq_lintegral_pos_part_sub_lintegral_neg_part`.

**Minimum deliverable.** L and U together, for a fixed path of requests, both scalar. The docstring must say: U_0 only; fixed path in U; the source proves the fixed-covariance case; increment bounds stay open.
**Cheap extension.** Policies: with count bounds and single deletions, the radius at step t is r(t) for every patient. So `runStages_indist_gdp` with fixed parameters r(t)/√V covers all adaptive policies.
**Worthwhile extension.** Replace (cap) by ∫ (a t y)² dQ ≤ V with a independent of s. Step 5 becomes Jensen for x^(−1/2).
**Cheaper alternative.** T = 2 with explicit rules ρ(y₁), a(y₁) as in `ref_attack.py`. I see little saving, because steps 2 and 3 do not depend on T.

Is the cost acceptable? With innovations, yes. With transcript kernels, stopping and trees (the scout's 750 to 1150 lines), no: the value does not pay for it.

### Rank 2 (not recommended; only as a small lemma): selected request
**Statement.** ι a finite type with n ≥ 1 elements; X a finite type; P, Q_i probability vectors on X; B ≥ 1, D ≥ 0; P(T) ≤ B·Q_i(T) + D for all T and i; J a probability vector on ι × X with X-marginal P; p_i the ι-marginal of J. Then for each E ⊆ ι × X: J(E) − Σ_i p_i Q_i(E_i) ≤ 1 − (Σ_i p_i² − D)/B.
**Proof.** z_i = J({i} × E_i) ≤ min(p_i, P(E_i)). So Q_i(E_i) ≥ (z_i − D)/B. The sum of z_i(1 − p_i/B) + p_i D/B is at most the sum of p_i(1 − p_i/B) + p_i D/B, because 1 − p_i/B ≥ 0. Use Σp_i = 1.
**Library.** `Curve.approx_pow` and `Indist.trans` give B and D from single edges.
**Minimum deliverable.** This inequality (about 80 to 150 lines), *with* the example A = 1, d = 0 (slack 1 − 1/n). Without the example the reader gets a wrong idea of the number.

## 5. Not checked
- Assumptions 3.1–3.3, Theorems 3.4, 3.6 and 4.1, and the (log M)² construction of the source.
- The vector case by computation. I checked the projection argument on paper only.
- The scout's scripts (not run, not opened) and the scout's 0.932 search ratio.
- Sharpness of 1 − (Σp_i² − D)/B for nonuniform p with k ≥ 2.
- The October 2026 title list after 2610.31075 and its earlier part; cs.LG, cs.CR and stat.ML day listings (I used the arXiv title and abstract search).
- Zenodo, pith.science, GitHub beyond one file, personal pages.
- Full texts of 2610.04310, 2610.17993, 2610.02268, 2612.20490, 2210.17520, 2209.15596; the second halves of 2611.03445 and 2210.08911; the last part of 2106.04378.
- "GDP implies KL ≤ μ²/2" was derived here, not looked up in a source.
- Not opened: PDF files, OpenReview, ePrint, Google Scholar, Project Euclid. One arXiv API query was refused (429).
- No Lean was run. Line counts are judgments.

## 6. Order of work
I read source 1 in full detail for the parts above before I opened the note. For source 2, I first took only its link and the words "Sections 4.1 and 4.2, Proposition 1" from the note by a text filter. Then I read the source, wrote it down, and only then read Section 4. While locating the sources I also saw the section headings of the note.
