# Referee check of round 13: binary teacher votes with Gaussian noise (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Order of work: source page, then my derivation and expectation (`scratch/night13/opus_s13_binvote/expectation.md`), then Section 2 of the scout's note, then its scripts (read, not run). When I opened the note, the whole file was printed, so I also saw its Sections 1 and 3. I did not check Section 1. My programs: `ref_numbers.py`, `ref_scale.py`, `ref_worst.py`, `ref_extra.py`. I read the web pages through a tool that summarises HTML. The source statements are paraphrases.

## Verdict

| Claim | Correct? | Reading needed | Prior art | Depth |
|---|---|---|---|---|
| A. Equation (2) of 2605.26802v1 is below the true Rényi divergence of the label | **Yes. The inequality as printed fails for these parameters** | σ = 1, k = 8. It also fails in each other reading that I tried | NOT FOUND for this formula. The missing hypothesis is printed in the 2017 source, so it FOLLOWS EASILY | small |
| B. One query: charge below 3, but ε = 3 needs δ ≥ 7.1e-4 | **Yes** | literal Algorithm 1, one query | as A | small |
| C. The returned ε̂ separates the two inputs | **Yes**, if the exact number is released (line 24) and the votes are deterministic | see 2.4 | **KNOWN** as a danger | remark |
| D. Theorem C.3 of 2612.17707v2 | Arithmetic correct, needs a negative denominator | not a fair reading | PARTLY KNOWN | remark |
| E (mine). The failure is not a small-σ corner: for each order α ≥ 7 it also occurs for all large σ | Yes: limit derived, numbers checked | gap 0 | NOT FOUND | small |

**Overall.** The claim is correct, and it is stronger than the scout says. The cause is simple. Equation (2) is the 2017 bound for *pure* DP (1610.05755, Theorem 3) with 2γ replaced by 2/σ². A label from Gaussian noise is not (2/σ², 0)-DP. Importance is low to medium: one preprint, one formula, an easy cause. The positive result is mostly in this library already.

## 1. What the source prints (Section 3.2, Algorithm 1)

- k teachers on disjoint shards. n_j is the number of votes "real" for query j.
- Release: Y_j = 1[n_j + N(0,σ²) > k/2]. One noise draw for each query, added to one count. σ is in votes.
- gap_j = |n_j − k/2| and q_j = ½ erfc(gap_j/(2σ)). It is called the probability that noise flips the majority.
- (2): ε(α) = 1/(α−1) · log[(1−q)((1−q)/(1−q e^{2/σ²}))^{α−1} + q e^{2(α−1)/σ²}]. Used iff q e^{2/σ²} < 1. If not, the charge is α/σ².
- (3): sum over the released labels. (4): minimum over α in {2,…,511} of the sum + log(1/δ)/(α−1).
- δ = 1e-5. Targets for ε: 3, 4, 2, 2. The page gives no value for k, σ, the batch size or the number of queries.
- Adjacency is not defined. Algorithm 1 returns the generator **and** ε̂. Smooth sensitivity and sanitisation are not mentioned.
- Training stops when ε̂ ≥ target. So the returned ε̂ is at least the target, not at most.

**Two older bounds.**
- 1610.05755, Theorem 3: the mechanism must be (2γ,0)-DP, and q < (e^{2γ}−1)/(e^{4γ}−1) = 1/(e^{2γ}+1). The conclusion has the form of (2) with 2γ. It was made for Laplace noise.
- 1802.08908, Theorem 6, for Gaussian noise: other terms A and B, orders μ₁ ≥ λ and μ₂, and a condition on q. The source cites this work, but prints the 2017 form.
- The source repeats neither the condition 1/(e^{2γ}+1) nor the conditions on the orders. In the example q = 0.0169 < 0.119 = 1/(e²+1). So even the 2017 condition on q holds. **Only the pure-DP hypothesis fails.** The log-ratio of the zero label is 3.752, not at most 2.

## 2. Claims A to C

### 2.1 Numbers rebuilt (60 digits)

| Quantity | Value |
|---|---|
| q at 7 and at 8 votes | 0.0169474, 0.0023389 |
| printed charge, order 10 | 1.546929, 1.326880 |
| D₁₀(7‖8) and D₁₀(8‖7) | **3.018183** and 0.0013156 |
| Gaussian bound α/(2σ²), printed fallback α/σ² | 5, 10 |
| δ needed at ε = 3 | 0.000713764 |
| ε̂ after one query (7, 8 votes) | 2.014579 (α = 511), 2.010696 (α = 511) |
| ε̂ after two queries | 4.006584, 3.887617 |
| exact ε at δ = 1e-5, one query | 3.7449 |

All numbers of the scout agree.

### 2.2 Readings (σ = 1, order 10)

| Reading | Charge at 7, at 8 | Actual | Result |
|---|---|---|---|
| literal: one noisy count, printed q | 1.547, 1.327 | 3.018 | fails |
| one noisy count, q = exact flip probability | 1.266, 0.849 | 3.018 | fails |
| two noisy counts, printed q | 1.547, 1.327 | 5.999 | fails |
| two noisy counts, q = exact flip probability | 0.732, 0.046 | 5.999 | fails |
| charge = maximum over both inputs | 1.547 | 3.018 | fails |
| one patient changes two votes (gap 3 to 5, needs k ≥ 10) | 1.547, – | 7.723 | fails |

The printed q is larger than the true flip probability (0.00135 at 7 votes). This is on the safe side, but not enough. If adding or removing a patient changes one vote, the pair is the same. I found no reading of (2) that is valid here. A fair reader would accept the literal reading: the source gives a validity condition for (2), and the example meets it.

### 2.3 How broad is it?

- σ in {1, 1.5, 2, 3, 5, 10, 20, 40, 100}, gaps 0 to 4σ, orders 2 to 511. At σ = 1 and gap ≤ 1 there is no failure. For σ ≥ 3, each gap tested has a failure. For σ ≥ 2, at gap σ it starts at order 4 or 5.
- **Limit.** Let gap = xσ and σ → ∞ with α fixed. Then σ²·(printed) → 4Φ(−x/√2), which does not depend on α. And σ²·(actual) → α φ(x)²/(2Φ(x)Φ(−x)). So (2) fails for large σ iff α > 8Φ(−x/√2)Φ(x)Φ(−x)/φ(x)². At x = 0 this is **α > 2π**. At x = 1, 2, 3 it is 4.37, 4.80, 9.31. A check at σ = 1000, gap 0 gives a first failure at α = 7.
- **Final (ε̂, 1e-5).** T queries, all with gap g on D and g+1 on D′. "Exact" uses the two binomial laws.

| σ | g | T | ε̂ printed (max of both) | exact ε | Gaussian ε |
|---|---|---|---|---|---|
| 1 | 3 | 1 | 2.015 | 3.745 | 4.377 |
| 1 | 3 | 20 | 13.489 | 7.459 | 28.37 |
| 2 | 4 | 20 | 5.426 | 6.132 | 11.48 |
| 10 | 10 | 300 | 3.403 | 5.478 | 8.385 |
| 20 | 20 | 1000 | 2.629 | 4.794 | 7.511 |
| 40 | 40 | 1000 | 0.657 | 2.178 | 3.341 |
| 40 | 40 | 20000 | 12.242 | 12.263 | 20.68 |

  In the last row and in the row σ = 1, T = 20, the loss of the Rényi conversion hides most or all of the error. So "the final ε is always too small" would be false. For moderate budgets it is too small, up to about three times here.
- These are vote sequences, not a training run. We do not know the source's σ and k. We cannot say that its reported targets were missed.

### 2.4 The returned charge

- The classical analyses say that a data-dependent ε is itself private. They add noise scaled to its smooth sensitivity. The source does not handle this. The audit 2406.13985 says the same about PATE-GAN: the unperturbed ε is output.
- The example is correct. With target 2 and one query, both inputs stop after one step. They return 2.014579 and 2.010696. If the votes are deterministic, δ = 1 for each finite ε. The scout's logistic teachers are valid: the derivative at 0 is (1/2 − x)/2, so the vote is positive iff x > 1/2.
- Hypotheses: exact number published, deterministic votes, fixed shards. If only the generator is released, this does not apply. A data-dependent stopping time is a separate leak.

### 2.5 What stays valid in the source

- The fallback α/σ². For one noisy count it is twice too large; α/(2σ²) is enough.
- The sum over adaptive queries and the conversion (4), if each charge is valid for both inputs.
- Post-processing: the generator sees only the labels.
- The utility results. I did not check them.

### 2.6 Corrected statement

Let L = log[Φ((1 − k/2)/σ)/Φ(−k/(2σ))]. The label is (L,0)-DP for a change of one vote, because Φ(x+μ)/Φ(x) decreases in x. This is the exact pure parameter. So **(2) is valid with L in place of 2/σ², if q ≥ Pr[minority label] and q < 1/(e^L+1).** Here L = 3.752, and the corrected charge at order 10 is 3.01818350 with the exact flip probability (3.299 with the printed q). The true value is 3.01818346. But L grows about like k/(2σ²): it is 0.514 for k = 100, σ = 10, where 2/σ² = 0.02. The Gaussian Theorem 6 gave no gain over the data-independent bound at gap 3, order 10, on my grid.

## 3. The positive result for a practitioner

Let s be the number of teachers that one patient reaches, μ = s/σ, threshold k/2, one noisy count n.

1. **One query, count known:** the law is a bit with p_n = Φ((n − k/2)/σ). The exact Rényi divergence and profile are two-point formulas. This is data-dependent, so it must not be published.
2. **Rényi, worst count:** the charge r_α(μ) = sup_t D_α(Bern Φ(t+μ) ‖ Bern Φ(t)). It is data-independent, so it can be published. It adds over adaptive queries. A patient in s teachers uses μ = s/σ; a smaller change is not worse. For two noisy counts and a changed vote, μ = √2·s/σ.
3. **(ε,δ), worst count:** for one query, δ(ε) ≤ Φ(μ/2 − ε/μ) − e^ε Φ(−μ/2 − ε/μ), the full Gaussian profile. Equality holds iff k/2 − s/2 − εσ²/s is an integer in [0, k − s]. I enumerated k ≤ 12, s ≤ 3, three σ, five ε: 141 equalities, 0 mismatches. So for one query at one ε the threshold can save nothing. The saving comes from several queries.

| σ | T | bit charge r_α | α/(2σ²) | printed fallback α/σ² | bit charge, s = 2 |
|---|---|---|---|---|---|
| 40 | 1000 | **3.231** | 4.106 | 6.003 | 6.861 |
| 10 | 100 | **4.164** | 5.303 | 7.838 | 8.975 |
| 4 | 100 | 11.77 | 15.13 | 24.01 | 27.58 |

(δ = 1e-5, simple conversion (4). The library documentation prints 2.806 for the first row, probably from a sharper conversion.) So a safe charge that can be published is about half of the source's own fallback.

**This is not new for the project.** `DPLean/Selection/GaussianVote.lean` has `bitMoment`, `bitMoment_le_gaussian`, `vote_moment_le`, `adaptive_vote_moment_le` and `vote_moment_sharp`. Item 3 over real counts is also there: `cutGain_le` (upper bound) and `cutGain_best` (attained at `bestThreshold`) in `DPLean/Selection/GaussianWinnerSup.lean`. The scout's note (last section) has the same grid condition as item 3. Only the wording for a fixed threshold, integer counts and s teachers is missing.

## 4. Prior art

- **NOT FOUND** for the failure of (2). Searches: data-dependent PATE bounds with Gaussian noise, pure-DP form misapplied, errata, binary votes, thresholded counts, Lean, Zenodo, December 2026.
- The needed hypothesis is KNOWN: it is printed in 1610.05755, Theorem 3.
- 2406.13985v3: 19 privacy violations in six PATE-GAN implementations. It also notes that PATE-GAN's own theorem omits the condition on q. It concerns Laplace accountants and code, not this formula. Closest in spirit.
- GitHub, ooples/AiDotNet, pull request 3234: limits the 2017 bound to its proven range and compares it with the exact moment of a one-bit vote, for Laplace noise. It found no violation there. The page does not discuss Gaussian noise.
- pith.science on 2605.26802 (machine review, 29 June 2026): asks for σ, the teacher count and the accounting trace. It does not say that (2) fails. No comments on the page.
- 2611.05582v1 cites the source in related work only.
- GitHub, Tongji708A/verified-patedp: Lean lemmas on vote sensitivity. The page lists no data-dependent Rényi theorem.
- One-bit pair: Jin and Dai (ICML 2025), cited in the library. I did not read it again.

## 5. Theorem C.3 of 2612.17707v2 (one paragraph)

The theorem repeats Theorem 6 of 1802.08908 and refers to it for the proof. With λ = μ₁ = μ₂ = 2, e^{ε₁} = e^{ε₂} = 529/100 and q̃ = 1/4, the printed cutoff 529/1600 holds. The denominator of A is 1 − √(529/400) = −3/20. The printed moment is 77/50, and the true one is 7/3. The arithmetic is correct. But the proof needs a positive denominator, and a fair reader adds this condition. Low value. I agree with the scout.

## 6. Importance

- For: the error is on the unsafe side, it is broad, and the cause (a pure-DP bound used for Gaussian noise) can occur in other code.
- Against: one preprint of 2026, tabular data, no language model, one citing paper found, and the proof is a comparison of numbers.
- Suggested text: one paragraph and one row in a table. Not a headline.

## 7. Lean ranking

1. **T1, the witness (A and B).** Low difficulty, about 150 to 300 lines. Recommended if there is capacity.
2. **T2, the fixed-threshold corollary (Section 3).** Low difficulty, about 60 to 150 lines, because the core is in the library. More useful to a reader than T1. Best in the same file.
3. **T3, the limit α > 2π at gap 0.** Medium. Optional.
4. The returned charge, and Theorem C.3: remarks only.

### T1
**Statement.** Let p = Φ(−3), t = Φ(−4), and C(q) = (1−q)·((1−q)/(1−q e²))⁹ + q e¹⁸. For q₇ = Φ(−3/√2) and q₈ = Φ(−2√2), and for q in {q₇, q₈}:
(i) 0 < q and q e² < 1; (ii) C(q) < p¹⁰ t⁻⁹ + (1−p)¹⁰(1−t)⁻⁹; (iii) (log C(q) + log 10⁵)/9 < 3; (iv) p − e³ t > 10⁻⁵.
Here p and t are the probabilities of the label 0 at 7 and 8 votes, with k = 8 and σ = 1. No other hypothesis.

**Proof.**
1. Mills, x/(1+x²)·φ(x) < Φ(−x) < φ(x)/x. This gives p > (3/10)φ(3) > 1/1000 (value 0.0013296), t < φ(4)/4 < 1/25000 (value 0.0000335), and q₇ < φ(3/√2)·√2/3 < 1/40 (value 0.01982). Also q₈ < q₇, because Φ is increasing.
2. e < 2.72, so q e² < 7.3984/40 < 0.185 < 1. This is (i).
3. (1−q)¹⁰ ≤ 1, so C(q) ≤ (1/0.815)⁹ + e¹⁸/40 < 7 + 2.72¹⁸/40 < 1.7·10⁶.
4. p¹⁰ t⁻⁹ > 10⁻³⁰·25000⁹ > 3.8·10⁹. The second summand in (ii) is positive. This is (ii).
5. (iii) is C(q)·10⁵ < e²⁷. The left side is < 1.7·10¹¹. The right side is > 2.7²⁷ > 4·10¹¹.
6. p − e³t > 1/1000 − 2.72³/25000 > 0.00019 > 10⁻⁵. This is (iv).

`ref_extra.py` checks steps 3 to 6 with fractions.
**Minimum deliverable:** (i), (ii), (iv). **Lemmas:** `Phi_neg_lt_mills`, `mills_lt_Phi_neg` (`Noise/ClassicalGaussianRange.lean`), `Real.exp_one_lt_d9`, `Real.exp_one_gt_d9`, and a lower bound for π for the values of φ.

### T2
**Statement.** Let σ > 0, s > 0, μ = s/σ, c real (the threshold), n, n′ real with |n − n′| ≤ s, and p(n) = Φ((n − c)/σ).
(a) For α > 1: p(n)^α p(n′)^{1−α} + (1−p(n))^α (1−p(n′))^{1−α} ≤ sup_t `bitMoment α μ t`.
(b) For ε ≥ 0 and each event A in {0,1}: P_n(A) − e^ε P_{n′}(A) ≤ G(ε) := Φ(μ/2 − ε/μ) − e^ε Φ(−μ/2 − ε/μ).
(c) Equality in (b) holds for A = {1}, n′ = c − s/2 − εσ²/s, n = n′ + s. If c = k/2 and this n′ is an integer in [0, k − s], integer counts attain it.

**Proof.**
(a) For fixed p(n′), the function x ↦ x^α p(n′)^{1−α} + (1−x)^α (1−p(n′))^{1−α} is convex with its minimum at x = p(n′). So it grows as x moves away. If n ≥ n′, replace n by n′ + s; the result is `bitMoment α μ t` with t = (n′−c)/σ. If n < n′, replace n by n′ − s and exchange the labels, using 1 − Φ(x) = Φ(−x). The supremum is finite by `bitMoment_le_gaussian`.
(b) Let A = {1}. The left side increases in n, so take n = n′ + s. With x = (n′−c)/σ, let h(x) = Φ(x+μ) − e^ε Φ(x). Then h′(x) = φ(x)(e^{−μx−μ²/2} − e^ε), which is positive before x* = −ε/μ − μ/2 and negative after it. So h(x) ≤ h(x*) = G(ε). A = {0} follows by symmetry. The empty and the full event give at most 0 ≤ G(ε).
(c) Put x* into the definition of x.

**Minimum deliverable:** (b) and (c). **Lemmas:** `cutGain_le`, `cutGain_best`, `gaussProfile_eq_Phi`, `gaussProfile_lt` (these contain most of (b) and (c)), `bitMoment_le_gaussian`, `adaptive_vote_moment_le` as a model for several rounds.

### T3
**Statement.** Let α > 2π. There is σ₀ such that for each σ > σ₀ the value of (2) at gap 0 (q = 1/2) is less than D_α(Bern(1/2) ‖ Bern(Φ(−1/σ))).
**Proof.** Put a = 2/σ². The bracket in (2) is F(a) = ½(2 − e^a)^{1−α} + ½e^{(α−1)a}, so F(0) = 1 and F′(0) = α − 1. Hence (2) = a + o(a) = 2/σ² + o(σ⁻²). For the actual value put q = ½ − d, with d = Φ(1/σ) − ½ = 1/(σ√(2π)) + o(1/σ). The moment is ½(1−2d)^{1−α} + ½(1+2d)^{1−α} = 1 + 2α(α−1)d² + o(d²). So the divergence is 2αd² + o(d²) = α/(πσ²) + o(σ⁻²). This is larger for large σ iff α/π > 2.

## 8. Not read or not checked

- The source code of the implementation (anonymous repository), Appendix A of 1802.08908, and PDFs. OpenReview and Google Scholar were not opened.
- No general search over longer adaptive vote sequences. The table in 2.3 gives violations, not worst cases.
- No Lean code was run.
