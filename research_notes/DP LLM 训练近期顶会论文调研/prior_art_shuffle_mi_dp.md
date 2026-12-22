# Prior-art check: KL and mutual-information bounds for the shuffle model (differential-privacy side)

Date of check: 2026-12-22. Checker: Opus 5.6 subagent, alone. About 20 web searches, 21 arXiv API queries, 1 OpenReview query, 6 citation lists.

**Labels.**
- [read] = I read the theorem in the full text of the paper (not always the whole paper).
- [grep] = I downloaded the full text and searched it by keyword only.
- [abstract] = I saw only an abstract, a listing or a search result.
- [mine] = my own short derivation from the cited theorem. The paper does not state it. No Lean proof.

**Notation.** e = e^{ε₀} (a number, not 2.718). v = (e^{ε₀/2} − 1)². "Each n" = for every finite n. NOT FOUND = my search found no source. It is not a proof of novelty.

## 0. Short answer

| Statement | Verdict | One-line reason |
|---|---|---|
| T1: I(X₁;Z\|X₋₁) ≤ log(1+v/n) | **PARTLY** | The formula is NOT FOUND. Each step of the proof is published. Weaker bounds for each n follow from papers of 2019–2021. |
| T2: I ≤ v/(2n) + C(ε₀)/n² | **PARTLY** | The leading term is known (ePrint 2026/667, April, Thm 17). A bound with an explicit remainder of order n^{−3/2} follows in one step from the November version. The explicit n^{−2} form is NOT FOUND. |
| T3: KL ≤ ε₀(e−1)/(2n) | **PARTLY** | The formula is NOT FOUND. A 2020 theorem gives it up to a factor 2e/(e+1) < 2, for each n and also for adaptive randomizers. |

Five facts to act on:

1. **Do not write "first non-asymptotic, distribution-independent bound".** Erlingsson et al. (2019), Remark 1, already implies one: KL ≤ 2e^{4ε₀}(e−1)²/n for each n.
2. **T1 is still better than each rigorous closed-form 1/n bound that I found, at every ε₀.** (For very small n, such as n = 1, the known capacity of an ε₀-DP channel is better; see the companion note, Section 4.) But as ε₀ → 0 its constant (1/4) is the same as the one that follows from the 2020 theorem of Feldman, McMillan and Talwar. The gain is a factor 1 at ε₀ → 0, 2.2 at ε₀ = 1, 5.1 at ε₀ = 4, and about ε₀ for large ε₀.
3. **High risk that another group publishes T1 or T2 soon.** The November version of ePrint 2026/667 has the explicit remainder for the shuffle-only model. It announces a separate manuscript on shuffle-DP. On 27 Nov 2026, Feldman and Shenfeld published the reduction step of T1 (arXiv 2611.37850, Lemma 3.2).
4. **T1 is false if "R can differ between users" means that each user owns a fixed randomizer.** See Section 5.
5. T3 is an immediate corollary of Theorem 3.1 of arXiv 2208.04591. The authors withdrew that theorem for general randomizers. So T3 is as new as our result "S2" that restores it, and not more.

## 1. Verdict for each statement

### 1.1 T1: I(X₁;Z|X₋₁) ≤ log(1+v/n) ≤ v/n — PARTLY

**Closest prior result (same quantity).** ePrint 2026/667, April version, Theorem 17 [read]: I(X₁;Z|X₋₁) ≤ v/(2n) + O(n^{−3/2}). Asymptotic. Section 8 of that version asks for a non-asymptotic, distribution-independent bound.

**The proof steps and where they are published.**

| Step of T1 | Published in |
|---|---|
| Common part ν = inf_x R(x), mass γ; other users send blanket samples | Balle et al. 1903.02837, Section 5 [read] |
| Reduction to "one special report among 1+Bin(n−1,γ) positions", reference = a blanket sample from user 1 | Feldman–Shenfeld 2611.37850, **Lemma 3.2**, with reference output ν/γ and p = γ. For each n, adaptive, all divergences with data processing [read] |
| Exact χ²(mixture ‖ Q^m) = χ²(P‖Q)/m, then KL ≤ log(1+χ²/m) | Shvets 2603.21197v2, Prop. D.2; Feldman–Shenfeld 2502.08202, Thm 4.8 at α = 2; Girgis et al. 2105.05180, Thm 5 at λ = 2; Tahmasbi–Bloch 1703.01362, Lemma 6 (2017, covert communication) [all read] |
| E[1/(1+Bin(n−1,γ))] ≤ 1/(nγ) | Textbook identity |
| Maximum over γ is v, at γ = e^{−ε₀/2} | ePrint 2026/667, April, proof of **Lemma 2**: the same function e+1−eγ−1/γ [read] |

So T1 is a short combination of published steps. The honest description is: "a short argument from known parts; we did not find the statement in print". A specialist can find it quickly.

**Weaker each-n bounds on I that follow from prior theorems.** The step from KL to I is standard: a bound KL ≤ c for all neighbours gives I ≤ c (convexity). With ε₀-DP it also gives I ≤ c·e/(e+1) [mine; see Section 3].

| Source | Implied bound on I, each n | n·I/ε₀² for ε₀→0 | ε₀→∞ |
|---|---|---|---|
| 1811.12469, Remark 1 | 2e^{4ε₀}(e−1)²/n | 2 | 2e^{6ε₀}/n |
| 2105.05180, Thm 4 + Thm 5 [mine] | log(1+(e−1)²/n) | 1 | e^{2ε₀}/n |
| 2012.12803, Thm 3.2 [mine] | ε₀e²(e−1)/((e+1)²n) | **1/4** | ε₀e^{ε₀}/n |
| Blanket reduction of 2511.15051 / ePrint 2026/667 + χ² step + Jensen [mine] | log(1+(e−1)/n) | ∞ | e^{ε₀}/n |
| **T1** | log(1+v/n) | **1/4** | e^{ε₀}/n |

The row above T1 and T1 have the ratio (e−1)/v = 1/tanh(ε₀/4). It is 4.1 at ε₀ = 1, 1.3 at ε₀ = 4 and 1.04 at ε₀ = 8. So T1 combines the best small-ε₀ constant and the best large-ε₀ constant that known tools give. That is the fair claim.

### 1.2 T2: I(X₁;Z|X₋₁) ≤ v/(2n) + C(ε₀)/n² — PARTLY

**Closest prior results.**
- Leading term: ePrint 2026/667, April, **Theorem 17** [read].
- Explicit remainder for each n: ePrint 2026/667, November version, **Theorem 5.1 eq. (24)** and **Appendix C.3** (proof of Theorem 5.2) [read]. For the shuffle-only model and finite alphabets:
  |KL(shuffle(A,Q^{n−1}) ‖ Q^n) − χ²(A‖Q)/(2n)| ≤ C_A³√(3n−2)/(2n²), with C_A = max|A/Q − 1| (eq. (36)).
- The same expansion with a remainder of order 1/m² exists in covert communication: Tahmasbi–Bloch 1703.01362, eq. (138)–(139), from Bloch–Guha 2017, Lemma 1. It holds for large m, and the constants are not explicit [read there; the 2017 paper itself not opened].
- Fixed binary channel, uniform input: Shvets 2602.09029v6, Thm 6.3 and 6.4, JSD = χ²/(8n) + O(n^{−2}), asymptotic [read].

**One step from the November version to a T2-type bound [mine].** Use the April blanket reduction (Theorem 15, Lemma 2) with eq. (36). Here C_A ≤ max(1, e−1). This gives, for each n and each input law,

I ≤ v/(2n) + max(1, e−1)³·√(3n−2)/n².

The remainder has order n^{−3/2}, not n^{−2}. The constant is large: this bound is better than v/n only from n ≈ 1800 at ε₀ = 1, and n ≈ 94000 at ε₀ = 2.

**The n^{−2} remainder is also routine [mine].** Use two Taylor bounds that hold for all u ≥ −1:
u + u²/2 − u³/6 ≤ (1+u)log(1+u) ≤ u + u²/2 − u³/6 + u⁴/3.
With a = e−1 and C = max(1, a), the same reduction gives, for each n,

I ≤ v/(2n) + (Ca/3 + a² + C²a/3)/n².

This is a crude explicit C(ε₀). I found no paper that states it. It is better than v/n from n ≈ 27 at ε₀ = 1. If our C(ε₀) is not better than this one, call T2 a routine refinement.

**What is not found:** an explicit C(ε₀)/n² for all ε₀-DP randomizers.

### 1.3 T3: KL(shuffle on D ‖ shuffle on D') ≤ ε₀(e−1)/(2n) — PARTLY

**(a) For a subclass: immediate from a published theorem.** 2208.04591v2 (errata), **Theorem 7.1** [read]: the strong clone reduction holds for the class E_{ε₀} (examples: k-ary randomized response, RAPPOR). It reduces the pair to C ~ Bin(n−1, 2/(e+1)) clones. The computation in (b) then gives exactly KL ≤ ε₀(e−1)/(2n) [mine]. For all ε₀-DP randomizers this needs the withdrawn Theorem 3.1.

**(b) For all adaptive ε₀-DP randomizers: a factor below 2.** 2012.12803, **Theorem 3.2** [read]. The shuffled outputs on D and D' are a post-processing of (A+Δ, C−A+1−Δ) and of the pair with Δ replaced by 1−Δ. Here C ~ Bin(n−1, e^{−ε₀}), A ~ Bin(C, 1/2), Δ ~ Bern(e/(e+1)). It holds for each n and for position-dependent, adaptive randomizers.

Derivation of the KL bound [mine]. Let N = C+1 and t = (e−1)/(e+1) = tanh(ε₀/2). Given N, the two densities relative to Bin(N,1/2) are 1 ± tS, with S = (2k−N)/N and E[S²] = 1/N. So
KL = E[2tS·atanh(tS)] ≤ 2t·atanh(t)·E[S²] = tε₀/N.
With E[1/N] ≤ e/n this gives

**KL ≤ ε₀·e(e−1)/((e+1)n), for each n.**

The ratio to T3 is 2e/(e+1): 1 for ε₀ → 0, 1.46 at ε₀ = 1, 1.96 at ε₀ = 4, below 2 always. The paper does not state this. Its Section 6.1 computes Rényi values only numerically.

**(c) Published closed forms for each n have worse constants.** 1811.12469, Remark 1: KL ≤ 2e^{4ε₀}(e−1)²/n [read].

**(d) For large ε₀, T3 does not have the best order.** 2208.04591v2, Corollary 7.2 [read] gives a KL bound of order e^{ε₀}/n for large n. T3 has order ε₀e^{ε₀}/n. But the constant c is not stated. From the proof (Theorem 4.1 and Appendix B) I get about 3072·e^{ε₀}/n for ε₀ ≥ 1 and n ≥ 64ε₀e [mine]. So T3 is better for ε₀ up to about 6000, that is, always in practice.

**Fair claim for T3:** "the strong clone reduction, which we prove for all ε₀-DP randomizers, gives the constant ε₀(e^{ε₀}−1)/(2n). The 2020 reduction gives the same up to a factor below 2."

## 2. Table of prior bounds

"KL const." is the limit of n·KL/ε₀² for ε₀ → 0, with n large first. "Large ε₀" is the leading behaviour of the implied bound.

| Paper, theorem | Formula | Each n? | All ε₀-DP randomizers? | Implied KL bound | KL const. | Large ε₀ |
|---|---|---|---|---|---|---|
| Erlingsson et al. 1811.12469, Remark 1 after Thm 7 [read] | (α, 2αe^{4ε₀}(e−1)²/n)-RDP, all α ≥ 1 | Yes | Yes, adaptive | 2e^{4ε₀}(e−1)²/n | 2 | 2e^{6ε₀}/n |
| Balle et al. 1903.02837, Thm 5.3 [read] | (ε,δ) only | Yes | Yes | None stated (no KL, no Rényi) | – | – |
| Girgis et al. 2105.05180, Thm 1 [read] | (λ−1)^{−1}·log(1 + C(λ,2)(e−1)²/(n̄e) + terms i ≥ 3 + e^{ε₀λ−(n−1)/(8e)}), n̄ = ⌊(n−1)/(2e)⌋+1, integer λ ≥ 2 | Yes | Yes (discrete output, not adaptive) | λ=2: log(1+(e−1)²/(n̄e)+e^{2ε₀−(n−1)/(8e)}) ≈ 2(e−1)²/n | 2 (the last term does not go to 0 with ε₀) | 2e^{2ε₀}/n |
| same, Cor. 1 [read] | 4(e−1)²/n inside the log | No: λ⁴e^{5ε₀} < n/9 | same | ≈ 4(e−1)²/n | 4 | 4e^{2ε₀}/n |
| same, Thm 2 [read] | all real λ ≥ 1 | Yes | same | λ=2: ≈ 8e(e−1)²/n; useless as λ → 1 | 8 | 8e^{3ε₀}/n |
| same, Thm 4 + Thm 5 [read; combination mine] | Reduction to Bin(n−1,e^{−ε₀}) clones; χ² = (e−1)²/(me) | Yes | same | log(1+(e−1)²/n) | 1 | e^{2ε₀}/n |
| Girgis et al. 2107.08763, Thm 1 (subsampled) [read] | as Thm 1 above, with factor 4 | Yes | same | no subsampling, λ=2: ≈ 8(e−1)²/n | 8 | 8e^{2ε₀}/n |
| Feldman et al. 2012.12803, Thm 3.2 [read; KL mine] | Clone pair, p = e^{−ε₀} | Yes | Yes, adaptive | ε₀e(e−1)/((e+1)n) | **1/2** | ε₀e^{ε₀}/n |
| Feldman et al. 2208.04591v1, Thm 3.1 [read] | Clone pair, p = 2/(e+1) | Yes | **Withdrawn** for general R | ε₀(e−1)/(2n) = T3 | 1/2 | ε₀e^{ε₀}/(2n) |
| same v2, Thm 7.1 (errata) [read; KL mine] | same pair | Yes | Only class E_{ε₀} | T3 | 1/2 | ε₀e^{ε₀}/(2n) |
| same v2, Cor. 7.2 (errata; replaces Cor. 4.3) [read] | (α, αρ)-RDP, ρ ≤ c(1−e^{−ε₀})²e/n | No: α < n/(32ε₀e) | Yes, adaptive | c(1−e^{−ε₀})²e/n, c not stated (≈ 3072 for ε₀ ≥ 1 [mine]) | c (not stated) | c·e^{ε₀}/n |
| Chen, Cao, Ge 2401.04306, Thm 2, Cor. 2 [read] | "approximately" 2e^{ε₀/2}/√(n−1)-GDP | **No**: normal approximation, no error bound | Yes | formal: 2e^{ε₀}/(n−1) | ∞ | 2e^{ε₀}/n |
| Su et al. 2511.15051, Thm 14 [read] | I ≤ (e−1)/(2n) + O(n^{−3/2}) | No | Yes | bound on I, not KL | ∞ | e^{ε₀}/(2n) |
| ePrint 2026/667 April, Thm 17 [read] | I ≤ v/(2n) + O(n^{−3/2}) | No | Yes | bound on I | 1/8 | e^{ε₀}/(2n) |
| ePrint 2026/667 Nov., Thm 5.1, App. C.3 [read] | χ²/(2n) ± C³√(3n−2)/(2n²) | Yes | Shuffle-only; to all R by one step [mine] | v/(2n) + max(1,e−1)³√(3n−2)/n² (on I) | 1/8 + remainder | remainder e^{3ε₀}·√3/n^{3/2} |
| Shvets 2603.21197v2, Prop. D.2 [read] | D₂ = log(1+χ²/n), exact | Yes | Only if all other users have the same input; Prop. D.5 is a counterexample else | log(1+(e−1)²/(en)) | 1 | e^{ε₀}/n |
| Feldman–Shenfeld 2611.37850, Lemma 3.2 [read] | Reduction to random allocation | Yes | Yes, adaptive | No KL, χ² or MI statement | – | – |
| Han–Niles-Weed 2408.09341v3, Thm 1.5 [statement read, proof not] | Squared TV ≤ C/n for permutation mixtures | Yes | Yes (finite χ² diameter) | None direct: the reference is a product of averages | – | – |
| **T1** (on I) | log(1+v/n) | Yes | Yes (common R) | – | 1/4 | e^{ε₀}/n |
| **T2** (on I) | v/(2n)+C/n² | Yes | Yes (common R) | – | 1/8 | e^{ε₀}/(2n) |
| **T3** | ε₀(e−1)/(2n) | Yes | Yes, adaptive | – | 1/2 | ε₀e^{ε₀}/(2n) |

**Effect of the errata of 2208.04591.** The strong reduction (v1 Thm 3.1, 3.2) is no longer claimed for all randomizers. The Rényi corollary stays valid, because the errata prove it again from the 2020 reduction, with a changed dependence on ε₀.

**Other papers, no bound on KL or I for one user found.**
- 2304.05007 (variation-ratio) [read Thm 4.7]: numeric reduction. Our earlier note says that its proof has a gap for small β.
- 2106.00477 (Koskela et al.) [grep]: numeric (ε,δ).
- 2504.07414 [grep]: numeric (ε,δ).
- 2601.19154v4 (Takagi–Liew) [grep]: asymptotic (ε,δ) and FFT.
- 2310.19973 [Thm 4.2 read]: trade-off function. It uses the strong reduction of 2208.04591, so the errata concern it too. No closed KL form.
- 2407.18157, 2206.03151, 2206.09569, 2410.03407, 2312.14388, 2302.11152, 2604.28032, 2606.09402, 2603.10073, 2603.13407, 2603.18080, 2511.03213, 2610.42139 [grep].
- 2205.04410, 2205.08858 (k-ary randomized response) [abstract]: (ε,δ) only.

**Lower-bound papers that use mutual information.** None gives T1–T3.
- Ghazi et al. 1908.11358, Lemmas 3.8 and 3.14 [read]: they bound the information in one *local* report, not in the shuffled output.
- Cheu–Ullman 2009.08000 [read, the relevant passages]: they say that (ε,δ) pan-private algorithms can have unbounded mutual information, so the local-model proof method does not carry over. The example needs δ > 0. This is not about one ε₀-DP report per user, so it does not contradict T1.
- Chen, Ghazi, Kumar, Manurangsi 2009.09604 [read, the KL step]: n times the KL of one report. No gain from shuffling.
- Beimel et al. 2004.09481 [grep]: no KL bound.

## 3. Checks that I ran

- Exact KL of the two clone pairs for ε₀ from 0.05 to 6 and n = 2, 10, 200. The bounds in 1.3 hold. For ε₀ → 0 they are tight.
- Exact KL and exact capacity for 2- and 3-ary randomized response, e ∈ {1.5, 3, 8}, n ≤ 4. No violation.
- 600 random small randomizers (n ≤ 4, 2–3 inputs, 3–4 outputs). No violation of T1, T3, log(1+(e−1)/n), log(1+(e−1)²/n), the 2020-based bound on I, or the n^{−2} bound in 1.2.
- The step I ≤ c·e/(e+1) [mine]: let L be the reverse KL, averaged over the input. Then I + L = E KL(P_x‖P_{x'}) ≤ c. All likelihood ratios are in [e^{−ε₀}, e^{ε₀}], so L ≥ e^{−ε₀}·I.

These are small floating-point tests. They are not proofs.

## 4. What I could not open

- eprint.iacr.org (as instructed). I read two local text copies of 2026/667: the April version, and a version with file date 1 Nov 2026. I do not know any later version.
- The separate shuffle-DP manuscript of Su, Cheng and Wang. The November version announces it. I found no trace on arXiv or the web. The arXiv list of the first author has only 2504.07414, 2511.03213 and 2511.15051 on this topic.
- Bloch–Guha 2017 (IEEE). I read it only as cited in 1703.01362.
- The conference versions of 2105.05180, 2106.00477 and 2504.07414. I read the arXiv versions.
- Jurado et al. (quantitative information flow for shuffling, 2305.13075) [abstract]; Balcer–Cheu 2020 (cited by Cheu–Ullman).
- The citation list of 2107.08763 (HTTP 429). DBLP returned no usable answer to 5 queries.
- I did not read the proof of Han–Niles-Weed, Theorem 1.5.

## 5. Warning on the text of T1: "R can also differ between users"

As a statement about fixed users, this is **false**. Example: user 1 uses binary randomized response on {a, b}. All other users always send c (this is 0-DP). Then Z shows Y₁. For ε₀ = 1 and a uniform input bit, I = 0.111 for each n, but v/n = 0.0042 at n = 100.

T1 needs a common blanket. Two correct versions:
- all users use the same R; or
- the randomizers belong to the *positions*, and the data are shuffled first (the model of 1811.12469, 2012.12803 and 2611.37850).

Please compare this with the exact text of our theorem.

## 6. How sure I am

| Claim | Confidence |
|---|---|
| Weaker each-n bounds follow from 1811.12469 and 2012.12803 | Very high (theorems read, derivations short, numbers checked) |
| T3 follows at once from the withdrawn theorem, and up to a factor < 2 from the 2020 theorem | Very high |
| All steps of T1 are published | High |
| The formula log(1+v/n) or v/n for each n is not in print | Medium-high. The risk is a very recent paper, or a remark inside a long paper |
| The explicit C(ε₀)/n² remainder is not in print for ε₀-DP randomizers | Medium-high |
| The closed form ε₀(e^{ε₀}−1)/(2n) is not in print | Medium-high |
| Another group can publish T1 or T2 soon | High risk; I cannot give a date |

At the end of my work I also read the companion note `prior_art_shuffle_mi_it.md` (information-theory side). Its verdict on T1 agrees with this one. It has more sources for the step KL ≤ log(1+χ²/n) (for example Gour, arXiv 2502.06526, the convex-split lemma).

## 7. Suggested wording

- **T1:** "We combine the blanket reduction with the exact χ² of a hidden sample. This gives an explicit bound for each n with the constant v, which is twice the asymptotic constant of Su, Cheng and Wang. Rényi and clone results from 2019–2021 imply weaker bounds of the same type."
- **T2:** "An explicit second-order remainder for the asymptotic bound of Su, Cheng and Wang." Cite the November version for its explicit remainder in the shuffle-only model.
- **T3:** "A corollary of the strong clone reduction." Give the comparison with the 2020 reduction (factor below 2).
- Do not use "first" for non-asymptotic or distribution-independent bounds.

## 8. Update after the codex review (22 Dec 2026)

- The Lean theorem is `mutualInfo_shuffleKernel_le`: the smaller of log(1 + v/n) and v/(2n)·(1 + 2a + 4a²), with a = (e − 1)/(n + 1). All users use the same randomizer.
- A better bound follows from the 2020 clone theorem than the one in Section 1.1 (codex, derivation checked by hand): I ≤ e·(ε₀e − e + 1)/((e+1)n). At ε₀ = 1 the Lean bound is smaller by a factor of about 3.5, not 4.4.
- The question for a bound for each n is also in arXiv 2511.15051.
