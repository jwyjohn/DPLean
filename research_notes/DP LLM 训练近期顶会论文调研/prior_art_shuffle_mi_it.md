# Prior-art check: mutual information after shuffling (information theory and statistics side)

Date of check: 2026-12-22. Checker: Opus 5.6 subagent. 33 web searches.

**Labels.**
- [read] = I opened the full text and read the relevant statements (not always the whole paper).
- [search only] = I saw only an abstract, a search result or a page summary.
- [mine] = my own derivation or computation. No Lean proof.

**NOT FOUND** means that my search found no source. It is not a proof of novelty.

**Notation.** E = e^{ε₀}. v = (e^{ε₀/2} − 1)². W = dP/dQ. M_N and Q^N as in the task.

## 0. Summary

| Item | Verdict | Best source | Confidence |
|---|---|---|---|
| L1 | **KNOWN**, exactly | Gour, arXiv 2502.06526v2, Lemma 1 and eq. (19), (63); Shvets, arXiv 2603.21197v2, Prop. D.2 | High |
| L2 | **KNOWN** up to the exact form of the remainder | ePrint 2026/667 (current version), Thm 5.1, eq. (24); Bloch–Guha 2017, Lemma 1 | High for the leading term, medium for the explicit 1/N² term |
| L3 | Exact statement **NOT FOUND**. Weaker bounds of the same type follow from **known** results | Erlingsson et al. 2019, Remark 1; Feldman et al. 2022, Cor. 7.2; Girgis et al. 2021, Thm 1 | Medium-high |
| L4, constant v | **KNOWN** | ePrint 2026/667 (April version), Lemma 2 | High |
| L4, capacity at n = 1 | **KNOWN**, and the known result is stronger than log(1+v) | Wang et al. 2016, arXiv 1607.08025, Thm 2.1 | High |
| L5, limit ε₀ → 0 | **Follows from KNOWN** (2-ary randomized response) | arXiv 2511.15051, kRR example | High |
| L5, fixed ε₀ | **NOT FOUND**, in both directions | — | Medium |

Four facts to act on:

1. **Do not present L1 as new.** It is the classical case of the "convex-split lemma". It is also the soft-covering bound with the roles exchanged. One 2026 paper states it for shuffling.
2. **Do not write "the first non-asymptotic, distribution-independent bound".** The 2019 Rényi bound of Erlingsson et al. already gives one, with a much worse constant. I found no paper that says this about mutual information.
3. What seems new in L3 is the **constant v for each n**. It is the leading constant of Su–Cheng–Wang times 2.
4. The proof of L3 is a short combination of known steps. Su, Cheng and Wang say that they prepare a separate paper on shuffle-DP. So another group can find the same result soon.

---

## 1. L1: KL(M_N ‖ Q^N) ≤ log(1 + χ²(P‖Q)/N)

**Verdict: KNOWN.**

### 1.1 Direct statements

1. **Gour, "Convex Split Lemma without Inequalities", arXiv 2502.06526v2 (2025)** [read].
   - Setting: the uniform mixture over j of "ρ^{RA} at place j, σ^A at the other n − 1 places".
   - Eq. (19): D₂(mixture ‖ ρ^R ⊗ σ^{⊗n}) = log(1 + μ/n), with μ = Q₂(ρ^{RA} ‖ ρ^R ⊗ σ^A) − 1. It is an equality for each n.
   - Eq. (63): D(mixture ‖ ρ^R ⊗ σ^{⊗n}) ≤ log(1 + μ/n).
   - If all states commute and R is trivial, then μ = χ²(P‖Q). This is L1.
   - If R holds the input X₁, this is a bound on mutual information. This is the form that L3 needs.
2. **Shvets, arXiv 2603.21197v2 (24 Oct 2026), Appendix D** [read].
   - Prop. D.1: the likelihood ratio is the mean of n independent copies of dQ/dP.
   - Prop. D.2, eq. (44)–(45): χ² of the mixture is χ²/n, and D₂ = log(1 + χ²/n). Exact, for each n, also for the histogram.
   - The setting is shuffling with a homogeneous background. L1 follows from KL ≤ D₂.
   - The paper says that this gives no bound for arbitrary other users.

### 1.2 Older sources

3. **Anshu, Devabathini, Jain, arXiv 1410.3031 (PRL 2017), convex-split lemma** (Lemma .12 in the supplement) [read]. D ≤ log(1 + 2^k/n) with k = D_max. The proof gives (2^k − 1)/n. This has D_max in place of χ², so it is weaker.
4. **Li, Yao, arXiv 2111.06343, Lemma 13** [read]. A version with D_{1+s}, 0 < s ≤ 1.
5. **Csiszár, Hiai, Petz, arXiv 0704.0046 (J. Math. Phys. 2007), Thm 1** [read, first pages]. KL(M_n ‖ Q^n) → 0. No rate. They also write that they know no published exact proof for the classical case.
6. **Hou, Kramer, arXiv 1302.0215, eq. (9)–(10)** [read]. For a random codebook of size M: E[D] ≤ E[log(1 + W/M)]. One step before, the text has W/M + (M − 1)/M. With Jensen this is log(1 + χ²/M). This is the same proof as for L1.
7. **Polyanskiy, Wu, *Information Theory: From Coding to Learning*, Prop. 7.17, eq. (7.54)–(7.55)** [read, 2024 draft].
   - E[D(P_{Y|X}∘P̂_n ‖ P_Y)] ≤ log(1 + I_{χ²}(X;Y)/n), for each n.
   - lim inf n·E[D] ≥ I_{χ²}(X;Y)/2.
8. **Huggins, Roy, arXiv 1503.00966 (Bernoulli 2019), Thm A.3** [read, the statement]. KL ≤ log(1 + V/N) for importance resampling, with V the variance of the normalised weight. The object is different. The bound and the proof idea are the same.

### 1.3 The exact link between soft covering and shuffling [mine]

Let the other n − 1 reports be i.i.d. with the same law as Y₁. Take the n reports as a codebook. Take the posterior channel Y₁ → X₁. Then

E[D(posterior channel applied to the codebook ‖ P_{X₁})] = I(X₁; Z).

This is an identity (checked numerically on 100 random small cases, error below 1e−15). So Prop. 7.17 **is** L3 for i.i.d. users with a common input law: I(X₁;Z) ≤ log(1 + I_{χ²}(X₁;Y₁)/n), with a matching lower bound up to the factor 2. I found no paper that writes this link for shuffling.

---

## 2. L2: KL(M_N ‖ Q^N) ≤ χ²/(2N) + O(1/N²)

**Verdict: KNOWN**, up to the exact form of the remainder.

1. **Su, Cheng, Wang, ePrint 2026/667, current version, Thm 5.1, eq. (22)–(24)** [read].
   - |KL(M_n ‖ Q^n) − χ²/(2n)| ≤ C³√(3n − 2)/(2n²) for **each n ≥ 1**, with C the maximum of P/Q − 1 as defined there.
   - The remainder is explicit, but its order is n^{−3/2}.
   - The text also shows that KL(M_n ‖ Q^n) does not increase with n.
   - The April version has only the asymptotic form.
2. **Bloch, Guha, "Optimal covert communications using pulse-position modulation", ISIT 2017, Lemma 1** [not opened; read as quoted in two papers].
   - Tahmasbi–Bloch, arXiv 1703.01362, Lemma 8, eq. (138)–(141): for ℓ PPM blocks, D ≤ ℓχ²/(2m) + O(1/m²) terms, for large n, constants not given.
   - arXiv 1811.09695, eq. (107): ℓ(χ²/(2m) + O(1/m²)).
   - One PPM block is exactly M_m. So L2 with an O(1/N²) term is known in covert communication.
3. **Bloch, arXiv 1503.08778 (IEEE Trans. IT 2016), Lemma 1, eq. (9)** [read]. For each n: D(Q_α ‖ Q₀) ≤ α²χ₂/2 − α³χ₃/6 + α⁴χ₄/3. This is for the i.i.d. mixture (1−α)Q₀ + αQ₁, not for a random position.
4. **Shvets, arXiv 2602.09029 (v4 Thm 5.4; v6 Thm 6.3)** [read]. The same type of expansion for the Jensen–Shannon divergence: χ²/(8n) − μ₃/(16n²) + 7(χ²)²/(64n²) + O(n^{−3}).

**Explicit form [mine].** The inequality behind item 3 is (1+u)log(1+u) ≤ u + u²/2 − u³/6 + u⁴/3. With the mean of N copies it gives, for each N,

KL(M_N ‖ Q^N) ≤ χ₂/(2N) − χ₃/(6N²) + (N−1)χ₂²/N³ + χ₄/(3N³), with χ_k = E_Q[(W−1)^k].

I tested it on 300 random small cases: no violation. I did not find this formula in print. It is routine. Call it "a standard Taylor argument" and cite items 1–3.

---

## 3. L3: I(X₁; Z | X₋₁) ≤ log(1 + v/n) ≤ v/n

**Verdict: the exact statement is NOT FOUND.** The question is still open in the texts that I read: arXiv 2511.15051 (Section on open problems) and the April ePrint version (Section 8).

### 3.1 Known results that imply a weaker bound of the same type

Standard step: I(X₁; Z | X₋₁ = x) ≤ the maximum of KL over neighbouring datasets ≤ D_α for each α ≥ 1. So each Rényi-DP bound for shuffling gives a bound on I. I found no paper that writes this remark.

| Source | Bound on I that follows | Conditions |
|---|---|---|
| Erlingsson et al., arXiv 1811.12469, **Remark 1** [read] | 2e^{4ε₀}(E − 1)²/n (use α = 1) | each n > 1, each ε₀ |
| Feldman, McMillan, Talwar, arXiv 2208.04591v2, **Cor. 7.2** [read] | c(1 − e^{−ε₀})²E/n, constant c not given | n large compared with ε₀E |
| Girgis et al., arXiv 2105.05180, **Thm 1** with λ = 2 [read] | log(1 + (E−1)²/(n̄E) + e^{2ε₀ − (n−1)/(8E)}), n̄ = ⌊(n−1)/(2E)⌋ + 1 | each n |

- (1 − e^{−ε₀})²E lies between v and 4v. So the **order** v/n was already known (Feldman et al.), for large n and with an unnamed constant.
- For large n, the bound from Girgis et al. is about 2(E−1)²/n. This is 2(e^{ε₀/2}+1)² times v/n, so at least 8 times larger.

**Fair claim:** "the first bound with the explicit constant v for each n, each randomizer and each input law; it is within a factor 2 of the asymptotic bound of Su et al." Also say that Rényi-DP bounds imply weaker bounds.

### 3.2 Best citation for each step

| Step | Citation | Status |
|---|---|---|
| Common part ν = inf_x R(x), mass γ; each other user sends a blanket sample with probability γ | Balle, Bell, Gascón, Nissim, arXiv 1903.02837, Section 5 (Lemma 5.2: γ ≥ e^{−ε₀}; Lemma 5.3) | [read] |
| Reduction for arbitrary fixed inputs of the other users, for mutual information | Su, Cheng, Wang, arXiv 2511.15051, Thm 13 and Cor. 3 (April ePrint: Thm 15 and Cor. 3) | [read] |
| L1 | Gour, eq. (19), (63); Shvets, Prop. D.2; Hou–Kramer, eq. (10); Polyanskiy–Wu, Prop. 7.17 | [read] |
| E[1/(1+Bin(n−1,γ))] = (1 − (1−γ)^n)/(nγ) ≤ 1/(nγ) | Textbook identity. Chao, Strawderman, JASA 67 (1972), 429–431 | [search only] |
| Maximum over γ is v, at γ = e^{−ε₀/2} | April ePrint 2026/667, **Lemma 2** and its proof. The function is E + 1 − Eγ − 1/γ. It is the same function as in our proof [mine] | [read] |
| Asymptotic form v/(2n) | April ePrint 2026/667, Thm 17. (arXiv 2511.15051, Thm 14, has the weaker constant (E−1)/2) | [read] |

### 3.3 Is the combination stated anywhere?

**No, not in what I found.** The arXiv API query "shuffle model" and "mutual information" gave two papers. Only 2511.15051 is relevant. The arXiv list of Su has no newer shuffle paper. I read or searched six other 2026 papers on shuffling (2601.19154, 2602.09029, 2603.13407, 2603.18080, 2603.21197, 2604.28032). None has L3.

The four quantum convex-split papers that I opened do not contain the words "shuffle" or "differential privacy". One web search for this link gave nothing.

Honest description: L3 replaces the Taylor step of Su et al. (their Lemma 1) by the convex-split bound, and keeps their Lemma 2. A specialist can find this in a short time.

---

## 4. L4: the case n = 1

### 4.1 The constant v

**KNOWN.** Lemma 2 of the April ePrint: E_x[χ²(R_x ‖ Q̄)] − χ²(P̄ ‖ Q̄) ≤ (e^{ε₀/2} − 1)², and it is tight. Q̄ is the blanket with one extra symbol. The bound on it is the same as max χ²(R(x) ‖ ν/γ)/γ [mine, one line].

A related sharp constant: Asoodeh, Zhang, arXiv 2210.13386, Thm 2 [read]: χ²(PK ‖ QK) ≤ e^{−ε}(e^ε − 1)² · min{4TV², TV}. This is for two input laws, not for the blanket.

### 4.2 The capacity of an ε₀-LDP channel

**KNOWN, and better than log(1 + v).**

- **Wang et al., arXiv 1607.08025, Thm 2.1** [read]: the exact maximum of I(X;Y) for the uniform input on d symbols. Subset selection reaches it. The value is at most I_β for a real number β.
- I_β does not depend on d [mine]: **C(ε₀) = ε₀/(E−1) − 1 + log((E−1)/ε₀)**.
- The same formula is the sharp zCDP constant for ε-bounded-range mechanisms: arXiv 2510.25746, Thm 24 and Lemma 25 [read as a page summary]. With the reference law ν/γ, it gives I ≤ C(ε₀) for each input law [mine]. So C(ε₀) is the supremum over all alphabets and input laws.
- Kairouz, Oh, Viswanath, arXiv 1407.1338 [search only]: staircase mechanisms are optimal for mutual information.

| ε₀ | log(1+v) | C(ε₀) | ratio |
|---|---|---|---|
| 0.1 | 0.00263 | 0.00125 | 0.48 |
| 1 | 0.351 | 0.123 | 0.35 |
| 2 | 1.374 | 0.474 | 0.35 |
| 4 | 3.733 | 1.670 | 0.45 |
| 8 | 7.963 | 4.923 | 0.62 |

**Consequence.** Do not promote the case n = 1 of L3. It is weaker than a known exact result. By data processing, the better statement is I ≤ min{C(ε₀), log(1 + v/n)}.

---

## 5. L5: is the leading constant v/2 sharp?

**Verdict: known in the limit ε₀ → 0 (implied). NOT FOUND for fixed ε₀.**

Known:
- Upper bound on the limit of n·I: v/2 (April ePrint, Thm 17). The paper says that this coefficient is optimal **inside the blanket method**. It does not say that a real randomizer reaches it.
- Lower bound: kRR with uniform i.i.d. inputs gives n·I → (k−1)(E−1)²/(2(E+k−1)²) (arXiv 2511.15051, last example; April ePrint, Example 6.1) [read].
- With k = 2 and ε₀ → 0, both values are ε₀²/8 to first order. So v/2 is sharp in this limit. The papers do not say this, as far as I saw.
- For binary inputs and a fixed composition, Shvets, arXiv 2602.09029v6, gives the exact coefficient I_π/8 [read, the passage before Lemma 6.1; Thm 5.5 in v4].

Derived here [mine], not found in print:
- All users i.i.d. with the same input law: the best coefficient over all randomizers is **(E−1)²/(8E)**. Subset selection reaches it (fraction 1/(1+E)). kRR with k = 1 + E also reaches it if E is an integer. The asymptotic step is Prop. 7.17 of Polyanskiy–Wu or Lemma 1 of Su et al.
- All other users at one fixed input: I found the formula **(E−1)²/(2(1+√(1+E))²)** again as the best value of a construction with two output blocks. I did not prove that it is the best possible.
- The larger of these two values is at least 0.765 times v/2 for each ε₀ (numerical, ε₀ < 20, minimum near 0.58). The ratio tends to 1 for ε₀ → 0 (first formula) and for ε₀ → ∞ (second formula).

So the constant v/2 is sharp at both ends. For fixed ε₀ the exact value is open in what I read. I found no paper with the second formula.

---

## 6. Places that gave nothing directly useful

- **Sampling with and without replacement, finite de Finetti** (arXiv 2404.06632 [searched by keyword]; 2407.12921 [search only]). They compare different laws. No L1. I did not open Stam 1978 or Diaconis–Freedman 1980.
- **Noisy permutation channel** (Tang–Polyanskiy, arXiv 2111.00559 [searched by keyword]). Coverings of the simplex in KL. No L1.
- **Rényi resolvability** (Yu–Tan, arXiv 1707.00810 [searched by keyword]), **exact exponents** (Parizi–Telatar–Merhav, arXiv 1601.04276 [searched by keyword]), **exact order of soft covering** (arXiv 1902.07956, eq. (95) [read]: the bound of Hou–Kramer, cited there as well known, from Hayashi 2011, Appendix IV).
- **Convex splitting in trace distance** (Cheng–Gao, arXiv 2304.12055, Thm 6 [read]). Not relative entropy.
- **Quantitative information flow** (Jurado et al., arXiv 2305.13075 [read as a page summary, first half]). Exact Bayes vulnerability for kRR and shuffling. No mutual information.
- **Mix networks, needle in a haystack, InfoNCE** [search only]: no bound of this form found.

## 7. What I could not open, and how sure I am

Not opened:
- eprint.iacr.org (as instructed). I used the two local text copies.
- Bloch–Guha 2017 (IEEE). Read only as quoted in two later papers.
- Chao–Strawderman 1972, Hayashi 2006 and 2011, Han–Verdú 1993, Cuff 2013, Stam 1978, Diaconis–Freedman 1980.
- The planned shuffle-DP paper of Su, Cheng, Wang. I found no trace of it.

Confidence:
- **L1 is known: very high.** I read the exact statement in two papers.
- **L2 is known up to the remainder: high.**
- **L3 with the constant v is not in print: medium-high.** The risk is a paper of 2026 that search engines do not show yet, or a remark inside a long paper.
- **Weaker bounds of the type of L3 are implied by older Rényi results: high.** Remark 1 of arXiv 1811.12469 is explicit. The step from Rényi divergence to mutual information is standard.
- **L4: high.**
- **L5: medium.** The search on this point was smaller. The formulas marked [mine] have only a hand derivation and small numerical checks.

I did not check the project's own proof of L3 line by line. That was not the task.
