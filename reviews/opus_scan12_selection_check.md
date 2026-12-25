# Referee check of round 12: selection among hidden candidates (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_selection_check.txt` (claims N1 to N4). Note under review: `research_notes/DP LLM 训练近期顶会论文调研/scan12_rl_rollouts.md`, Sections 2 to 4.
My scripts and outputs: `scratch/night12/opus_s12_selection/` (`n1_exhaustive`, `n1_compose`, `n2_softmax`, `n34`).

**How I read.** The question file states the claims, so no reading was blind. I looked at 2501.19080, 2608.26324 and 2402.06701 before I opened the note. I read all papers through a web tool that extracts and
summarises HTML pages. I did not see the raw pages, so short quotations and theorem numbers come through that tool. Before I wrote my scripts I printed the scout's outputs and the file `slot_shift.py`. My scripts are new code, but
my stream for N3 has the same form as the scout's stream.

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Closest source | Collision risk |
|---|---|---|---|---|---|
| **N1, E1** `s^n ≤ E φ(Y_J) ≤ 1-(1-s)^n` | **FULLY PROVED** | yes, both sides | **FOLLOWS EASILY** (one line). The weaker one-sided bound `P(Y_J ∈ A) ≤ n π(A)` is KNOWN | Block and Polyanskiy, 2302.04658 (Feb 2023), Lemma 29, for any "selection rule" | high for the inequality alone |
| **N1, E2** trade-off curve and `δ(ε)` | **FULLY PROVED**, and for **every real `ε`** | Exact maximum. For each single `ε` a base law with **two texts** attains it | **NOT FOUND** as a privacy statement. The proof is an exercise | the same; PrivBoN, 2608.26324 (Aug 2026), has no theorem about zero noise | medium |
| **N1, sharpness** | **PROVED WITH A CHANGE**: "standard Borel" is not needed; with atoms there is an exact value (Section 2.3) | One pair for all `ε` if `π` has no atoms. With atoms: attained at `ε` if and only if an event of mass `s*(ε)` exists | law of the best of `n`: KNOWN (textbook) | – | medium |
| **N1, T texts** (mine) | **PROVED** from a known composition theorem; numbers ONLY NUMERIC | yes, if `π` has no atoms | FOLLOWS EASILY | Dong, Roth, Su, 1905.02383 | medium |
| **N2, E3** softmax, `D = R` | **FULLY PROVED**, exact, for every real `ε` and every `π` (form with events) | Maximum; the reward pair depends on `ε` | NOT FOUND | PrivBoN, Theorem 3.1 (`2Δ/σ`, not exact) | low to medium |
| **N3** stream of users | The arithmetic is right. The printed conclusion fails for one reading (deletion and re-indexing). **One number needs a change** (Section 4) | Shift `2√I/z` is attained for general bounded updates | **KNOWN** effect; for this paper NOT FOUND | 2403.17673 (Mar 2024), Section 2.2 | high |
| **N4** buffer reuse | Correct | – | **KNOWN** | 2310.16960v2, Section 4, states the correct order | high |

## 2. N1: best of n, private judge, no noise

### 2.1 Exact conditions

- `(𝒴, π)` is any probability space. `n ≥ 1` for E1, `n ≥ 2` for the formula. For `n = 1` nothing private is used, and the divergence is `max(0, 1 - e^ε)`.
- `Y_1, …, Y_n` are **independent** with the law `π`. `J` is **any** random index on the same probability space. It can use all candidates, private data and extra randomness. Ties and tie-breaking do not matter.
- `π` and `n` do not depend on the private data. If the private data choose `n`, the theorem holds with a public upper bound `n_max`, because this is again a selection rule among `n_max` candidates.
- The neighbouring relation does not matter: the bound compares **any two** rules. So it is the same for one label, one patient or the whole data set.
- The observer sees **only the text**. Three changes of the setting destroy the result completely:
  1. *The index is also released.* The rules "always 1" and "always 2" give `δ(ε) = 1` for all `ε`. The same holds for each side channel that shows the index, for example a halting time or the number of rejected drafts.
  2. *Candidates are not independent.* Draw two different texts without replacement from two texts, `n = 2`. The two rules can give disjoint outputs, so `δ = 1`. Beam search and "diverse" sampling are of this type.
  3. *The prompt or the base model is private.* Then `π` changes.
- Generalisation: if the candidates are independent with different laws, replace `s^n` by `∏ s_i` and `(1-s)^n` by `∏ (1-s_i)`.

### 2.2 Proof, checked

*E1.* For numbers `φ(Y_i) ∈ [0,1]`: `∏_i φ(Y_i) ≤ min_i φ(Y_i) ≤ φ(Y_J) ≤ max_i φ(Y_i) ≤ 1 - ∏_i (1 - φ(Y_i))`. Take expectations and use independence. Correct.

*E2.* Let `P`, `Q` be the laws for two rules, `φ` a test, `α = E_Q φ`, `β = 1 - E_P φ`, `s = E_π φ`. Then `α ≥ s^n` and `β ≥ (1-s)^n`. So `α^(1/n) + β^(1/n) ≥ 1`. Correct.

*Profile.* Let `c = e^ε`, **any real `ε`**. `E_P φ - c E_Q φ ≤ g(s) := 1 - (1-s)^n - c s^n`. Put `r = c^(1/(n-1))`, `a = r/(1+r)`, `b = 1/(1+r)`. Then `a + b = 1` and `c b^(n-1) = a^(n-1)`.
The tangent inequality `x^n ≥ a^n + n a^(n-1) (x - a)` for `x ≥ 0`, `a > 0` gives

`(1-s)^n + c s^n ≥ a^n + c b^n + n a^(n-1) ((1-s) - a + s - b) = a^n + c b^n = a^(n-1) (a + b) = a^(n-1)`.

So `δ(ε) ≤ 1 - a^(n-1) = 1 - (1 + e^(-ε/(n-1)))^(-(n-1))`, with equality at `s* = b = 1/(1 + e^(ε/(n-1)))`. This proof uses no derivative. The formula also has the
symmetry `δ(-ε) = 1 - e^(-ε) (1 - δ(ε))`, so negative `ε` is consistent.

### 2.3 Sharpness and atoms

**Proposition (exact value for each base law, mine).** For each probability space `(𝒴, π)`, each `n ≥ 1` and each real `ε`, the largest `ε`-hockey-stick divergence over all pairs of selection rules is
`max_S g(π(S))`, over the measurable events `S`. It is a maximum.

*Proof.* The divergence is a supremum over events, and E1 with `φ = 1_S` gives the upper bound. For the lower bound fix `S`. Rule 1 takes a candidate in `S` if there is one. Rule 2 takes a candidate outside `S` if there is one. Then
`P(S) = 1 - (1-π(S))^n` and `Q(S) = π(S)^n`. The set of values `π(S)` is closed (range of a finite measure) and `g` is continuous, so the supremum is a maximum. ∎

Consequences:
- **No atoms.** Each `s ∈ [0,1]` is the mass of an event. So the formula of E2 is the exact value. For **all `ε` with one pair**: a space without atoms (any such probability space, not only standard Borel) has a function `F` with the uniform law; take the largest
  and the smallest `F(Y_i)`. The set `{F > 1-s}` has the masses `1-(1-s)^n` and `s^n`.
- **Finite vocabulary of whole texts.** The formula is attained at a given `ε` if and only if an event has mass exactly `s*(ε)`. Otherwise the value is strictly smaller, because `g` is strictly concave for `n ≥ 2`. The formula is approached if the largest atom tends to 0.
  For `n = 2` and largest atom `p`: `0 ≤ gap ≤ (1 + e^ε) p²/4`.
- **Two texts are enough for one `ε`.** The base law `π = Bernoulli(s*(ε))` attains it. This is the shortest route to a Lean proof of exactness.
- **Large atoms help.** If one text has the probability 0.99, then the exact `δ(1)` is 0.0196 for `n = 2` and 0.0394 for `n = 4`, against 0.2689 and 0.8023. A model with low entropy on a prompt reveals less. This needs a known bound on the masses.
- **A sensitivity bound on the reward does not help.** The rewards `r = Δ 1_S` and `r' = Δ 1_(S^c)` differ by `Δ` and give the worst case for each `Δ > 0`.

### 2.4 Tests

- *Exhaustive.* All pairs of deterministic rules for (2 texts, `n = 2`), (2, 3), (3, 2), four random base laws, `e^ε ∈ {0.3, 1, 2.7, 20}`. Kernels are mixtures of deterministic rules and the divergence is jointly convex, so this covers all kernels. The maximum
  equals `max_S g(π(S))` up to `1e-13`. It never exceeds the formula of E2.
- *Random.* 20,000 pairs of kernels (random, greedy for the test, greedy against it) with random tests: least `α^(1/n) + β^(1/n) = 1.00004`.
- *Numbers of the note.* All reproduced: `ε` at `δ = 1e-5` is 11.51 (`n = 2`), 37.83 (`n = 4`), 94.21 (`n = 8`), 213.3 (`n = 16`). At `δ = 1e-3`: 6.91, 24.02, 61.97, 144.2. New: `n = 3` gives 24.41 at `1e-5`.
  The approximation `(n-1) ln((n-1)/δ)` agrees to three decimals at `δ = 1e-5`.

### 2.5 Composition over T released texts

Let each text have a public prompt and new independent hidden candidates. The rules can depend on earlier released texts. Each step has the trade-off function `f(α) = (1 - α^(1/n))^n`, so `f^{⊗T}` is valid (composition theorem of Dong, Roth and Su).
If the base laws have no atoms, `T` independent copies of (best, worst) attain it. So `f^{⊗T}` is exact.
The privacy loss of one text under the first law is `L = (n-1) log(U/(1-U))` with `U ~ Beta(n,1)`. Therefore:
- KL divergence `= (n-1) H_(n-1)`, with the harmonic number `H`: 1 nat for `n = 2`, 5.5 for `n = 4` (confirmed by integration).
- Rényi divergence of order `λ` is finite if and only if `λ < n/(n-1)`. So an RDP accountant with orders `≥ 2` gives **no** finite value, also for `n = 2`.

| `n`, `T` | total variation | `ε` at `δ = 1e-5` |
|---|---|---|
| 2, 1 | 0.500 | 11.51 |
| 2, 2 | 0.667 | 14.8 |
| 2, 5 | 0.877 | 22.6 |
| 2, 10 | 0.971 | 33.2 |
| 2, 20 | 0.998 | 51.3 |
| 4, 5 | 0.9995 | 79.8 |

Method: convolution of a discretised loss with rounding down and up; the two results agree to the digits shown (FFT rounding is not bounded formally). The Monte Carlo values 0.88 and 0.998 of the note agree.

### 2.6 Prior art

- **2302.04658** (Block and Polyanskiy; v1 February 2023, COLT 2023, v3 February 2024). It has the same object: a "selection rule" is any random index that can depend on all samples. Lemma 29: the density of the selected sample is at most `n`. The tool found neither
  `1-(1-π(A))^n` nor `π(A)^n` as a bound, and no comparison of two rules. **The note must cite this paper. The scout did not find it.**
- **2603.05739** (best-of-N, uses the same formalism): no such bound found in the part read, no privacy. **2612.10757** (best-of-N with discrete judges): `1-(1-q)^N` only as the probability that a top score occurs; no privacy.
- **2608.26324v1** (PrivBoN): Theorem 3.1 and Lemma E.1 are about added noise. I found no theorem about zero noise and none that uses the hidden candidates. The abstract says that plain best-of-N gives no privacy protection. N1 makes this exact: at `n = 2` some approximate
  protection exists, and at `n ≥ 4` almost none. Pith has not reviewed this paper.
- **1811.07971, 2402.06701**: each candidate comes from a DP run, and the number of runs is random. A different object. The same holds for `BestOfKPatient.lean` and `BestOfKProfile.lean`: there the law of one run changes with the data and the score is common. Here the law is common
  and the score changes. No overlap of statements.
- **2401.01879, 2505.03156, 2507.05913**: not opened. Search summaries for this group speak of the divergence to the base law or to the tilted law.
- Statistics: the laws `F^n` and `1-(1-F)^n` are Lehmann alternatives (textbook). I found no source for the curve `α^(1/n) + β^(1/n) = 1`. Search engines read this formula badly, so "not found" is weak evidence here.
- AI-written work: web searches and Pith, no hit. I did not search inside Zenodo or GitHub.

**New statement or textbook exercise?** The inequality is an exercise. The privacy statement (exact for all pairs of rules, for each `ε`, with the exact role of atoms) was not found. Present it as "a simple exact answer", never as a deep theorem.

**Rule for a practitioner.** "The text comes from the public model" is not a privacy argument. With `n = 2` hidden candidates one released text costs `ε = 11.5` at `δ = 1e-5`; with `n = 4` it costs 37.8. Never release the index or the number of rejected drafts. Use noise in the selection.

## 3. N2: softmax selection, rewards in [0, R], arbitrary neighbours

**Exact statement.** `a = R/τ ≥ 0`, `n ≥ 1`, any `π`, any real `ε`, `J' ~ Bin(n,s)`, `U(s) = E[J'/(J' + (n-J')e^(-a))]`, `L(s) = E[J'/(J' + (n-J')e^a)]`. For each `π` the exact divergence over all pairs of measurable rewards `𝒴 → [0,R]` is
`max_S [U(π(S)) - e^ε L(π(S))]`. If `π` has no atoms, this is `max_(0≤s≤1) U(s) - e^ε L(s)`. **FULLY PROVED; the claim is correct and exact.**

*Proof.* Fix an event `S` and the candidates, and let `j` of them lie in `S`. The selection probability of `S` is `A/(A+B)`, with `A = Σ_(Y_i ∈ S) e^(r(Y_i)/τ) ∈ [j, j e^a]` and `B ∈ [n-j, (n-j)e^a]`. It increases in `A` and decreases in `B`. So it lies between
`j/(j+(n-j)e^a)` and `j/(j+(n-j)e^(-a))` (0 for `j = 0`, 1 for `j = n`). Average over `j ~ Bin(n, π(S))`. This gives `P(S) ≤ U` and `Q(S) ≥ L`. The rewards `R 1_S` and `R 1_(S^c)` give equality in both at the same time. The maximum exists because the range of
`π` is closed and `U`, `L` are polynomials in `s`. ∎

- *Attained:* yes, for each `ε`, by two-valued rewards. The event depends on `ε`. I do not claim one pair for all `ε`.
- *Limits:* `a → ∞` gives N1. `n = 1` gives `U = L = s`. The pure value is `log((1+(n-1)e^a)/(1+(n-1)e^(-a)))`, the limit `s → 0`, as in the project note `scan4`; for `n ≥ 2` and `a > 0` it is not attained by an event.
- *Test:* 6,000 random cases (2 to 4 texts, `n` 2 to 4, `ε` from -1 to 6, random and two-valued rewards): largest excess over the formula `9e-16`, attainment error `4e-15`. Numbers of the note reproduced: `(16, 3.9)`: pure 6.344, 6.339 at `1e-5`; `(2, 8)`: 8.0 and 7.83.
- *Open:* neighbours with `D < R`. The best common shift can differ for different `j`, so the pointwise bounds are perhaps not attained together.
- *Use:* small. At `δ = 1e-5` the gain over the pure value is below 0.2 in these examples.

## 4. N3: a stream of users, 2501.19080v1

**What the paper prints.** Definition 4.1: `D'_M = D_M \ {τ_u}`, the data differ only in user `u`. Section 3.3: add-or-remove adjacency for the sensitivity. Algorithm 2: users `u = 1, 2, …`; update when `u mod K = 0`; sum of clipped updates divided by the fixed `K`; noise `zS/K`.
Theorem 4.3: if one update is `(ε,δ)`-TDP, then the whole training is. The proof uses parallel composition on disjoint data and says that the analysis "does not depend on the number of iterations". I found no sentence that says that batch membership is fixed, or that the place of a removed user stays
empty. Only v1 exists (31 January 2025).

| Reading | Status of Theorem 4.3 |
|---|---|
| R1. Zero-out: the place of `u` stays, with a null update; divisor, noise and schedule are fixed | **Holds** |
| R2. Batch membership is a function of the user alone (public label, calendar slot), and updates occur at public times | **Holds** |
| R3. Replacement in the same place | Parallel composition holds, but one update then has sensitivity `2S/K`, not `S/K` |
| **R4. Deletion, and Algorithm 2 runs on the shorter list** | **The printed conclusion fails** |
| R5. Deletion, labels stay, the loop skips `u`, and `u` is a multiple of `K` | Literal reading: the test `u % K = 0` never occurs for this batch, so the update is missing. A borderline case |

The word "neighbour" and the set difference support deletion. The notation `M_(-u)` (outputs for all users except `u`) and the phrase about differing only in the data of `u` support a fixed index. The text does not decide. So write "the definition does not exclude R4", not "the theorem is false".

**R4, exact size.** Let `u` be the first of `KI + 1` users. Batch `i` loses one user and gains one, so its sum moves by at most `2S`. With updates `±S` at the batch borders all `I` shifts are `2S`. Exhaustive check for `K = 2`, `I = 3`: the largest sum of squared shifts is
`4I`. So for general bounded updates the whole training is `2√I/z`-GDP, and this is exact. I did not check that a real policy gradient can produce such updates at each step.

**Correction to the note.** The "claimed ε" 1.27 (`z = 3`) and 4.38 (`z = 1`) are exact Gaussian values, not the numbers of the paper. The formula of its Appendix B.1 for `ε ≥ 1` gives **1.56** and **5.00**. The conclusion is the same:

| `z` (`δ = 1e-5`) | formula of the paper | exact, zero-out | R4, `I = 1` | `I = 2` | `I = 10` | `I = 100` |
|---|---|---|---|---|---|---|
| 1 | 5.00 | 4.38 | 10.0 | 15.5 | 46.2 | 284 |
| 3 | 1.56 | 1.27 | 2.75 | 4.09 | 10.7 | 49.9 |
| 6 | 0.76 | 0.59 | 1.27 | 1.87 | 4.65 | 19.1 |

*Distance to the experiments.* `K = 8` and `z` from 0.25 to 6 occur in the paper (Table 3, Figure 6). The locomotion runs use `z = 0.05` and `0.1`, where the formula already gives about 290 and 95.

**Public comments.** Pith has a machine review (9 August 2026). It does not discuss adjacency or batch shifts. Its main objection is different: the advantage estimates use a value function trained on private trajectories, so one user can change all `K` updates. I did not check this objection. A
Moonlight review has no criticism. A doctoral thesis by the first author exists (theses.fr entry, not read).

**Prior art, value.** KNOWN effect. 2403.17673, Section 2.2, says that add/remove cannot be used for deterministic batches, because the number of records is fixed there, and it takes zero-out from Kairouz et al. (2021). **N3 is a remark about a definition.** The useful rule: "one pass, each patient
once" gives parallel composition only if the slot of a patient does not depend on the other patients. Use calendar slots or public labels, or declare zero-out. No separate Lean headline.

## 5. N4: one rollout buffer for K updates (short check)

- Correct for a buffer drawn once by Poisson sampling, `K` full-buffer updates, each with new noise, public learning rates: one coin and the shift `√K/σ`. The updates can be adaptive.
- My own accountant (`δ = 1e-5`, `q = 0.02`, 50 buffers): `σ = 1`, `K = 4`: reuse 8.00, fresh 1.90 (note: 8.00, 1.95). `σ = 0.6`, `K = 4`: reuse 29.8, fresh 7.34 (note: 29.8, 7.36). The small differences for "fresh" come from discretisation; I did not find which value is nearer.
- 2310.16960v2, Section 4: `T_PPO = 1` in the main results; for `T_PPO > 1` it says that composition over the rounds must come first and amplification second. Table 5 has rows for `T_PPO = 1, 2, 4, 8` at `ε = 4`, and the paper does not say how the noise was computed. **No claim is possible.**
- 2610.07212v1 (DP-GRPO): one gradient step for each batch. Not affected. 2501.19080v1: 4 or 8 local epochs, but only one clipped and noised release for each user. Not affected.
- 2603.03054v2 (PrivMedChat): 3 PPO epochs. The text that I read does not state the sampling or the noise of this stage. I did not check its code.
- So: I found **no** published table for which a wrong account is shown.

## 6. Ranking for Lean

| Rank | Target | Importance | Collision | Length (estimate) |
|---|---|---|---|---|
| **1** | N1: Theorems A, B, C below, plus the released-index example | medium to high: best-of-n and synthetic notes chosen by a private judge | medium | 200 to 350 lines |
| **2** | N2 in the same file, for a finite set of texts | medium | low to medium | 200 to 300 lines more |
| 3 | N3 as a docstring remark, or one small example | low | high | – |
| 4 | N4 | low | high | not recommended |

### 6.1 Target 1: statements

*Definitions.* `𝒴` a measurable space, `π` a probability measure on `𝒴`, `m : ℕ` with `1 ≤ m`, `n = m + 1`. `(Ω', ν)` a probability space for the randomness of the rule. A rule is a measurable `J : (Fin n → 𝒴) × Ω' → Fin n`.
`selectLaw π ν J := ((Measure.pi fun _ => π).prod ν).map (fun p => p.1 (J p))`. Put `a(ε) = 1/(1 + exp(-ε/m))`, `b(ε) = 1 - a(ε)`, `δ_n(ε) = 1 - a(ε)^m`.

**Theorem A.** For each rule and each measurable `S`, with `s = π(S)` as a real number: `s^n ≤ selectLaw(S) ≤ 1 - (1-s)^n`.
*Proof.* (1) The map `p ↦ p.1 (J p)` is measurable, because the preimage of `S` is the finite union over `i` of `{J = i} ∩ {p.1 i ∈ S}`. (2) `{∀ i, y_i ∈ S} ⊆ {y_J ∈ S}`, and `{∀ i, y_i ∈ Sᶜ} ⊆ {y_J ∈ Sᶜ}`. (3) The left sets are `Set.pi univ (fun _ => S)` times `univ`; their masses are
`s^n` and `(1-s)^n` (`Measure.pi_pi`, `Finset.prod_const`, `Measure.prod_prod`). (4) Monotonicity, and `selectLaw(S) = 1 - selectLaw(Sᶜ)`. ∎

**Theorem B.** For **any two** rules `J_1, J_2` (also with different `Ω'`), each real `ε` and each measurable `S`: `selectLaw_1(S) ≤ e^ε selectLaw_2(S) + δ_n(ε)`.
*Proof.* (1) By A it is enough that `(1-s)^n + e^ε s^n ≥ a^m` for `s ∈ [0,1]`. (2) `0 < a`, `0 < b`, `a + b = 1`, and `a/b = e^(ε/m)`, so `e^ε b^m = a^m`. (3) For `x ≥ 0`, `t > 0`: `x^n ≥ t^n + n t^m (x - t)`. This is Bernoulli `1 + n u ≤ (1+u)^n` with `u = x/t - 1 ≥ -1`, times `t^n`
(`one_add_mul_le_pow`). (4) Use (3) with `(x,t) = (1-s, a)`, and `e^ε` times (3) with `(x,t) = (s, b)`. The linear terms are `n a^m (1-s-a)` and `n e^ε b^m (s-b) = n a^m (s-b)`. Their sum is 0, because `1 - s - a = b - s`. (5) The rest is
`a^n + e^ε b^n = a^m a + a^m b = a^m`. ∎
In the library form this is `Indist (Curve.approx ε (ENNReal.ofReal (δ_n ε))) (selectLaw_2) (selectLaw_1)`. The order of the arguments is important: `indist_approx_iff` bounds the **second** law by the first.

**Theorem C (exact).** For each `m ≥ 1` and each real `ε`, `δ_n(ε)` is the least `δ ≥ 0` that is valid in Theorem B for all `𝒴`, `π` and pairs of rules. A base law on `Bool` attains it.
*Proof.* `𝒴 = Bool`, `π{true} = b`, `S = {true}`, `Ω' = Unit`. `J_1(y)` is an index with `y_i = true` if there is one, and `0` otherwise. `J_2(y)` is an index with `y_i = false` if there is one, and `0` otherwise. Then `{y_(J_1) = false} = {all false}`, so `selectLaw_1(S) = 1 - a^n`.
And `{y_(J_2) = true} = {all true}`, so `selectLaw_2(S) = b^n`. The difference is `1 - a^n - e^ε b^n = 1 - a^m`, by step (5) of B. All functions on the finite space are measurable. ∎

**Corollaries.** `n = 2`: `δ = 1/(1+e^ε)`. `ε = 0`: total variation `1 - 2^(-m)`. For each `ε`: `δ_n(ε) > 0`, so no finite pure-DP parameter is valid for the class.
**Example (index released).** `J_1 = 0`, `J_2 = 1` constant, observer sees `(J, Y_J)`: the event "index = 0" has the probabilities 1 and 0. So only `δ ≥ 1` is valid, for each `ε`.

*Minimum deliverable:* A, B, C and the case `n = 2`. *Optional:* the trade-off form, from `(selectLaw_2 S)^(1/n) ≥ s` and `(1 - selectLaw_1 S)^(1/n) ≥ 1-s` (`Real.rpow`); the exact value for each base law (for a finite `𝒴` the maximum is over a finite set of events).
*Library:* `Curve.approx`, `Indist`, `indist_approx_iff`, `indist_pureDP_iff` (`Core/Curve.lean`, `Core/Indist.lean`). Mathlib: `Measure.pi_pi`, `Measure.prod_prod`, `one_add_mul_le_pow`. For tests with values in `[0,1]`: `integral_fintype_prod_eq_pow`.

*Text for the docstring.* One released text. Public prompt and base model. Independent hidden candidates. The index is not released. "Exact" is a statement about the class of all rules; for one given reward model the loss can be much smaller. Cite 2302.04658 and 2608.26324.

### 6.2 Target 2: softmax selection

`𝒴` finite, `π` a probability on `𝒴`, `n ≥ 1`, `a ≥ 0`, scores `r : 𝒴 → [0,a]` (the reward divided by `τ`). `softLaw r (y) = Σ_(x ∈ 𝒴^n) (∏ π(x_i)) · (Σ_(i : x_i = y) e^(r(x_i))) / Σ_i e^(r(x_i))`.
`u_j = j/(j+(n-j)e^(-a))`, `l_j = j/(j+(n-j)e^a)`, `U(s) = Σ_(j≤n) C(n,j) s^j (1-s)^(n-j) u_j`, and `L` in the same way with `l_j`.
**Theorem D.** For all scores `r, r'` with values in `[0,a]`, each `S ⊆ 𝒴` and each real `ε`: `softLaw r (S) - e^ε softLaw r' (S) ≤ U(π(S)) - e^ε L(π(S))`. Equality holds for `r = a 1_S`, `r' = a 1_(S^c)`. So the exact divergence for `π` is the maximum over the finite set of events `S`.
*Proof:* Section 3. Steps: (1) exchange the sum over `y ∈ S` with the sum over `x`; (2) for fixed `x` with `j` entries in `S`, bound `A/(A+B)`; for `0 < j < n` cross-multiply `A (n-j) e^(-a) ≤ j B`, from `A ≤ j e^a` and `B ≥ n-j`; the other direction is the same; `j = 0` and `j = n` are direct;
(3) group the tuples by `j`; the mass of the tuples with `j` entries in `S` is `C(n,j) s^j (1-s)^(n-j)`; (4) equality: the scores are constant on `S` and on its complement. ∎
*Minimum deliverable:* Theorem D for finite `𝒴`. The step with the longest proof is (3).

## 7. Not read, not checked

- 2401.01879, 2505.03156, 2507.05913; the PMLR version of 2302.04658; the last parts of the long HTML pages of 2302.04658, 2603.05739, 2612.10757, 2603.03054, 2610.07212 and 1811.07971.
- OpenReview, eprint, Project Euclid, Google Scholar, the thesis on theses.fr. Textbooks on Lehmann alternatives and ROC curves.
- Zenodo and GitHub were covered only by general web search. Code of PrivMedChat and of the DP-PPO paper.
- The Pith objection about the value function in 2501.19080. The other candidates of the note (Section 1, the clip with batch statistics) are outside my question file.
