# Referee check of round 11: adaptive (Claude Opus 5.6, 24 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan11.md`; its claim names differ from the theorem names of the final document `docs/数据处理、误差反馈、模型合并与推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan11_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts: `scratch/night11/opus_s11_adaptive/`. No project file was changed. No `lake build`, no PDF, no git write.
Notation: "clip(z, C)" is the projection on the ball of radius C. Φ̄ is the normal upper tail. δ(ε) is the hockey-stick divergence.

## 0. Verdict table

| Claim | Correctness | Prior art | Closest source, date | Collision risk |
|---|---|---|---|---|
| A1: the noise condition of Theorem 3.7 of 2311.14632v2 is too small | FULLY PROVED. The inequality as printed fails. New: with fixed-size batches, raw gradients of 3·C1 are enough at the GPT-2 parameters | NOT FOUND (the failure) | 2311.14632v2, 17 Apr 2024; no public comment found | low to medium |
| A1, final model alone, very large gradient | FULLY PROVED (numbers reproduced) | NOT FOUND | same | low to medium |
| A1b: account with 2·C2 after the first participation | FULLY PROVED (upper bound); attained for full batches | FOLLOWS EASILY from `adaptive_mixture_le` | 2310.15526, Lemma 4.5 | low |
| A1b, new: account for a finite raw residual H (energy lemma and budget mixture) | FULLY PROVED (proof in Section 2) | PARTLY KNOWN: the case of one scenario is Theorem 11 of 2209.15596. The mixture form and the energy lemma: NOT FOUND | 2209.15596 | low |
| A2 (i): number n of adapters is missing in the noise | FULLY PROVED for Eq. 6 with Theorem B.10; the public code has the same defect | PARTLY KNOWN: the √n principle is known; a machine review saw that n is missing; no numeric violation found | 2212.01539; pith.science review, 6 Aug 2026 | medium |
| A2 (ii): the raw median in the noise scale | FULLY PROVED, for both readings of "buffer" | PARTLY KNOWN, same review | same | medium |
| A2, new: the CLT accountant is not a bound, fails with one adapter | ONLY NUMERIC (one closed event per number) | KNOWN phenomenon | not searched further | high |
| A3: noise scale, limit √(2d)·r | FULLY PROVED: exact formula and two-sided finite-d bounds (Section 4) | FOLLOWS EASILY / PARTLY KNOWN | NDIS, 2309.01243 v4 (18 May 2026), Theorem 4.1, Lemmas 2 and 3; 1810.08693, Theorem 1.1 | medium |
| A3: with a mean shift, √(Δ²/s² + 2dr²) | ONLY NUMERIC for finite d; the limit is standard local normality | FOLLOWS EASILY | same | medium |
| A4: uncentred count, μ² = σ⁻² + 3/(4σ_u²) | FULLY PROVED | **KNOWN**: Opacus issue #851 has the same formula | issue #851 and pull request #852, 19 Oct 2026 | already public |

## 1. A1: Theorem 3.7 of arXiv 2311.14632v2

### 1.1 All assumptions of the theorem

Read: the whole HTML of v2, with A.2, A.3 and C.1 to C.4.

- **Algorithm 2.** e⁰ = 0. v^t = (1/B) Σ clip(g_i, C1) + clip(e^t, C2). x^{t+1} = x^t − η^t (v^t + w^t), w^t ~ N(0, σ1² I). e^{t+1} = e^t + (1/B) Σ g_i − v^t.
- **Hypotheses.** Only Assumptions 3.4 and 3.5. Assumption 3.4: the per-sample gradients are unbiased with variance bound σ²/N; the text derives |∇f − g_i| ≤ σ. Assumption 3.5: G = sup |∇f| (the average gradient).
  Assumptions 3.1 and 3.2 (lower bound, smoothness) belong to the convergence theorem, not to this theorem.
- **Thresholds.** 0 < C1 ≤ C2 ≤ C/B, and B/N ≤ 1/5. They need no relation to G or σ.
- **Noise.** σ1² ≥ 32·T·G̃·log(1/δ)/(N²ε²), with G̃ = C1² + 2·min{C², G'²} and G' = max{0, G + σ − C1}.
- **No upper limit on ε. No lower limit on T.** The step sizes η^t are free.
- **Released:** x^t at every step; not e^t and not v^t. The proof bounds the full sequence x⁰, ..., x^T.
- **Sampling.** The text says a random minibatch of size B. The proof lets each record enter independently with p = B/N.
- **Neighbours.** One record is added (proof), or the sets differ in one sample (definition).

### 1.2 Does a hypothesis or a constant pay for the late effect?

No.

- The term min{C², G'²} is the only term for the error state. It has the factor B²/N² (amplification), like the clipped gradient. It pays for one participation, not for the later effect.
- C ≥ B·C2. So for ordinary gradients the minimum is G'², not C². The noise is then much smaller than the σ1 = 1.6716 of the scout. The scout did not use this.
- No hypothesis excludes a linear loss or a large gradient. The paper says that the bounds can be arbitrarily large.

**Where the proof breaks.**
1. It uses |clip e − clip e'| ≤ α·|e − e'| with α < 1. Only α = 1 is true in general.
2. Lemma A.6, step (c), replaces (1−α_e)e − (1−α_e')e' by (1−α_e)(e − e'). So it gets a geometric loss of memory. In truth e − clip(e) keeps all differences along a ray outside the ball. The difference does not decay.
3. Lemma A.10 has conditions on the order α and on σ. They do not appear in the theorem. So the limit on ε is lost. This is a separate, known type of gap (Section 1.7).

### 1.3 The smallest counterexample that I found: "store and release"

C1 = C2 = 1, dimension 1.

- **D:** N records with the same loss φ. φ' = 2 for x ≥ 0, φ' = 1 for x ≤ −1, smooth and increasing between.
- **D':** one record is replaced by one with loss φ(x) + h·x. Its raw gradient is φ' + h ≤ 2 + h.
- **Batches:** uniform with fixed size B. More generally: the sum of the other records in the batch is fixed.
- **Path:** x⁰ = 1/2, η^t = 1/(100T) except η^{T−3} = 1. So x^t ≥ 0 for t ≤ T−3, and x^{T−2}, x^{T−1} ≤ −1.

*What happens.* Every clipped gradient is 1 in both worlds.
In D: e^t = 1 for 1 ≤ t ≤ T−2, then e^{T−1} = 0. In D': e^t is larger by K_t·h/B, where K_t counts the participations before t. But clip(e^t, 1) = 1 in both worlds. So nothing is visible before the last step.
At step T−1 the difference is released: v' − v = min(K·h/B, 1), with K ~ Bin(T−1, B/N).

*Result.* On the event that the path has the two phases, the transcripts are Σ_k P(K=k)·N(min(kh/B,1), σ1²) against N(0, σ1²) in the last coordinate, and equal before.
The bad event has probability at most 2Φ̄(0.3/σ1) + 2TΦ̄(10/σ1). This is below 1e-50 for every row with σ1 ≤ 0.0184.

*Hypotheses.* σ = h, G = 2 + h/N, G' = 1 + h + h/N. All conditions hold. The loss is smooth. It can be made bounded below by a change far away; the theorem does not ask for this.

*Size.* The mean shift divided by σ1 is about √T·ε/(8√log(1/δ))·h/(1+h). It grows with √T. **So no absolute constant in place of 32 repairs the theorem.**

**Numbers** (exact mixture formula, noise of the theorem). "max raw" is the largest raw gradient norm in units of C1.

| Setting | h | max raw | σ1 | δ(ε) | claimed δ |
|---|---|---|---|---|---|
| GPT-2: N=42000, B=1000, T=420, ε=8 | 0.25 | 2.25 | | 1.7e-8 | 8e-6 (no violation) |
| | 0.5 | 2.5 | | 2.6e-3 | 8e-6 |
| | **1** | **3** | 0.00355 | **0.109** (true ε at this δ: 29.3) | 8e-6 |
| | 10 | 12 | 0.0184 | 0.685 (ε: 101) | 8e-6 |
| GPT-2 ablation, T=210 | 1 | 3 | | 0.0228 | 8e-6 |
| CIFAR: N=50000, B=1000, T=150, ε=2 | 1 | 3 | | 3.4e-5 (ε: 2.22) | 1e-5 |
| | 2 | 4 | | 1.7e-3 | 1e-5 |
| CIFAR ablation, T=100 | 1 | 3 | | 4.8e-6 | 1e-5 (no violation) |
| | 2 | 4 | | 5.1e-4 | 1e-5 |

With the formula of Appendix C.4, σ1 = √(96·T·log(1/δ))·C/(Nε) (the theorem with min = C², where C now means the clip threshold): GPT-2 h=0.5: 0.0456; h=1: 0.595; CIFAR T=150, h=1: 0.0103.

**Second method.** Monte Carlo of the literal Algorithm 2, constant step size, 600,000 runs, GPT-2, h = 1: event probability 0.14694 under D' (exact 0.14718); 1.0e-5 under D (exact 1.27e-5). The predicted shifts agree with the algorithm to 1e-15.

**Control.** With the same noise, DP-SGD without error state is far inside the budget, even if it releases the RAW gradient of the record: true ε ≤ 2.54 (GPT-2, h=1) and ≤ 0.45 (CIFAR). So the error state is the cause.

**A closed form for a proof.** GPT-2 parameters, h = 10 (raw gradient at most 12): δ(8) ≥ 0.117. See target 1 in Section 6.

### 1.4 How large must the raw gradients be?

| Model | Raw gradient that gives a violation at GPT-2, theorem noise |
|---|---|
| Batches of fixed size, or fixed sum of the others (this report) | about 2.5·C1 |
| Strict Poisson, others random and hidden (this report) | about 100·C1 (h=100: 1.27e-5; h=150: 1.3e-3) |
| Scout's example, final model alone, theorem noise | 5000·C1 (9.6e-5); 1e4·C1 (0.123) |
| Scout's example, formula of C.4 | about 10·C1 (0.039) |

In the strict Poisson model the random batch size hides the stored sum: standard deviation about √(T/B)·C2. For CIFAR T=150 the violation is weak: h=100 gives 2.2e-5, h=200 gives 1.3e-4.
With h = 1 the Poisson model also violates every constant, but only for very long training (normal approximation: N=10000, B=2000, T=200000: δ(2) ≥ 0.076). That is not a realistic length.

### 1.5 Readings

| Reading | Result |
|---|---|
| Fixed batch size (text), all iterates released | fails, raw gradients about 2.5·C1 |
| Poisson (proof), all iterates released | fails, about 100·C1 |
| Only the final model released | fails for very large gradients (scout), or with a free step size that is large at the end. With constant step size and gradients of a few C1: not shown |
| C as in the theorem (C ≥ B·C2) | the noise is G'² for ordinary gradients; it fails |
| C as the clip threshold (C.4) | smaller noise; it fails more |
| Normalisation in place of clipping (Algorithm 4, C.4) | by reasoning only, not scripted: worse, because the normalised state moves by order C after one participation |

I found no reading under which the theorem is right for all parameters.
**What stays valid:** the convergence theorem 3.6, the DP-SGD part, and all cases with raw residual zero. For small h (GPT-2, h ≤ 0.25) I found no violation.

### 1.6 What did the experiments use?

- The paper prints C.4 for the experiments section, but does not say which formula each run used. Settings: GPT-2 as above; CIFAR 3 epochs (T = 150), ablation 2 epochs (T = 100). The scout's T = 100 is the ablation.
- **There is a public repository**, github.com/564612540/DiceSGD (16 commits). I read `optimizers_utils.py` and `trainers.py` on the page. I do not know if the paper's final runs used it. It differs from the paper:
  - Noise: (standard DP-SGD multiplier for ε = 2) × C × √(1 + 2·C2/C1). This is neither Theorem 3.7 nor C.4. The README lists the update of the noise calculation as an open task.
  - State: e·min(c, 1−c) in place of e·(1−c), with c = min(1, C2/|e|). So the kept part has norm at most C2. The two rules agree for |e| ≤ 2·C2. The stored example above stays in that range when K·h/B ≤ C2.
  - I computed no δ for the code. The scale of its gradient sums depends on a second library that I did not read.
  - Issue 2 (26 Feb 2025) asks about this extra factor. It does not speak about privacy.

### 1.7 A separate, small failure

The theorem has no upper limit on ε. Without any error feedback (G' = 0) and T = 1 it already fails: q = 0.2, ε = 10, δ = 1e-5 gives 6.8e-5; q = 1/42, ε = 8 gives 0.0238. This is the known defect of "σ ≥ c·q√(T log(1/δ))/ε" without conditions. Do not present it as new.

### 1.8 Later papers that use the claim

- **2404.10995v2** (30 Jan 2025). It uses DiceSGD with one sample per step (B = 1) and refers to Theorem 3.7 for the privacy. Noise as in C.4, C1 = C2 = 1; one setting has N = T = 1e5, ε = 0.1, δ = 1/N.
  Store and release with h = 1 gives δ(0.1) ≥ 0.20 for all iterates (`last_checks.py`, σ1 = 1.051). One participation is enough here. The paper outputs the last iterate; for this I computed nothing.
- **2601.15061v1** (21 Jan 2026). Image generation with error feedback, ε = 10, δ = 1e-5. It refers to the DiceSGD paper for the proof and has no theorem of its own.

### 1.9 Prior art

Searches: arXiv listing (DiceSGD; error feedback with privacy and clipping; hidden state; error in the analysis), the pages of 2502.13482, 2502.11682, 2305.18929, 2404.10995, the GitHub issues, pith.science (the page exists and says that the paper has no review). Nothing reports the problem. **NOT FOUND.** Not read: OpenReview (a reviewer may have asked), the ICLR PDF, Google Scholar.

## 2. A1b: the correct account

### 2.1 The scout's bound

Let I_t be the participation of the record. Condition on I and on the batches of the others (equal in both worlds). Then e^t is a function of the released history and of I.
The shift at step t has norm at most I_t·C1/B + 2C2·1[sampled before t]. `adaptive_mixture_le` then gives the claimed mixture, in both directions. Joint convexity removes the conditioning on the others. **FULLY PROVED.**

- *Replacement:* I_t includes the index; use 2C1/B in place of C1/B.
- *Full batch:* exact value √(C1²/B² + (T−1)(C1/B + 2C2)²)/σ1. It is attained: others at −(C1+C2)u, the record with raw gradient G·u, G = C1 + 2·B·C2. Checked by script.
- *Can the states really differ by 2·C2 from the first participation on?* Yes, but only if G ≥ C1 + 2·B·C2 (full batch). For intermittent sampling, fixed sums of the others, the example needs G ≥ C1 + 2·B·C2·(T−1), about 8.4e5·C1 at GPT-2. In the strict Poisson model it is only an upper bound.

### 2.2 New: the account for a finite raw residual

Let H be a public bound on |g − clip(g, C1)| for one record. So H = (G_max − C1)₊. Add/remove, public divisor B, other batches fixed.

**Lemma E (energy).** Let P be the projection on a closed ball (or any closed convex set) of a Hilbert space. Let e_{t+1} = e_t − P e_t + s_t and e'_{t+1} = e'_t − P e'_t + s'_t, e_0 = e'_0, |s'_t − s_t| ≤ b_t, b_t ≥ 0. Put a_t = |P e'_t − P e_t|, D_t = |e'_t − e_t|. Then for all T:

  Σ_{t<T} a_t² + D_T² ≤ (Σ_{t<T} b_t)².

*Proof.* Put A = P e' − P e and R = (e' − P e') − (e − P e). Projection gives ⟨R, A⟩ ≥ 0. So D² = |R|² + 2⟨R,A⟩ + |A|² ≥ |R|² + a².
Then D_{t+1} ≤ |R_t| + b_t ≤ √(D_t² − a_t²) + b_t. Let S_t be the sum of a² before t.
S_{t+1} + D_{t+1}² ≤ S_t + a_t² + (D_t² − a_t²) + 2b_t√(D_t² − a_t²) + b_t² ≤ S_t + D_t² + 2b_t√(S_t + D_t²) + b_t² = (√(S_t + D_t²) + b_t)².
Induction with S_0 = D_0 = 0. ∎
(Test: 20,000 random and greedy trials in dimensions 1 to 4; largest ratio 1.0000. So the constant 1 is best possible.)

*Consequence.* The full shift vector of the run has norm at most, with K participations and first participation J:

  R(K, J) = (√K·C1 + min(K·H, 2·C2·B·√(T−J)))/B.

**Theorem M (mixture with a budget).** Hidden scenario j has probability p_j (finite set). In scenario j the step t has mean b_t(h) + m_t^j(h), noise N(0, σ²I); h is the released history. If Σ_t |m_t^j(h)|² ≤ R_j² for all j and all paths h, then in both directions the hockey-stick divergence between the mixed run and the run with means b is at most the one between Σ_j p_j N(R_j, σ²) and N(0, σ²) on the real line.

*Proof.* Take σ = 1, b = 0. Let ℓ_t^j be the likelihood ratio of scenario j after t steps, r_t^j = √(R_j² − Σ_{s<t}|m_s^j|²) (a function of the history before t). For a constant c put
V_t(h) = E_g (Σ_j p_j ℓ_t^j(h)·exp(r_t^j g − (r_t^j)²/2) − c)₊, g ~ N(0,1).
(1) V_T ≥ (Σ_j p_j ℓ_T^j − c)₊ by Jensen, because E exp(rg − r²/2) = 1.
(2) E[V_{t+1} | h] ≤ V_t(h). For fixed h the left side is the Gaussian mixture with weights p_jℓ_t^j(h) and vectors β_j = (m_t^j(h), r_{t+1}^j) in E × ℝ. We have |β_j| = r_t^j. So ⟨β_i, β_j⟩ ≤ r_t^i·r_t^j. This is the hypothesis of `kahane_call` with b_j = r_t^j in ℝ. The other direction is `kahane_put`.
(3) V_0 is the target. ∎
(Test: 60 random adaptive two-step runs with three scenarios, both directions: never above the bound.)

**Corollary (account for DiceSGD).** The transcript is dominated, in both directions, by Σ_{K} P(K, J)·N(R(K,J), σ1²) against N(0, σ1²). For batches of fixed size or Poisson batches; replacement: 2C1 and 2H.

*Is it sharp?* The term K·H/B is necessary: store and release has shift K·h/B with H = 1 + h. So the growth is linear in K, not √K. In dimension 1 with full batches, a one-shot release attains √((T−1)C1² + (C1 + (T−1)H)²)/(Bσ1) when (T−1)H/B ≤ 2C2. For sampled batches the bound is a least upper bound only up to constants.

**Noise that is sufficient** (`budget.py`; J replaced by 0):

| Setting | H | sufficient σ1 | Theorem 3.7 with G' = H | C.4 |
|---|---|---|---|---|
| GPT-2 | 1 | 0.0097 | 0.0021 | 0.0021 |
| | 2 | 0.0175 | 0.0036 | 0.0021 |
| | 10 | 0.080 | 0.017 | 0.0021 |
| | no bound | 24.8 | 1.67 | 0.0021 |
| CIFAR | 2 | 0.0187 | 0.0071 | 0.0041 |
| | no bound | 47.8 | 3.32 | 0.0041 |

**Rule for a practitioner.** With error feedback, clip what enters the state: H must be a public number. Then B·σ1 must scale with K·H, where K is the number of participations of one patient. Amplification by sampling helps only through K. Without a bound H, B·σ1 must scale with 2·C2·B·√T.

## 3. A2: RLDP, arXiv 2507.22565v1 (30 Jul 2025, only version)

Read: Sections 2, 3.1, 3.2, 5, Appendix B, and the public code (`dpoptimizer.py`, `train.py`).

### 3.1 Facts

- Noise of adapter i: σ²C_i² (Eq. 6). n is an input of Algorithm 1. It appears in the proof of B.13 (stage 2). It does not appear in Eq. 7, in Theorem B.10, or in line 3 of Algorithm 1. The proof first gets n·ρ1 and then states the same budget per step.
- Definition B.1 is replacement, with sensitivity 2C in B.2. Eq. 6 uses σC. So under replacement one more factor 2 is missing.
- The controller sees raw quartiles, the batch loss and moments. Corollaries B.12 and B.14 assume that it sees only noisy gradients. So post-processing does not apply.
- Released: the noisy gradients (and the ledger values) at each step. Private inputs: per-sample norms, loss.
- Settings: N = 73271, B = 16, q = 2.184e-4, T = 13738, qT = 3.0, δ = 1e-5. n = 12 (GPT-2), 32 (Llama 1B), 56 (Llama 3B), 64 (Mistral).

### 3.2 Failure (i): the adapters. Confirmed by two methods

| ε | σ | n | one event (lower bound) | full convolution |
|---|---|---|---|---|
| 4 | 0.9525 (scout) | 12 | 0.092 | 0.154 |
| 4 | 0.9525 | 32 | 0.855 | 0.869 |
| 2 | 1.760 | 32 | 0.087 | 0.117 |
| 2 | 1.760 | 64 | 0.62 | 0.66 |
| 8 | 0.523 | 12 | 0.856 | 0.879 |

- The scout's σ0 (0.9525, 1.782, 0.5828) come from integer orders. With real orders α > 1 the formula of B.10 gives 0.9390, 1.7599, 0.5229. B.10 is proved only for integer α ≥ 2.
- With n = 1 and B.10 I found no violation. For ε = 0.5 none with B.10.

**Closed form (new).** With τ = √n/σ and one Gaussian tail:
δ(ε) ≥ 1 − exp(−qT/2) − (T/2)·exp(ε − n/(2σ²)).
For n = 32, σ = 1 (more noise than the paper), ε = 4: δ(4) ≥ 0.73.

**CLT accountant (new).** Line 3 of Algorithm 1 and the code use the "GDP" accountant. It gives σ0 = 0.3733 (ε = 4). Then the claim already fails with ONE adapter: δ(4) ≥ 6.2e-4; ε = 2: 1.7e-3; ε = 0.5: 3.7e-4. That this accountant is not an upper bound is known.

### 3.3 Failure (ii): the raw median in the noise scale. Confirmed

- Reading "buffer = norms of this step": δ ≥ 0.0043 over 50 steps with batch size 16 (scout, Poisson batch size: 0.00315; consistent).
- Reading "buffer over many steps". The scout left this open. The code does this: a window of all earlier norms, up to 10,000, computed before the step on the same batch. It also fails: δ ≥ 0.0051 (50 steps) and 0.0117 (112 steps), with one adapter.
- Both hold for every ε up to 100 or more. The error of the scale test is about 1e-88 for d = 24576 and ratio 1.2. More noise does not help.

### 3.4 The public code (github.com/akhadangi/RLDP)

- The noise multiplier comes from the GDP accountant, without n. The noise of each adapter is multiplier × its clip radius. So failure (i) applies to the code.
- The loader shuffles; it does not do Poisson sampling. The account assumes Poisson.
- The ledger keeps the first noise multiplier. Later changes of σ are not tracked.
- I saw no issue in the repository about privacy.

### 3.5 Prior art: a correction to the note

The note says that the pith.science page is empty. It is not. The page of 2507.22565 has a machine review of 6 Aug 2026. It objects to: raw statistics in the controller, 2C against σC_i, the CLT formula, and one proof step of B.5. It also sees that B.10 has no adapter factor while B.13 inserts n. It computes no violation.
So the qualitative defect is public. The numbers were NOT FOUND.

**What stays valid:** B.5 (the standard statement), B.6 to B.9, and B.10 for one adapter, public radius, integer orders. **Repair:** multiplier σ√n (or Σ C_i² = C²), a private quantile, a valid accountant.

## 4. A3: the noise scale shows the threshold

P = N(0, (1+r)²s² I_d), Q = N(0, s² I_d). Put a = (1+r)², θ = a − 1, μ² = dθ²/2 (this is 2dr² for small r). W ~ χ²_d.

**Exact answer.** τ = (2ε + d ln a)/(1 − 1/a), τ' = (d ln a − 2ε)/(1 − 1/a).
δ_{P‖Q}(ε) = P(W > τ/a) − e^ε P(W > τ). δ_{Q‖P}(ε) = P(W < τ') − e^ε P(W < τ'/a) if τ' > 0, else 0.
The release is (ε,δ)-DP if and only if both are ≤ δ. By Lemma 3 of NDIS the first direction is the larger one for ε ≥ 0, so one check is enough.
Both are monotone in r (the map x ↦ cx + √(1−c²)z, c² = (a−1)/(a'−1), sends the pair a' to the pair a). So there is one threshold r*(d, ε, δ).

**Theorem S, upper bound.** If 2ε > μ², put t = (2ε − μ²)/(dθ). Then both directions satisfy δ(ε) ≤ exp(−d·t²/(4(1+t))).

*Proof.* Direction P‖Q: δ ≤ P(W > τ/a), and τ/a = (2ε + d ln(1+θ))/θ ≥ d + (2ε − dθ²/2)/θ = d(1+t), by ln(1+θ) ≥ θ − θ²/2.
Chernoff: P(W ≥ d(1+t)) ≤ exp(−(d/2)(t − ln(1+t))), and t − ln(1+t) ≥ t²/(2(1+t)).
Direction Q‖P: δ ≤ P(W < τ'), and τ' = ((1+θ)(d ln(1+θ) − 2ε))/θ ≤ d(1−t), by (1+θ)ln(1+θ) ≤ θ + θ²/2. Chernoff: P(W ≤ d(1−t)) ≤ exp(−dt²/4) (zero if t ≥ 1). ∎

**Theorem S, lower bound.** For every ε: δ_{P‖Q}(ε) ≥ 1 − exp(−dθ²/(16(1+θ)²)) − exp(ε − dθ²/(8(2+θ))).
For θ ≤ 1: δ_{P‖Q}(ε) ≥ 1 − exp(−dr²/16) − exp(ε − dr²/6).

*Proof.* Event |x|²/s² > d(1 + θ/2). Under P: its complement is W ≤ d(1−u), u = θ/(2(1+θ)); probability at most exp(−du²/4). Under Q: probability at most exp(−d(θ/2)²/(4(1+θ/2))).
For θ ≤ 1 we have r ≤ √2 − 1, then θ/(1+θ) ≥ r and θ²/(8(2+θ)) ≥ r²/6. ∎

Together: the order r ≈ ε/√(2d) up to constants and log(1/δ) is right, and no fixed r is private for large d.

**Largest allowed relative change r**, δ = 1e-5 (exact; the GDP limit is 1% higher at d = 24576):

| d | ε = 1 | ε = 4 | ε = 8 |
|---|---|---|---|
| 24576 | 0.120% | 0.413% | 0.743% |
| 294912 | 0.035% | 0.120% | 0.216% |

- The scout's values for δ(8) ≥ 0.5 (1.9%, 0.55%, 0.0134%) are right.
- *Mean shift.* √(Δ²/s² + 2dr²) agrees with an exact integral at d = 1e7: 0.28620 against 0.28621, and 0.53117 against 0.53128. It is the standard limit, because location and scale have orthogonal information. No finite-d proof here.
- *Library.* `TokenDependentNoise.lean` has only the ratio 2 in dimension 4096. The law in d and r is new there.
- *Prior art.* The exact profile of any two Gaussians is Theorem 4.1 of 2309.01243; its Lemma 2 is an upper bound for a covariance shift. Total variation of order min(1, √d·θ) is Theorem 1.1 of 1810.08693. So the mathematics FOLLOWS EASILY. The rule "a threshold in the noise scale needs relative sensitivity below μ/√(2d)" as a statement on private training: NOT FOUND, but I did not search the statistics literature.

## 5. A4: the count that is not centred

- With z_Δ⁻² = z⁻² − (2σ_b)⁻² and sensitivity 1 of the raw bit, μ² = z⁻² + 3/(4σ_b²). It is attained: the record has clipped norm C and bit 1. Add/remove, public divisor. FULLY PROVED.
- I read the lines of `adaclipoptimizer.py` in Opacus (main): raw count, no −1/2, formula of Theorem 1, realised sample size as divisor. The scout could not read them.
- **KNOWN.** Opacus issue #851 (19 Oct 2026) gives exactly this formula with a test script. Pull request #852 repairs it and was open when I read it. The paper 1905.03871 is not affected.
- Under replacement the centring does not matter, because a constant shift cancels.
- Do not spend a Lean file on this as a new finding.

## 6. Ranking of Lean targets

| Rank | Target | Importance | Collision | Length |
|---|---|---|---|---|
| 1 | Error feedback: exact failure of the noise condition at GPT-2 parameters | high: every method with a hidden state per patient | low to medium | medium |
| 2 | Theorem M and Lemma E: a correct account for hidden states | high: reusable for local steps, momentum of clipped residuals, error feedback | low | medium (Kahane is in the library) |
| 3 | Theorem S: noise scale, two-sided | medium to high: one rule for all "adaptive clip radius" designs | medium | short to medium |
| 4 | n adapters, closed form | medium to high: LoRA on hospital records | medium | short |
| – | A4 | low | public | not recommended |

Targets 1 and 2 belong in one file.

### Target 1. `errorFeedback_store_release`

*Definitions.* N = 42000, B = 1000, T = 420, C1 = C2 = 1, ε = 8, δ = 1/125000, h = 10. G' = 11 + 1/4200, G̃ = 1 + 2G'², σ1² = 32·T·G̃·log(125000)/(N·8)². K ~ Bin(419, 1/42).

*Statement (core).* P* = Σ_k P(K=k)·N(min(k/100, 1), σ1²), Q* = N(0, σ1²). Then hockeyStick 8 P* Q* ≥ 11/100.

*Proof.* Event y ≥ 8/100.
1. K ≥ 8 gives min(K/100, 1) ≥ 8/100. So P*(event) ≥ P(K ≥ 8)/2.
2. E K = 419/42 = 9.976, Var K = 9.739. Cantelli: P(K ≤ 7) ≤ 9.739/(9.739 + 2.976²) ≤ 0.524. So P*(event) ≥ 0.238.
3. σ1² ≤ 3.396e-4, from log(125000) ≤ 11.737. Q*(event) ≤ ½·exp(−0.0064/(2σ1²)) ≤ ½·exp(−9.42).
4. e⁸·Q*(event) ≤ ½·exp(−1.42) ≤ 0.121. The difference is at least 0.117. ∎
(True value for h = 10: 0.685. With exact binomial and normal tails for the same event: 0.369.)

*Statement (algorithm).* Run Algorithm 2 with the losses and step sizes of Section 1.3, T ≥ 4. As long as the path is good (x^t ≥ 0 for t ≤ T−3; x^{T−2}, x^{T−1} ≤ −1), for every inclusion pattern with k participations in steps 0, ..., T−2:
v'^t = v^t for t < T−1 and v'^{T−1} − v^{T−1} = min(kh/B, 1).

*Proof.* Induction. Claim: e^t = 1 and e'^t = 1 + k_t·h/B for 1 ≤ t ≤ T−2.
Step 0: v = 1, mean raw = 2 (+h/B). Step t in the first phase: v = 1 + 1 = 2, mean raw = 2 (+h/B), so e stays and e' gets +I_t·h/B. Step T−2: v = 2, mean raw = 1 (+h/B), so e^{T−1} = 0 and e'^{T−1} = kh/B. ∎

*To join both parts:* intersect the event with the good path. The path depends only on w⁰, ..., w^{T−2} and is the same in both worlds; K is independent of w. The good path contains the event |w^{T−3}| ≤ 0.3 and |w^t| ≤ 10 for the other t. Its complement has probability below 1e-50.
So δ(8) ≥ 0.238·(1 − 1e-50) − 0.121 ≥ 0.11.
*Simpler for Lean:* let the raw gradients be a given sequence in t (a schedule of losses). Then there is no bad path. Say in the docstring that the fixed-loss version costs only the bad event.

*Library:* `Phi` tail bound ½·exp(−x²/2), `hockeyStick` lower bound from one event, binomial mean and variance (Mathlib), `Fin.sum_univ` not needed.

### Target 2. `errorFeedback_energy`, `adaptive_budget_mixture_le`, `errorFeedback_account`

Statements and proofs: Section 2.2. Suggested form of Theorem M, with the names of `Allocation/Adaptive.lean`:

```
theorem adaptive_budget_mixture_le {J} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
  {σ : ℝ≥0} (hσ : σ ≠ 0) (hb : ∀ t, Measurable (b t)) (hm : ∀ j t, Measurable (m j t)) (T : ℕ)
  {R : J → ℝ} (hR : ∀ j, 0 ≤ R j)
  (hbud : ∀ j (y : Fin T → E), ∑ t : Fin T, ‖m j t (fun i => y ⟨i, _⟩)‖ ^ 2 ≤ R j ^ 2) (ε : ℝ) :
  hockeyStick ε (∑ j, ofReal (p j) • meanRun σ (b + m j) T) (meanRun σ b T)
    ≤ hockeyStick ε (∑ j, ofReal (p j) • gaussianReal (R j) (σ^2)) (gaussianReal 0 (σ^2)) ∧ (the other direction)
```

*Order of work.* Induct on T with the stronger claim E_h (Σ_j p_j ℓ_T^j(h) e^{r_j(h)g − r_j(h)²/2} − c)₊ ≤ E_g (Σ_j p_j e^{R_j g − R_j²/2} − c)₊. The step T+1 → T conditions on the first T outputs and uses `kahane_call` / `kahane_put` with E × ℝ (as `WithLp 2`) against ℝ.
*Library:* `kahane_call`, `kahane_put`, `integral_mixLR`, `integrable_mixLR`; private lemmas to reuse: `runLR_snoc`, `lintegral_meanRun_add`, `lintegral_meanRun_succ`. For Lemma E: `norm_eq_iInf_iff_real_inner_le_zero` or the explicit ball projection.

### Target 3. `noiseScale_hockeyStick_le`, `noiseScale_hockeyStick_ge`

Statement: Theorem S. Hypotheses: d ≥ 1, s > 0, r > 0, ε ≥ 0; the upper bound also needs 2ε > dθ²/2.
*Steps:* (1) MGF E e^{cW} = (1−2c)^{−d/2} for c < 1/2 (exists as private `tdn_mgf_sq`). (2) c = t/(2(1+t)) gives the upper tail; c = −t/(2(1−t)) gives the lower tail. (3) The four scalar inequalities: ln(1+θ) ≥ θ − θ²/2; (1+θ)ln(1+θ) ≤ θ + θ²/2; t − ln(1+t) ≥ t²/(2(1+t)); ln(1−t) ≤ −t − t²/2. (4) Hockey-stick from one event.
*Concrete corollary:* d = 24576, r = 1/10: δ(8) ≥ 1 − e^{−15.36} − e^{8 − 40.96} ≥ 0.999. So a 10% change of a raw median is visible at any useful ε.

### Target 4. `adapters_lower_bound`

*Hypotheses.* T independent steps. In each step the record enters with probability q. If it enters, block i (i < n) has mean C_i·u_i with |u_i| = 1; noise N(0, σ²C_i² I) in block i. Neighbour: a record with gradient zero.
*Statement.* δ(ε) ≥ 1 − exp(−qT/2) − (T/2)·exp(ε − n/(2σ²)).
*Proof.* Z_t = Σ_i ⟨y_{t,i}, u_i⟩/(C_i σ √n). Without the record Z_t ~ N(0,1). If the record enters, Z_t ~ N(√n/σ, 1). Event: some Z_t ≥ √n/σ. With the record: probability at least 1 − (1 − q/2)^T ≥ 1 − e^{−qT/2}. Without: at most T·Φ̄(√n/σ) ≤ (T/2)e^{−n/(2σ²)}. ∎
*Concrete:* q = 16/73271, T = 13738, n = 32, σ = 1, ε = 4: at least 0.777 − 0.043 ≥ 0.73.

## 7. Corrections to the scout's note

1. A1 does not need gradients of 1e4·C1. With fixed-size batches 2.5 to 3·C1 is enough.
2. For ordinary gradients the noise of Theorem 3.7 is set by G'², not by C². σ1 = 1.6716 belongs to very large gradients only.
3. CIFAR: the main run has T = 150. T = 100 is the ablation.
4. The lower bounds 77.0 and 7.2 for the true ε are valid but not the best. I get 120.0 and 17.7. The values δ(8) ≥ 0.9956 and δ(2) ≥ 0.399 are reproduced. The table for C.4 differs in the third digit (0.0391 against 0.0383; 0.00437 against 0.00459; the note used Monte Carlo).
5. σ0 of RLDP uses integer orders only (Section 3.2).
6. pith.science has a review of RLDP (Section 3.5).
7. The median over many steps also fails (Section 3.3).
8. A4 is public since 19 Oct 2026 (Section 5).
9. Public code exists for DiceSGD and for RLDP.

## 8. What I read and did not read

**Read:** 2311.14632v2 (full HTML); 2507.22565v1 (parts listed); 2404.10995v2 and 2601.15061v1 (privacy parts); 2309.01243v4 (Section 4); 1810.08693 (Theorem 1.1); 2212.08018v2 (one calculation); the code pages named above; Opacus issue #851 and pull request #852; two pith.science pages; the library files `Adaptive.lean`, `Kahane.lean`, `TokenDependentNoise.lean`.
**Not read:** OpenReview, eprint.iacr.org, Google Scholar, every PDF (also the ICLR version of DiceSGD), figures, logs of RLDP on other sites, the library that the DiceSGD code uses, statistics literature on local normality, 2310.00829 and the other papers of Section 5 of the note. 2111.11320: abstract only. Citation lists are incomplete (one service returned nothing).
**Only reasoned, no script:** normalisation in place of clipping (Section 1.5).

## 9. Summary

| Claim | Correctness | Prior art | Collision |
|---|---|---|---|
| A1 DiceSGD, Theorem 3.7 | FULLY PROVED: the inequality as printed fails | NOT FOUND | low-medium |
| A1b, bound with 2·C2 | FULLY PROVED | FOLLOWS EASILY | low |
| A1b, new account for finite residual H | FULLY PROVED | PARTLY KNOWN | low |
| A2 (i) adapters, (ii) raw median | FULLY PROVED | PARTLY KNOWN | medium |
| A3 noise scale, two-sided bound | FULLY PROVED; mean shift ONLY NUMERIC | FOLLOWS EASILY / PARTLY KNOWN | medium |
| A4 uncentred count | FULLY PROVED | KNOWN | public |

**A1.** No hypothesis or constant pays for the late effect. For ordinary gradients the noise is set by G', not by C, so it is much smaller than the note says. New example: the error state stores the record invisibly and releases it in the last step. GPT-2 parameters, theorem noise, raw gradients at most 3·C1: δ(8) ≥ 0.109, claimed 8e-6. The shift grows like √T, so no absolute constant repairs it. This needs batches of fixed size and all iterates released. With strict Poisson batches it needs about 100·C1. With the final model alone it needs very large gradients or a large last step size. The public DiceSGD code uses a third noise formula; I computed no δ for it.

**A2.** Both failures are confirmed, and both are in the public code. The median over many steps also fails. Closed form: δ(ε) ≥ 1 − e^(−qT/2) − (T/2)e^(ε − n/(2σ²)).

**Corrections to the note.** pith.science has a review of RLDP (6 Aug 2026) with the qualitative defects, but no numeric violation. A4 is Opacus issue #851 (19 Oct 2026). The main CIFAR run has T = 150.

**Best Lean targets** (complete statements and proofs in Section 6):
1. Store and release at GPT-2 parameters, h = 10, δ(8) ≥ 0.11 (Cantelli and one Gaussian tail).
2. Energy lemma and mixture with a budget (uses `kahane_call`, `kahane_put`). Same file as 1.
3. Noise scale, two-sided chi-square bound.
4. Adapter count, closed form.
Do not formalise A4 as new.

**Not read:** OpenReview, eprint, Google Scholar, all PDFs (also the ICLR version), statistics literature on local normality, the library behind the DiceSGD code. Normalisation in place of clipping was only reasoned.
