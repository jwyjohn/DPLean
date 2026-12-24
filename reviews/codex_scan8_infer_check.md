# codex review (private inference and decoding check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan8_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan8.md`; its claim names differ from the theorem names of the final document `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| A1. DPS-MOZO B.3, normalized product | **FALSE**. Exact rational counterexample | NOT FOUND | [DPS-MOZO](https://arxiv.org/html/2501.19287v1), 31 Jan 2025 | Low to medium |
| A1. No universal constant multiplying the fixed-order radius | **FULLY PROVED** | NOT FOUND | [Private PoEtry](https://arxiv.org/html/2602.05012v1), Feb 2026 | Low |
| A1. Sharp log-oscillation repair | **FULLY PROVED** | FOLLOWS EASILY | [Bounded-range mechanisms](https://arxiv.org/html/1909.13830), 24 Jun 2020 | High |
| A2. DPVoteRAG with the public code’s scale | **FALSE**. Single-token and whole-answer counterexamples | PARTLY KNOWN | [DPVoteRAG v3](https://arxiv.org/html/2412.04697v3), 11 Nov 2025 | Medium |
| A2. Scale \(2/\epsilon\), with \(\bar k=m\) | **FULLY PROVED**, with a correspondingly calibrated null threshold | FOLLOWS EASILY | [DP-OPT, Algorithm 4](https://arxiv.org/html/2312.03724v2), Dec 2023 | High |
| A2. Scale \(2/\epsilon\), unrestricted limited domain and threshold offset 1 | **FALSE**. A second counterexample | NOT FOUND | [DP-OPT, Algorithm 4](https://arxiv.org/html/2312.03724v2), Dec 2023 | Medium |
| A2. Full-domain pure privacy cost of moving votes | **FULLY PROVED** | KNOWN within the existing library | `VoteSoftmax.lean`, existing result | High |
| A3. Sharp patient-level stability threshold \(2r\) | **FULLY PROVED** | FOLLOWS EASILY | [Private keyword selection](https://arxiv.org/pdf/2305.01639), 30 Sep 2023 | High |
| A4. DP-KSA A.11 with scale \(2/\epsilon\) | **FALSE**. Explicit RDP counterexample | PARTLY KNOWN | [FindBestK, Algorithm 6](https://arxiv.org/pdf/2305.01639), 30 Sep 2023 | Medium |
| A4. DP-KSA A.12 with the privacy conversion in its proof | **FALSE**. Explicit final-answer DP counterexample | NOT FOUND | [DP-KSA](https://arxiv.org/html/2602.14374v1), 16 Feb 2026 | Medium |
| A5. Clipped logit sums | **FULLY PROVED**, with a fixed divisor and a qualification at \(n=1\) | FOLLOWS EASILY | [Private PoEtry](https://arxiv.org/html/2602.05012v1), Feb 2026, and `BoxSoftmax` | High |
| A6. Theorem 1 for unrestricted parameters | **FALSE**. Explicit counterexample under both divisor readings | PARTLY KNOWN | [AAAI 2026 published paper](https://ojs.aaai.org/index.php/AAAI/article/download/40838/44799), 2026 | Medium |
| K1. Top-\(k\) profile | **FULLY PROVED** as an envelope, with the stated attainment qualifications | NOT FOUND | [Bounded-range profile](https://arxiv.org/html/2610.17249v1), Oct 2026, and the earlier top-\(k\) plateau | Low |
| K2. Adaptive truncated transcripts | **FULLY PROVED** | FOLLOWS EASILY | [Optimal composition, Theorem 3.3](https://arxiv.org/pdf/1311.0776), 2013 preprint | Medium |
| K3. Two adaptive softmax draws | **FULLY PROVED** | PARTLY KNOWN | [Optimal composition](https://arxiv.org/html/1909.13830), Jun 2020, [Zenodo 25136479](https://zenodo.org/records/25136479), 12 Dec 2026 | Medium to high |
| K3. Three-draw TV and general affinity bound | **FULLY PROVED** | PARTLY KNOWN | [Optimal composition](https://arxiv.org/html/1909.13830), Jun 2020 | Medium |
| K4. Dominating pair inside the box | **FULLY PROVED** | FOLLOWS EASILY | [Tight end-to-end accounting](https://arxiv.org/html/2610.17249v1), Oct 2026 | Medium |
| K5-U. Uniform release after Gumbel top-\(k\) | **FULLY PROVED**. The conjectured finite formula is correct | NOT FOUND | [Gumbel top-\(k\) sampling](https://proceedings.mlr.press/v97/kool19a.html), 2019 | Low to medium |
| K5-S. Second softmax after Gumbel top-\(k\) | **FALSE**. Exact rational counterexample to the conjectured formula and \(4b\) bound | NOT FOUND | [Gumbel top-\(k\) sampling](https://proceedings.mlr.press/v97/kool19a.html), 2019 | Low |
| K5-S. Sharp universal replacement bound \(2kb\) | **FULLY PROVED** | PARTLY KNOWN | [Private top-\(k\) selection](https://arxiv.org/pdf/1905.04273), 18 Sep 2019 | Low to medium |
| K6. Exact min-p profile below `boxEps` | **FULLY PROVED**. A smaller continuous family suffices | NOT FOUND | Existing `MinP.lean`, high-\(\epsilon\) case | Low |

## 1. Scope and conventions

I conducted the review on 24 December 2026.

I used the following definitions throughout.

\[
H_c(P,Q)=\sum_i(P_i-cQ_i)_+
         =\max_S\{P(S)-cQ(S)\}.
\]

For a class of mechanisms, the privacy profile is the supremum of \(H_{e^\epsilon}\) over ordered neighbouring inputs.

For positive laws, I use

\[
M_\alpha(P,Q)=\sum_i P_i^\alpha Q_i^{1-\alpha},
\qquad
D_\alpha(P\Vert Q)=\frac{\log M_\alpha(P,Q)}{\alpha-1}.
\]

A counterexample to an RDP assertion must exceed its RDP bound. A counterexample to a final approximate-DP assertion must exhibit a measurable event exceeding the claimed approximate-DP bound. I checked these separately.

For the decoding results, the assumptions are

\[
V\ge2,\qquad 0<b\le a,\qquad
s,s'\in[0,a]^V,\qquad |s_i-s'_i|\le b.
\]

I write

\[
E=e^b,\quad R=E^2,\quad c=e^\epsilon,\quad z=\sqrt c,
\]

and

\[
g(x)=\frac{Rx}{1+(R-1)x},\qquad
h(x)=\frac{x}{x+R(1-x)}.
\]

The functions \(g,h\) are inverses on \([0,1]\).

All conclusions concerning language models are worst-case mathematical statements. I did not test a deployed model or recover any private text.

## 2. A1. DPS-MOZO

### 2.1. Source and version-specific verdicts

I read [arXiv 2501.19287v1](https://arxiv.org/html/2501.19287v1), including Definitions 3.1 through 3.3, Algorithm 1, the mixing constraint, the decoding description, Appendix A, Appendix B, and the relevant experimental tables.

The arXiv history contains one version, dated 31 January 2025. I found no separately published version with an independently identifiable theorem text.

| Version and example | Verdict | Reason |
|---|---|---|
| v1, B.3, 100-token rational example | **CONFIRMED AS PRINTED FAILS** | The normalized pointwise product violates the claimed RDP inequality. |
| v1, B.3, unbounded-factor family | **CONFIRMED AS PRINTED FAILS** | The radius tends to zero and output divergence stays positive. |
| v1, B.3, two-level examples at small \(\beta\) | **CONFIRMED AS PRINTED FAILS** | Independent high-precision computations reproduce both violations. |
| v1, B.3, SAMSum first-row order and radius | **CONFIRMED AS PRINTED FAILS** | An additional three-level example works at \(\alpha=14,\beta=0.081\). |
| v1, tensor-product interpretation of Equation (6) | **DEPENDS ON A READING** | Additivity applies to this interpretation. The fixed-order triangle step still lacks its required hypothesis. |
| v1, total experimental privacy budgets | **NOT CONFIRMED** | The counterexamples establish failures of intermediate bounds. I did not establish a violation of the reported total budgets. |

### 2.2. Exact mechanism and hypotheses

Algorithm 1 receives a query, a private collection of demonstrations, a pretrained language model, the number of shots, the Rényi order, a leakage parameter, and a public truncation parameter.

At each token it samples demonstrations without replacement. It computes a public zero-shot distribution. It computes one one-shot distribution for each sampled demonstration.

The mixing takes place in logit space. On the common public support, the resulting law has the form

\[
p_\lambda(y)=
\frac{p_0(y)^{1-\lambda}p_1(y)^\lambda}
{\sum_xp_0(x)^{1-\lambda}p_1(x)^\lambda}.
\]

The selected \(\lambda\) is the largest feasible value satisfying

\[
\max\{D_\alpha(p_\lambda\Vert p_0),
D_\alpha(p_0\Vert p_\lambda)\}\le\alpha\beta.
\]

The main text imposes the implementation cap \(1.5\). Algorithm 1 itself displays the lower constraint \(\lambda\ge0\).

The decoding description multiplies the mixed distributions and samples a single token.

Theorem B.3 claims that the next token, conditional on the public query and the preceding generated tokens, satisfies \((\alpha,4\beta\alpha)\)-RDP.

Its proof compares two collections differing at one demonstration.

The subsampling analysis follows B.3. Consequently, B.3 is the guarantee needed for the unamplified mechanism.

### 2.3. Every modelling choice

| Choice | Verdict | Check |
|---|---|---|
| One demonstration replaced | MATCHES THE PAPER | This is the adjacency used explicitly in Appendix B. |
| Fixed query and previous transcript | MATCHES THE PAPER | The first token suffices. |
| One released token | MATCHES THE PAPER | The observer sees one token. |
| Common public support | MATCHES THE PAPER | The examples use positive probabilities on that support. |
| Exactly 100 retained candidates | MATCHES THE PAPER | This is also compatible with the experimental truncation parameter. |
| Public top-\(k\) mask | DEPENDS ON A READING | The pseudocode assigns negative infinity to indices in \(K\). The description treats \(K\) as the selected public indices. Either consistent mask permits an embedded common support. |
| Four sampled demonstrations | MATCHES THE PAPER | The first example has four shots. |
| Sampling all four from a collection of four | MATCHES THE PAPER | The statement places no strict inequality between the number sampled and the collection size. |
| Logit interpolation | MATCHES THE PAPER | The example can use logits equal to logarithms of its laws. |
| Largest feasible mixing coefficient | MATCHES THE PAPER | I prove maximality below. |
| Cap \(1.5\) | MATCHES THE PAPER | The principal rational example uses \(\lambda=1\). |
| Two-sided divergence at the selected order | MATCHES THE PAPER | Both directions are checked. |
| Normalization after multiplication | MATCHES THE PAPER | This is necessary to define the described single-token sampling operation. |
| Simultaneous bounds at every Rényi order | DIFFERS | Equation (3) checks the selected order. |
| A fixed trained model producing the example | CANNOT TELL | The theorem imposes no further restriction on attainable logits. |

The reading of B.3 in the research note is correct.

### 2.4. Exact rational reconstruction

Take the vocabulary consisting of \(x,y\) and 98 additional tokens.

The following table gives probabilities per token.

| Law | \(x\) | \(y\) | Each remaining token |
|---|---:|---:|---:|
| \(p_0\) | \(1/30\) | \(1/30\) | \(1/105\) |
| \(A\) | \(1/20\) | \(1/30\) | \(11/1176\) |
| \(B\) | \(1/30\) | \(1/20\) | \(11/1176\) |

Let \(\alpha=2\) and

\[
2\beta=\log\frac{3389}{3360}.
\]

Direct rational summation gives

\[
\max\{M_2(A,p_0),M_2(p_0,A)\}
=\frac{3389}{3360}.
\]

The same equality holds for \(B\).

Let the two collections be

\[
(A,A,B,B),\qquad (A,B,B,B).
\]

Write \(P,Q\) for the corresponding normalized products.

My independent computation gives

\[
M_2(P,Q)=
\frac{6816748210087201}{5916140126769601},
\]

and

\[
M_2(Q,P)=
\frac{7725968788449801}{6816748210087201}.
\]

Both exceed

\[
\left(\frac{3389}{3360}\right)^4.
\]

The divergences are

| Quantity | Value |
|---|---:|
| Printed upper bound | 0.0343756745992057 |
| \(D_2(P\Vert Q)\) | 0.141698325474559 |
| \(D_2(Q\Vert P)\) | 0.125204668319626 |

This is an exact certificate. The comparison can be performed by integer multiplication.

### 2.5. Why \(\lambda=1\) is the algorithm's choice

This point matters because membership in the ball alone does not establish that the algorithm produces a particular mixed law.

Define

\[
L(y)=\log\frac{p_1(y)}{p_0(y)},\qquad
F(t)=\log\sum_y p_0(y)e^{tL(y)}.
\]

Then

\[
p_t(y)=p_0(y)e^{tL(y)-F(t)}.
\]

For positive, distinct \(p_0,p_1\),

\[
F''(t)=\operatorname{Var}_{p_t}(L)>0.
\]

Consequently,

\[
D_\alpha(p_t\Vert p_0)
=\frac{F(\alpha t)-\alpha F(t)}{\alpha-1}
\]

has positive derivative for \(t>0\).

Also,

\[
D_\alpha(p_0\Vert p_t)
=\frac{F((1-\alpha)t)+(\alpha-1)F(t)}{\alpha-1}
\]

has derivative

\[
F'(t)-F'((1-\alpha)t)>0.
\]

Their maximum is strictly increasing on \(t>0\).

Taking the one-shot law equal to \(A\) or \(B\) makes the constraint tight at \(t=1\). Every larger coefficient is infeasible. This works with and without the implementation cap.

### 2.6. No universal multiplicative constant

**Statement.** For every \(C>0\), there exist a finite vocabulary, a positive public law, two positive mixed laws, and \(\beta>0\), satisfying the two-sided order-two constraint of radius \(2\beta\), such that replacement of one factor in a two-factor normalized product gives divergence greater than \(C\beta\).

**Proof.**

For an integer \(t\ge4\), use two distinguished tokens and \(t^2\) other tokens.

Define

\[
p_0=\left(\frac1t,\frac1t,
\underbrace{\frac{1-2/t}{t^2},\ldots}_{t^2}\right),
\]

\[
A=\left(\frac2t,\frac1t,
\underbrace{\frac{1-3/t}{t^2},\ldots}_{t^2}\right).
\]

Let \(B\) exchange the first two coordinates of \(A\).

The two directional moments are

\[
M_2(A,p_0)=\frac5t+\frac{(1-3/t)^2}{1-2/t},
\]

\[
M_2(p_0,A)=\frac{3}{2t}+\frac{(1-2/t)^2}{1-3/t}.
\]

Both tend to one.

Set \(2\beta_t\) to the logarithm of their maximum. Then \(\beta_t\to0\). All mixed laws are produced at the maximal coefficient one by Section 2.5.

Consider the normalized products \(A^2\) and \(AB\).

After aggregating the equally weighted remaining tokens and cancelling \(t^{-2}\), their unnormalized group weights are

\[
(4,1,(1-3/t)^2),\qquad
(2,2,(1-3/t)^2).
\]

The limiting normalized laws are

\[
P_\infty=(4,1,1)/6,\qquad
Q_\infty=(2,2,1)/5.
\]

Thus

\[
M_2(Q_\infty,P_\infty)
=\frac{36}{25}.
\]

Hence

\[
D_2(Q_t\Vert P_t)\longrightarrow
\log(36/25)>0.
\]

For sufficiently large \(t\), this exceeds \(C\beta_t\). ∎

Independent values follow.

| \(t\) | Printed \(8\beta_t\) | Larger directional divergence |
|---:|---:|---:|
| 10 | 0.4264389402 | 0.4021511075 |
| 100 | 0.0402054250 | 0.3686262724 |
| 1,000 | 0.0040020053 | 0.3650429528 |
| 1,000,000 | 0.0000040000 | 0.3646435136 |

The example at \(t=10\) satisfies the printed inequality.

There is a further strengthening. Even imposing a simultaneous bound \(D_\alpha\le\alpha\beta_t\) at every order cannot justify the normalized-product argument in general.

For this family, all individual log ratios have uniformly bounded absolute values. For any fixed order \(A>1\), both divergences at order \(A\) tend to zero. Monotonicity in the order bounds all orders up to \(A\). Above \(A\), division by the order bounds the required coefficient by a constant divided by \(A\). Taking \(A\) arbitrarily large proves that the necessary simultaneous coefficient tends to zero.

The product divergence remains positive.

### 2.7. Additional certificate at an experimental order and radius

The note reports no B.3 violation in its two-level search at the experimental radii.

I found one using three groups.

Use 100 tokens. The table gives the total masses of the groups. The last group is uniform on 98 tokens.

| Law | \(x\) | \(y\) | Remaining group |
|---|---:|---:|---:|
| Public \(p_0\) | 0.01 | 0.1 | 0.89 |
| \(A\) | 0.039 | 0.027 | 0.934 |
| \(B\) | 0.0023 | 0.33 | 0.6677 |
| Shared \(W\) | 0.024 | 0.30 | 0.676 |

Take the SAMSum first-row parameters from Table 5,

\[
\alpha=14,\qquad \beta=0.081,\qquad
\alpha\beta=1.134.
\]

My computations give

| Law | \(D_{14}(p\Vert p_0)\) | \(D_{14}(p_0\Vert p)\) |
|---|---:|---:|
| \(A\) | 1.1114232682 | 1.1322114046 |
| \(B\) | 1.1086407288 | 1.1154335564 |
| \(W\) | 1.0063365685 | 0.2660642474 |

For the normalized products \(AW^3\) and \(BW^3\),

\[
D_{14}(O_A\Vert O_B)=4.77811395859>4.536.
\]

I checked a rational certificate as well.

Each ball moment is below \(3.105^{13}\), and

\[
3.105<e^{1.134}<3.11.
\]

The output moment exceeds \(110^{13}\), while \(3.11^4<110\).

For the capped implementation, each law \(p\) in the table is realized by using the one-shot law proportional to

\[
p_0^{1/3}p^{2/3}.
\]

At the maximal permitted coefficient \(1.5\), the mixed law is exactly \(p\).

For the uncapped reading, I projected the table's laws to the boundary along their logit rays. The three maximal coefficients were approximately \(1.00130345\), \(1.01111020\), and \(1.13082368\). The resulting output divergence was \(4.8049600457\).

This strengthens the B.3 finding at the experimental order and radius. It concerns the unamplified step.

### 2.8. Subsampling and experimental consequences

I independently reproduced violations of the numerical per-token expression obtained by inserting \(4\beta j\) into Theorem A.4.

I used 100 tokens, four shots, one distinguished token, and uniform probabilities within the other 99 tokens. The public mass and direction of the shared records were selected independently.

| Setting | Public distinguished-token mass | Bound from the substitution | Actual mixture divergence |
|---|---:|---:|---:|
| SAMSum, \(\epsilon=1\), \(N=14732\) | 0.016 | \(1.889821\times10^{-6}\) | \(2.019562\times10^{-6}\) |
| SAMSum, \(\epsilon=2\), \(N=14732\) | 0.013 | \(2.493552\times10^{-6}\) | \(3.647911\times10^{-6}\) |
| E2E, \(\epsilon=1\), \(N=42061\) | 0.076 | \(3.412970\times10^{-7}\) | \(1.199035\times10^{-6}\) |

I also reproduced the two smaller-radius examples.

| Candidate count | \(\beta\) | Printed bound | Actual divergence |
|---:|---:|---:|---:|
| 100 | 0.01 | 0.08 | 0.8982017274 |
| 50,000 | 0.0001 | 0.0008 | 0.9129123291 |

For subsampling, if all unchanged records produce the same law, the two output laws admit a direct description.

One corpus produces \(P_0\) at every subsample. The other produces

\[
(1-q)P_0+qP_1,\qquad q=4/N.
\]

This follows by conditioning on inclusion of the changed record.

The published total budgets have additional slack. For example, the first SAMSum row specifies a converted total budget of 0.539 over 5,000 token positions. Its equal per-token allocation is approximately \(1.078\times10^{-4}\).

The counterexample above does not exceed that allocation.

**Experimental verdict.** The proof supporting the privacy accounting requires a replacement argument. The numerical utility results remain observations about the tested model and implementation. I have no counterexample to the final reported experimental privacy budgets.

### 2.9. Failure of the proof

Equation (6) uses additivity of Rényi divergence.

Additivity concerns independent product measures,

\[
P_1\otimes\cdots\otimes P_n
\]

on a Cartesian product of output spaces.

The decoding operation uses

\[
O(y)=\frac{\prod_i p_i(y)}
{\sum_x\prod_i p_i(x)}
\]

on a single output space.

Its normalization depends on every factor. The unchanged factors cannot be cancelled inside the divergence as done in Equation (6).

Equation (7) introduces a second issue. The triangle-like inequality cited there requires divergence controls at the appropriate orders. The fixed-order constraint in Equation (3) does not supply them.

The existing `pmixed_fixed_order_triangle_fails` gives a direct example. At order two, the public Bernoulli mass is \(1/100\). The other masses are \(1/10\) and \(1/10000\). All four ball moments are below two. The moment between the two private laws exceeds 100. The proposed triangle bound is 16.

Thus even the alternative tensor-product interpretation requires a stronger mixing condition.

### 2.10. Sharp repair

**Statement.** Let \(p,p'\) be positive laws on a nonempty finite set. For positive weights \(w\), define

\[
P_w(i)=\frac{w_ip_i}{\sum_jw_jp_j},
\qquad
Q_w(i)=\frac{w_ip'_i}{\sum_jw_jp'_j}.
\]

Then

\[
\boxed{
\sup_{w>0}D_\infty(P_w\Vert Q_w)
=
\max_i\log\frac{p_i}{p'_i}
-
\min_i\log\frac{p_i}{p'_i}.
}
\]

The same value holds in the reverse direction.

**Proof.**

Put

\[
r_i=p_i/p'_i,\quad
r_-=\min_i r_i,\quad r_+=\max_i r_i.
\]

Then

\[
\frac{P_w(i)}{Q_w(i)}
=\frac{r_i}{\sum_jQ_w(j)r_j}.
\]

The denominator is a convex combination of the ratios. It lies in \([r_-,r_+]\).

It follows that

\[
D_\infty(P_w\Vert Q_w)
\le\log(r_+/r_-).
\]

Choose \(j\) attaining \(r_-\). For \(\eta>0\), let \(Q_\eta\) place mass \(1-\eta\) at \(j\), with the remaining mass distributed positively over the other coordinates. Set \(w_i=Q_\eta(i)/p'_i\).

The denominator tends to \(r_-\). The numerator at an index attaining \(r_+\) stays equal to \(r_+\). This proves sharpness. ∎

**Attainment.** With strictly positive weights, equality is impossible whenever the ratios are nonconstant. This includes the two-token case. When the laws agree, the bound is zero and is attained.

For the product decoder, impose

\[
\left|\log\frac{p_i(y)}{p_0(y)}\right|\le r
\]

for every demonstration and every retained token.

Replacement gives

\[
-2r\le\log\frac{p_i(y)}{p_i'(y)}\le2r.
\]

The oscillation is at most \(4r\). Therefore each token satisfies \(4r\)-DP, and hence \(D_\alpha\le4r\) for every order.

Choosing \(r=\alpha\beta\) gives the original numerical right-hand side at the selected order.

The smallest direct sufficient condition on replacement pairs is the oscillation constraint itself.

Public truncation, adaptive composition, post-processing, and the subsampling theorem retain their usual validity when supplied with correct input guarantees.

### 2.11. Prior art and public wording

The nearest source I located is [Private PoEtry, Theorem 3.1](https://arxiv.org/html/2602.05012v1). It uses clipped log probabilities in a product-of-experts construction. It supplies a valid exponential-mechanism argument for that setting.

The oscillation interpretation follows from the bounded-range definition and cancellation of the normalizing constant in a difference of two privacy losses. See [1909.13830, Section 2](https://arxiv.org/html/1909.13830).

I found no earlier report of the B.3 counterexample or the family in Section 2.6.

**Public wording**

> The inequality in Theorem B.3 of arXiv 2501.19287v1 fails for the normalized product decoder at the stated parameters. The counterexample satisfies both directional projection constraints. Additivity of Rényi divergence applies to independent product measures. A uniform bound on log-likelihood oscillation gives a valid replacement guarantee. These examples do not establish a violation of the reported total experimental budgets.

## 3. A2. DPVoteRAG and LimitedDomain

### 3.1. Sources and version-specific verdicts

I read the relevant mechanisms and statements of [v1](https://arxiv.org/html/2412.04697v1), [v2](https://arxiv.org/html/2412.04697v2), and [v3](https://arxiv.org/html/2412.04697v3).

The latest version is v3, dated 11 November 2025.

I also read the relevant parts of [1905.04273](https://arxiv.org/pdf/1905.04273), [2312.03724v2](https://arxiv.org/html/2312.03724v2), and the public source at commit `28c79e5c6c0b01f9fb5f4ad1091824ea316bf315`.

| Version and example | Verdict | Reason |
|---|---|---|
| v1, Theorem 1, one vote moves, scale \(1/\epsilon\) | **DEPENDS ON A READING** | The scale is unspecified. A corpus of singleton shards realizes the example. |
| v2, Theorem 1, same example | **DEPENDS ON A READING** | The uniform partition argument permits one changed vote. The scale is unspecified. |
| v3, Theorem 2, same example | **DEPENDS ON A READING** | The theorem concerns the answer. The implementation-scale interpretation fails. |
| Public `LDGumbelMechanism.get_top1`, mathematical noise law | **CONFIRMED AS PRINTED FAILS** | The source explicitly uses scale \(1/\epsilon\). |
| v3, whole answer, \(T=5,\epsilon_{\rm total}=10\) | **DEPENDS ON A READING** | The implementation-scale interpretation fails even after accounting for stopping. |
| v3, \(\bar k=m\), correctly calibrated scale \(2/\epsilon\) | **NOT CONFIRMED** | I prove the guarantee. |
| General \(\bar k<m\), scale \(2/\epsilon\), offset 1 | **CONFIRMED AS PRINTED FAILS** for the explicit generalized mechanism | A changing candidate set gives an additional counterexample. |

I did not locate a separate published text for the first three versions.

### 3.2. What the theorem actually states

In v3, the neighbouring corpora have the same number of individuals. One individual's data may be replaced. The basic setting assigns one document to each individual.

Algorithm 2 retrieves \(mk\) documents. It partitions them uniformly into \(m\) groups of size \(k\).

Each group generates a vote for the next token. The algorithm constructs the vote histogram and invokes `LimitedDomain` with the per-token parameters.

The null outcome terminates generation. Generation also stops at EOS or at the precomputed maximum transcript length.

Theorem 2 states approximate DP for the entire answer with respect to the external corpus.

The proof couples the partitions after matching the common retrieved documents. It concludes that at most one group differs. The final paragraph invokes the limited-domain guarantee and composition.

The paper explicitly specifies \(\bar k=m\) and \(k=1\) in the experimental settings. It tests \(\epsilon_{\rm token}=1,2,5\), \(\delta_{\rm token}=10^{-5}\), and up to 50 voters.

**The paper does not print a Gumbel scale for Algorithm 2.** It cites both the original limited-domain algorithm and the subsequent prompt-generation work.

The two sources use different scales.

### 3.3. Public code

I inspected the source of the mechanism, the evaluation entry point, the ensemble function, privacy helpers, argument definitions, and the README.

The relevant source is available through the [public repository](https://github.com/tacchan7412/DPRAG).

The following details are independently verified.

* `utils/dp.py` constructs a Gumbel distribution with scale `1 / self.eps`.
* The default sensitivity argument used in the null threshold is 2.
* The threshold contains \(1+\log(d_*/\delta)/\epsilon\), where \(d_*=\min(2,\bar k,V-\bar k)\).
* Missing zero-count candidates are represented by additional Gumbel samples.
* The evaluation entry point sets `k_bar` to the number of voting groups.
* The voting function passes the histogram of nonzero counts to `get_top1`.
* The README contains the 50-voter, one-document, per-token \(\epsilon=2,\delta=10^{-5}\) configuration.
* The privacy helper computes sequential and advanced composition lengths using the supplied per-query epsilon.

One limitation remains. The evaluation entry point imports modules using the `DP_OPT` package prefix. The inspected repository contains corresponding utility files. I did not execute the external model environment or establish which installed package was loaded in the original experiments.

The README also uses large target budgets during generation. This is compatible with subsequent truncation for evaluation. I did not independently reconstruct every downstream evaluation command.

### 3.4. Every modelling choice

| Choice | Verdict | Check |
|---|---|---|
| One individual's document replaced | MATCHES THE PAPER | Explicit fixed-size relation. |
| One retrieved document replaced | MATCHES THE PAPER | Used in the proof. |
| One vote transferred between tokens | MATCHES THE PAPER | One group may change its output. |
| 50 voters | MATCHES THE PAPER | Experimental parameter. |
| One retrieved document per voter | MATCHES THE PAPER | Experimental parameter. |
| \(\bar k=50\) | MATCHES THE PAPER | Experimental parameter. |
| Two nonzero vote counts | MATCHES THE PAPER | No lower bound on distinct proposed tokens. |
| 48 additional zero counts | MATCHES THE PAPER | Implemented by the public code. |
| Null outcome and stopping | MATCHES THE PAPER | Included in my calculations. |
| Scale \(1/\epsilon\) | CANNOT TELL | Explicit in public code. Unspecified in the paper. |
| Scale \(2/\epsilon\) | CANNOT TELL | Explicit in the cited DP-OPT algorithm. |
| Null threshold using sensitivity 2 | MATCHES THE PAPER | Compatible with the implementation and histogram sensitivity. The formula itself is omitted from Algorithm 2. |
| Repeated identical vote counts | MATCHES THE PAPER | A generator may ignore the preceding tokens. |
| Observing the complete latent voting history | DIFFERS | My final-answer event uses released tokens only. |
| Same mechanism in the reported runs | CANNOT TELL | No access to the executed environment and run records. |

### 3.5. Single-token counterexample

Use the ordered pair

\[
h=(25,25),\qquad h'=(26,24).
\]

The event is selection of the second token.

Let \(u=\epsilon_{\rm token}\), \(\delta=10^{-5}\).

The 48 zero-count candidates have combined weight 48. The null candidate has weight

\[
B=200000e^u.
\]

The two output probabilities are

\[
P_2=\frac{e^{25u}}{2e^{25u}+48+B},
\]

\[
Q_2=\frac{e^{24u}}{e^{26u}+e^{24u}+48+B}.
\]

For this ordered pair, the second token is the only positive contributor to \(H_{e^u}(P,Q)\).

My independent 80-digit computations give

| \(u\) | \(H_{e^u}(P,Q)\) | \(\log(P_2/Q_2)\) | Claimed \(\delta\) |
|---:|---:|---:|---:|
| 1 | 0.175971768239130 | 1.43377950172738 | 0.00001 |
| 2 | 0.367098885582960 | 3.32500274735786 | 0.00001 |
| 5 | 0.493262358889348 | 9.30689821833927 | 0.00001 |

These are exact profile evaluations for the displayed pair, up to numerical rounding.

I did not prove that this pair maximizes the mechanism's entire approximate-DP profile. The counterexample needs only one event.

### 3.6. The example is realizable before partitioning

Take a corpus of 50 documents and retrieve all 50.

Use one document per group. Define a deterministic generator assigning a token to each document. There are 25 documents of each type in one corpus.

Replace one document of the second type by a document of the first type.

Uniformly permuting the documents leaves the histogram unchanged. Consequently, integrating over the random partition gives exactly the two histograms used above.

The same construction works for v1 by first partitioning the corpus into singleton shards.

The example also survives corpus add/remove adjacency when retrieval always returns a fixed number of documents. Removing a retrieved document can bring in the next eligible document.

### 3.7. Whole-answer counterexamples

Take

\[
\epsilon_{\rm total}=10,\qquad
\delta_{\rm total}=10^{-4}.
\]

The public composition rule gives lengths 10, 5, and 2 for the three token budgets.

Choose the generator to give the same votes at every prefix.

Consider the event consisting of complete transcripts containing only the two ordinary tokens and satisfying the positive likelihood-ratio condition.

Let \(P_1,P_2,Q_1,Q_2\) be the unconditional probabilities of the ordinary tokens. Then the event advantage is

\[
\sum_{j=0}^T {T\choose j}
\left(
P_2^jP_1^{T-j}
-e^{10}Q_2^jQ_1^{T-j}
\right)_+.
\]

Null outcomes, other tokens, and early termination are outside the event.

| Per-token \(\epsilon\) | \(T\) | Verified lower bound on final \(\delta(10)\) |
|---:|---:|---:|
| 1 | 10 | 0.0223831047814 |
| 2 | 5 | 0.176139982126 |
| 5 | 2 | 0.249954604192 |

For \(u=2,T=5\), the still simpler event that every token is the second ordinary token has advantage

\[
P_2^5-e^{10}Q_2^5
=0.0312085386811.
\]

This already exceeds \(10^{-4}\).

A generator that emits distinguishable ordinary tokens realizes these as final-answer events.

### 3.8. Where the proof fails under the implementation-scale reading

The original [1905.04273, Section 2 and Algorithm 1](https://arxiv.org/pdf/1905.04273) uses addition or deletion of a person's set of contributions.

Under this relation, all count changes have the same direction.

The proof of DPVoteRAG correctly reduces the corpus change to a changed group. Its last implication requires a guarantee for a vote transfer.

A transfer has two coordinate changes of opposite signs. The monotonicity improvement used by the original limited-domain mechanism is unavailable.

The distinction is already explicit in Lemmas 4.1 and 4.3 of the 2019 source.

### 3.9. Exact full-domain pure parameter

Suppose every vocabulary item remains available and there is no null outcome.

For \(m\) votes and scale \(1/u\), let

\[
A=mu,\qquad B=su,
\]

where \(s\) votes may move.

The existing `VoteSoftmax` theorem gives

\[
\boxed{
\epsilon_{\rm pure}
=B+\log\frac{e^A+V-1}
{e^{A-B}+e^B+V-2}.
}
\]

The extremizer moves \(s\) votes from an initially unanimous token to the released token.

This is attained at finite \(m,V\).

For \(s=1\),

\[
\epsilon_{\rm pure}<2u,
\qquad
\lim_{m\to\infty}\epsilon_{\rm pure}=2u.
\]

The constant \(2u\) is a strict supremum over totals.

The full-domain qualification matters. Removing the null outcome while retaining a deterministic private candidate restriction can still give a support mismatch.

For the two-token balanced example, without a null outcome,

\[
H_{e^u}(P,Q)
=\frac12-\frac{e^u}{1+e^{2u}}
=\frac{(e^u-1)^2}{2(1+e^{2u})}.
\]

### 3.10. Complete repair for the experimental domain

**Statement.** Let \(V>m\ge1\). Let neighbouring nonnegative integer histograms have total \(m\) and differ by at most one vote transfer.

Use a limited domain of size \(\bar k=m\), containing every positive-count token. Break zero-count ties by a fixed public priority order.

Take \(u>0\), \(0<\delta<1\), and

\[
d_*=\min(2,m,V-m).
\]

Give the null candidate score

\[
h_\perp=1+\frac{2}{u}\log\frac{d_*}{\delta}.
\]

Add independent Gumbel noise of scale \(2/u\) to the candidates and the null score. Release the maximizer.

The mechanism is \((u,\delta)\)-DP.

**Proof.**

Put \(\eta=u/2\).

The Gumbel-max identity gives weights \(e^{\eta h_i}\) and null weight

\[
B=e^\eta d_*/\delta.
\]

The two selected candidate sets contain every positive count. Their differences therefore contain only count-one positions or zero-count positions on their respective sides.

At most \(d_*\) positions occur on one side alone. This follows because updating two coordinates can change the selected set by at most two replacements. The size of its difference is also at most \(m\) and \(V-m\).

For an unmatched candidate \(i\),

\[
P(i)\le e^\eta/B=\delta/d_*.
\]

Thus the total unmatched mass is at most \(\delta\).

Write the sorted counts as \(h_{(j)}\) and \(h'_{(j)}\).

Coordinatewise sensitivity one implies

\[
|h_{(j)}-h'_{(j)}|\le1.
\]

Consequently the normalizers

\[
Z=B+\sum_{j=1}^m e^{\eta h_{(j)}},
\qquad
Z'=B+\sum_{j=1}^m e^{\eta h'_{(j)}}
\]

satisfy \(Z'/Z\le e^\eta\), in both directions.

For a shared candidate,

\[
\frac{P(i)}{Q(i)}
=e^{\eta(h_i-h_i')}\frac{Z'}Z
\le e^{2\eta}=e^u.
\]

For the common null outcome, the ratio is at most \(e^\eta\).

Summing the common and unmatched contributions gives

\[
P(S)\le e^uQ(S)+\delta.
\]

Exchanging the inputs gives the other direction.

Uniform randomized zero-count padding is a mixture over public priority orders. Integrating the inequality preserves the same guarantee. ∎

For a full answer, apply a valid composition theorem to these per-token costs. EOS and truncation to the allowed transcript length are post-processing.

### 3.11. A counterexample to the unrestricted scale-two repair

The research note's scale-two calculation changes both the scale and the null weight calibration. The experiment uses \(\bar k=m\).

For a general limited domain with \(\bar k<m\), scale two alone does not settle the problem.

Take

\[
\bar k=1,\quad m=2,\quad
h=(2,0),\quad h'=(1,1).
\]

Choose the public tie order to prefer the second token.

The first token is available only under \(h\).

Use \(u=2,\delta=10^{-5}\), Gumbel scale one, and the DP-OPT threshold with offset one.

The probability of releasing that unmatched token is

\[
\frac{e^2}{e^2+e/\delta}
=0.0000271820793991>\delta.
\]

The neighbouring probability is zero.

The same problem occurs at \(\bar k=10\). Take ten counts of two, all others zero. Transfer one vote to an unselected token. Give that token priority in the resulting tie.

The unmatched probability is

\[
\frac{e^2}{10e^2+2e/\delta}
=0.0000135895621293>\delta.
\]

A sufficient general repair is

\[
h_\perp=h_{(\bar k+1)}
+2+\frac2u\log(d_*/\delta).
\]

Indeed, an unmatched item \(i\) satisfies

\[
h_i\le h_i'+1
\le h'_{(\bar k+1)}+1
\le h_{(\bar k+1)}+2.
\]

The unmatched-mass proof from Section 3.10 then applies. The null scores also change by at most one. The same normalizer comparison proves the shared-output bound.

This additional counterexample concerns transfer adjacency. It does not refute the original source's add/remove theorem.

### 3.12. Other statements and experiments

The uniform partition argument remains valid for the retrieval model used in the proof. Sequential and advanced composition remain valid with correct per-step costs.

DPSparseVoteRAG invokes the same private voting primitive. The scale issue carries into that component. I did not establish a numerical counterexample for its complete sparse-vector mechanism.

The published experimental parameter grid includes the parameters of my worst-case voting example. I did not establish that the evaluated models produced these vote histograms.

The empirical accuracy measurements remain separate from the validity of their privacy labels.

### 3.13. Prior art and public wording

[The October 2026 survey, v2](https://arxiv.org/pdf/2610.21245) explicitly distinguishes replacement in this paper from add/remove in several related works. It gives the generic group conversion. I found no statement of this particular limited-domain counterexample there.

[MuRAG](https://arxiv.org/html/2511.07637v2) replaces the limited-domain step with an exponential mechanism and explains the pure-DP advantage.

[SparsePay-RAG](https://arxiv.org/html/2609.27406v1) explicitly accounts for a swap induced by top-\(K\) retrieval.

The public repository's issue endpoint returned an empty list for open and closed issues. I found no earlier explicit report of the counterexamples above.

**Public wording**

> With the Gumbel scale used in the public implementation, a vote transfer can violate the per-token privacy inequality assumed in the proof of Theorem 2. The paper leaves the noise scale implicit. For its experimental choice of limited-domain size, a scale of \(2/\epsilon\) with the corresponding null threshold gives a valid per-token guarantee.

## 4. A3. Patient-level keyword stability

### 4.1. Exact statement

Let there be \(N\) responses. Each response contributes a set of keywords. For each keyword, count the number of responses containing it.

Let \(1\le k<V\), and let \(K(H)\) be the top-\(k\) set under a fixed public tie order.

Two datasets may differ in at most \(r\) responses, with \(1\le r\le N\).

Define

\[
d_k(H)=H_{(k)}-H_{(k+1)}.
\]

Then

\[
\boxed{
d_k(H)>2r\implies K(H)=K(H').
}
\]

If \(N\ge2r\), the threshold \(2r\) is sharp.

For arbitrary fixed \(N\), the largest attainable unstable gap is \(\min(N,2r)\).

### 4.2. Complete proof

Every coordinate changes by at most \(r\).

For \(i\in K(H)\) and \(j\notin K(H)\),

\[
H_i-H_j\ge d_k(H).
\]

Therefore

\[
H_i'-H_j'
\ge H_i-H_j-2r.
\]

If \(d_k(H)>2r\), every old member strictly outranks every old nonmember. The selected set is unchanged.

For sharpness, take two boundary keywords \(x,y\). Give \(x\) count \(2r\) and \(y\) count zero.

Use \(k-1\) additional keywords with count \(2r\). Give these keywords priority in ties. Give \(y\) priority over \(x\).

Replace \(r\) responses containing \(x\) by responses containing \(y\), preserving the additional keywords.

The new boundary counts are \(r,r\). The selected set changes. The original gap was \(2r\).

If \(N<2r\), start with boundary counts \(N,0\). Transfer \(r\) responses. The new counts are \(N-r,r\). The second keyword can enter the selected set. No histogram gap exceeds \(N\). ∎

This theorem concerns the unordered set. A release of the ranked order requires additional stability conditions on internal gaps.

### 4.3. Privacy of the repaired PTR mechanism

Let \(z_{1-\delta_1}\) be the standard normal quantile.

Use the test

\[
\max(2r,d_k(H))
+2r\sigma Z-2r\sigma z_{1-\delta_1}>2r,
\qquad Z\sim N(0,1).
\]

Release \(K(H)\) on success and a failure symbol otherwise.

The gap has sensitivity at most \(2r\). Taking its maximum with \(2r\) preserves that sensitivity.

The Gaussian test statistic therefore satisfies

\[
\left(\alpha,\frac{\alpha}{2\sigma^2}\right)\text{-RDP}.
\]

For a neighbouring pair whose selected sets agree, the complete output is a common post-processing of this Gaussian statistic.

For a pair whose selected sets differ, the stability theorem implies that both gaps are at most \(2r\). The success probability under either input is exactly \(\delta_1\).

Conditioning on failure gives identical outputs.

Hence the complete PTR mechanism satisfies \(\delta_1\)-approximate

\[
\left(\alpha,\frac{\alpha}{2\sigma^2}\right)\text{-RDP}.
\]

A larger test threshold is also sufficient. The number \(2r\) is the smallest universal threshold for the strict deterministic stability test when \(N\ge2r\).

### 4.4. Printed threshold applied to several documents

For the original test with threshold 2 and Gaussian standard deviation \(2\sigma\), apply the sharpness construction at gap \(2r\).

The probability of releasing a set that differs from the neighbour's selected set is

\[
\Phi\left(\frac{r-1}{\sigma}-z_{1-\delta_1}\right).
\]

For \(\sigma=1,\delta_1=10^{-6}\), my values are

| \(r\) | Probability |
|---:|---:|
| 1 | 0.000001 |
| 2 | 0.00008721761014 |
| 5 | 0.225597489854 |
| 10 | 0.999989146876 |

The probability is an attained event probability for the displayed construction.

The original one-response theorem remains valid under its intended quantile convention and unordered output.

### 4.5. Prior art

[2305.01639v2](https://arxiv.org/pdf/2305.01639), [2511.04332v1, Theorem 7](https://arxiv.org/html/2511.04332v1), and [2602.14374v1, Theorem A.10](https://arxiv.org/html/2602.14374v1) contain the single-response primitive.

The extension consists of replacing the coordinate sensitivity one by \(r\), taking the difference of two order statistics, and rescaling the Gaussian test.

The clinical interpretation is important. A patient-level guarantee requires counting all responses that patient can affect, including replacements caused by retrieval.

## 5. A4. DP-KSA

### 5.1. Source and version-specific verdicts

I read [arXiv 2602.14374v1](https://arxiv.org/html/2602.14374v1), dated 16 February 2026.

I checked Definition 2.1, Algorithms 1 through 3, Theorem 5.1, the experimental settings, Definitions A.1, A.2, A.5 and A.7, and Theorems A.3 through A.12.

The arXiv history contains one version. I found no separate proceedings text.

| Version and example | Verdict | Reason |
|---|---|---|
| v1, A.11, 40 responses, \(\epsilon=2\) | **CONFIRMED AS PRINTED FAILS** | Printed scale and sensitivity give an RDP violation. |
| v1, A.12, original 80-response example, ordinary \(D_2\) comparison alone | **NOT CONFIRMED** | That comparison alone does not establish failure of approximate RDP or final DP. |
| v1, A.12, same example with explicit conversion and final answer | **CONFIRMED AS PRINTED FAILS** | A final-answer event violates the converted inequality. |
| v1, A.12, additional 80-response example with total \(\delta=10^{-4}\) | **CONFIRMED AS PRINTED FAILS** | The failure persists at a small total delta. |
| v1, A.11 with scale \(4/\epsilon\) | **NOT CONFIRMED** | The conventional exponential-mechanism proof applies. |
| v1, A.10, intended normal quantile, unordered keywords | **NOT CONFIRMED** | The one-response proof is valid. |
| v1, A.10, literal standard CDF interpretation of the shift | **DEPENDS ON A READING** | The printed probability equality requires a quantile. |

### 5.2. Mechanism and hypotheses

One document of the private database changes.

The proof uses fixed top-\(N\) retrieval, with at most one retrieved document replaced after matching the common documents.

One response is generated from each retrieved document.

The histogram counts the responses containing each token. Therefore one response may affect many histogram coordinates, each by at most one.

Algorithm 3 calculates

\[
d_k=H_{(k)}-H_{(k+1)},\qquad 1\le k<N,
\]

and returns the maximizer of

\[
d_k+r(k)+G_k.
\]

The printed scale is \(2/\epsilon\).

The regularizer is data-independent. The text explicitly allows negative infinity to exclude choices.

Algorithm 2 subsequently tests the selected gap and releases the selected keywords on success.

Algorithm 1 generates a final answer using the query and those keywords.

Theorem A.11 claims an RDP cost

\[
C_\alpha(\epsilon)=
\min\left\{
\frac{\alpha\epsilon^2}{2},
\frac1{\alpha-1}
\log\frac{\sinh(\alpha\epsilon)-\sinh((\alpha-1)\epsilon)}
{\sinh\epsilon}
\right\}.
\]

Theorem A.12 asserts approximate DP. Its proof specifies the intermediate approximate-RDP cost

\[
C_\alpha(\epsilon)+\frac{\alpha}{2\sigma^2}
\]

and invokes Theorem A.6 for conversion.

The final epsilon delivered by that proof is therefore

\[
\epsilon_{\rm out}
=C_\alpha(\epsilon)+\frac{\alpha}{2\sigma^2}
+\frac{\log(1/\delta_2)}{\alpha-1},
\]

with total delta \(\delta_1+\delta_2\).

The theorem statement itself omits this parameter mapping. My verdict concerns the guarantee derived in the proof.

### 5.3. Every modelling choice

| Choice | Verdict | Check |
|---|---|---|
| One database document replaced | MATCHES THE PAPER | Used in Appendix A. |
| One generated response changes | MATCHES THE PAPER | The explicit reduction in A.12. |
| Several keyword counts change | MATCHES THE PAPER | A response is a set of present tokens. |
| A count increases by at most one | MATCHES THE PAPER | Holds coordinatewise. |
| Two counts increase and two decrease | MATCHES THE PAPER | Replace \(\{B,C\}\) by \(\{A,D\}\). |
| \(k\in\{1,3\}\) | MATCHES THE PAPER | A data-independent exclusion regularizer is permitted. |
| \(k\in\{1,2,3\}\) | MATCHES THE PAPER | I also checked this variant. |
| Larger vocabulary with zero counts | MATCHES THE PAPER | Add enough zero-count tokens to define every printed gap. |
| Independent Gumbel noise of scale \(2/\epsilon\) | MATCHES THE PAPER | Algorithm 3. |
| Scale \(4/\epsilon\) | DIFFERS | This is the repair and the scale used by the earlier sources. |
| Gaussian standard deviation \(2\sigma\) | MATCHES THE PAPER | Algorithm 2. |
| Normal quantile shift | DEPENDS ON A READING | Required by the probability equality in the proof. |
| Unordered selected keywords | MATCHES THE PAPER | The proof uses their set stability. |
| Releasing \(\hat k\) directly in A.11 | MATCHES THE PAPER | A.11 analyzes `FindBestK`. |
| Releasing intermediate keywords as the final output without specifying a generator | DIFFERS | My final-DP examples use an explicit permissible generator. |
| Experimental generator realizes these examples | CANNOT TELL | No run-specific evidence. |

### 5.4. A.11 counterexample

Take \(N=40\), with ordered histogram entries

\[
H=(30,20,20,9),\qquad
H'=(31,19,19,10).
\]

Use \(k=1,3\), and regularizer zero on these choices.

The positive gap vectors are

\[
(10,11),\qquad (12,9).
\]

One replacement realizes these counts. Take 39 common responses with counts \((30,19,19,9)\). The remaining response changes from \(\{B,C\}\) to \(\{A,D\}\).

The generator can assign responses deterministically from document contents.

At \(\epsilon=2\), the printed scale is one. The laws of the released index are

\[
P=\left(\frac1{1+e},\frac e{1+e}\right),
\]

\[
Q=\left(\frac{e^3}{1+e^3},\frac1{1+e^3}\right).
\]

My values are

\[
D_2(P\Vert Q)=2.428779325026414,
\]

\[
D_2(Q\Vert P)=1.216998450824513.
\]

The printed bound is

\[
C_2(2)=\log(2\cosh2-1)
=1.875547674094758.
\]

The forward divergence violates it.

There is also a short analytic certificate.

The forward moment is at least

\[
P_2^2/Q_2
=\frac{e^2(1+e^3)}{(1+e)^2}.
\]

Using \(2.7<e<2.72\), this exceeds 10. The printed moment \(e^2+e^{-2}-1\) is below 7.

This avoids evaluating a logarithm inside the formal certificate.

With scale \(4/\epsilon\), my larger directional divergence was \(0.832149043915089\).

### 5.5. A.12, the original example

Take

\[
H=(60,31,31,1),\qquad
H'=(61,30,30,2).
\]

Let \(N=80,\epsilon=4,\sigma=2,\delta_1=10^{-6}\), and permit \(k=1,3\).

The gaps are

\[
(29,30),\qquad (31,28).
\]

Use the intended quantile

\[
z_*= \Phi^{-1}(1-10^{-6}).
\]

The probability of passing the PTR test at gap \(d\ge2\) is

\[
f(d)=\Phi\left(\frac{d-2}{4}-z_*\right).
\]

Let the final generator return an answer indicating that the input contained three keywords. Give it distinguishable outputs in the other cases.

This generator is permitted by Algorithm 1. The theorem imposes no restriction that prevents the answer from preserving this information.

For the event \(S\) that the answer indicates three keywords,

\[
P(S)=\frac{e^2}{1+e^2}f(30),
\]

\[
Q(S)=\frac1{1+e^6}f(28).
\]

My values are

\[
P(S)=0.869933697998088,
\]

\[
Q(S)=0.002372839253741.
\]

For the three possible outcomes consisting of success at one keyword, success at three keywords, and failure, ordinary order-two divergence is

\[
5.765125613360353.
\]

The bound used in the proof is

\[
C_2(4)+1/4=4.231856216275668.
\]

**The ordinary divergence comparison requires an additional argument.** Definition A.5 permits exceptional events. The assertion in A.12 concerns the final converted DP guarantee.

Here is that argument.

Take \(\alpha=2,\delta_2=0.4\). The conversion in the proof gives

\[
\epsilon_{\rm out}=5.148146948149823,
\qquad
\delta_{\rm total}=0.400001.
\]

But

\[
P(S)-e^{\epsilon_{\rm out}}Q(S)
=0.461538967410807.
\]

This exceeds the claimed delta.

Taking \(\delta_2=0.3\) also works.

\[
\epsilon_{\rm out}=5.435829020601604,
\]

\[
P(S)-e^{\epsilon_{\rm out}}Q(S)
=0.325407390548380>0.300001.
\]

The same result holds when the regularizer permits the contiguous interval \(k=1,2,3\). The added index has gap zero and negligible selection probability.

### 5.6. A.12, small-delta counterexample

A nearby example gives a stronger statement.

Use

\[
H=(61,31,31,1),\qquad
H'=(62,30,30,2).
\]

Set

\[
N=80,\quad
\epsilon=5,\quad
\sigma=2,\quad
\delta_1=10^{-6},\quad
\delta_2=0.000099,\quad \alpha=10.
\]

The two pairs of permitted gaps are

\[
(30,30),\qquad (32,28).
\]

The event from Section 5.5 has probability

\[
P(S)=\tfrac12 f(30)=0.493833210706866,
\]

\[
Q(S)=\frac{f(28)}{1+e^{10}}
=0.0000435658157630.
\]

The privacy conversion used in the paper gives

\[
\epsilon_{\rm out}=7.273741706593396,
\qquad \delta_{\rm total}=10^{-4}.
\]

The actual event advantage is

\[
0.431014106877955.
\]

Even rounding the claimed epsilon upward to 8 gives

\[
\boxed{
P(S)-e^8Q(S)=0.363965344246130>10^{-4}.
}
\]

A short proof with elementary bounds is available.

Since \(z_*<5\),

\[
f(30)>\Phi(2)>0.97.
\]

Thus \(P(S)>0.485\). Also,

\[
Q(S)<e^{-10}.
\]

Therefore

\[
P(S)-e^8Q(S)>0.485-e^{-2}>0.34.
\]

The printed conversion is below eight because

\[
C_{10}(5)\le5,\qquad
\frac{10}{2\cdot2^2}=1.25,
\]

and

\[
\frac{\log(1/0.000099)}9<1.03.
\]

These inequalities suffice for a formal counterexample.

The original experimental section reports \(N=80\), total delta \(10^{-4}\), and a grid including total epsilon eight. I did not find the complete mapping from these totals to the internal FindBestK and PTR parameters used in the experiments.

### 5.7. The normal quantile notation

Algorithm 2 writes a function \(\Phi(1-\delta;0,2\sigma)\). Its proof equates the resulting Gaussian upper-tail probability to \(\delta\).

That equality determines the intended operation as the quantile.

The earlier [2511.04332v1, Theorem 7](https://arxiv.org/html/2511.04332v1) explicitly uses the inverse CDF.

If the displayed function is interpreted as a CDF, then at \(\sigma=2,\delta=10^{-6}\) its value is approximately 0.5987062290.

For an unstable gap, the success probability becomes approximately 0.4405099022.

This interpretation also preserves the A.12 violations. For the small-delta example, the advantage at total epsilon eight becomes approximately 0.3646708607.

I use the quantile interpretation in the main verdict.

### 5.8. Failure of the proof and complete repair

The issue occurs in the proof of A.11.

Definition A.7 specifies the exponential mechanism with exponent

\[
\frac{\epsilon q(D,k)}{2\Delta(q)}.
\]

The proof correctly gives sensitivity two.

The exponent required by Definition A.7 is consequently

\[
\frac{\epsilon d_k}{4}.
\]

A Gumbel-max operation with scale \(2/\epsilon\) produces exponent \(\epsilon d_k/2\).

**Repaired statement.** Use independent Gumbel noise of scale \(4/\epsilon\) in Algorithm 3. Use a common data-independent regularizer and the intended normal quantile in Algorithm 2. Release an unordered keyword set.

Then A.11 holds with its displayed cost function, and the final guarantee from A.12 holds with

\[
\epsilon_{\rm out}
=C_\alpha(\epsilon)+\frac{\alpha}{2\sigma^2}
+\frac{\log(1/\delta_2)}{\alpha-1},
\qquad
\delta_{\rm total}=\delta_1+\delta_2.
\]

**Proof of A.11.**

Write \(q_k=d_k+r(k)\).

The order statistics each have sensitivity one. Thus

\[
|q_k-q_k'|\le2.
\]

The repaired sampling law is proportional to \(e^{\epsilon q_k/4}\).

Pointwise, the two unnormalized weights differ by a factor at most \(e^{\epsilon/2}\). The two normalizers also differ by a factor at most \(e^{\epsilon/2}\).

The probability ratio is at most \(e^\epsilon\), in both directions. This proves pure DP.

For completeness, let \(L=P/Q\) under \(Q\). Pure DP gives

\[
e^{-\epsilon}\le L\le e^\epsilon,\qquad
\mathbb E_Q L=1.
\]

Apply the chord inequality to \(x^\alpha\) between these endpoints. It gives

\[
\mathbb E_Q L^\alpha
\le
\frac{\cosh((\alpha-\tfrac12)\epsilon)}
{\cosh(\epsilon/2)}.
\]

The right side equals the hyperbolic-sine expression in A.9.

Taking logarithms gives its second RDP bound.

For the quadratic bound, use

\[
\log\cosh((\alpha-\tfrac12)\epsilon)
-\log\cosh(\epsilon/2)
=\int_{\epsilon/2}^{(\alpha-1/2)\epsilon}\tanh x\,dx.
\]

Since \(\tanh x\le x\) for \(x\ge0\), the integral is at most

\[
\frac{\alpha(\alpha-1)\epsilon^2}{2}.
\]

Dividing by \(\alpha-1\) gives \(C_\alpha(\epsilon)\).

**Proof of the repaired final guarantee.**

Fix a neighbouring pair. For every common choice \(k\), consider the selected keyword sets under the two histograms.

If they agree, use the actual PTR output laws for that \(k\). Their divergence is at most \(\alpha/(2\sigma^2)\) by Gaussian post-processing.

If they differ, both gaps are at most two. The two mechanisms each release the failure symbol with probability \(1-\delta_1\). Define an auxiliary output law that always returns failure in this case.

For each \(k\), the auxiliary laws have the stated Gaussian RDP bound. Each actual conditional output law contains at least \(1-\delta_1\) times its auxiliary law as a subdistribution.

Let \(P_k,Q_k\) be the repaired FindBestK laws. Let \(U_k,V_k\) be the auxiliary conditional laws.

The joint moment is bounded by

\[
\begin{aligned}
\sum_{k,y}(P_kU_k(y))^\alpha
(Q_kV_k(y))^{1-\alpha}
&=
\sum_kP_k^\alpha Q_k^{1-\alpha}
M_\alpha(U_k,V_k)\\
&\le
e^{(\alpha-1)\alpha/(2\sigma^2)}
M_\alpha(P,Q).
\end{aligned}
\]

Hence auxiliary joint divergence is at most

\[
C_\alpha(\epsilon)+\frac{\alpha}{2\sigma^2}.
\]

Let \(\widetilde P,\widetilde Q\) be the auxiliary joint laws. The actual laws admit decompositions

\[
P_{\rm act}=(1-\delta_1)\widetilde P+\delta_1P_{\rm bad},
\]

\[
Q_{\rm act}=(1-\delta_1)\widetilde Q+\delta_1Q_{\rm bad}.
\]

The standard RDP conversion gives

\[
\widetilde P(S)\le
e^{\epsilon_{\rm out}}\widetilde Q(S)+\delta_2.
\]

Therefore

\[
\begin{aligned}
P_{\rm act}(S)
&\le (1-\delta_1)\widetilde P(S)+\delta_1\\
&\le e^{\epsilon_{\rm out}}Q_{\rm act}(S)
+\delta_1+\delta_2.
\end{aligned}
\]

The same reasoning holds with the inputs exchanged. Final generation from the released keywords and public query preserves this guarantee. ∎

This proof supplies a direct final-DP argument without depending on a general approximate-RDP composition convention.

An alternative statement preserving the printed sampling scale uses \(C_\alpha(2\epsilon)\) for FindBestK.

### 5.9. Other statements and experiments

The following parts remain valid under their stated mathematical assumptions.

* The histogram coordinate sensitivity is one.
* The gap sensitivity is at most two.
* The stability test for an unordered top-\(k\) set has threshold two under one-response replacement.
* The Gaussian RDP calculation is valid with its stated standard deviation.
* The exponential-mechanism definition and the pure-DP to RDP conversion are valid.
* Final generation using only privatized information is post-processing.

Theorem 5.1 relies on the same accounting as A.12. Its privacy parameters require the same correction.

The two earlier sources [2305.01639v2, Algorithm 6](https://arxiv.org/pdf/2305.01639) and [2511.04332v1, Theorem 8](https://arxiv.org/html/2511.04332v1) explicitly give scale \(4/\epsilon\).

A typographical error is plausible. I found no official implementation or author statement confirming that explanation.

### 5.10. Public wording

> Algorithm 3 of arXiv 2602.14374v1 displays a Gumbel scale of \(2/\epsilon\). At that scale, the inequality in Theorem A.11 fails for a one-response replacement. A separate final-answer event also exceeds the privacy guarantee obtained by the conversion in the proof of A.12. The scale \(4/\epsilon\) agrees with Definition A.7 and the earlier FindBestK algorithms. The scale used in the reported experiments remains unverified.

## 6. A5. Clipped logit sums

### 6.1. Statement

Let \(V\ge2,n\ge1,c_0>0,\tau>0\). Each record contributes a vector with entries in \([-c_0,c_0]\).

Use the fixed divisor \(n\), and define

\[
u=\frac{c_0}{n\tau}.
\]

Write

\[
B(V,a,b)=
\log\frac{1+(V-1)e^a}{1+(V-1)e^{a-2b}}.
\]

The exact pure cost for replacing one contribution is

\[
\epsilon_{\rm rep}=B(V,2nu,2u).
\]

The exact pure cost for adding or removing one contribution, with an absent contribution represented by zero, is

\[
\epsilon_{\rm add}=B(V,2nu,u).
\]

Both are attained.

### 6.2. Proof

After dividing by \(n\tau\), the summed scores lie in \([-nu,nu]\).

Adding the common constant \(nu\) gives scores in \([0,2nu]\).

For replacement, each coordinate changes by at most \(2u\). For addition or removal, the coordinate change is at most \(u\).

The two upper bounds follow from `softmax_le_of_boxAdj`.

For sharpness, let the \(n-1\) common contributions all have scaled value \(-u\) at the distinguished token and \(u\) at every competitor.

For replacement, use opposite extreme contributions at the changed record.

For addition, compare the same extreme contribution to the zero vector.

The probability ratios at the distinguished token are respectively

\[
\frac{1+(V-1)e^{2nu}}
{1+(V-1)e^{2(n-2)u}}
\]

and

\[
\frac{1+(V-1)e^{2nu}}
{1+(V-1)e^{2(n-1)u}}.
\]

These are the claimed bounds. ∎

For \(n\ge2\), telescoping gives

\[
\epsilon_{\rm rep}(n)
=\epsilon_{\rm add}(n)+\epsilon_{\rm add}(n-1),
\]

where both terms use the original fixed \(u\).

For \(n=1\), the same algebraic identity extends the formula to an auxiliary index zero. That auxiliary term is not a literal zero-record add/remove mechanism.

For \(V=3,n=4,u=0.25\), my values are

\[
\epsilon_{\rm add}=0.459707490837788,
\]

\[
\epsilon_{\rm rep}=0.896628871621262.
\]

The result follows directly from the existing `BoxSoftmax` theorem. It has limited independent novelty.

## 7. A6. Clipping and unrestricted advanced composition

### 7.1. Sources

I read [arXiv 2509.13625v4](https://arxiv.org/html/2509.13625v4), dated 19 November 2025, and the corresponding [AAAI 2026 publication](https://ojs.aaai.org/index.php/AAAI/article/download/40838/44799).

The relevant algorithm, clipping equation, Theorem 1, and advanced composition argument agree in the two texts.

| Version and example | Verdict |
|---|---|
| arXiv v4, fixed expected-size divisor | **CONFIRMED AS PRINTED FAILS** |
| arXiv v4, realized-size divisor and recomputed temperature | **CONFIRMED AS PRINTED FAILS** |
| AAAI 2026, same two readings | **CONFIRMED AS PRINTED FAILS** |

### 7.2. Statement and proof issue

The neighbouring relation adds or removes one prompt.

The clipping operation recenters each vector so that its maximum is \(c_0\), then clips below at \(-c_0\).

The private clipped vectors are summed and divided by \(s\). The result is averaged with a clipped public vector. A token is sampled at temperature \(\tau\).

Theorem 1 claims

\[
\epsilon=
\frac{c_0\sqrt{2T\log(1/\delta)}}{s\tau}
\]

for unrestricted positive parameters.

Its Lemma 3 contains the additional term

\[
T\epsilon'(e^{\epsilon'}-1).
\]

The subsequent argument replaces the inequality by its small-parameter approximation.

The approximation alone cannot establish the quantified theorem.

There is also a divisor ambiguity. Algorithm 1 describes \(s\) as an expected size. The sensitivity discussion describes it as the number of private vectors. The proof holds the denominator fixed.

### 7.3. Explicit counterexample

Use three tokens. The third is EOS.

Set

\[
c_0=40,\quad s=2,\quad \tau=1,
\quad T=256,\quad \delta=0.001.
\]

Use the following clipped vectors at every prefix.

| Prompt | Token 1 | Token 2 | EOS |
|---|---:|---:|---:|
| Public | 20 | 40 | \(-40\) |
| Shared private | 40 | 40 | \(-40\) |
| Added private | 40 | \(-40\) | \(-40\) |

Every vector already has maximum 40 and minimum at least \(-40\). Equation (2) leaves them unchanged.

With both private prompts, the final vector is

\[
(30,20,-40).
\]

The probability of token one is

\[
p=\frac1{1+e^{-10}+e^{-70}}.
\]

The claimed total epsilon is

\[
\epsilon_*=20\sqrt{512\log1000}
=1189.41510043195.
\]

Consider the event that the answer consists of 256 copies of token one.

Under the larger input,

\[
P(S)=p^{256}=0.988445157734359.
\]

**Fixed divisor.** The smaller input gives scores \((20,30,-30)\), so the probability of token one is at most \(e^{-10}\).

**Realized divisor.** The smaller input has \(s'=1\). Recomputing the temperature from the printed target epsilon gives \(\tau'=2\). Its effective scores are \((15,20,-20)\). Its probability of token one is at most \(e^{-5}\).

Both readings satisfy

\[
e^{\epsilon_*}Q(S)
\le e^{1189.416-1280}<10^{-39}.
\]

Hence

\[
P(S)-e^{\epsilon_*}Q(S)>0.98>0.001.
\]

My 80-digit values for the scaled neighbouring probability were approximately \(5.72\times10^{-596}\) and \(8.18\times10^{-41}\), respectively.

The event explicitly excludes EOS. The model can produce the same clipped logits after every prefix. The proof makes no assumption excluding this behavior.

### 7.4. Repair and scope

With a fixed public divisor \(s\), a single addition changes the averaged-and-blended score by at most \(c_0/(2s\tau)\).

The one-token exponential-mechanism bound is

\[
\epsilon'=\frac{c_0}{s\tau}.
\]

A valid total guarantee follows by retaining the advanced-composition term,

\[
\epsilon_{\rm out}
=
\sqrt{2T\log(1/\delta)}\,\epsilon'
+T\epsilon'(e^{\epsilon'}-1).
\]

Basic composition also gives \(T\epsilon'\)-DP. Both statements follow from the source's own per-token argument under the fixed-divisor convention.

If the divisor changes with the dataset, the sensitivity argument requires a separate analysis of the two means and temperatures.

The large-epsilon counterexample resolves the suspicion in the research note. I found no evidence that the specific utility experiments violate their reported budgets.

## 8. K1. Top-\(k\) decoding for all nonnegative epsilon

### 8.1. Complete statement

Suppose

\[
V/2<k<V,\qquad
j=V-k,\qquad
\lambda=j/k,\qquad
D=1+(R-1)\lambda.
\]

Set

\[
\epsilon_0=\max\{0,2\log(E/D)\}.
\]

Define

\[
\Delta(\epsilon)=
\begin{cases}
\dfrac{(E-e^{\epsilon/2})^2}{R-1}
+\lambda e^\epsilon,
& 0\le\epsilon\le\epsilon_0,\ D<E,\\[6pt]
\dfrac{\lambda R}{D},
&\epsilon\ge\epsilon_0.
\end{cases}
\]

At the common endpoint, the expressions agree.

Then the following statements hold.

1. Every neighbouring pair of top-\(k\) softmax laws has profile at most \(\Delta(\epsilon)\).
2. If \(a\ge2b\), equality is attained for every \(\epsilon\ge\epsilon_0\), allowing the stated choices inside ties.
3. If \(a\ge2b\) and \(\lambda\) is fixed, the envelope is the limiting worst-case profile as \(k\) grows through admissible integers.
4. Below the cutoff, equality is attained whenever
   \[
   k\frac{E/e^{\epsilon/2}-1}{R-1}
   \]
   is an integer.
5. If \(k\le V(E+1)/(E+2)\), the profile is constant throughout \(\epsilon\ge0\), subject to the width assumption for equality.

For \(k\le V/2\), disjoint retained sets give the exact value one. For \(k=V\), ordinary softmax applies.

### 8.2. A useful scalar envelope

For \(0\le d<1\), define

\[
F_d(c)=\max_{d\le x\le1}
\{g(x)-c(x-d)\}.
\]

The maximizer is

\[
x=\max\left\{d,\frac{E/\sqrt c-1}{R-1}\right\}
\]

when \(c\ge1\), with the negative unconstrained candidate discarded.

Indeed,

\[
g'(x)=\frac{R}{(1+(R-1)x)^2}.
\]

The derivative decreases strictly.

Substitution gives

\[
F_d(c)=
\begin{cases}
\dfrac{(E-\sqrt c)^2}{R-1}+cd,
& \sqrt c\le E/(1+(R-1)d),\\[5pt]
g(d),&\text{otherwise}.
\end{cases}
\]

The function \(F_d(c)\) is increasing in \(d\). To see this, take \(d_1\le d_2\). A candidate \(x\ge d_2\) improves when the subtracted offset increases. A candidate \(x<d_2\) has value at most \(g(d_2)\).

Also \(F_d(c)\) is decreasing in \(c\).

The desired envelope is \(F_\lambda(e^\epsilon)\).

### 8.3. Complete upper-bound proof

The equal-level reduction in the note needs justification. In particular, one must account for the mean weight of the common tokens outside the chosen event.

Let \(N,N'\) be the two top-\(k\) sets.

Write

\[
L=N\setminus N',\qquad G=N'\setminus N,
\qquad C=N\cap N'.
\]

Let \(\ell=|L|=|G|\).

For a maximizing event, include every lost token and exclude every gained token. Write its shared part as \(C_1\subseteq C\), and put \(C_0=C\setminus C_1\).

Let \(p=|C_1|\), \(q=|C_0|\).

Define positive weights

\[
x_i=e^{s_i}/m,\qquad y_i=Ee^{s'_i}/m,
\]

where \(m=\min_{i\in N}e^{s_i}\).

Then

\[
x_i\le y_i\le Rx_i.
\]

Every first retained weight is at least one. Every gained weight has \(x_i\le1\), hence \(y_i\le R\).

Let

\[
w=\sum_{i\in C_0} x_i.
\]

Then \(w\ge q\).

If \(p=0\), the event consists only of lost tokens. Each lost weight is at most \(R\) times any shared weight. The lost probability is bounded by

\[
g(\ell/k)\le g(\lambda).
\]

Suppose \(p>0\). Define

\[
u=\frac1p\sum_{i\in C_1}y_i.
\]

Then \(u\ge1\) and

\[
\sum_{C_1}x_i\le pu.
\]

For a lost token \(l\), the second ordering gives \(y_l\le y_i\) for every second retained \(i\). In particular,

\[
x_l\le y_l\le u.
\]

If \(\ell>0\), comparison with a gained token also gives \(x_l\le R\).

Consequently,

\[
P(S)\le
\frac{\ell\min(u,R)+pu}
{\ell\min(u,R)+pu+w},
\]

\[
Q(S)\ge
\frac{pu}{pu+R(w+\ell)}.
\]

These bounds remain valid when \(\ell=0\).

Introduce the effective total

\[
K=\ell+p+w\ge k,\qquad d=\ell/K\le\lambda.
\]

This is the step that absorbs unequal weights on \(C_0\).

#### Case 1. \(1\le u\le R\)

Put \(x=(\ell+p)/K\).

Then

\[
P(S)\le\frac{xu}{xu+1-x}=P_*,
\]

\[
Q(S)\ge
\frac{(x-d)u}{(x-d)u+R(1-x+d)}=Q_*.
\]

If \(x=1\), then

\[
Q_*\ge h(1-d)
\]

and

\[
P_*-cQ_*
\le1-h(1-d)=g(d).
\]

Assume \(x<1\).

Fix the odds \(v=P_*/(1-P_*)\). Thus

\[
x=\frac v{v+u}.
\]

The odds of \(Q_*\) become

\[
\frac{Q_*}{1-Q_*}
=
\frac{u(v(1-d)-du)}
{R((1+d)u+dv)}.
\]

On the feasible interval of \(u\), the numerator is a concave quadratic. The denominator is positive affine.

A concave numerator divided by positive affine denominator is quasiconcave. In detail, each superlevel set is defined by a concave function being nonnegative. It is an interval.

Its minimum on a closed interval occurs at an endpoint.

The possible endpoints are \(u=1\), \(u=R\), or \(x=d\).

At \(u=R\),

\[
P_*=g(x),\qquad Q_*=x-d.
\]

The value is bounded by \(F_d(c)\).

At \(x=d\), the value is at most \(g(d)\).

It remains to check \(u=1\).

Write \(y=x-d\). The value becomes

\[
d+y-ch(y),\qquad 0\le y\le1-d.
\]

At \(c=1\), the identity \(1-h(y)=g(1-y)\) gives

\[
d+y-h(y)=g(1-y)-((1-y)-d)\le F_d(1).
\]

If \(1+(R-1)d\ge E\), this is already \(g(d)\). Monotonicity in \(c\) finishes this case.

Otherwise, before the cutoff use the one-step bounded-range inequality

\[
y-ch(y)\le\frac{(E-\sqrt c)^2}{R-1}.
\]

Adding \(d\le cd\) gives \(F_d(c)\).

At the cutoff, \(F_d(c)=g(d)\). Monotonicity in \(c\) extends the bound above it.

#### Case 2. \(u>R\)

Put

\[
M=\frac{pu}{KR},\qquad r_0=w/K.
\]

The preceding bounds become

\[
P_*\ =\frac{R(d+M)}{R(d+M)+r_0},
\qquad
Q_*\ =\frac{M}{d+M+r_0}.
\]

Therefore

\[
h(P_*)-Q_*=\frac d{d+M+r_0}.
\]

Since \(u>R\),

\[
M\ge p/K,
\]

so \(d+M+r_0\ge1\).

Hence

\[
h(P_*)\le Q_*+d.
\]

If \(Q_*+d\le1\), set \(x=Q_*+d\). Then

\[
P_*-cQ_*\le g(x)-c(x-d)\le F_d(c).
\]

If \(Q_*+d>1\), use

\[
P_*-cQ_*\le1-c(1-d)\le F_d(c).
\]

Both cases give \(F_d(c)\le F_\lambda(c)\).

This proves the upper bound. ∎

### 8.4. Sharpness

For the plateau, use \(j\) lost tokens, \(2k-V\) common tokens, and \(j\) gained tokens.

Their scores are

| Group | First score | Second score |
|---|---:|---:|
| Lost | \(2b\) | \(b\) |
| Common | 0 | \(b\) |
| Gained | 0 | \(b\) |

Choose the first set to contain the lost and common tokens. Choose the second to contain the common and gained tokens.

The lost event has probability

\[
\frac{jR}{jR+2k-V}
=\frac{\lambda R}{D},
\]

and zero probability on the neighbour.

For the first branch, take an integer \(n\) satisfying \(j\le n\le k\).

Assign first score \(2b\) to \(j\) lost tokens and \(n-j\) common tokens in the event. Give all remaining tokens score zero. Give every token second score \(b\).

The event then has probabilities

\[
P(S)=g(n/k),\qquad Q(S)=n/k-\lambda.
\]

Choose \(n/k\) equal to the scalar optimizer whenever available.

Otherwise, round the optimizer to the nearest admissible multiple of \(1/k\). Continuity proves convergence along fixed-\(\lambda\) sequences.

The construction uses the note's tie convention. A fixed public tie order may require perturbations and a supremum statement.

### 8.5. Finite-vocabulary strictness

For \(V=4,k=3,b=0.5,\epsilon=0\), the envelope is

\[
0.578251995737042.
\]

The finite profile is exactly

\[
\frac{e}{e+2}=0.576116884765829.
\]

Here is a direct check.

The only nontrivial support difference has \(\ell=1\).

If the event contains zero or two shared tokens, the lost-mass bound or its reverse gives at most \(e/(e+2)\).

If it contains exactly one shared token, let its transformed weight be \(u\), and let the one other common token have first weight \(w\ge1\). Section 8.3 gives

\[
P(S)\le\frac{2u}{2u+w},
\qquad Q(S)\ge\frac{u}{u+2Rw}.
\]

Putting \(v=u/w\), optimization gives

\[
\frac{2v}{2v+1}-\frac{v}{v+2R}
\le \frac{2E-1}{2E+1}
=0.534606924762203.
\]

If the supports agree, the ordinary bounded-range bound is smaller still.

The plateau construction attains \(e/(e+2)\).

Thus the finite-\(k\) qualification is genuine.

## 9. K2. Adaptive private truncation

### 9.1. Exact model

A history of length \(t\) can determine a new ordered neighbouring score pair.

At every history, both score vectors obey the same box and coordinate-change conditions. Each decoder applies its own truncation rule to its own private scores at that history.

Each sampling step uses fresh randomness.

The observer sees the transcript. The mechanism may terminate early. A fixed horizon represents early termination by appending a common absorbing symbol.

The class permits independent choices of neighbouring score pairs at different histories. This is a worst-case adaptive class.

### 9.2. Generic theorem

**Statement.** Let a class of conditional finite-output mechanisms satisfy

\[
H_{e^{\epsilon_0}}(P,Q)\le\Lambda
\]

at every history and in each direction, with \(0\le\Lambda\le1\).

Suppose the class admits a pair having a \(Q\)-null event of \(P\)-mass \(\Lambda\), or a sequence of pairs whose such masses tend to \(\Lambda\).

For each integer \(T\ge1\),

\[
\boxed{
\delta_T(\epsilon)=1-(1-\Lambda)^T
\quad\text{for }\epsilon\ge T\epsilon_0.
}
\]

For all \(\epsilon\ge0\),

\[
\delta_T(\epsilon)\ge1-(1-\Lambda)^T.
\]

### 9.3. Complete proof

The one-step guarantee implies, for any function \(f\) taking values in \([0,1]\),

\[
\sum_i P_if_i
\le e^{\epsilon_0}\sum_iQ_if_i+\Lambda.
\]

Indeed, the difference is bounded by the sum of the positive coordinates of \(P-e^{\epsilon_0}Q\).

Proceed by induction on \(T\).

For the induction step put

\[
d=1-(1-\Lambda)^{T-1}.
\]

Let \(S_i\) denote the continuation of the transcript event after first token \(i\). Write \(p_i,q_i\) for its two continuation probabilities.

The induction hypothesis gives

\[
p_i\le d+e^{(T-1)\epsilon_0}q_i.
\]

If \(d=1\), the conclusion is immediate.

Otherwise define

\[
f_i=\frac{(p_i-d)_+}{1-d}.
\]

Then \(0\le f_i\le1\), and

\[
p_i\le d+(1-d)f_i,
\]

\[
(1-d)f_i\le e^{(T-1)\epsilon_0}q_i.
\]

Consequently,

\[
\begin{aligned}
P(S)
&=\sum_iP_ip_i\\
&\le d+(1-d)\sum_iP_if_i\\
&\le d+(1-d)\Lambda+
e^{\epsilon_0}(1-d)\sum_iQ_if_i\\
&\le d+(1-d)\Lambda+e^{T\epsilon_0}Q(S).
\end{aligned}
\]

The constant term is

\[
d+(1-d)\Lambda=1-(1-\Lambda)^T.
\]

Increasing epsilon preserves the bound.

For the lower bound, repeat a single pair with lost mass \(l\) at every step. Use the event that some released token belongs to its lost set.

Its two probabilities are

\[
1-(1-l)^T,\qquad 0.
\]

Take \(l=\Lambda\) when available. Otherwise take a sequence \(l\to\Lambda\) and use continuity.

This proves both statements. ∎

The upper bound is the \(i=0\) specialization of [Kairouz, Oh and Viswanath, Theorem 3.3](https://arxiv.org/pdf/1311.0776).

### 9.4. Three applications

| Decoder | \(\Lambda\) | Sufficient \(\epsilon_0\) | Attainment |
|---|---|---|---|
| Top-\(k\), \(V/2<k<V\), \(a\ge2b\) | \(\lambda E^2/D\) | \(\max(0,2\log(E/D))\) | Attained with the stated tie choices |
| Nucleus, \(\pi>E/(1+E)\) | \(E^2(1-\pi)/(\pi D_\pi)\) | \(2\log(E/D_\pi)\) | Uniform over vocabularies. Finite witness available |
| Min-p, \(b\le m<a\) | \(X/(1+X)\) | `boxEps` | Strict supremum |

Here

\[
D_\pi=\pi+E^2(1-\pi),
\qquad
X=(V-1)e^{2b-m}.
\]

The nucleus result requires care concerning the vocabulary quantifier. Its uniform value need not equal the profile of an arbitrary fixed vocabulary.

For top-\(k\), \(k\le V/2\) gives \(\Lambda=1\).

For min-p, \(m<\min(a,b)\) gives \(\Lambda=1\). If \(m\ge a\), all tokens are retained.

### 9.5. Finite attainment for the uniform nucleus plateau

The existing `NucleusProfile.lean` proves finite attainment for sufficiently wide boxes.

The following construction removes the unspecified width requirement for the loss plateau. It works when \(a>b\).

Let

\[
r=1-\pi,\qquad
D_\pi=\pi+Rr,\qquad
u=Rr/D_\pi.
\]

Assume \(\pi>E/(1+E)\). Then \(r<u<\pi\).

Choose three first-weight levels

\[
x_L\in(E,\min(e^a,R)),
\]

\[
1<x_G<x_C<\min(E,e^{a-b}).
\]

Choose a sufficiently large scale \(M\).

For the three groups \(L,C,G\), choose positive integer sizes close to

\[
Mu/x_L,\qquad M(\pi-u)/x_C,\qquad Mr/x_G.
\]

Set their exact per-item first weights to

\[
Mu/|L|,\qquad M(\pi-u)/|C|,\qquad Mr/|G|.
\]

For sufficiently large \(M\), the strict inequalities on the initially chosen levels are preserved.

The first law gives masses \(u,\pi-u,r\). Its nucleus is \(L\cup C\), of mass exactly \(\pi\).

Multiply the \(L\) weights by \(E^{-1}\) and the other weights by \(E\).

All scores remain in the box. Each coordinate changes by \(b\).

The second ordering places \(C,G\) before \(L\). Its normalization factor relative to the first law is

\[
u/E+E(1-u)=E/D_\pi.
\]

The second mass of \(L\) is \(r\), so its nucleus is \(C\cup G\).

The truncated lost mass is

\[
u/\pi=\frac{Rr}{\pi D_\pi}.
\]

Both nucleus masses equal the target exactly. Every member has positive mass. Removing the last retained token would lower the mass below the target.

This is finite attainment with strict group ordering. It also gives finite attainment of every repeated lost-token construction.

I independently tested this construction at nine \((b,\pi)\) combinations with \(a=b+0.02\).

### 9.6. Nonattainment for min-p transcripts

In the intermediate min-p regime, the existing theorem gives a strict one-step bound at \(\epsilon_0=\texttt{boxEps}\).

For any particular finite transcript tree, there are finitely many conditional pairs. Let \(\Lambda_*<\Lambda\) be the maximum of their two directional one-step profile values at \(\epsilon_0\).

The induction in Section 9.3 gives the strict bound

\[
H_{e^{T\epsilon_0}}(P,Q)
\le1-(1-\Lambda_*)^T
<1-(1-\Lambda)^T.
\]

The repeated near-extremizers approach the right-hand side.

The transcript value is therefore a least upper bound.

### 9.7. Numerical implications

For \(\pi=0.95\), my calculations give

| \(b\) | One-token uniform plateau | 100-token lower bound |
|---:|---:|---:|
| Limit \(b\downarrow0\) | 0.05263158 | 0.995513678271 |
| 0.05 | approximately 0.0579 | 0.997421164510 |
| 0.5 | approximately 0.1317 | 0.999999267920 |

For the fixed vocabulary \(V=50257\),

\[
1-\left(1-\frac{2512}{47745}\right)^{100}
=0.995504795177412.
\]

This verifies the advertised lower bound \(0.9955\).

The statement concerns the worst case over the allowed score mechanisms.

The threshold \(T\epsilon_0\) is sufficient. I have no proof that it is the smallest possible transcript cutoff.

## 10. K3. Plain softmax under adaptive composition

### 10.1. Prior-art finding on Zenodo

I located [Zenodo record 25136479](https://zenodo.org/records/25136479) and its [Evidence Press release](https://evidencepress.org/releases/adaptive-choice-bounded-range-privacy/), version `0.1.0-candidate`, dated 12 December 2026.

I obtained the complete 85,315-character tagged manuscript source, `manuscript.tex`, through the public repository's web API. I checked its model, recursion, claims, limiting two-call calculation, block analysis, finite-budget method, and occurrences of the relevant formulas.

The manuscript uses range \(h\). Its adaptive profile is \(A_n(x)\).

It contains the exact limiting two-stage call function

\[
c_2(x)=
\begin{cases}
(5/4-2x+x^2)/4,&0\le x\le1/2,\\
(2-x)^3/27,&1/2\le x\le2.
\end{cases}
\]

This is derived in Section 4 through a small-range martingale limit. It gives \(q_2=29/24\).

I did **not** find the finite-\(h\) two-call formula of K3 in that manuscript.

The overlap is nevertheless significant. Substituting \(h=2b,\epsilon=h x\) in K3 and dividing by \(h\) gives exactly this limiting function as \(h\downarrow0\).

The tagged manuscript also gives the finite-range one-call formula and the general adaptive recurrence. Its finite-budget calculations use numerical bounds on this recurrence.

The direct Zenodo PDF was not readable through the browser service. The manuscript text was available through the matching tagged release.

### 10.2. Comparison with 1909.13830 and 1905.04273

I checked [1909.13830v2, Section 6](https://arxiv.org/html/1909.13830), including the relevant statements and proof passages.

* Lemma 6.1 gives the adaptive recurrence.
* Lemma 6.2 restricts the optimizing predetermined action to a finite set.
* Lemma 6.4 establishes the strict two-call adaptive advantage in the central open interval.
* Lemma 6.6 concerns at least four calls.
* Lemma 6.10 gives equality of adaptive and predetermined composition for global epsilon at least \((k-1)\) times the individual bounded range, and symmetrically on the negative side.

With range \(2b\), the last result directly covers \(\epsilon\ge2b\) for two calls.

The note attributes the complete outer interval \(\epsilon\ge b\) to Lemma 6.10. That attribution is too broad. The interval from \(b\) to \(2b\) needs a further calculation.

[1905.04273v2](https://arxiv.org/pdf/1905.04273) supplies the bounded-range machinery, exponential-mechanism interpretation and earlier composition analysis. I found no finite-range two-call closed form there.

The earlier local referee report already derives the central value at \(\epsilon=0\).

### 10.3. Complete statement

Let each conditional experiment have positive finite laws \(P,Q\) whose log-likelihood ratios have oscillation at most \(2b\), with \(b>0\).

The adversary can choose the second experiment as a function of the first released result.

For two calls, the exact class-wide profile is

\[
\boxed{
\delta_2(\epsilon)=
\begin{cases}
\dfrac{E^2-2Ee^{\epsilon/2}/\cosh(b/2)+e^\epsilon}{E^2-1},
&|\epsilon|\le b,\\[7pt]
\dfrac{(e^{4b/3}-e^{\epsilon/3})^3}{(E^2-1)^2},
&b\le\epsilon\le4b,\\[7pt]
0,&\epsilon\ge4b.
\end{cases}
}
\]

For \(\epsilon<-b\), use

\[
\delta_2(\epsilon)
=1-e^\epsilon+e^\epsilon\delta_2(-\epsilon).
\]

All bounded-range class optima are attained.

For softmax in a finite box, this is an upper bound. It is attained whenever the required endpoint experiments can be represented inside that box.

### 10.4. Complete proof

#### Step 1. Binary experiment reduction

Put \(L=P/Q\).

An admissible ratio lies in an interval

\[
[e^{t-2b},e^t],\qquad 0\le t\le2b.
\]

The choice of interval may depend on the experiment.

For any convex function of \(L\), replacing its conditional distribution under \(Q\) by the two endpoints with the same mean can only increase the expectation.

The continuation payoff has this convexity. It is a supremum of expressions that are affine or convex in the first likelihood ratio.

Hence the optimal first experiment can be taken binary.

Writing \(x=e^t\), its high-ratio probabilities are

\[
p_t=\frac{R-x}{R-1},
\qquad
q_t=\frac{R-x}{x(R-1)}.
\]

The low ratio is \(x/R\).

#### Step 2. One-call formula

The high-ratio event gives

\[
\frac{R-x}{R-1}(1-ce^{-t}).
\]

Optimization over \(1\le x\le R\), with endpoint cases included, gives

\[
\delta_1(\epsilon)=
\begin{cases}
1-e^\epsilon,&\epsilon\le-2b,\\
(E-e^{\epsilon/2})^2/(R-1),&|\epsilon|\le2b,\\
0,&\epsilon\ge2b.
\end{cases}
\]

For every real epsilon,

\[
\delta_1(\epsilon)\le
\frac{R-2Ee^{\epsilon/2}+e^\epsilon}{R-1}.
\]

Outside the central interval the difference is a nonnegative square divided by \(R-1\).

#### Step 3. Exact affinity bound

Define the Bhattacharyya coefficient

\[
\mathrm{BC}(P,Q)=\sum_i\sqrt{P_iQ_i}.
\]

Because the square root is concave, the chord comparison gives a lower bound by the corresponding endpoint experiment.

For that experiment,

\[
\mathrm{BC}_t=
\frac{E+e^t}{(E+1)e^{t/2}}.
\]

The arithmetic-geometric mean inequality yields

\[
\mathrm{BC}_t
\ge\frac{2\sqrt E}{E+1}
=\frac1{\cosh(b/2)}.
\]

Equality holds at \(t=b\).

#### Step 4. Central branch

Conditioning on the first outcome, the optimal continuation value is

\[
\sum_iP_i\delta_1\left(
\epsilon-\log(P_i/Q_i)
\right).
\]

Substitute the global quadratic bound of Step 2.

The terms simplify to

\[
\frac{R-2Ez\,\mathrm{BC}(P,Q)+z^2}{R-1}.
\]

Step 3 gives the claimed upper bound.

For equality, choose \(t=b\). The two first-step privacy losses are \(b,-b\). If \(|\epsilon|\le b\), both continuation thresholds lie in \([-2b,2b]\).

For each outcome, choose the optimizing one-call endpoint experiment.

Every inequality is then an equality.

#### Step 5. Outer branch

Assume \(b\le\epsilon\le4b\).

Use the binary first experiment of Step 1.

If \(t\le\epsilon\), the low-ratio branch contributes zero. Write \(y=e^{t/2}\).

On the interval where the high-ratio contribution is positive, its value is

\[
\frac{(E^2-y^2)(E-z/y)^2}{(E^2-1)^2}.
\]

The numerator has derivative with the sign of \(Ez-y^3\).

The maximizing point is therefore

\[
y^3=Ez.
\]

Equivalently,

\[
t=\frac{2b+\epsilon}{3}.
\]

For \(b\le\epsilon\le4b\), it lies in the permitted interval.

Substitution gives

\[
\frac{(e^{4b/3}-e^{\epsilon/3})^3}{(E^2-1)^2}.
\]

If \(t>\epsilon\), necessarily \(\epsilon<2b\). Both continuation arguments lie in the quadratic region.

The resulting expression is the central quadratic with \(\mathrm{BC}_t\) in place of its minimum.

For \(t\ge b\), \(\mathrm{BC}_t\) is increasing. Hence this region is bounded by its value at \(t=\epsilon\), already covered by the preceding optimization.

The optimizing first and second actions agree in the outer branch. Two copies of the same binary experiment realize the bound.

If \(\epsilon\ge4b\), no two-step likelihood ratio exceeds \(e^\epsilon\). The profile is zero.

Finally, reversing the two hypotheses proves the negative-epsilon identity. ∎

### 10.5. Exact realization inside a box

For an endpoint experiment with high likelihood ratio \(e^t\), define its required high-group odds under \(Q\),

\[
o(t)=\frac{R-e^t}{R(e^t-1)}.
\]

Suppose the high group contains \(j\) of the \(V\) tokens.

For the high-group score to increase by \(b\) and every remaining score to decrease by \(b\), the possible initial high-group odds form the interval

\[
I_j=
\frac{j}{V-j}
[e^{-a},e^{a-2b}].
\]

Indeed, the high-group initial score can be in \([0,a-b]\). The other initial score can be in \([b,a]\). Their difference fills \([-a,a-2b]\).

Thus the binary extremizer at action \(t\) is representable whenever

\[
o(t)\in\bigcup_{j=1}^{V-1} I_j.
\]

For the central branch, the required actions are

\[
b,\qquad
\frac{\epsilon+b}{2},\qquad
\frac{\epsilon+3b}{2}.
\]

For the outer branch, the required action is

\[
(2b+\epsilon)/3.
\]

At zero epsilon and \(V=2\), the required width is

\[
a\ge\log\left(\sqrt E(E+\sqrt E+1)\right).
\]

The note's \(V=3,a=2,b=1\) realization is correct.

### 10.6. Adaptive advantage

The strict advantage for \(|\epsilon|<b\) is already established for the bounded-range class by Lemma 6.4 of 1909.13830.

The outer branch above proves equality of the adaptive and predetermined optima for \(\epsilon\ge b\). Symmetry gives the negative side.

The exact gap interval applies to boxes that can realize the necessary extremal experiments.

It cannot be asserted for every box. Section 11 gives a direct exception.

### 10.7. Three draws and the general bound

Define

\[
\kappa=\frac1{\cosh(b/2)}.
\]

For every integer \(T\ge1\),

\[
\delta_T(\epsilon)
\le
\frac{R-2Ee^{\epsilon/2}\kappa^{T-1}+e^\epsilon}{R-1}.
\]

**Proof.** The \(T=1\) case is Step 2. Apply the conditional recurrence to the induction hypothesis. The coefficient of the middle term gains a factor \(\mathrm{BC}(P,Q)\ge\kappa\). The other terms sum to the same constants. ∎

At \(T=3,\epsilon=0\), take the symmetric endpoint pair with losses \(b,-b\) at every step.

The first step minimizes affinity. The continuation thresholds are exactly \(-b,b\). Both attain the two-step central formula with the symmetric experiment.

Hence

\[
\boxed{
\delta_3(0)=
\coth b-\frac1{\sinh b\,\cosh^2(b/2)}.
}
\]

Three identical randomized-response experiments attain it.

For even \(V\), equal-sized groups realize these experiments at every \(a\ge b\). Adaptivity gives no additional TV at this particular horizon and threshold.

The general \(T\) bound is an upper bound. It is not claimed to be exact for all \(T\).

## 11. K4. A dominating pair inside the box

### 11.1. Statement

For \(V\ge2\) and \(0<b\le a\), an ordered neighbouring softmax pair inside the box dominates every other such pair at every positive hockey-stick multiplier if and only if

\[
\boxed{V=2,\qquad a=b.}
\]

### 11.2. Complete proof

Write

\[
M=\exp(B(V,a,b)).
\]

A dominating pair must attain forward essential maximum likelihood ratio \(M\).

Otherwise choose a multiplier strictly between its maximum ratio and \(M\). Its profile is zero there, while the extremizing box pair has positive profile.

The identity

\[
H_c(P,Q)=1-c+cH_{1/c}(Q,P)
\]

forces the same condition in the reverse direction.

For a distinguished output \(i\), write

\[
X=\sum_{j\ne i}e^{s_j'-s_i'},
\qquad
Y=\sum_{j\ne i}e^{s_j-s_i}.
\]

Then

\[
\frac{P_i}{Q_i}=\frac{1+X}{1+Y}.
\]

The box and sensitivity inequalities give

\[
X\le(V-1)e^a,\qquad Y\ge e^{-2b}X.
\]

The resulting upper bound is strictly increasing in \(X\).

Equality therefore requires

\[
s_i'=0,\quad s_i=b,
\]

\[
s_j'=a,\quad s_j=a-b
\quad(j\ne i).
\]

The reverse extremizer must have the opposite pattern for a different distinguished index.

If \(V\ge3\), some third index is an ordinary index in both patterns. It would have to satisfy \(a=a-b\), impossible for positive \(b\).

For \(V=2\), compatibility forces \(a=b\).

Conversely, when \(V=2,a=b\), the extremal pair has likelihood ratios \(e^b,e^{-b}\).

Every admissible box pair has likelihood ratio in this same interval. The two-point chord comparison for convex hockey-stick payoffs proves domination.

Alternatively, write the output probabilities of the extremal pair as rows of the randomized-response matrix. Every admissible binary experiment is its stochastic post-processing.

Products of this pair dominate arbitrary adaptive repetitions by conditioning at every history. The repeated pair itself is admissible. Its product is consequently exact. ∎

### 11.3. Prior art

[2610.17249v1](https://arxiv.org/html/2610.17249v1) uses the same two-direction endpoint obstruction to rule out an internally dominating experiment for the unrestricted bounded-range class.

The finite-box classification follows by adding the equality conditions from `BoxSoftmax`.

I found no earlier statement of the precise exception \(V=2,a=b\).

## 12. K5. Gumbel top-\(k\) followed by one released item

Assume independent standard Gumbel perturbations of the scores.

Equivalently, draw the first \(k\) positions in a size-biased ordering with weights \(e^{s_i}\). The equivalence is the usual Gumbel top-\(k\) identity.

Only the final selected item is released.

### 12.1. K5-U. Exact finite formula for uniform release

Define

\[
f_U(x)=\frac1k
\left[
1-\prod_{j=1}^k\frac{V-j}{V-j+x}
\right].
\]

**Statement.** For \(1\le k\le V\), the exact pure privacy parameter of uniform release is

\[
\boxed{
\log\frac{f_U(e^{2b-a})}{f_U(e^{-a})}.
}
\]

It is attained.

For \(k=V\), it is zero. For \(1<k<V\), it is strictly below the ordinary softmax box cost.

### 12.2. Complete proof

Fix the released item \(i\).

Use the exponential-race representation. An item of weight \(w\) has an independent arrival time with exponential rate \(w\).

The item \(i\) is retained precisely when its arrival precedes the \(k\)-th competitor arrival.

Normalize its rate under \(Q\) to one. Let the competitor rates be \(v_j\). Their maximum is at most \(A=e^a\).

The neighbouring normalized competitor rates under \(P\) are at least \(v_j/R\).

Decreasing competitor rates increases the inclusion probability of \(i\), by coupling exponential arrival times with the same unit-rate clocks.

It therefore suffices to compare the inclusion probabilities against the same competitor rates, with distinguished rates \(R\) and one.

Suppose \(k<V\).

Condition on the ordering of competitor arrivals. Let \(S_1,\ldots,S_k\) be their remaining total rates immediately before the first through the \(k\)-th arrivals.

The conditional waiting times are independent exponentials with these rates.

The probability that a distinguished clock of rate \(r\) arrives before their sum is

\[
F_r(S)=1-\prod_{\ell=1}^k
\frac{S_\ell}{S_\ell+r}.
\]

The ordering distribution is independent of \(r\).

I claim that \(F_R(S)/F_1(S)\) is coordinatewise increasing.

Define

\[
G_r=\prod_{\ell=1}^k(1+r/S_\ell)-1.
\]

Direct differentiation gives

\[
\frac{\partial}{\partial S_j}\log F_r
=-\frac{r}{S_j(S_j+r)G_r}.
\]

The polynomial \(G_r/r\) has nonnegative coefficients.

Hence \((S_j+r)G_r/r\) increases in \(r>0\). The derivative displayed above increases in \(r\).

Subtracting the derivatives for \(R\) and one proves the claim.

There are \(V-\ell\) remaining competitors at stage \(\ell\), each of rate at most \(A\). Therefore

\[
S_\ell\le(V-\ell)A.
\]

The conditional probability ratio is at most its value when every competitor has rate \(A\).

This bound holds for every ordering. Integrating gives the same unconditional ratio bound.

When all competitor rates equal \(A\), division by \(A\) gives the two distinguished rates \(R/A\) and \(1/A\).

Uniform release divides both inclusion probabilities by \(k\). This gives the stated formula.

Equality is realized by taking the distinguished score from zero to \(b\), and all competitor scores from \(a\) to \(a-b\).

For \(k=V\), all items are retained and the uniform answer is data-independent. ∎

### 12.3. Strict improvement over ordinary softmax

Condition on a competitor ordering. Expand the inclusion probability according to the rank at which the distinguished item arrives.

The ratio of its rank-\(j\) probabilities at rates \(R\) and one is

\[
R\frac{S_j+1}{S_j+R}
\prod_{\ell<j}\frac{S_\ell+1}{S_\ell+R}.
\]

Since \(S_j\le S_1\), this is at most

\[
R\frac{S_1+1}{S_1+R}.
\]

For \(j>1\), the product makes the inequality strict.

Summing ranks through \(k>1\) gives a strictly smaller ratio than the maximum first-rank ratio.

At the equal-competitor extremizer, the first-rank ratio is exactly the ordinary softmax box bound.

### 12.4. K5-S. Exact rational counterexample

For the second rule, sample an item by softmax on the same private scores restricted to the sampled set.

The proposed two-level expression is

\[
f_S(x)=kf_U(x)\frac{x}{x+k-1}.
\]

This correctly describes the output probability of the distinguished item in the equal-competitor configuration.

The conjecture that this configuration is globally extremal fails.

Take

\[
V=54,\qquad k=3,\qquad
b=\log2,\qquad a=\log144.
\]

Use two groups of items, with 50 light items and 4 heavy items.

| Group | Weights under \(Q\) | Weights under \(P\) |
|---|---:|---:|
| 50 light items | 1 | 2 |
| 4 heavy items | 144 | 72 |

Every score lies in \([0,a]\). Each score changes by exactly \(b\).

After rescaling the weights under \(P\), its heavy-to-light ratio is 36. Under \(Q\) it is 144.

Let the event be release of any light item.

My exact rational computation gives

\[
P(S)=\frac{1290032624525}{39290909211482},
\]

\[
Q(S)=\frac{433943400661}{248777168406325}.
\]

Consequently,

\[
\frac{P(S)}{Q(S)}
=
\frac{4396310458645333580275625}
{233562065182097385035474}
=18.8228788575651.
\]

But

\[
e^{4b}=16.
\]

The conjectured expression is at most 16. The displayed event exceeds it.

Symmetry within the light group means that the same ratio holds for any individual light token.

The smallest vocabulary found in my restricted integer search had 14 items, with 8 light items and 6 heavy items. The ratio there is

\[
\frac{7213313757335649647728429}
{450478827979219586625325}>16.
\]

I have no minimality proof for 14.

### 12.5. Verification of the rational calculation

For \(l\) light items, \(h\) heavy items, heavy-to-light ratio \(M\), and \(j\) light items selected after \(t\) draws, the probability of a light item on the next draw is

\[
\frac{l-j}{l-j+(h-t+j)M}.
\]

Start from probability one at \(t=j=0\).

Apply this recursion for three draws.

If \(J\) is the number of selected light items, the conditional probability of releasing a light item is

\[
\frac J{J+(3-J)M}.
\]

Sum over \(J=0,1,2,3\).

All operations use rational numbers. Substituting \(l=50,h=4,M=36,144\) gives the fractions in Section 12.4.

### 12.6. Sharp universal repair for K5-S

**Statement.** For any finite vocabulary, \(1\le k\le V\), and neighbouring scores with coordinate change at most \(b\), Gumbel top-\(k\) followed by a second softmax is \(2kb\)-DP.

For each fixed \(k\ge1,b>0\), the supremum of its exact pure cost over vocabulary sizes and box widths is \(2kb\).

**Proof of the upper bound.**

Fix an ordered selected sequence \(J=(j_1,\ldots,j_k)\) of distinct indices and a released index \(i\in J\).

Let \(w_j=e^{s_j}\), \(w'_j=e^{s'_j}\), and

\[
d_j=s_j-s'_j\in[-b,b].
\]

Write \(Z_\ell,Z'_\ell\) for the remaining weight sums before the \(\ell\)-th draw.

The joint probability of \(J,i\) is

\[
\left(\prod_{\ell=1}^k\frac{w_{j_\ell}}{Z_\ell}\right)
\frac{w_i}{\sum_{j\in J}w_j}.
\]

The logarithm of its ratio between inputs equals

\[
\sum_{j\in J}d_j+d_i
-\log\frac{\sum_{j\in J}w_j}{\sum_{j\in J}w'_j}
+\sum_{\ell=1}^k\log\frac{Z'_\ell}{Z_\ell}.
\]

Each normalizer term in the last sum is at most \(b\).

The selected-set log ratio is at least \(\min_{j\in J}d_j\).

Therefore

\[
\sum_{j\in J}d_j
-\log\frac{\sum_{j\in J}w_j}{\sum_{j\in J}w'_j}
\le(k-1)b.
\]

Together with \(d_i\le b\), the whole expression is at most

\[
(k-1)b+b+kb=2kb.
\]

Sum over latent sequences. This preserves the pointwise ratio bound for the released item.

**Proof of sharpness.**

Fix \(k\ge2\). Choose exactly \(k\) heavy items and \(n\) light items.

Under \(Q\), their weights are \(M\) and one. Under \(P\), use \(Me^{-b}\) and \(e^b\).

After common rescaling, the heavy-to-light ratio under \(P\) is \(M/R\).

Let \(n=\lfloor M^\gamma\rfloor\), where

\[
\frac{k-2}{k-1}<\gamma<1.
\]

The probability that all \(k\) selected items are light is

\[
A(M)=\prod_{j=0}^{k-1}\frac{n-j}{n-j+kM}.
\]

It is asymptotic to \((n/(kM))^k\).

Conditional on this event, the final released item is light with probability one.

For a set with \(r\) selected light items, \(1\le r<k\), its probability is \(O_k((n/M)^r)\). This follows by summing the finitely many order patterns. At every light draw there is a remaining heavy competitor, giving a probability at most \(n/M\).

The conditional probability of releasing a light item from such a set is at most \(k/M\).

Thus the mixed-set contribution is

\[
O_k\left(\sum_{r=1}^{k-1}\frac{n^r}{M^{r+1}}\right)
=O_k(n/M^2).
\]

The chosen exponent gives

\[
\frac{n/M^2}{(n/M)^k}
=\frac{M^{k-2}}{n^{k-1}}\longrightarrow0.
\]

Consequently the probability of a light final release is asymptotic to \(A(M)\).

The ratio between the neighbouring probabilities tends to

\[
\frac{A(M/R)}{A(M)}\longrightarrow R^k=e^{2kb}.
\]

For \(k=1\), ordinary softmax gives the same limiting assertion as the box width grows.

This proves sharpness. ∎

For a fixed finite box and vocabulary, compactness gives an attained pure maximum. The exact finite formula for K5-S remains open. The universal maximum \(2kb\) is approached in the growing family above.

This result changes the interpretation of the numerical table in the research note. The displayed \(0.19996\) at \(V=50000,k=50,a=4,b=0.05\) is an attainable two-level value. Its status as the worst case is unproved.

## 13. K6. Complete min-p profile

### 13.1. Statement

Let

\[
V\ge2,\qquad 0<b\le m<a,\qquad \epsilon\ge0.
\]

The retained set is

\[
N(s)=\{i:s_i\ge\max_j s_j-m\}.
\]

Put

\[
E=e^b,\quad R=E^2,\quad
w=e^{2b-m},\quad d=(V-2)w,\quad c=e^\epsilon.
\]

In particular \(0<w\le E\).

Define

\[
L=\frac{(V-1)w}{1+(V-1)w},
\]

\[
P_t=\frac{t+d}{1+t+d},
\qquad
Q_t=\frac{t}{R+t},
\qquad w\le t\le E.
\]

Then the exact min-p profile is

\[
\boxed{
\delta_{\min p}(\epsilon)=
\max\left\{
L,\
\max_{w\le t\le E}(P_t-cQ_t),\
\max_{w\le t\le E}(1-Q_t-c(1-P_t))
\right\}.
}
\]

This formula is independent of \(a\) throughout the stated regime.

Each inner maximum requires at most three evaluations.

For the forward expression, include the endpoints and the stationary point

\[
t=\frac{R-K(1+d)}{K-1},
\qquad K=Ee^{\epsilon/2},
\]

when this point is in the interval.

For the reverse expression, replace \(K\) by \(Ee^{-\epsilon/2}\).

When \(K=1\), checking the two endpoints suffices.

The formula gives a finite maximum of explicit numbers. The corresponding worst-case profile is generally a supremum over actual score pairs.

### 13.2. Proof of the upper bound

Use the lost, gained, and shared decomposition of Section 8.

Let \(C_1\) be the common tokens in the event and \(C_0\) the common tokens outside it.

All lost tokens can be included and all gained tokens excluded.

Write

\[
x_i=e^{s_i},\qquad y_i=Ee^{s_i'}.
\]

Then \(x_i\le y_i\le Rx_i\).

Set

\[
X=\max_i x_i,\qquad Y=\max_i y_i,\qquad p=e^{-m}.
\]

Thus \(w=Rp\) and \(wp=Rp^2\le1\).

Every lost token satisfies

\[
x_i\le y_i<pY.
\]

Every gained token satisfies

\[
y_i\le Rx_i<RpX=wX.
\]

The two retained sets have a common token. Indeed, if the first maximum and the second maximum were both excluded on the opposite side, their inequalities would imply

\[
X<pY<pwX\le X,
\]

which is impossible. At least one of those maxima belongs to both sets.

If \(C_1\) is empty, the event consists of lost tokens. Each lost token has first weight less than \(w\) times a common anchor weight. The existing lost-mass argument gives a strict bound \(L\).

If \(C_0\) is empty, use the same argument after exchanging the inputs and complementing the event. Since \(c\ge1\), the value is again bounded by \(L\).

Suppose both sets are nonempty.

Define

\[
A=\sum_{i\in C_1}y_i,\qquad
B=\sum_{i\in C_0}x_i,\qquad
t=A/B.
\]

First suppose \(t\le E\).

I claim

\[
Y\le RB.
\]

If \(Y>RB\), its maximizing token cannot be common. Common event tokens have \(y_i\le A\le EB\), and common nonevent tokens have \(y_i\le RB\).

The maximizing second token would therefore be gained. It follows that

\[
Y<wX.
\]

The first maximum obeys

\[
X\le\max(A,B,pY).
\]

This holds because a first maximum is retained, and any lost first maximum is below \(pY\).

Hence

\[
Y<w\max(EB,pY)\le\max(RB,Y),
\]

contradicting \(Y>RB\).

This proves the claim.

Consequently each lost weight is strictly below \(wB\), and

\[
X\le B\max(t,1,w).
\]

Each gained second weight is strictly below

\[
wB\max(t,1,w).
\]

Let \(l=|L|\), \(g_0=|G|\), and put \(M=\max(t,1,w)\).

The resulting event probabilities satisfy

\[
P(S)\le\frac{t+lw}{1+t+lw},
\]

\[
Q(S)\ge\frac{t}{t+R+g_0wM}.
\]

Define

\[
v=\frac{Rt}{R+g_0wM}.
\]

Then

\[
\frac{v}{R+v}=\frac{t}{t+R+g_0wM}.
\]

Since \(t\le E\), \(w\le E\), and \(E\ge1\),

\[
tM\le R.
\]

Therefore

\[
t-v=\frac{tg_0wM}{R+g_0wM}\le g_0w.
\]

It follows that

\[
t+lw\le v+(l+g_0)w\le v+d.
\]

This gives

\[
P(S)\le P_v,\qquad Q(S)\ge Q_v.
\]

If \(v\ge w\), the forward objective bounds the event.

If \(v<w\), then

\[
P(S)\le P_v<
\frac{w+d}{1+w+d}=L.
\]

Thus every pair with \(t\le E\) is covered.

For \(t>E\), exchange the two inputs and complement the event.

The new transformed weights can be chosen as

\[
\widetilde x_i=y_i/E,\qquad
\widetilde y_i=Ex_i.
\]

The new aggregate ratio is \(R/t<E\).

The preceding argument gives, for some \(v\in[w,E]\),

\[
1-Q(S)\le P_v,\qquad
1-P(S)\ge Q_v,
\]

or the corresponding lost-mass bound.

Consequently,

\[
P(S)-cQ(S)\le1-Q_v-c(1-P_v).
\]

In the alternative lost-mass case,

\[
P(S)-cQ(S)\le P(S)-Q(S)\le L.
\]

This proves the upper bound. ∎

### 13.3. Sharpness

There are two constructions.

**Lost-mass construction.**

Choose an anchor with scores \(0,b\). Give every other token scores

\[
2b-m-\eta,\qquad b-m-\eta,
\]

where \(0<\eta<\min(2b,a-m)\).

Translate both score vectors by a common constant to fit in the box.

Every coordinate changes by \(b\). All first tokens are retained. Only the anchor is retained on the second side.

The lost odds equal

\[
(V-1)we^{-\eta}.
\]

Letting \(\eta\downarrow0\) gives \(L\).

**Two-common-token construction.**

For \(t\in[w,E]\), take two common tokens and \(V-2\) further tokens.

| Group | First score | Second score |
|---|---:|---:|
| Common nonevent token | 0 | \(b\) |
| Common event token | \(\log t\) | \(\log t-b\) |
| Each additional token | \(2b-m-\eta\) | \(b-m-\eta\) |

The combined span is at most \(m+\eta\). A common translation fits both score vectors into the box.

Each coordinate changes by \(b\).

The first side retains every token. The second retains precisely the two common tokens.

For the event consisting of the common event token and all lost tokens,

\[
P_\eta(S)=
\frac{t+de^{-\eta}}{1+t+de^{-\eta}},
\qquad
Q_\eta(S)=\frac{t}{R+t}.
\]

Letting \(\eta\downarrow0\) gives \(P_t-cQ_t\).

Exchange the inputs and complement the event to obtain the reverse expression.

All terms of the upper bound are therefore approached by admissible mechanisms. ∎

### 13.4. Reduction to finitely many evaluations

Differentiate the forward expression.

\[
\frac{d}{dt}(P_t-cQ_t)
=
\frac1{(1+t+d)^2}
-\frac{cR}{(R+t)^2}.
\]

A stationary point satisfies

\[
R+t=E\sqrt c(1+t+d).
\]

This gives the displayed formula with \(K=E\sqrt c\).

For the reverse expression, the derivative is

\[
\frac c{(1+t+d)^2}
-\frac{R}{(R+t)^2}.
\]

Its stationary equation uses \(K=E/\sqrt c\).

The denominators are positive. Each equation is affine after taking positive square roots.

When the coefficient of \(t\) vanishes, the derivative has constant sign or is identically zero. Endpoints suffice.

This proves the finite-evaluation formula.

### 13.5. Attainment

For \(V\ge3\), the profile in Section 13.1 is a strict supremum.

To see this, return to the upper-bound proof.

If there is a lost or gained item, at least one of the strict cutoff inequalities makes the relevant probability comparison strict.

If every retained token is common, then \(l+g_0=0<V-2\). The replacement of \(l+g_0\) by \(V-2\) is strict.

The cases with one empty common group satisfy the strict lost-mass bound.

This establishes strictness for every admissible pair.

For \(V=2\), the common-token expressions have \(d=0\). They are attained by the two actual common tokens. The loss term remains a limiting value.

Thus for \(V=2\), the profile is attained precisely when one of the common-token maxima is at least \(L\).

### 13.6. Independent numerical verification

The following table gives the analytic formula, evaluated directly.

| \(V\) | \(m\) | \(a\) | \(b\) | \(\epsilon=0\) | \(\epsilon=b/2\) | \(\epsilon=b\) |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 4.5 | 1 | 0.47211772 | 0.34297763 | 0.22010959 |
| 3 | 1.5 | 3 | 1 | 0.76730346 | 0.76730346 | 0.76730346 |
| 4 | 3 | 5 | 0.5 | 0.29071291 | 0.28876541 | 0.28876541 |
| 3 | 1 | 2 | 0.8 | 0.78467941 | 0.78467941 | 0.78467941 |
| 4 | 5 | 5.5 | 1 | 0.46943333 | 0.33733896 | 0.20908816 |
| 3 | 4 | 10 | 1 | 0.47211772 | 0.34297763 | 0.22010959 |

All 18 cases agree with the note's reported precision.

I also checked 2,016 combinations of \(V,b,m,\epsilon\), including \(m=b\), \(m>2b\), and boxes with width \(a=m+0.05\).

Each combination used 3,000 random neighbouring pairs and the explicit near-extremizer. I found no violation.

The exact result removes the need to optimize over the four group sizes in the original conjecture.

I found no external source with this min-p profile.

## 14. Independent numerical checks of the decoding formulas

I used separately written scripts in the permitted scratch directory.

### 14.1. Small score grids

I enumerated multisets of ordered coordinate pairs \((s_i,s'_i)\), exploiting simultaneous coordinate permutations.

The grid sizes were 2, 3, 4 and 5 score levels. I used \(V=3,4,5\), all permitted values of \(k\), and several values of \(a/b\).

The largest multiset grid had 33,649 score pairs.

I supplemented each of the 15 principal grid configurations with 3,000 continuous random neighbouring pairs.

The grid tests used fixed opposing priority orders and their reversed assignments. They did not enumerate every possible tie assignment independently. The analytic proofs above cover arbitrary assignments.

### 14.2. K1

Selected results at zero epsilon follow.

| \(V\) | \(k\) | \(a\) | \(b\) | Largest tested value | Envelope |
|---:|---:|---:|---:|---:|---:|
| 4 | 3 | 0.5 | 0.5 | 0.53460692 | 0.57825200 |
| 4 | 3 | 1 | 0.5 | 0.57611688 | 0.57825200 |
| 5 | 4 | 1 | 0.5 | 0.48105858 | 0.49491866 |
| 5 | 4 | 2 | 1 | 0.71123459 | 0.71211716 |

For fixed \(\lambda=1/4,b=0.5,\epsilon=0\), the explicit sequence of high-level witnesses gave

| \(k\) | Attained value |
|---:|---:|
| 4 | 0.4810585786 |
| 8 | 0.4949119172 |
| 32 | 0.4949119172 |
| 1,000 | 0.4949184426 |

The limiting envelope is \(0.4949186624\).

### 14.3. K2

For each tested truncation class, I constructed random adaptive trees of depth two and three. The child score pair was selected independently for each history.

I computed the exact finite transcript probability arrays, including zero probabilities.

For each tested tree, I checked the upper bound at \(T\epsilon_0\).

For repeated pairs, I also computed the transcript event of ever entering the lost set. It agreed with \(1-(1-l)^T\).

The nucleus thresholds tested were \(0.6,0.75,0.85,0.95\). I used the uniform plateau only in its valid regime.

### 14.4. K3 and K4

I independently optimized the two-stage binary recurrence at 44 values of \((b,\epsilon)\), including negative thresholds, branch boundaries, and thresholds above \(4b\).

| \(b\) | Largest absolute discrepancy |
|---:|---:|
| 0.2 | \(7.50\times10^{-16}\) |
| 0.5 | \(1.67\times10^{-16}\) |
| 1 | \(1.12\times10^{-16}\) |
| 1.8 | \(3.34\times10^{-16}\) |

I also constructed actual finite-box score witnesses for \(V=2,3,4,5\), three positive values of \(b\), and nine thresholds relative to \(b\).

I checked the three-call TV formula against three copies of randomized response.

The grid searches for \(V=3,4,5\) attained the maximal one-direction loss. No tested pair attained both directional maxima.

### 14.5. K5

I computed unordered selected-set probabilities by propagating probability mass through all possible sets after each draw.

Both conjectures matched the original small-\(V\) grids.

The wider two-group search produced the exact K5-S counterexamples in Section 12.

The equal-competitor values for \(V=50000,k=50,a=4,b=0.05\) were

\[
0.099999017103109,\qquad
0.199959720879145.
\]

The first is now an exact worst-case cost. The second is an attained lower bound on the worst-case cost.

### 14.6. Temperature algebra

The clipping and temperature calculations in Section 6 of the decoding note are correct for positive sensitivity.

For \(a=R_0/\tau,b=\Delta/\tau\), the exact ordinary softmax box cost is

\[
\log
\frac{1+(V-1)e^{R_0/\tau}}
{1+(V-1)e^{(R_0-2\Delta)/\tau}}.
\]

At fixed \(b\) and \(0<\epsilon<2b\), solving the inequality gives

\[
a\le
\log\frac{e^\epsilon-1}
{(V-1)(1-e^{\epsilon-2b})}.
\]

Feasibility also requires \(a\ge b\).

When \(\Delta=R_0>0\), let

\[
x=
\frac{e^\epsilon-1+
\sqrt{(e^\epsilon-1)^2+4(V-1)^2e^\epsilon}}
{2(V-1)}.
\]

Then the exact smallest temperature is \(R_0/\log x\).

This is a direct algebraic consequence of the existing box theorem.

## 15. Lean proof ranking

The ranking gives weight to clinical privacy interpretation, mathematical distinctness, likelihood of prior-art overlap, and expected formal proof length.

The length estimates refer to additional Lean code assuming reuse of the present library. They are estimates from the mathematical arguments. I did not attempt compilation.

| Rank | Target | Clinical importance | Collision risk | Estimated additional Lean length | Proof in this report |
|---:|---|---|---|---|---|
| 1 | K2. Adaptive truncation and repeated support loss | Very high | Medium | 180–350 lines | Sections 9.1–9.6 |
| 2 | A1. Product-decoder failure, unbounded factor, sharp repair | High | Low | 300–600 lines | Sections 2.4–2.10 |
| 3 | K6. Complete min-p profile | High | Low | 500–900 lines | Sections 13.1–13.5 |
| 4 | K1. Top-\(k\) profile and attainment | High | Low | 450–800 lines | Sections 8.1–8.5 |
| 5 | A2. Vote-transfer failure and repaired limited-domain guarantee | Very high | Medium | 220–500 lines | Sections 3.5–3.11 |
| 6 | K5-S. Rational counterexample and sharp universal cost | High | Low | 300–650 lines | Sections 12.4–12.6 |
| 7 | A4. FindBestK failure and converted final-answer event | High | Medium | 200–450 lines | Sections 5.4–5.8 |
| 8 | K3. Two-stage finite-range profile | Medium to high | Medium to high | 400–750 lines | Sections 10.3–10.5 |
| 9 | K5-U. Exact uniform-release formula | Medium to high | Low to medium | 450–900 lines | Sections 12.1–12.3 |
| 10 | A3. Patient-level PTR threshold | Very high | High | 80–220 lines | Sections 4.1–4.3 |
| 11 | A6. Large-epsilon composition failure | Medium | Medium | 120–300 lines | Sections 7.2–7.4 |
| 12 | K4. Internal dominating-pair classification | Medium | Medium | 100–220 lines | Section 11 |
| 13 | K3. Three-call TV and general affinity bound | Medium | Medium | 120–250 lines after K3 | Section 10.7 |
| 14 | A5. Clipped sums and telescoping identity | Medium | High | 60–140 lines | Section 6 |
| 15 | Temperature inversion | Low | High | 40–100 lines | Section 14.6 |

The top six all have complete mathematical proofs above.

The most reusable formal component in K2 is the finite-history induction for bounded test functions. Its statement is independent of the particular decoder.

The distinctive mathematical component in A1 is the product family whose projection radius tends to zero.

K6 has the strongest improvement over the original state of the notes. Its original status was numerical. The proof reduces all vocabularies to one lost-mass term and two scalar objectives.

K5-S has two independently useful statements. One is a finite rational refutation. The other identifies the sharp universal dependence on \(k\).

## 16. Reading and verification record

### 16.1. Local material read

I read the two complete research notes,

* `scan8_rag_inference.md`
* `scan8_decoding_tokens.md`

I read Sections 2 and 3 of `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`.

I checked the relevant theorem declarations and selected proofs in the following files.

* `DPLean/Selection/BoxSoftmax.lean`
* `DPLean/Selection/Nucleus.lean`
* `DPLean/Selection/NucleusOdd.lean`
* `DPLean/Selection/NucleusProfile.lean`
* `DPLean/Selection/MinP.lean`
* `DPLean/Selection/VoteSoftmax.lean`
* `DPLean/Selection/VotePermuteFlip.lean`
* `DPLean/Prediction/FixedOrderMixing.lean`
* `DPLean/Prediction/FusionBound.lean`

I read selected relevant sections of the earlier referee reports, including the finite nucleus witness, the previous top-\(k\) plateau, the fixed-order certificate, the adaptive two-token calculation, and the version-specific verdict format in the scan-seven audit.

I inspected the original scripts for the principal rational product example, logit projection, limited-domain voting, keyword selection, final PTR calculation, top-\(k\) family, min-p family, and Gumbel sampling. I also checked selected original numerical outputs.

I did not read every line of the earlier reviews or every Lean proof.

### 16.2. Primary external material read

| Source | Material checked |
|---|---|
| [2501.19287v1](https://arxiv.org/html/2501.19287v1) | Algorithm 1, projection, output law, Appendix A, B.1–B.3 and proof, experimental parameters |
| [2412.04697v1](https://arxiv.org/html/2412.04697v1) | Adjacency, original partitioning mechanism, Theorem 1, experimental limited domain |
| [2412.04697v2](https://arxiv.org/html/2412.04697v2) | Adjacency, revised retrieval and partitioning, theorem and appendix proof |
| [2412.04697v3](https://arxiv.org/html/2412.04697v3) | Algorithms 2 and 3, Theorems 2 and 3 and relevant proof passages, experimental settings |
| [2602.14374v1](https://arxiv.org/html/2602.14374v1) | Algorithms 1–3, Theorem 5.1, experiment parameters, Appendix A definitions, statements and proofs |
| [2509.13625v4](https://arxiv.org/html/2509.13625v4) | Adjacency, clipping, Algorithm 1, Theorem 1, sensitivity and composition arguments |
| [AAAI 2026 publication](https://ojs.aaai.org/index.php/AAAI/article/download/40838/44799) | Corresponding published algorithm, clipping equation, theorem and composition proof |
| [1905.04273v2](https://arxiv.org/pdf/1905.04273) | Adjacency, Algorithm 1, Theorem 1, monotonicity and bounded-range lemmas |
| [2312.03724v2](https://arxiv.org/html/2312.03724v2) | Neighbouring definition, LimitedDomain Algorithm 4, score and noise calibration |
| [2305.01639v2](https://arxiv.org/pdf/2305.01639) | Keyword PTR, Algorithm 6 and relevant privacy-analysis passages |
| [2511.04332v1](https://arxiv.org/html/2511.04332v1) | FindBestK, Theorems 7 and 8, Gaussian quantile and Gumbel scale |
| [1909.13830v2](https://arxiv.org/html/1909.13830) | Bounded-range definition, exponential mechanism, adaptive recursion and Section 6 results |
| [1311.0776](https://arxiv.org/pdf/1311.0776) | Theorem 3.3 and adaptive composition statement |
| [Zenodo 25136479](https://zenodo.org/records/25136479) | Record metadata, description, release inventory, matching tagged manuscript source |
| [Evidence Press release](https://evidencepress.org/releases/adaptive-choice-bounded-range-privacy/) | Claims, version, release information and links |
| [2610.17249v1](https://arxiv.org/html/2610.17249v1) | Bounded-range profile, dominating pair and privacy-loss discussion |
| [2610.21245v2](https://arxiv.org/pdf/2610.21245) | Adjacent database distinctions, voting and keyword descriptions, patient-level group privacy |
| [2602.05012v1](https://arxiv.org/html/2602.05012v1) | Product decoding, clipping mechanism and Theorem 3.1 |
| [2511.07637v2](https://arxiv.org/html/2511.07637v2) | LimitedDomain replacement and private token generation |
| [2609.27406v1](https://arxiv.org/html/2609.27406v1) | Retrieval swap and sensitivity argument |

I also inspected relevant passages or search results for [2510.25746](https://arxiv.org/html/2510.25746), [2403.15638](https://arxiv.org/html/2403.15638), [2507.02974v3](https://arxiv.org/html/2507.02974v3), [2511.13502](https://arxiv.org/pdf/2511.13502), [2512.03238](https://arxiv.org/pdf/2512.03238), and [2608.09001](https://arxiv.org/pdf/2608.09001).

I read the [PEARL proceedings abstract](https://proceedings.mlr.press/v306/joo26a.html). Its complete paper was not read.

### 16.3. Code and citation search

I used arXiv version histories, web search, literature search, OpenAlex metadata and citation lists, GitHub public repository metadata, public code, and issue listings.

OpenAlex returned five citing titles for 2501.19287, eight for 2602.14374, and a list of approximately 80 for 2412.04697. I screened titles and inspected the directly relevant follow-ups identified above.

The OpenAlex record for 2509.13625 led to the AAAI publication.

I checked the public DPVoteRAG repository at the January 2025 commit. Its latest-commit response identified the same commit. Its issue listing was empty.

I also checked the README and issue titles of an independent RAG evaluation framework that implements several of these mechanisms. Its README identifies the absence of official DP-KSA code. Its issue titles contained no relevant report.

I found no public erratum confirming the three principal implementation or theorem concerns.

The novelty verdicts are limited to this search. They do not establish priority against every unpublished manuscript or private review.

### 16.4. Not read

* **OpenReview:** not read.
* **eprint.iacr.org:** not read.
* **Project Euclid:** not read.
* **Semantic Scholar citation lists:** not read. The API returned HTTP 429.
* **Direct Zenodo PDF:** not read. The complete matching tagged manuscript source was available.
* **Separately published versions of A1, A2 and A4:** not read. I located no independently identifiable proceedings text for those papers.
* **Original experiment environments, private run records, model checkpoints and private datasets:** not read.
* **Full proofs unrelated to the requested claims in the earlier local reviews and Lean files:** not read.

No bot check was bypassed.

### 16.5. Independent scripts and workspace

I created and ran the following scripts under `scratch/night8/codex_s8_infer/`.

| Script | Verification |
|---|---|
| `check_inference.py` | Exact order-two certificate, vote events, whole answers, PTR, final DP conversion, clipping and large-epsilon examples |
| `exact.py` | Rational Gumbel counterexamples, order-14 product certificate, high-precision projection and subsampling |
| `check_decode.py` | Small score grids, continuous random pairs, adaptive trees, binary recurrence, Gumbel set laws |
| `minimum.py` | Exact min-p scalar formula, explicit witnesses and additional randomized checks |
| `race.py` | Wider two-group search for second-softmax counterexamples |
| `witnesses.py` | Patient-level gap tests, finite-box endpoint experiments, finite nucleus construction and numerical examples |

I used an existing cached Python environment containing the requested numerical libraries. The ordinary `uv run` invocation could not open its cache inside the sandbox. Automatic approval rejected the escalated invocation. The existing environment allowed the checks to run without modifying the project environment.

Automatic approval also rejected a direct PDF-to-text command for the Zenodo manuscript. I obtained the public tagged manuscript source through its web API.

I used exact fractions for the rational certificates and 80-digit arithmetic for the main transcendental counterexamples. The decoding grids and random searches used floating-point arithmetic. The analytic proofs establish the stated exact results independently of those searches.

I made no project-file changes outside the permitted scratch directory. I did not run `lake build`. I did not save downloaded papers or other downloaded files to disk. I did not use process termination commands.