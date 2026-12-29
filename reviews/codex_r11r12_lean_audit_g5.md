# codex review (audit of rounds 11 and 12, part g5: theorems V2 of round 11 and M3, M4 of round 12), 29 December 2026

> Note for this repository: this is the original text of the review. The reviewer's own check files (the paths that start with `work/`), the files in `scratch/` and other working files are not in this repository. After the review, an independent instance of another model (Claude Opus 5.6) checked each finding again, and the text of the Lean files and of the documents was corrected; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files and documents at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. This audit had eight parts. The sixth part (theorems I1, I2, I3 of round 12) did not finish, so it has no report.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Severity | Finding |
|---|---|---|---|
| V2. One-token sampling law | OK |  | The definitions implement the stated acceptance and replacement rules. |
| V2. View A and the bit alone | OK |  | Both maxima are attained, with the stated vocabulary condition. |
| V2. View B | OK |  | The two branches, crossing point and maximum agree with the Lean statements. |
| V2. Text-only privacy for multiple tokens | PROBLEM | serious | A later token can reveal an earlier hidden acceptance bit under the permitted adaptive choices. |
| V2. Steps without drafts | PROBLEM | moderate | The maximum allows every step to use a draft. The prose also suggests equality for prescribed plain steps. |
| V2. Adjacency and vocabulary conditions | PROBLEM | moderate | Several sentences omit support conditions or confuse sufficient vocabulary sizes with necessary ones. |
| V2. Repair | OK |  | The exact parameter for A and sufficient parameter for B match the statements. |
| V2. Repair and alternative-rule prose | PROBLEM | minor | Some strict comparisons and parameter ranges need qualifications. |
| V2. Open questions | PROBLEM | moderate | Several questions have answers from the later files or short mathematical arguments. |
| M3. Five-point laws and domination | OK |  | The pair is normalized. Domination includes all nonnegative weights. |
| M3. Adaptive composition and exact range | OK |  | The account is an upper bound for every real ε. The claimed maximum is attained in the stated range. |
| M3. Interpretation of the five points | PROBLEM | moderate | The illustrative records can be mistaken for actual outputs of the decoder. |
| M3. Numerical gap of 0.026 | PROBLEM | minor | Independently reproducible on a specified grid. The original grid and strategy are missing. |
| M4. Two-level inequality and mixture | OK |  | The quantifiers and the direction of the inequalities are correct. |
| M4. Absence of a common pair | PROBLEM | moderate | The introductory prose omits `ε₀ > 0` and the distinction between the universal curve and smaller vocabularies. |
| M4. Two-token maximum | OK |  | Both upper and lower statements use the intended adaptive class. |
| M4. Negative levels and remaining cases | PROBLEM | moderate | The docstring contradicts several theorems in its own file. Some open ranges are too broad. |
| Published guarantees | OK |  | None of these three modules tests or refutes a printed privacy guarantee. |
| Prior-art wording | PROBLEM | moderate | Earlier results give the five-point construction and several other ingredients directly. |
| Numerical tables | OK |  | Every displayed numerical table agrees with independent calculations. |
| Numerical labels and file metadata | PROBLEM | minor | Two numerical examples need clearer labels. The V2 file length is incorrect. |

## 1. Files and mathematical conventions

I use these abbreviations for the files.

| Abbreviation | File |
|---|---|
| V | `DPLean/Prediction/SpeculativeDecoding.lean` |
| A | `DPLean/Prediction/SpeculativeAccount.lean` |
| B | `DPLean/Prediction/SpeculativeTwoPairs.lean` |
| D | `docs/数据处理、误差反馈、模型合并与推测解码.md` |
| E | `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md` |

I use the following notation throughout.

\[
\begin{aligned}
E_0&=e^{\varepsilon_0},&
t&=\frac{E_0-1}{E_0+1},&
r&=\sqrt{1-1/E_0},\\
V&=\frac{2t}{1+r},&
s&=\frac{E_0(1+2r)}{(1+r)^2},&
\varepsilon_*&=\log s,\\
m&=\frac1{E_0(E_0+1)},&
W(u)&=t+\frac{1-u/E_0}{E_0+1}.
\end{aligned}
\]

Here \(u=e^\varepsilon\). In the Chinese documents the argument of \(W\) is ε. In B the argument is \(u\). These conventions give the same function after substitution.

For ordered probability laws \(P,Q\), write

\[
H_u(P,Q)=\sum_i(P_i-uQ_i)_+.
\]

The definition is in `DPLean/Selection/BoxNoDominatingPair.lean`, line 101.

On a finite set this equals the maximum of \(P(S)-uQ(S)\) over all events \(S\). This explains why the single-token theorems use `finHockeyStick` and the adaptive theorems use sets of event values.

`DPLean/Selection/AdaptiveTruncation.lean`, lines 102–109, 131 and 353–355, supplies the other important definitions.

* `IsFinLaw` requires nonnegative entries summing to one.
* `transcriptLaw` multiplies conditional probabilities along a history.
* `adaptiveValues` quantifies over two complete systems of conditional laws and a transcript event.
* Every history must have a permitted pair of conditional laws. This includes histories of probability zero.

The conditional laws need no consistency with a trained neural network. The maxima are over mathematical models satisfying the stated conditions.

I found no contradictory hypotheses in any of the principal extremum statements.

## 2. V2

### 2.1 Sampling and observers

**V lines 184–222, 278–372. D lines 513–520.**

The sampling definitions are faithful.

For a target \(p\) and draft \(q\), the accepted mass at \(x\) is

\[
\min(p_x,q_x).
\]

The rejected mass at draft \(x\) and replacement \(y\) is

\[
\frac{(q_x-p_x)_+(p_y-q_y)_+}{Z},
\qquad Z=\sum_y(p_y-q_y)_+.
\]

The branch `Sum.inl x` records acceptance. The branch `Sum.inr (x,y)` records the rejected draft and the replacement.

`hideDraft` retains the final token and the bit. `outToken` retains the final token. Neither map introduces additional randomness.

The two zero-denominator cases are harmless in these definitions.

* At \(q_x=0\), the draft \(x\) is never drawn.
* At \(Z=0\), rejection has zero probability.

`replaceLaw` at \(Z=0\) is the zero function under Lean's real division. It need not constitute a probability law on that unused branch. `isFinLaw_draftView` establishes the required normalization of the complete experiment.

`tokenLaw_eq` at line 350 proves the exact output marginal.

### 2.2 Adjacency needs a more precise definition

**V lines 17–18, 39–41, 928–930. A lines 8–18. B lines 8–11. D lines 31, 513. E lines 818–820.**

`RatioAdj` is

\[
\forall x,\quad p_x\le E_0p'_x
\quad\land\quad p'_x\le E_0p_x.
\]

Shared zeros are allowed. Literal statements about every probability ratio being in a closed interval are undefined at shared zeros.

This matters for the four-symbol construction at V lines 1435–1453. Both target laws assign zero mass to one symbol.

The code contains no record-level adjacency relation. It assumes a condition on output laws which could follow from several different data-level relations.

**Replacement for the adjacency sentences in V, A, B and D line 513**

> For each fixed history and each token \(x\), the target laws satisfy \(p(x)\le e^{\varepsilon_0}p'(x)\) and \(p'(x)\le e^{\varepsilon_0}p(x)\), with \(\varepsilon_0\ge0\). Shared zeros are allowed. The draft law is the same on both data sets at that history.

**Replacement for E line 820, first sentence**

> At every fixed observable history, the two target laws satisfy both pointwise inequalities of pure \(\varepsilon_0\)-DP, including at histories of probability zero.

### 2.3 View A

**V lines 936–970, 1392–1433, 1547–1589, 1769–1775 and 1943–1948. D lines 524 and 541.**

The main statements are correct.

| Theorem | Exact scope |
|---|---|
| `bitView_le_gap` | Any three probability laws and ε ≥ 0. No ratio assumption is needed for this intermediate bound. |
| `bitView_eq_gap` | Equality with the total variation distance when \(q=p'\). |
| `isGreatest_bitView` | All admissible ordered triples on a fixed finite vocabulary of size at least two. |
| `isGreatest_acceptBit` | The same class, projected onto the Boolean bit. |
| `exists_bitView_eq_pos` | A single pair of positive laws attains the value for every ε ≥ 0. |
| `isGreatest_bitView_adaptive` | All histories of token-and-bit observations, every natural \(T\), every ε ≥ 0. |

The maximum is \(t\). The adaptive maximum is \(1-(1-t)^T\).

The construction uses target masses \(E_0/(E_0+1)\) and \(1/(E_0+1)\), with the probabilities interchanged on the other data set. The public draft equals the second target law.

The rejection event has probability \(t\) on one data set and zero on the other. Thus increasing ε cannot remove this contribution.

The claim about the bit alone is a worst-case equality. For a particular triple, the bit can convey strictly less information than the token and bit together.

**Replacement for D line 31, first conclusion**

> For a vocabulary of at least two tokens, the largest one-token \(\delta(\varepsilon)\) over all admissible laws is \(\tanh(\varepsilon_0/2)\) for every \(\varepsilon\ge0\), both for the accept bit alone and for the final token together with that bit.

The vocabulary condition matters. With one token, the value is zero.

### 2.4 Serious problem with text-only composition

**V lines 26–29, 40–42. D lines 539 and 549.**

The assertion about \(T\varepsilon_0\) for the text alone needs an additional hypothesis.

The file's adaptive class permits a later target law to depend on a previous acceptance bit. Hiding the bits from the final observer does not remove that dependence.

Here is a two-token counterexample.

Set \(\varepsilon_0=\log 2\). Use two symbols numbered 0 and 1.

The first target laws and common draft law are

\[
p=(2/3,1/3),\qquad
p'=q=(1/3,2/3).
\]

At the second step use exactly the same target law on both data sets at each fixed complete history.

* After acceptance, use the point mass at 0.
* After rejection, use the point mass at 1.

Keep the second draft public.

Every conditional target pair satisfies `RatioAdj`. The first pair saturates the ratio bound. The second pairs are identical.

The text-only event that the second token is 1 has probabilities

\[
\Pr_p(Y_2=1)=1/3,\qquad
\Pr_{p'}(Y_2=1)=0.
\]

Consequently, the released text has no finite pure privacy parameter.

The numerical program reproduced these two probabilities. The example uses constructed laws and an intentionally history-dependent target. It makes no claim about an ordinary trained language model.

The usual autoregressive guarantee remains valid when the next target law depends only on the released text prefix and the private data, with the ratio bound at every such prefix.

**Replacement for V lines 26–27 and D line 549**

> For one token, the released text has law \(p\). For \(T\) tokens, basic composition gives pure \(T\varepsilon_0\)-DP when the conditional target laws satisfy the ratio bound given each released text prefix. The adaptive model in this file also permits dependence on hidden acceptance decisions, which requires separate analysis for a text-only release.

**Replacement for D lines 43, 609 and 612 where they describe the practical implication of V2**

> An observable acceptance decision must be included in the privacy analysis. Hiding it preserves the usual text-only composition argument when later target laws depend on the released text prefix and satisfy the conditional privacy bound there.

### 2.5 View B

**V lines 975, 1133–1177, 1435–1539, 1602–1632, 1695–1742 and 1811–1813. D lines 525–527.**

The stated maximum is correct.

| Theorem | Exact scope |
|---|---|
| `draftView_le_draftCost` | Every finite vocabulary, ε ≥ ε₀ ≥ 0. |
| `draftView_le_max` | Every finite vocabulary, 0 ≤ ε ≤ ε₀. |
| `isGreatest_draftView` | At least four symbols, ε ≥ ε₀ ≥ 0. |
| `isGreatest_draftView_all` | At least four symbols, ε ≥ 0 and ε₀ ≥ 0. |
| `isGreatest_draftView_zero` | At least three symbols and ε = 0. |
| `isLUB_draftView_pos` | At least four symbols, all three laws strictly positive, ε ≥ ε₀ ≥ 0. |

All the `IsGreatest` sets quantify over genuine probability laws, a common draft law and the symmetric ratio condition.

The two constructions in V lines 132–135 agree with the code. I independently calculated their output distributions. The four-symbol construction has \(H_1=H_{E_0}=V\). The three-symbol construction has \(H_1=r^2\) and \(H_{E_0}=t\).

`draftCost_le_iff` at lines 1722–1724 is a genuine equivalence. It states

\[
V\le W(e^\varepsilon)
\iff
e^{\varepsilon-\varepsilon_0}
\le \frac{1+2r}{(1+r)^2}.
\]

Equality is included. The formula holds for real ε under \(\varepsilon_0\ge0\).

The asymptotic statement at line 1895 is a right-hand limit. This is the relevant limit for a privacy parameter.

#### Vocabulary wording

**V lines 60–61. B lines 13–14.**

Four symbols are sufficient for the whole curve. Three suffice throughout the region where the \(W\) branch is largest. This follows already from `exists_draftView_ge_three` and the upper bound.

**Replacement for V lines 60–61**

> Two symbols suffice for the stated exact View A values and the exact View A repair parameter. Four symbols suffice for the whole View B curve. Three suffice whenever \(0\le\varepsilon\le\varepsilon_*\). The upper bounds hold on every finite vocabulary.

**Replacement for B lines 13–14**

> For vocabularies of at least four symbols, the largest one-token value at each \(u\ge1\) is \(\max(V,W(u))\). Two constructions attain its respective branches.

#### Proof description

**V lines 117–130 and 977. B lines 46–49.**

The proof summaries divide by \(Z\) or \(Z'\) without first excluding zero. The Lean proofs handle those cases separately.

V line 977 also says that all numbers become rational. The relevant identities are rational functions of \(r\). Their values need not be rational numbers.

**Replacement for the start of V lines 117–118 and 123–125**

> First handle \(Z=0\) and \(Z'=0\) directly. For the remaining cases assume \(Z,Z'>0\) and use the following quantities.

**Replacement for V line 977**

> The quantities \(E_0,t,V\) can be expressed as rational functions of \(r=\sqrt{1-e^{-\varepsilon_0}}\).

**Replacement for B lines 46–47**

> For \(Z>0\), \(l\ge0\) and \(lZ'\le uZ\), the rejected contribution is at most \(a+b(l)(1-a/Z)\). The case \(Z=0\) is handled separately.

The condition \(l\ge0\) appears explicitly in `rejectPart_le`, lines 515–517.

### 2.6 Adaptive View B and plain steps

**V lines 45–46, 86–87 and 1950–1984. D line 542.**

`isGreatest_draftView_adaptive` has the advertised event class and maximum.

`isGreatest_draftView_adaptive_plain` uses

\[
\texttt{draftPairs}\ \cup\ \texttt{plainPairs}.
\]

A plain token is encoded as an accepted token. An admissible choice may use a tested token or a plain token after each history.

There is no requirement to use any plain token. The lower bound at line 1973 explicitly takes the draft construction using `Or.inl`.

A simple counterexample to the stronger reading uses \(T=1\) and a mandatory plain step. Its worst-case divergence is zero for \(\varepsilon\ge\varepsilon_0\). The claimed unrestricted maximum \(V\) is positive for \(\varepsilon_0>0\).

For a fixed schedule with exactly \(k\) tested steps, the corresponding large-ε value is \(1-(1-V)^k\). This follows by composing the plain and tested bounds and repeating the singular-event construction at the tested positions.

**Replacement for V line 87, V lines 1963–1964 and D line 542, second sentence**

> When each step may freely be either a tested draft or a plain target draw, the maximum over all choices remains \(1-(1-V)^T\) for \(\varepsilon\ge T\varepsilon_0\). The maximizing construction tests a draft at every step.

### 2.7 Private draft

**V lines 48–50 and 1590–1598. D lines 548, 612 and 683. E lines 818, 911 and 998.**

The counterexample `private_draft_reveals` is genuine. It uses a common target concentrated on one symbol. The drafts on the two data sets are concentrated on different symbols. Acceptance is certain on one data set and impossible on the other.

The theorem establishes the possibility of complete disclosure in a binary experiment.

The prohibition against reading any private prompt is stronger than the mathematical hypothesis. The relevant condition concerns the conditional draft distribution. A program may read a private input and still induce identical draft laws.

Also, `tokenLaw_eq` holds for each draft law separately. The one-token marginal identity survives a change of draft law.

**Replacement for the private-draft sentences at these locations**

> The bounds for the observable acceptance decision and rejected draft assume the same conditional draft law on both data sets. A draft model that uses private information can violate this condition. In that case the accept bit can distinguish two data sets perfectly even when their target laws are identical. The one-token output marginal remains the target law.

### 2.8 The repair

**V lines 1988–2155 and 2214–2317. D lines 551–558.**

The repair definitions and the principal statements match.

The repaired acceptance mass is \(\beta\min(p,q)\). The denominator of the repaired rejection law is at least \(1-\beta>0\).

`repair_tokenLaw_eq` proves the target marginal.

`isLeast_repairCost` quantifies over every real \(\kappa\) satisfying the pointwise likelihood inequality for every admissible triple and outcome. It proves the least such parameter. The set includes the claimed parameter by `repairBitView_le`. Its optimality proof supplies an actual lower-bound construction.

The exact View A parameter is

\[
\log\frac{E_0-\beta}{1-\beta}.
\]

`repairDraftView_le` proves the sufficient View B likelihood factor

\[
\frac{(E_0-\beta)^3}{E_0^2(1-\beta)^3}.
\]

Its statement contains the factor directly. Taking the logarithm gives the advertised pure parameter.

The alternative rule is implemented with the appropriate normalized residual. `dampedDraftView_not_pure` supplies a zero-versus-positive atom. It requires at least two symbols.

#### Prose qualifications

**V lines 96–98, 151. D lines 555–556.**

A smaller β need not strictly reduce acceptance. If the target and draft have disjoint supports, acceptance is always zero.

At \(\varepsilon_0=0\), the stated privacy parameters are zero for every permitted β.

The alternative rule has a pure parameter on a singleton vocabulary.

**Replacement for V line 151 and D line 555**

> Decreasing \(\beta\) weakly decreases the stated privacy bounds and the acceptance probability. The privacy bounds decrease strictly when \(\varepsilon_0>0\), and acceptance decreases strictly when the target and draft have positive overlap.

**Replacement for V lines 96–98 and D line 556**

> For a vocabulary of at least two symbols, \(\varepsilon_0>0\) and \(0<\beta<1\), the alternative rule has no finite uniform pure parameter for View B. For View A it satisfies the same sufficient pure bound as the repair and accepts at least as often.

**V lines 2104 and 2150–2151.**

The likelihood ratio at a common zero is undefined.

**Replacement**

> For every outcome, its probability under the first law is at most the stated factor times its probability under the second law.

## 3. M3

### 3.1 Five-point pair

**A lines 22–26, 114–126, 181–242 and 290–303. E lines 822–841.**

The stated pair is correct.

\[
P_*=(V,sm,(E_0-1)m,m,0),
\qquad
Q_*=(0,m,(E_0-1)m,sm,V).
\]

Its total mass is \(V+m(s+E_0)=1\).

For \(u\ge1\), its divergence is

\[
H_u(P_*,Q_*)=V+m(s-u)_+.
\]

This is exactly \(\max(V,W(u))\).

`star_dominates` quantifies over every pair belonging to `draftPairs Ω ε₀`. It covers every \(x,y\ge0\), including unequal weights in either direction and zero weights.

The weighted claim is stronger than a claim restricted to ε ≥ 0. This is necessary for the composition proof.

The symmetry argument at A lines 293–303 is valid because the target relation is symmetric and the five-point laws are reversals of one another.

### 3.2 Composition and extremum

**A lines 326–333, 370–385 and 425–466. E lines 837–843.**

`transcript_dominated` assumes entrywise nonnegative vectors and domination at every pair of nonnegative weights. It does not need normalization for this algebraic inequality.

The application to the star pair supplies normalized laws and the one-step domination theorem.

`starAccount_mem_upperBounds` states exactly the advertised inclusion in the upper bounds of `adaptiveValues`. It works for every natural \(T\) and every real ε.

`starAccount_eq` computes the account when \(e^\varepsilon\ge s^T\). It does not itself establish the decoder's lower bound.

`exists_draftView_adaptive_ge` provides that lower bound on vocabularies of size at least four, at every real ε.

`isGreatest_adaptive_of_starLevel` and `isGreatest_adaptive_of_log` combine these results. Both use the same `draftPairs` as V2.

The result at \(T=0\) is consistent. The empty transcript has divergence zero at ε ≥ 0.

The lower bound is meaningful because a fixed admissible pair has a \(Q\)-null event of \(P\)-mass \(V\). Repeating that event gives the probability \(1-(1-V)^T\).

### 3.3 The five points are artificial outcomes

**E lines 824–833 and 866.**

The table labels the laws by two medical records. It then describes observing point 1.

The five points belong to the dominating experiment. M4 shows that, when \(\varepsilon_0>0\), no single admissible decoder pair realizes the whole curve.

The table can therefore be mistaken for the complete output law of a real decoder.

Also, a fixed dominating pair is a convenient accounting method. The claim that accounting requires such a pair is too strong.

**Replacement for E line 824**

> A convenient accounting method uses one fixed pair of distributions that dominates every permitted conditional experiment at every level. Its independent products then give bounds for adaptive transcripts.

**Replacement for E lines 828–833, explanatory sentence**

> The five points are artificial outcomes of the accounting experiment. Point 1 has probability \(V\) under \(P_*\) and zero under \(Q_*\). For \(\varepsilon_0=1\), its probability under \(P_*\) is approximately 0.515. An actual four-symbol decoder realizes the same singular mass through a union of rejected outcomes.

**Replacement for E line 866, first three sentences**

> The five-point pair consists of genuine probability distributions. For \(\varepsilon_0>0\), no single admissible decoder pair has its whole hockey-stick curve.

### 3.4 Meaning of the lower bound

**A lines 51–53. E lines 34, 841–843 and 919.**

The lower bound concerns a guarantee uniform over the class. Some individual models can have zero privacy loss.

For example, take \(p=p'\) after every history.

The statement about approaching one also requires a fixed positive \(\varepsilon_0\) and the vocabulary condition for the exact lower bound.

**Replacement for E line 34, last clause, and lines 843 and 919**

> With at least four symbols and fixed \(\varepsilon_0>0\), every guarantee uniform over the permitted class needs \(\delta\ge1-(1-V)^T\), regardless of ε. This lower bound tends to one as \(T\) increases. Particular model pairs can have smaller privacy loss.

### 3.5 The assertion about all results having the same assumption

**A line 30.**

The sentence is literally inaccurate. `starMass_pos`, `starQ_eq_rev` and `transcript_dominated` do not assume \(\varepsilon_0\ge0\).

**Replacement**

> The decoder-accounting results assume \(\varepsilon_0\ge0\). The strict comparison `starLevel_lt_exp` assumes \(\varepsilon_0>0\).

## 4. M4

### 4.1 The two-level tradeoff

**B lines 620–645, 779–796 and 848–913. E lines 870–875.**

The key inequality is exactly

\[
H_1+(r^2+2r)H_{E_0}\le 2t(1+r).
\]

The equivalent tradeoff is

\[
(r^2+2r)(H_{E_0}-t)\le r^2-H_1.
\]

The two equality statements concern actual triples of finite probability laws. Both include the ratio assumption. The two examples attain the quoted values.

The mixture statement has the important quantifier order

\[
\forall(P,Q)\quad
\exists\theta\in[0,1]\quad
\forall u\ge1.
\]

The same θ controls every level for that pair. This is exactly what the later two-token argument needs.

`level_exp_le_tanh` and `curve_le_of_level_one` include the additional equality assumption \(H_1=r^2\). That assumption is attainable whenever the vocabulary has at least three symbols.

For positive \(\varepsilon_0\), this assumption cannot hold on a vocabulary of one or two symbols. Thus the implication is vacuous for those particular vocabulary sizes. The general result has meaningful instances.

### 4.2 No common pair

**B lines 967–975 and 1011–1016. E lines 35, 866, 868 and 874.**

The formal statement is correct. It requires

\[
\varepsilon_0>0,\qquad e^\varepsilon>s.
\]

The inequality is strict at the second level. Equality at the crossing is possible.

The introductory prose needs two qualifications.

First, if \(\varepsilon_0=0\), every admissible pair has identical laws and attains the zero curve.

Second, `not_exists_common_pair` compares a pair with the universal function `tokenCurve`. The theorem continues to make sense on a vocabulary too small to attain the universal maximum.

A two-symbol vocabulary actually has a single pair attaining its own maximum at every nonnegative ε.

The assertion that an optimal choice must use one of the two displayed constructions also goes beyond the code. There is no classification of all optimizers.

**Replacement for E lines 35 and 866–868**

> For \(\varepsilon_0>0\), no admissible pair attains both the universal value \(1-e^{-\varepsilon_0}\) at \(\varepsilon=0\) and the universal value \(V\) at any \(\varepsilon>\varepsilon_*\). On vocabularies of at least four symbols these are the respective maxima. The two displayed constructions attain different parts of the curve.

### 4.3 Exact two-token value

**B lines 932–944, 1005–1009, 1047–1073, 1109–1150 and 1191–1366. E lines 885–892.**

`crossLevel` and `starLevel` have identical defining expressions.

The one-token function is

\[
G(u)=V+m\left((s-u)_+
 +(E_0-1)(1-u)_+
 +(1-su)_+\right).
\]

It equals the five-point divergence for every \(u\ge0\).

`isGreatest_tokenCurve` uses the same one-token class as V2. It handles \(u\ge1\) with at least four symbols.

`token_step` gives the upper bound for every \(u\ge0\).

`exists_attain` gives an admissible pair and event attaining \(G(u)\) for every \(u>0\), with at least four symbols.

The two-token upper bound applies to every finite vocabulary when \(e^\varepsilon\ge s\).

The exact maximum for at least four symbols is

\[
\max\left\{
1-(1-V)^2,\quad
t+\frac{G(e^{\varepsilon-\varepsilon_0})+V}{E_0+1}
\right\}.
\]

`exists_two_tokens_ge` provides the same expression as a lower bound for every real ε.

The second pair may depend on the whole first outcome. In particular it may depend on the rejected draft and on the acceptance decision.

This dependence is real mathematical content. Restricting the choice to the first released text token can give a different optimization problem.

The docstring's explanation of the threshold is faithful. At B lines 1138–1140, the mixture theorem is applied at \(u/s,u,su\). All three must be at least one.

### 4.4 Negative levels

**B lines 58–60.**

The claim that levels below one are absent from the file is false.

`tokenCurve_swap` handles every positive \(u\). `token_step` handles every nonnegative \(u\). `exists_attain` handles every positive \(u\). The two-token lower bound handles all real ε.

The exact two-token theorem has the stated restricted range.

**Replacement**

> The file treats the one-token curve below level one and proves a two-token lower bound for every real ε. Its exact two-token theorem assumes \(\varepsilon\ge\varepsilon_*\). By symmetry, the worst-case value at \(-\varepsilon\) equals \(1-e^{-\varepsilon}+e^{-\varepsilon}\) times the value at \(\varepsilon\), with the multiplication applying only to the last term.

For complete clarity, the last formula is

\[
D_T(-\varepsilon)=1-e^{-\varepsilon}
 +e^{-\varepsilon}D_T(\varepsilon).
\]

The adaptive symmetry identity itself is not a theorem in these three files.

### 4.5 Claims about the size of the accounting loss

**E lines 862, 866 and 903.**

Absence of a common pair alone does not prove a strict composition gap. The exact two-token theorem and numerical evaluation give actual examples.

At \(\varepsilon_0=\varepsilon=1\), the absolute gap is approximately 0.0141892.

A judgment that this is a small loss depends on the use of the guarantee. No uniform small-error theorem is present.

**Replacement for the heading at E line 862**

> Theorem M4. The five-point account can be conservative, and the exact two-token value is known for \(\varepsilon\ge\varepsilon_*\).

**Replacement for E line 903**

> For \(\varepsilon_0=\varepsilon=1\), numerical evaluation gives a maximum of approximately 0.7706 and an M3 upper bound of approximately 0.7848. The absolute difference is approximately 0.0142. The theorem establishes the exact formula for the maximum. No uniform bound on the accounting error is proved here.

## 5. Open questions and additional mathematical checks

The arguments in this section are my own. They are outside the supplied Lean proofs.

### 5.1 The three-symbol formula can be proved directly

**V lines 147–149. D lines 566 and 650. E lines 858 and 962.**

The formula labelled numerical in V2 is correct for three symbols.

Let \(R,R'\) be the rejected-outcome matrices. Their row marginals are \(A=(q-p)_+\) and \(A'=(q-p')_+\). Their column marginals are \(B=(p-q)_+\) and \(B'=(p'-q)_+\).

For each target law the positive row indices and positive column indices are disjoint. With three symbols, the rejection matrix therefore has at most one positive row or at most one positive column.

It follows that

\[
\sum_{ij}(R_{ij}-R'_{ij})_+
\le
\max\left\{\sum_i(A_i-A'_i)_+,
           \sum_j(B_j-B'_j)_+\right\}.
\]

For example, suppose \(R\) has only row \(i\) and \(R'\) has only column \(j\). Their only possible overlap is the cell \((i,j)\).

If \(R_{ij}\ge R'_{ij}\), the positive difference equals the positive difference of row \(i\). Otherwise it equals the mass of \(R\) outside column \(j\). The other configurations follow by exchanging rows and columns.

Each marginal difference is at most \(\operatorname{TV}(p,p')\le t\). At level \(E_0\), accepted outcomes contribute zero. Hence \(H_{E_0}\le t\).

Convexity in \(u\), together with \(H_1\le r^2\), gives \(H_u\le W(u)\) for \(1\le u\le E_0\). Monotonicity gives \(H_u\le t\) above \(E_0\).

The three-symbol example in V attains both branches.

Thus the exact value is

\[
\boxed{\max(t,W(u))}
\]

for every \(u\ge1\).

My exhaustive finite-grid checks also reproduced both endpoint maxima. The checks considered 19,656, 33,579 and 717,486 admissible triples for the three grids described in Section 7.

**Replacement for V lines 147–149 and D line 566**

> With two symbols the rejected draft is determined by the final token and the bit, so View B has value \(t\). With three symbols its one-token value is \(\max(t,W(e^\varepsilon))\). These statements have elementary arguments outside the current Lean theorems.

**Replacement for E line 858**

> For vocabularies with fewer than four symbols, M3 supplies a general upper bound. The one-token values for smaller vocabularies require separate arguments. The exact adaptive values for those vocabularies are not established in this file.

### 5.2 Strictly positive laws cannot attain the large-ε View B maximum when ε₀ is positive

**V lines 80, 1809–1813. D line 650.**

`isLUB_draftView_pos` is correctly described as a least upper bound. Attainment is left undecided.

For \(\varepsilon_0>0\) and \(\varepsilon\ge\varepsilon_0\), nonattainment follows from the equality conditions of the supplied bounds.

Here is the argument.

Suppose \(H_{E_0}=V\). Since \(V>t\), the case \(Z<Z'\) is impossible by the argument in B lines 697–706. The cases of zero rejection mass also give at most \(t\).

Thus \(Z\ge Z'>0\).

Use the quantities \(a,b=b(E_0)\) from V lines 117–119. The proof of `step_five`, especially lines 473–491, implies that equality at \(V\) requires

\[
Z>t,\qquad
a+b=(E_0-1)(1-Z).
\]

The pointwise inequalities in `step_four_a`, lines 412–431, must therefore be equalities at every symbol.

Under strictly positive \(p,p',q\), these equalities imply the following.

* On every positive row of \(A'\), \(A_i>A'_i\).
* On every positive column of \(B'\), \(B_j>E_0B'_j\).
* There is no row where \(A'_i>A_i\).

In particular \(Z>Z'\).

At any intersection of such a row and column,

\[
\min\left(\frac{A_iB_j}{Z},
          \frac{E_0A'_iB'_j}{Z'}\right)
>
\frac{A'_iE_0B'_j}{Z}.
\]

This makes the rejected-mass inequality used in V lines 1002–1065 strict. Equality at \(V\) is impossible.

Monotonicity extends the conclusion to every \(\varepsilon\ge\varepsilon_0\).

At \(\varepsilon_0=0\), the maximum zero is attained by positive laws.

**Replacement for the positive-law question at D line 650**

> For strictly positive laws and at least four symbols, Lean proves that \(V\) is the least upper bound when \(\varepsilon\ge\varepsilon_0\). For \(\varepsilon_0>0\), the equality conditions give nonattainment in this range by an argument outside Lean.

### 5.3 A sharper and optimal View B repair parameter

**V lines 150 and 2150–2210. D lines 554 and 650.**

The published sufficient bound is valid. The open question about its optimum admits a short answer for at least four symbols.

Put \(b=\beta\). The least uniform pure parameter in this range is

\[
\boxed{
\log\left[
\frac{(E_0-b)^2}{E_0(1-b)^2}
\left(1+\frac{bt}{1-b}\right)
\right].
}
\]

The first two factors estimated in V lines 2188–2192 are bounded by

\[
\frac{E_0-b}{E_0(1-b)},\qquad
\frac{E_0-b}{1-b}.
\]

For the normalizing factor, use

\[
N_p=1-b+b\,\operatorname{TV}(p,q).
\]

The triangle inequality yields

\[
\frac{N_{p'}}{N_p}
\le 1+\frac{b\,\operatorname{TV}(p,p')}{N_p}
\le 1+\frac{bt}{1-b}.
\]

This improves the third factor in the file.

For sharpness choose \(0<h<1\) and use

\[
\begin{aligned}
p&=(h,E_0h,1-h,E_0(1-h))/(E_0+1),\\
p'&=(E_0h,h,E_0(1-h),1-h)/(E_0+1),\\
q&=(E_0h,h,1-h,E_0(1-h))/(E_0+1).
\end{aligned}
\]

The rejected outcome consisting of the first draft symbol and the second replacement symbol attains both pointwise factors. Its normalizing factor tends to the improved bound as \(h\downarrow0\).

These are strictly positive distributions. The limit proves optimality of the uniform parameter.

At \(\varepsilon_0=0.1,\ \beta=0.5\), my calculation gives approximately 0.3305562 for this parameter. The file's sufficient parameter is approximately 0.3727085.

**Replacement for the repair question at D line 650**

> For View B, the current Lean theorem gives a sufficient pure parameter. For at least four symbols, a sharper optimal parameter follows from the total variation triangle inequality and a four-symbol limiting construction outside Lean. The smaller-vocabulary optima remain to be established.

### 5.4 The stated open range for three or more tokens is too broad

**V lines 142–146. D lines 31, 542 and 650. A lines 83–87. B lines 58–60. E lines 857, 859, 909–910 and 962–963.**

The older V2 document describes the entire region below \(T\varepsilon_0\) as open.

M3 resolves the region \(\varepsilon\ge T\varepsilon_*\). M4 resolves the two-token region \(\varepsilon\ge\varepsilon_*\).

There is a further elementary consequence.

Suppose M4 gives the two-token value \(1-(1-V)^2\) at some \(\varepsilon_2<2\varepsilon_*\). Compose this two-token guarantee with the remaining \(T-2\) single-token guarantees.

The resulting upper bound is \(1-(1-V)^T\) whenever

\[
\varepsilon\ge \varepsilon_2+(T-2)\varepsilon_*.
\]

M3 supplies the matching lower bound for every ε.

For \(\varepsilon_0=1\), solving the M4 formula numerically gives

\[
\varepsilon_2\approx1.2014071243.
\]

For three tokens, the exact constant value therefore starts no later than approximately 1.9830344025. The M3 sufficient threshold is approximately 2.3448818345.

This is a concrete range inside the region described as open.

For negative ε, symmetry also supplies exact values whenever the corresponding positive level is known.

**Replacement for D line 31, status column, and D line 542, last sentence**

> Later results establish the constant maximum for \(\varepsilon\ge T\varepsilon_*\) and the exact two-token formula for \(\varepsilon\ge\varepsilon_*\). The remaining low-ε adaptive cases are only partly understood.

**Replacement for V lines 145–146, D line 650, E lines 910 and 962**

> The exact two-token value below \(\varepsilon_*\) remains unresolved here. For longer transcripts, the complete curve below \(T\varepsilon_*\) remains unresolved. Some additional ranges follow by composing the sharper two-token bound with the one-token bound.

The claim at A line 87 and E line 859 that the threshold has not been established as minimal is correct.

## 6. Published papers and prior art

I searched again on 29 December 2026. I used HTML paper pages and literature searches. I did not consult the project repository or earlier reviews.

### 6.1 The decoding algorithm

**V lines 9–15 and 155. D lines 513, 560 and 632. B line 66. E lines 905 and 941.**

[Fast Inference from Transformers via Speculative Decoding, v2](https://arxiv.org/html/2211.17192v2), Section 2.3 and Algorithm 1, uses the same single-token acceptance and residual correction.

The paper uses \(p\) for the target and \(q\) for the draft.

Its full algorithm drafts a block of length \(\gamma\), verifies a prefix, and produces an additional token. The Lean model covers the elementary sampling step. The full block algorithm is expressly excluded in V lines 45–46.

[Accelerating Large Language Model Decoding with Speculative Sampling, v1](https://arxiv.org/html/2302.01318v1), Algorithm 2 and Theorem 1, uses \(q\) for the target and \(p\) for the draft. Theorem 1 gives the normalized residual and the output-marginal calculation.

Both citations are correct. Neither paper supplies the neighboring-data privacy assumption used here.

The statements at V line 31, D lines 63 and 513, and E lines 679, 818 and 864 correctly say that no printed privacy guarantee is being tested.

There is consequently no printed-inequality failure verdict for V2, M3 or M4. No practical-parameter comparison with a refuted printed guarantee arises.

### 6.2 The public-reference comparison

**V lines 159–163. A lines 94–96. D lines 560 and 632. E line 940.**

[Answer-Only Disclosure, v1](https://arxiv.org/html/2610.38126v1), Section 3, explicitly uses a public reference.

Proposition 3.1 gives private drafts that disclose information even though the answer is independent of the secret.

Proposition 3.2 considers a public draft and a private target. It establishes infinite divergence from the reference for Rényi orders at least one when the two laws differ. It also gives an additive total variation bound.

Under the ordinary acceptance rule, a rejection produces a different output symbol. The draft and final token therefore determine the acceptance bit.

The paper's joint view and View B contain equivalent information for this ordinary one-token experiment.

The paper's special reference experiment corresponds to \(q=p'\). The event of rejection gives the same total variation calculation used by `bitView_eq_gap`.

The citation is accurate. The earlier paper does not supply the general maximum over neighboring target laws.

### 6.3 Observable acceptance patterns

**V lines 23–29 and 156–158. A lines 94–95. B line 66. D lines 519, 560 and 632. E line 940.**

The cited precedents support the stated physical side channels.

* [When Speculation Spills Secrets, v4](https://arxiv.org/html/2411.01076v4) studies packet sizes, iteration output counts and padding. I found no differential privacy analysis there.
* [Remote Timing Attacks on Efficient Language Model Inference, v1](https://arxiv.org/html/2410.17175v1) studies inter-packet delays and speculative decoding, including Section VI-B1.
* [Beyond KV Isolation, v1](https://arxiv.org/html/2612.26615v1) studies returned acceptance metadata and streaming behavior with shared private draft history.

These are system-level precedents. They support the possibility of inference from observable behavior. They do not establish that every implementation reveals an exact bit for each token.

**Replacement for the system sentences in V lines 23–28 and D line 519**

> In some implementations, packet sizes, timing or returned counters reveal information about acceptance patterns. The mathematical observers here receive the stated outcomes exactly. The accuracy of inferring them from network traffic is outside the model.

### 6.4 The alternative acceptance rule

**V lines 164–167. D lines 560 and 632.**

[SpecTr, v2](https://arxiv.org/html/2310.15141v2), Algorithm 2, equation (5), and Theorem 1, supplies the relevant precedent.

For one draft and \(\rho=1/\beta\), its accepted mass, in the Lean notation, is \(\min(q,\beta p)\). Its residual simplifies to the residual at V line 2217 when the overlap is positive.

Algorithm 2 prints \(1\le\rho\le k\). For \(k=1\) this permits only \(\rho=1\). Theorem 1 gives the validity condition \(\rho\ge\rho^*\), with \(\rho^*=1\) in the one-draft positive-overlap case.

The identity requires \(\beta>0\). The formulas involving division by overlap need an interpretation at disjoint supports.

**Replacement for V lines 164–166 and the corresponding sentences in D lines 560 and 632**

> For \(0<\beta<1\) and positive draft-target overlap, the alternative rule follows from the one-draft specialization of SpecTr Algorithm 2, equation (5), with \(\rho=1/\beta\). Theorem 1 supplies the extended validity condition. The printed algorithm lists the smaller range \(1\le\rho\le k\).

The discussion of lenience in [2211.17192v2, Appendix A.5](https://arxiv.org/html/2211.17192v2) and typical acceptance in [2401.10774v3, Section 2.3.1](https://arxiv.org/html/2401.10774v3) is broadly correct. These modifications allow changes in the output distribution.

Strictly speaking, the output need not change in every instance.

**Replacement for V lines 166–167 and D line 632**

> The lenience rule of Appendix A.5 and the typical acceptance rule of Section 2.3.1 allow changes to the target output distribution.

### 6.5 V2's total variation bound is partly known

**V lines 115, 168–169 and 936–950. D lines 560 and 632.**

[Extremal Mechanisms for Local Differential Privacy, v3](https://arxiv.org/html/1407.1338v3), Theorem 6 and Corollary 11, gives the sharp total variation contraction factor

\[
\frac{e^{\varepsilon_0}-1}{e^{\varepsilon_0}+1}.
\]

Take two distinct point masses as the input laws of a binary-input channel. Give the channel rows \(p,p'\). The local privacy condition is exactly the two pointwise inequalities in `RatioAdj`.

This gives `gap_le_tanh` immediately. Binary randomized response gives the equality example.

The View A bound additionally uses the elementary comparison between the token-and-bit divergence and this total variation distance. Proposition 3.2 of the public-reference paper supplies the closely related lower-bound experiment.

[The Composition Theorem for Differential Privacy, v4](https://arxiv.org/html/1311.0776v4), Theorem 3.3, equations (5) and (6), gives the adaptive upper bound \(1-(1-\delta)^T\) at the composed level \(T\varepsilon_0\), taking \(i=0\).

The lower-bound witness for this particular decoder class remains necessary.

**Replacement for V lines 168–169 and the novelty sentences in D lines 560 and 632**

> The sharp total variation factor is known from arXiv 1407.1338v3, Theorem 6 and Corollary 11. The public-reference rejection example is closely related to arXiv 2610.38126v1, Proposition 3.2. The adaptive upper-bound step follows easily from arXiv 1311.0776v4, Theorem 3.3. We did not find the complete neighboring-law View B curve or these privacy guarantees for the repaired rule in the sources examined.

### 6.6 M3's five-point construction has a direct precedent

**A lines 92–93 and 99. E lines 34, 853, 920 and 940.**

[Optimal Accounting of Differential Privacy via Characteristic Function, v3](https://arxiv.org/html/2106.08567v3), Section 4.1, contains the following relevant results.

* Definition 7 requires domination at all nonnegative levels.
* Proposition 8 gives existence of a tightly dominating pair.
* Lemma 9 characterizes valid hockey-stick curves and gives a construction.
* Theorem 10 and its footnote cover adaptive composition.
* Appendix C.2 restates the result as Theorem 27 and proves it using a common dominating measure.

The last point matters because the examples have singular mass.

The paper's general data convention is addition or removal of one record. The composition argument uses domination of the conditional experiments. The finite proof in A applies that argument directly to ordered output-law pairs. There is no sampling amplification step.

The description of `transcript_dominated` as a finite-sum version is accurate.

There is a more specific precedent for the explicit five-point law.

[Connect the Dots, v1](https://arxiv.org/html/2207.04380v1), Lemma 3.2 and Algorithm 1, constructs distributions from a piecewise-linear hockey-stick curve by computing its changes of slope.

Apply that algorithm to \(G\), using the points

\[
0,\quad 1/s,\quad 1,\quad s,\quad +\infty.
\]

For \(E_0>1\), its finite positive breakpoints give the following \(Q\)-masses, in increasing order of likelihood ratio.

\[
sm,\quad (E_0-1)m,\quad m.
\]

Multiplying by the corresponding likelihood ratios gives the \(P\)-masses

\[
m,\quad (E_0-1)m,\quad sm.
\]

The remaining masses are the two singular masses \(V\). Reversing the point order gives exactly `starP` and `starQ`.

At \(E_0=1\), the coincident breakpoints can be combined directly.

The threshold for the product account also follows immediately from the largest finite likelihood ratio \(s\). The matching decoder lower bound uses V2's singular event.

This is a direct application of an existing construction. The present novelty wording omits that connection.

**Replacement for A lines 92–93 and 99, and the corresponding novelty claims in E lines 34, 853, 920 and 940**

> Adaptive composition of dominating pairs is known from arXiv 2106.08567v3, Theorem 10. The five-point pair follows easily from the V2 curve by arXiv 2207.04380v1, Lemma 3.2 and Algorithm 1. Its largest finite likelihood ratio gives the threshold \(T\varepsilon_*\). The V2 singular-event construction gives the matching lower bound. We did not find this application to speculative decoding in the sources examined.

### 6.7 M4's lack of a common optimizer is partly known in other settings

**B lines 64–70. E lines 905 and 941.**

The general phenomenon has earlier examples.

[2106.08567v3, Appendix A, Example 16](https://arxiv.org/html/2106.08567v3) describes a mechanism whose different privacy levels have different worst-case data sets.

[Avoiding Pitfalls for Privacy Accounting of Subsampled Mechanisms under Composition, Section 5, Proposition 11](https://arxiv.org/html/2405.20769) gives an example involving subsampling without replacement and combined addition/removal adjacency.

These precedents establish the general distinction between a dominating distribution pair and a single optimizing data pair.

I did not find the specific weighted inequality

\[
H_1+(r^2+2r)H_{E_0}\le2t(1+r)
\]

or the exact two-token formula for this decoder class in the sources examined.

**Replacement for B line 70 and E lines 905 and 941**

> The lack of one optimizing data pair at all privacy levels is partly known. See arXiv 2106.08567v3, Appendix A, Example 16, and arXiv 2405.20769, Section 5, Proposition 11. We did not find the two-level inequality, its uniform mixture consequence or the exact two-token formula for this decoder class.

### 6.8 Rejection-sampling runtime

**A lines 97–98. B lines 68–69. E lines 853 and 940.**

[Privacy-Aware Rejection Sampling, v2](https://arxiv.org/html/2108.00965v2), Theorem 10, studies the geometric stopping time of repeated rejection sampling.

Its parameter is obtained from ratios of logarithms of rejection probabilities across neighboring databases. Adjacency is metric distance at most one.

Corollary 11 treats release of the sampled answer together with that runtime.

The observer does not see the individual rejected proposals. The paper does not analyze the single-test residual correction experiment of V2.

The existing description is substantially correct. The runtime results are guarantees. Calling them the exact privacy cost would overstate Theorem 10.

**Replacement**

> ArXiv 2108.00965v2, Theorem 10, bounds the privacy loss of the geometric runtime of repeated rejection sampling. Corollary 11 includes the sampled answer. Neither result gives the observer the rejected proposals.

### 6.9 Reading limits

I could access HTML for all the arXiv papers specifically cited in the three module docstrings.

I did not read PDFs, the project repository, earlier audit reports or other copies of the sources.

The literature search supports qualified statements about what was found. It cannot establish that no earlier statement exists.

## 7. Independent numerical checks

I wrote and ran `work/check.py` and `work/grid.py`.

The first program uses 50-digit decimal arithmetic. It constructs the actual draft-and-replacement outcomes. It also computes product divergences by multinomial enumeration. For two tokens it independently sums the 25 five-point product outcomes.

The second program uses dynamic programming over explicit adaptive choices. It also enumerates finite grids of three-symbol probability laws.

All final assertions passed.

### 7.1 V2 numerical table

**V lines 100–110. D lines 529–535.**

| ε₀ | View A | View B at ε = 0 | V | ε* |
|---:|---:|---:|---:|---:|
| 0.1 | 0.0499583750 | 0.0951625820 | 0.0763606775 | 0.0428142640 |
| 1 | 0.4621171573 | 0.6321205588 | 0.5148765302 | 0.7816272782 |
| 2 | 0.7615941560 | 0.8646647168 | 0.7892684758 | 1.7358242476 |

All printed entries round correctly.

### 7.2 Remaining V2 examples

**V lines 108–110 and 142–143. D lines 537, 544, 558 and 565.**

| Quantity | Recomputed value |
|---|---:|
| View B, ε₀ = 1, ε = 0.3 | 0.5975062212 |
| View B, ε₀ = 1, ε = 0.7 | 0.5318218734 |
| Higher binary target probability, ε₀ = 1 | 0.7310585786 |
| Lower binary target probability | 0.2689414214 |
| Rejection probability in the binary example | 0.4621171573 |
| View A, ε₀ = 0.1, T = 10 | 0.4010006674 |
| View B, ε₀ = 0.1, T = 10, ε ≥ 1 | 0.5481189382 |
| Repair A, ε₀ = 0.1, β = 0.5 | 0.1909028289 |
| Printed sufficient repair B parameter | 0.3727084868 |
| Two-token maximum, ε₀ = ε = 1 | 0.7705921847 |
| Two-token constant branch, ε₀ = 1 | 0.7646552190 |

All numerical values agree.

The binary medical-record example is constructed. The rounded probabilities 0.73 and 0.27 are illustrative. The exact extremal probabilities should remain the mathematical definition of the example.

### 7.3 M3 table

**A lines 55–61. E lines 833 and 845–851.**

| ε₀ | T | Tε* | Tε₀ | \(1-(1-V)^T\) | Account at ε = 0 |
|---:|---:|---:|---:|---:|---:|
| 0.1 | 10 | 0.4281426404 | 1 | 0.5481189382 | 0.5716846187 |
| 0.3 | 5 | 0.8958973509 | 1.5 | 0.6667871112 | 0.7162645577 |
| 1 | 3 | 2.3448818345 | 3 | 0.8858287232 | 0.9314947829 |

All printed entries round correctly.

The illustrative probability 0.515 at E line 833 agrees with \(V=0.5148765302\).

The 200-token example at E line 824 specifies a hypothetical response length. It is an input to the example. It is not an empirical measurement.

### 7.4 M4 equality examples

**E lines 877–883.**

For \(\varepsilon_0=1\), direct enumeration gives the following.

| Pair | \(H_1\) | \(H_{E_0}\) |
|---|---:|---:|
| Four-symbol decoder | 0.5148765302 | 0.5148765302 |
| Three-symbol decoder | 0.6321205588 | 0.4621171573 |
| Five-point account | 0.6321205588 | 0.5148765302 |

Both actual decoder examples satisfy the two-level equality to the precision used.

### 7.5 M4 two-token table

**B lines 58–60. A line 84. E lines 894–903, 909 and 963.**

For \(\varepsilon_0=1\):

| ε | Exact value or lower bound | M3 account | Constant branch |
|---:|---:|---:|---:|
| 0 | 0.8215330490 | 0.8414649327 | 0.7646552190 |
| 0.8 | 0.7837032965 | 0.7896046739 | 0.7646552190 |
| 1 | 0.7705921847 | 0.7847813654 | 0.7646552190 |
| 1.5 | 0.7646552190 | 0.7675198449 | 0.7646552190 |
| 2 | 0.7646552190 | 0.7646552190 | 0.7646552190 |

At ε = 0 the first numerical column is a lower bound. All four other entries in that column are exact-formula evaluations in the proved range.

The interval with rounded endpoints 0.8215 and 0.8415 is valid.

These numbers are consequences of the symbolic formulas evaluated numerically. The decimals themselves are not Lean theorems.

### 7.6 The 0.026 gap claim

**A lines 84–85. E line 857.**

The original account of this computation omits the exact grid of ε values and the strategy.

I tested the following independent grid.

* \(\varepsilon_0=0.1,0.2,\ldots,2.0\).
* \(T=2,3,\ldots,7\).
* \(\varepsilon=j\varepsilon_*/20\), for integers \(0\le j\le20T\).

At each history I allowed the next pair to be the four-symbol construction, its reversal, the three-symbol construction or its reversal. I optimized over these four choices by dynamic programming.

The three-symbol construction was embedded into four symbols by assigning zero mass to the fourth.

The largest observed gap was **0.02551636697**.

| Parameter | Value |
|---|---:|
| ε₀ | 0.5 |
| T | 3 |
| ε | 0.0339137973 |
| Explicit adaptive strategy | 0.6999095482 |
| M3 account | 0.7254259152 |

This supports the numerical claim on a specified grid. It does not provide a theorem for the continuous range.

**Replacement for A lines 84–85 and E line 857**

> On the numerical grid \(\varepsilon_0=0.1,0.2,\ldots,2.0\), \(T=2,\ldots,7\) and \(\varepsilon=j\varepsilon_*/20\) for \(0\le j\le20T\), the largest observed gap was approximately 0.02552. The comparison strategy optimizes adaptively over the three-symbol and four-symbol examples and their reversals. This is a finite numerical check.

### 7.7 Numerical labels requiring changes

**D line 565.**

The numbers 0.7706 and 0.7647 are written as attained values. They lack an explicit numerical or approximation label in this sentence.

**Replacement**

> For \(T=2\) and \(\varepsilon_0=\varepsilon=1\), numerical evaluation gives approximately 0.7706 for the exact maximum and approximately 0.7647 for \(1-(1-V)^2\). The exact maximum follows from `isGreatest_two_tokens` in M4.

**V lines 142–143.**

The first number is marked rounded. The second is written with an exact equality sign.

**Replacement**

> For \(T=2\) and \(\varepsilon_0=\varepsilon=1\), the numerical values are approximately 0.7706 for the maximum and 0.7647 for \(1-(1-V)^2\).

**E line 903.**

The 0.7706 figure is repeated as though it were an exact attained decimal. The replacement in Section 4.5 supplies the necessary label.

The other displayed numerical examples are identified as numerical, rounded, approximate or hand-calculated.

## 8. Document and docstring differences

| Location | Difference |
|---|---|
| D line 31 versus V lines 60–69 | The document omits the two-symbol condition for the View A maximum. |
| D line 542 versus V lines 45–46 and 87 | The document makes the plain-step equality sound stronger. The docstring partially qualifies it. |
| D line 542 versus V lines 142–146 | The document describes the pre-M3 and pre-M4 open range. The docstring acknowledges the later results. |
| D line 548 versus V lines 48–50 and 350 | The document says all results cease to apply with a private draft. The marginal identity remains valid. |
| D line 556 versus V lines 2237–2242 | The document omits the two-symbol requirement. |
| D line 565 versus V lines 142–145 | The document presents an adaptive example. The updated docstring correctly identifies the later exact formula. |
| D line 650 versus V lines 1809–1813 | The document omits the four-symbol condition of the positive-law supremum. |
| E line 35 versus B lines 26–29 | The document omits the positive \(\varepsilon_0\) assumption. |
| E lines 866–868 versus B lines 9–14 | The document does not distinguish the universal envelope from the optimum of each smaller vocabulary. |
| E line 885 versus B lines 58–59 | The document correctly includes levels below one. The docstring says they are absent. |
| E lines 909–910 versus B lines 58–60 | Both describe unresolved cases. The longer-transcript range admits further deductions from M4. |

I found no reversed inequality, incorrect coefficient or wrong principal theorem name in the named sections.

### File lengths

**D line 667. E lines 982–983.**

| File | Document | Actual |
|---|---:|---:|
| `SpeculativeDecoding.lean` | 2322 | 2323 |
| `SpeculativeAccount.lean` | 472 | 472 |
| `SpeculativeTwoPairs.lean` | 1372 | 1372 |

**Replacement for D line 667, file-length entry**

> 2323

All 24 listed V2 theorem names occur in the supplied file. The 11 M3 names and 13 M4 names also occur.

The historical build-task counts, historical theorem counts, dates of earlier searches and claims about previous reviewers cannot be independently recomputed from the three modules. I relied on the supplied facts about compilation and axioms. I did not rely on previous review verdicts.

## 9. Lean tests requested

The following test concerns the serious issue in Section 2.4. It uses the actual `bitView`, `bitPairs`, `tokenLaw` and `transcriptLaw` definitions.

It checks both admissibility at every history and the probabilities of a text-only event.

I could not execute Lean in this environment. The file below is unrun.

**`TextOnlyAdaptive.lean`**

```lean
import DPLean.Prediction.SpeculativeDecoding

open Finset
open DPLean
open DPLean.SpecDecoding

noncomputable section

namespace TextOnlyAudit

abbrev O := Fin 2 × Bool

def p : Fin 2 → ℝ := ![2 / 3, 1 / 3]

def q : Fin 2 → ℝ := ![1 / 3, 2 / 3]

def nextLaw (b : Bool) : Fin 2 → ℝ :=
  if b then ![1, 0] else ![0, 1]

def K (a : Fin 2 → ℝ) : List O → O → ℝ
  | [] => bitView a q
  | i :: _ => bitView (nextLaw i.2) q

def textEvent : Finset (Fin 2 → O) :=
  univ.filter fun y => (y 1).1 = 1

def mass (a : Fin 2 → ℝ) : ℝ :=
  ∑ y ∈ textEvent, transcriptLaw (K a) 2 y

theorem hp : IsFinLaw p := by
  constructor
  · intro i
    fin_cases i <;> norm_num [p]
  · norm_num [p, Fin.sum_univ_two]

theorem hq : IsFinLaw q := by
  constructor
  · intro i
    fin_cases i <;> norm_num [q]
  · norm_num [q, Fin.sum_univ_two]

theorem hn (b : Bool) : IsFinLaw (nextLaw b) := by
  constructor
  · intro i
    cases b <;> fin_cases i <;> norm_num [nextLaw]
  · cases b <;> norm_num [nextLaw, Fin.sum_univ_two]

theorem admissible :
    ∀ h, (K p h, K q h) ∈ bitPairs (Fin 2) (Real.log 2) := by
  intro h
  cases h with
  | nil =>
    refine ⟨p, q, q, hp, hq, hq, ?_, rfl⟩
    intro i
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    fin_cases i <;> norm_num [p, q]
  | cons i l =>
    refine ⟨nextLaw i.2, nextLaw i.2, q,
      hn i.2, hn i.2, hq, ?_, rfl⟩
    intro j
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hj := (hn i.2).1 j
    constructor <;> linarith

theorem nextText (b : Bool) :
    pushLaw Prod.fst (bitView (nextLaw b) q) =
      nextLaw b := by
  rw [bitView, draftView, pushLaw_fst_bit]
  exact tokenLaw_eq (hn b) hq

theorem mass_eq (a : Fin 2 → ℝ) (ha : IsFinLaw a) :
    mass a = ∑ x, max (a x - q x) 0 := by
  calc
    mass a =
        ∑ i : O, bitView a q i *
          pushLaw Prod.fst (bitView (nextLaw i.2) q) 1 := by
      unfold mass textEvent
      rw [sum_filter, ← (finTwoArrowEquiv _).symm.sum_comp,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp [transcriptLaw, K, finTwoArrowEquiv,
        pushLaw, sum_filter, mul_sum]
    _ = ∑ x, max (a x - q x) 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_bool]
      simp only [nextText, bitView_false ha hq]
      simp [nextLaw]

theorem text_probabilities :
    mass p = 1 / 3 ∧ mass q = 0 := by
  rw [mass_eq p hp, mass_eq q hq]
  norm_num [p, q, Fin.sum_univ_two, max_def]

theorem no_finite_pure_parameter (κ : ℝ) :
    ¬ mass p ≤ Real.exp κ * mass q := by
  rw [text_probabilities.1, text_probabilities.2, mul_zero]
  norm_num

end TextOnlyAudit
```

The expected mathematical result is that all conditional pairs satisfy the published adjacency hypothesis while the two-token text-only event has probabilities \(1/3\) and zero.