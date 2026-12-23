# Prior art for E1 to E5 (exact extraction risk): older and neighbouring literature

Date: 2026-12-23. Author: Opus 5.6 subagent. Claims: `reviews/claims_scan3_extraction.md` (the public copy of the claims list).
Marks: [read] = I read the statement in the HTML text. [abstract], [title] = only that part. [second-hand] = described by another paper.
"NOT FOUND" means only that this search did not find it. The deductions below are mine and nobody reviewed them.

## 1. Verdict table

| Claim | Upper bound | Attainment | Overall | Closest source |
|---|---|---|---|---|
| E1 | FOLLOWS EASILY. Standard meta-converse argument | NOT FOUND as a statement. The construction is short | PARTLY KNOWN | 1411.3292 Thm 1; 2110.14608 Thm 1 (list version) |
| E1' (GDP form) | The program and its solution are KNOWN in multiple testing, for equal prior weights and unequal means. Our case (unequal prior, one mean) FOLLOWS EASILY | as E1 | PARTLY KNOWN | "Spjotvoll weights": math/0604172; 1504.02935 eq. (1)-(2) |
| E2 | One guess: FOLLOWS EASILY. Uniform prior, one guess: KNOWN. Pure DP, any prior, any list: KNOWN. General f with a list: NOT FOUND, but the same proof works | Pure DP, one guess, near-uniform prior: KNOWN. General f, or a list: NOT FOUND | PARTLY KNOWN | 2603.12142 Thm 5.1; 2410.22235 Lemma 11; 2507.08158 Thm 3.2, Prop. A.2 |
| E3 | delta = 0: KNOWN. delta > 0: FOLLOWS EASILY | delta = 0: KNOWN. delta > 0: FOLLOWS EASILY | delta = 0 KNOWN; delta > 0 FOLLOWS EASILY, statement NOT FOUND | 2102.06062 Thm 3 and its "LP2" |
| E4 | NOT FOUND | NOT FOUND | NOT FOUND, but it is a counting argument of two lines | none (2604.18697 uses n trials, a different event) |
| E5 | FOLLOWS EASILY from E1 and group privacy | Two hypotheses: KNOWN (group privacy is tight). Any prior and list: NOT FOUND | PARTLY KNOWN | 1905.02383 Thm 2.14 |

**Plain statement on E1.** The upper bound is a standard converse argument. Do not present it as new.
The attainment under the two-sided f-DP constraint is NOT in the information-theory papers that I read.
Their "tightness" is a different fact: for a GIVEN family (P_z), the best auxiliary law Q makes the bound exact.
E1 says: for a given curve f, SOME family reaches the bound. That needs the two-point construction.

**Two sources that the earlier scout did not have.** 2603.12142 (close to E2) and the optimal-weight literature in multiple testing (close to E1').

## 2. The deductions

**E1, upper bound.** Take the binary test T(z, y) = 1{z in list(y)}. Under P it accepts with probability sum pi_z P_z(z in list). Under (uniform on Z) x Q it accepts with probability (1/M) sum a_z <= m/M. This is the meta-converse test. Bound each term with P_z(S) <= g(Q(S)) and maximize over the split (a_z). Done.

**E1, attainment.** Not a consequence of the cited theorems. It needs: a random list with inclusion probabilities a_z; the reweighting of Q on {z in list}; convexity and symmetry of f for both directions; and the "exactly one record" wrapper. The wrapper is the device of Lemma 5.2 of 2608.27782 [read]. That paper calls the fixed non-uniform prior open (Section 9, Remark C.6) [read].

**E1'.** The program is: maximize sum pi_z Phi(Phi^{-1}(a_z) + mu) with sum a_z = m. In multiple testing this is "maximize expected power, given the sum of the levels". The known solution for means mu_i and equal weights is a_i = Phi(mu_i/2 + c/mu_i), in the sign convention mu_i < 0 of 1504.02935. With prior weights the Lagrange condition is pi_z exp(-mu t_z - mu^2/2) = const. This gives t_z = ln(pi_z)/mu - L - mu/2, which is E1'.

**E2, one guess, from the proof in 2603.12142.** Let c = sum pi_z^2, and let U be the average over independent z', z with z' != z (not normalized) of P_{z'}(guess = z). The proof of their Theorem 5.1 (f-DP and Jensen on pairs z' != z) contains
sum pi_z (1 - pi_z) P_z(guess = z) <= (1 - c) g( U/(1 - c) ).
The left side is at least (1 - kappa) x. Also U <= kappa (1 - x). Since g is concave and g(0) >= 0, (1 - c) g(u/(1 - c)) <= g(u). This is E2.
Their final theorem is about an advantage (success minus a baseline). It does not state E2, and it has no list. The step U <= kappa(1 - x) is not there; they use U <= kappa.

**E2, uniform prior, one guess.** Lemma 11 of 2410.22235, with E = the whole output space, gives x <= sup{ a : a + f((1 - a)/(k - 1)) <= 1 }. This is the E2 formula with m = 1 and N = k. I saw no proof of attainment there.

**E3, delta > 0.** Let a_z = P_z(guess z) and c_z = max(a_z - delta, 0). Then P_{z'}(guess z) >= e^{-eps} c_z. For a row z' with a_{z'} >= delta: c_{z'} + e^{-eps} sum_{z != z'} c_z <= 1 - delta. If some a_z >= delta, that row gives the inequality for all other rows too, because c_z >= e^{-eps} c_z. (If there is no such z, then x <= delta.) So c/(1 - delta) is feasible for "LP2" in the proof of Theorem 3 of 2102.06062, and that proof already gives the value of LP2. The mechanism is: reveal z with probability delta, else use their RRWithPrior.
I tested the formula with the full linear program: 300 random cases, N = 2 to 5, delta up to 0.4, eps up to 3. Largest difference 1e-15.

**E5.** Group privacy gives the k-fold power g o ... o g (Theorem 2.14 of 1905.02383). The paper says that this bound cannot be improved in general. Put this power in E1. The attainment still needs a chain of laws for each z.

## 3. Line by line

### Line 1. Information theory

| Source | Mark | Closest statement in my words | E1 | E2, E3, E5 |
|---|---|---|---|---|
| Vazquez-Vilar et al., arXiv 1411.3292 | [read] Thms 1, 2 | The Bayes error of an M-ary test, with any prior, equals the best error of a binary test of P_VY against uniform x Q_Y, at level 1/M, maximized over Q_Y | upper: yes, in one step. Attainment: no | no |
| Asadi Kangarshahi and Guillen i Fabregas, arXiv 2110.14608 | [read] Thm 1, Cor. 1, Thm 2 | The same for lists of size L, any prior; the binary test is on L-tuples | upper: yes, the list form. Attainment: no | no |
| arXiv 2608.15169 | [read] Thm 20 | Meta-converse for joint source-channel coding with a list and a non-uniform source; tight for a given code | as above | no |
| Elkayam and Feder, arXiv 1512.09333 | [read] Thms 1, 2 | Saddle point and computation of the minimax converse | same tool, not the formula | no |
| Polyanskiy, Poor and Verdu 2010; Polyanskiy 2013 | [second-hand] | The original meta-converse | same tool | no |
| Esposito et al., arXiv 2303.12497 and 2202.02557 | [abstract] | Bayes risk bounds from information measures, one of them of hockey-stick type | not checked | no |

No paper here puts the constraint "every P_z is f-close to Q, in both directions" and then asks for the worst family.

### Line 1b. Multiple testing (not in the brief; found on the way)

- Roeder and Wasserman, math/0604172 [read in part]; Dobriban et al., arXiv 1504.02935 [read: Section 3.1]. They maximize the sum of Gaussian powers when the sum of the levels is fixed, and give the closed form. They trace it to Spjotvoll 1972 [second-hand].
- Westfall, Krishen and Young 1998 use prior information on the means [second-hand].
- Verdict: the optimization behind E1' is KNOWN in shape. No secret, no decoder, no DP. **Cite this line.**

### Line 2. Privacy as testing with many hypotheses

| Source | Mark | Content | Verdict |
|---|---|---|---|
| Balle, Cherubin, Hayes, 2201.04845 | [read] Thm 2, Cor. 3, Thm 5 | ReRo <= kappa e^eps; RDP and zCDP forms | only kappa enters. E1 not there |
| Hayes, Mahloujifar, Balle, 2302.07225 | [read: Section 3, part of 4; not the appendices] | ReRo <= blow-up function at kappa; the experiments use a uniform prior; near tightness is shown by an attack | E1 not found in the parts I read |
| Kaissis et al., 2307.03928 | [read] Thm 1 | f-DP gives 1 - f(kappa); non-uniform priors are named as future work | not E1 |
| Guo, Sablayrolles, Sanjabi, 2210.13662 | [read] Thms 1, 2 | Fano with Renyi or mutual information, any prior | not exact; different formula |
| Cherubin et al., 2402.14397 | [read in part] | Bayes security: the worst advantage over priors is at two equally likely secrets | no fixed prior |
| Chatzikokolakis et al., 2011.03396 | [read] Thms 1, 2, 5 | Bayes security = 1 - max total variation; 2/(1 + e^eps) under eps-LDP | no fixed prior |
| Wu et al., 2202.12968 | [read] Thm 2 | Label inference with a prior: advantage <= 1 - 2(1 - delta)/(1 + e^eps), times a utility factor | not exact for a given prior |
| **2603.12142** (reconstruction advantage) | [read] Thms 4.2, 4.3, 5.1, 5.5, Lemma 5.4 | Replace-one. Thm 5.1: f-DP and Jensen on pairs. Thm 5.5: (eps, delta), any prior, categorical secret, a greedy filling by prior mass | E2 for m = 1 FOLLOWS EASILY. E3: same question in advantage form, not the same formula, exactness for every prior not claimed. E1: no |
| Mahloujifar et al., 2410.22235 | [read] Thm 9, Lemma 11 | Uniform secret with k values, f-DP | E2 upper bound for a uniform prior, m = 1: KNOWN |
| SoK on privacy games, 2212.10986 | [read in part] | Definitions and reductions | no formula |

### Line 3. Quantitative information flow

- arXiv 1103.5188 [read: Thms 4.1, 4.2, Props 1, 2]. Min-entropy leakage under eps-DP is bounded for all priors. The bound is reached for the UNIFORM prior.
- arXiv 1109.6761 (ICALP 2011) [read: Thms 4.1, 5.1]. The same with graph symmetries, uniform input. No k tries.
- arXiv 1012.4250 [read: Thms 4.2, 4.3]. Mutual information and min-information bounds.
- arXiv 2210.12916 [read: Thms 1 to 3]. The largest lift over priors is e^eps for local DP. Not for one fixed prior.
- Pointwise maximal leakage, arXiv 2310.07381 [read in part]. Optimal mechanisms for a given prior, but the constraint is another one: P_x is close to the output law averaged over the prior, from one side.
- Barthe and Kopf 2011: not read.
- Verdict: the uniform case of E3 (delta = 0) is KNOWN here. E1, E2 for general f, E5, k tries under DP, exact value for a fixed non-uniform prior: NOT FOUND.

### Line 4. Local DP

- **arXiv 2102.06062, Theorem 3 [read, with the proof].** Confirmed: for each prior, RRWithPrior has the largest P[output = input] among all eps-DP randomizers. The proof gives the value max over Y of e^eps pi(Y) / (e^eps + |Y| - 1). This is E3 at delta = 0.
- The same paper asks in its conclusion if higher accuracy is possible for delta > 0 [read]. The question is about LabelDP training. E3 answers it for the single-label randomizer.
- (eps, delta) version: NOT FOUND. I read the titles of the 60 newest of the 203 works that OpenAlex lists as citing 2102.06062. I also ran one web search and arXiv queries. 1612.05568 [read: Thms 1 to 4] treats (eps, delta) for two values and another goal (variance).
- Kairouz, Oh and Viswanath, 1407.1338 [read: Thms 2, 4]. For eps-LDP and every sublinear utility, a linear program over staircase mechanisms is exact. List guessing with a prior has this form. So the delta = 0 list formula of the earlier scout is a special case of their program, but the closed form is not there.
- Ye and Barg, 1702.00610 [read in part]: the subset mechanism for estimation, not for guessing with a prior.
- arXiv 2612.28090 (17 Dec 2026) [read in part]: optimal eps-LDP channels for M-ary testing, with guessing and lists as utilities. In its related work it says that the point-mass case is 2102.06062. Pure DP only, no common reference law. A new neighbour: watch it.
- BlockRR, arXiv 2602.03277 [read: theorem statements]: variants of RRWithPrior; no (eps, delta) optimum.

### Line 5. Password and PII guessing

- Swanberg et al., arXiv 2507.08158 v2 [read: Thms 3.2, 3.3, Prop. A.2, Section 4.3]. Pure DP, replace-one, any prior: posterior success <= e^eps/(e^eps - 1 + 1/kappa). This is E2 for pure DP, and "z in list" is an allowed success event. Tight for randomized response if all prior ratios are at most e^eps. They say that a gap remains for skewed priors.
- arXiv 2604.18697 (extraction risk in LLM APIs) [read: theorem statements]. It quotes the bound of Swanberg et al. and studies n independent trials: 1 - (1 - p)^n. Not E4.
- arXiv 2612.07555 [read: theorem statements]. Bounds on MAP success over many turns, pure DP. Not exact.
- Verdict: E1, E3 with delta > 0, E4: NOT FOUND.

### Line 6. Works that cite 2608.27782

- arXiv 2611.31581 [read: structure, set-up, related work]. Experiments on repeated secrets. My text search found no theorem. No overlap with E5 as a formula.
- arXiv 2612.30256 [read: Props 2.1, 2.2, C.2]. Post-hoc auditing with a member/non-member shift. No extraction bound. My text search did not find the source paper's title or authors in it.
- OpenAlex today lists two citing works for this record: 2611.31581 and 2609.01944. No new one. The earlier scout saw four.
- Works that cite 2603.12142 (6) and 2110.14608 (3): I read the theorem statements of 2610.13768, 2608.30473, 2611.41214 and part of those of 2611.37024. No match. Works that cite 2507.08158 (10): titles, plus the ones named in this note.

## 4. What this means for wording

1. E1: call the upper bound "a list meta-converse with a common reference law" and cite 1411.3292 and 2110.14608. Claim only the exact value under f-DP, that is, the attainment for every prior and m.
2. E1': cite the optimal-weight literature.
3. E2: cite 2410.22235 (Lemma 11), 2507.08158 (Theorem 3.2) and 2603.12142 (Theorem 5.1). Claim only general f with lists, the exact uniform value, and the "if and only if" threshold.
4. E3: name it an extension of Theorem 3 of 2102.06062. Do not call it a new optimality principle.
5. E5: cite 1905.02383, Theorem 2.14.
6. The open problems in 2608.27782 are real, but the tools to close them are standard. Another group can do it fast.

## 5. Not read, and limits

- Not read: Barthe and Kopf 2011; Polyanskiy, Poor and Verdu 2010; Polyanskiy 2013 (PDF only); Spjotvoll 1972; Westfall et al. 1998; the appendices of 2302.07225; 2609.37344.
- Semantic Scholar refused (HTTP 429). OpenAlex refused at first and then answered. The arXiv query "Fano and differential privacy" failed (HTTP 429). No Google Scholar, OpenReview or eprint.
- "[read]" is mostly reading of extracted theorem statements and nearby text, not of full papers. A remark deep in an appendix can be missed.
- The IT literature on list decoding is large. A paper with E1's worst-family form under another name can exist.
