# codex review (extraction check), 23 December 2026

> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review. The list of claims that the reviewer checked is `reviews/claims_scan3_extraction.md`; its claim names differ from the theorem names of the final document.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

## Summary (final message of the reviewer)

Referee report

| Claim | Prior art | Correctness |
|---|---|---|
| E1 | Partly known | Correct with endpoint construction |
| E1′ | Easy deduction | Correct for positive μ and interior budgets |
| E2 | Partly known | Correct with variable budgets and alphabets |
| E3 | Easy deduction | Correct |
| E4 | Easy deduction | Equal suprema, subject to stated conditions |
| E5 | Partly known | Correct for fixed copy counts with identifiable records |

All 2,560 E3 linear programs passed, including exact rational certificates. The additional checks passed for 3,780 replacement-law pairs, 12,000 add/remove edges and 80 discovery thresholds.

The report documents counterexamples, proof gaps, source coverage and unread materials. Semantic Scholar was rate-limited. OpenAlex identified two citing papers, both checked.

No project files outside `scratch/night4/codex_ext/` were modified.

## Full report

| Claim | Prior-art verdict | Closest source with date | Correctness verdict | Collision risk |
|:---|:---|:---|:---|:---|
| E2 | PARTLY KNOWN | [Che, Xu & Yuan, Remark 5.4](https://arxiv.org/html/2608.27782v1), 27 Aug 2026. [Swanberg et al., Theorem 3.2](https://arxiv.org/html/2507.08158v2), 1 Jun 2026 | Both bounds hold. The uniform value is attained. The equivalence requires variable budgets and alphabets. | High. An explicit open problem. Pure DP is already covered. |
| E1 | PARTLY KNOWN | [Che et al., Eq. (4), Lemma 5.2 and Remark C.6](https://arxiv.org/html/2608.27782v1), 27 Aug 2026. [Kurri et al., Eq. (12)](https://arxiv.org/html/2209.13862v2), 7 Dec 2023 | Exact for positive integer budgets in the planted experiment below. Zero baseline probabilities need a separate construction. | High. Both the question and the optimization are public. |
| E1′ | FOLLOWS EASILY FROM A NAMED SOURCE | [Che et al., Theorem 5.1](https://arxiv.org/html/2608.27782v1), 27 Aug 2026, and the [Gaussian power allocation calculation of Dobriban et al.](https://arxiv.org/html/1504.02935v1), 12 Apr 2015 | Correct for positive Gaussian parameter and an interior budget, given E1. | High. One multiplier gives the formula. |
| E5 | PARTLY KNOWN | [Dong, Roth & Su, Theorem 2.14](https://arxiv.org/html/1905.02383v3), 30 May 2019. [Che et al., Section 4](https://arxiv.org/html/2608.27782v1), 27 Aug 2026 | Exact for each fixed copy count. The patient interpretation needs a condition on the records. | Medium. The group bound is standard. I found no joint list construction for all secrets. |
| E3 | FOLLOWS EASILY FROM A NAMED SOURCE | [Ghazi et al., Theorem 3, LP2](https://arxiv.org/html/2102.06062v2), 26 Oct 2021. [Kairouz et al., Theorem 18](https://arxiv.org/html/1407.1338v3), 19 Nov 2015 | Correct, including diagonals below δ. Exact certificates verified. | High. A positive part and rescaling reduce it to LP2. |
| E4 | FOLLOWS EASILY FROM A NAMED SOURCE | [Hayes et al., Definition 3.1 and Eq. (2)](https://arxiv.org/html/2410.19482v3), 20 Mar 2025. [Che et al., Definition 3.3](https://arxiv.org/html/2608.27782v1), 27 Aug 2026 | Equal suprema. Maxima require existence. Completions must be mutually exclusive. | High. The threshold inversion is published. |

## Scope of the equalities

I use finite secrets, integer $m\ge1$ and a secret-oblivious attack. I condition on a fixed public context. The mechanism can encode a finite list in the released model. In the oracle of [Definition 3.3](https://arxiv.org/html/2608.27782v1), a distribution on a padded list of distinct completions suffices. The attacker can inspect every relevant conditional probability. The release includes all randomness that must persist across prompts.

The lower bounds use a fixed remainder $B$, or a prefix reserved for the planted records. For fixed multiset $B$, count only multiplicities in excess of those in $B$. One edit changes at most one such count by one under add/remove. Under replacement, the construction in E2 checks every pair of possible output laws. These choices give valid global mechanisms. They suffice when the extremum includes the planted instance.

There is a quantifier issue if the remainder is prescribed, random and hidden. [Che et al., Appendix C, assumption A1](https://arxiv.org/html/2608.27782v1) allows a random remainder. Independence alone does not ensure a unique prefix. Take two uniform secrets, one guess and one independent uniform background record with the same prefix. Give the algorithm only the unordered multiset. When the multiset is mixed, either secret is equally likely. This happens with probability $1/2$. Even full disclosure succeeds with probability at most $3/4$. At $e^\varepsilon=4$, E1 gives $7/8$ and E2 and E3 give $4/5$ in the reserved experiment. This example concerns a stronger assertion of attainment for every hidden background law. The upper bounds still apply after conditioning.

## E1 and E1′

Let $E_z$ denote inclusion in the output list. Fold attack randomness into the output. With the record absent, $a_z=Q(E_z)$ and $\sum_z a_z=\mathbb E_Q|\Lambda|\le m$ after removing duplicates. With it present, $P_z(E_z)\le g(a_z)$. This is exactly the test step in [Che et al., Appendix C, Eq. (4)](https://arxiv.org/html/2608.27782v1). Keeping its individual levels gives the proposed upper bound. Continuity and compactness give an optimizer.

**List realization.** The polytope $[0,1]^N\cap\{\sum a_z\le m\}$ has only integral vertices. Two fractional coordinates allow opposite perturbations. A single fractional coordinate leaves slack because $m$ is integral. Thus a convex combination of incidence vectors gives $Q$. This covers every budget. Equivalently, pad to equality with dummy symbols, apply [Kurri, Kosut & Sankar, Lemma 2](https://arxiv.org/html/2108.08774v1), then erase the dummies.

**The singular case.** Fix two kernels $H_z,F_z$ supported on hits and misses. Use the conditional laws of $Q$ whenever defined. For $a_z=0$ take $H_z$ concentrated on the singleton $\{z\}$. For $a_z=1$ use an arbitrary miss, such as the empty list. Write

$$R_z(t)=tH_z+(1-t)F_z,\qquad Q=R_z(a_z),\qquad P_z=R_z(g(a_z)).$$

In particular $P_z$ can put mass $g(0)>0$ on a $Q$-null list. A likelihood ratio with respect to $Q$ alone cannot do this.

For $u\le v\le g(u)$ the Bernoulli pair with parameters $u,v$ satisfies symmetric $f$-DP. For the forward test the only nontrivial upper vertex is $(u,v)$. The reverse vertex is $(1-v,1-u)$. Symmetry gives $f(1-v)\le u$ since $1-v\ge f(u)$ and $f(f(u))\le u$ for the generalized inverse. Concavity bounds the chords, including vertical endpoint segments. This also follows from [Awan & Vadhan, Lemma 4.1](https://arxiv.org/html/2108.04303v4). Applying the same two kernels preserves privacy for this pair.

Release $P_z$ when there is exactly one relevant record and its secret is $z$. Use $Q$ otherwise. An edit outside the prefix preserves the law. A relevant edit takes the count between zero and one, one and two, or two successive counts at least two. No add/remove edge links different singleton secrets. Every success probability is attained at once.

For $m\ge|\operatorname{supp}\pi|$ the value is one. For $m=0$ the real value is zero. The displayed program then gives $g(0)$, so that extension fails when $f(0)<1$.

**Gaussian form.** For $\mu>0$ set $t=\Phi^{-1}(a)$. Then $g(a)=\Phi(t+\mu)$ and $g'(a)=\exp(-\mu t-\mu^2/2)$. The derivative decreases strictly from infinity to zero. For positive masses and $0<m<N$ all coordinates are interior. Equating $\pi_zg'(a_z)$ to the common multiplier $\lambda$ gives

$$t_z=\log(\pi_z)/\mu-L-\mu/2,\qquad L=\log(\lambda)/\mu.$$

The sum of the $\Phi(t_z)$ decreases continuously from $N$ to zero as $L$ increases. This proves uniqueness and the stated value. [Dobriban et al., Eqs. (1) and (2)](https://arxiv.org/html/1504.02935v1) allocate Gaussian test levels for different effects. Here the effects coincide and the prior weights multiply the powers. The DP interpretation uses E1. For $\mu=0$ the value is $\kappa$. Zero prior masses can be discarded. A saturated budget needs no finite multiplier.

For strictly concave increasing $g$ and $m$ below the support size, equality with $g(\kappa)$ requires constant $a_z$ on the support by Jensen. Their common value must be $\kappa$. The budget forces $\kappa\le m/|\operatorname{supp}\pi|$, hence uniformity on the support. This argument needs strictness.

## E2

**Arbitrary prior.** Draw $i,j$ independently from $\pi$. Let $A_{ij}$ mean that the list contains $i$ and omits $j$. Put $w=\pi(\Lambda)$, and take expectations below under a true secret $Z$ and its attacked release. The two weighted sums are

$$\sum_{ij}\pi_i\pi_jP_i(A_{ij})=\mathbb E[1_{Z\in\Lambda}(1-w)]\ge(1-\kappa)x,$$
$$\sum_{ij}\pi_i\pi_jP_j(A_{ij})=\mathbb E[1_{Z\notin\Lambda}w]\le\kappa(1-x).$$

The diagonal events are empty. Apply the ordered privacy inequality to each event and Jensen to the second sum. This proves E2 for every prior. Repeated guesses, ties and zero masses cause no change.

**Uniform prior.** Average over distinct ordered pairs instead. Given a hit, at least $N-m$ of the other $N-1$ secrets are absent. Given a miss, at most $m$ of them are present. Thus $A\le g(B)$ is necessary, where

$$A=x(N-m)/(N-1),\qquad B=m(1-x)/(N-1).$$

For $1\le m<N$ the largest feasible $x$ exists and is at least $m/N$. The left side increases strictly and the right side decreases weakly. The optimum is one exactly when $g(0)\ge(N-m)/(N-1)$. If zero budgets are admitted, the actual risk is zero. For $N>1$ the proposed uniform formula at $m=0$ would give $(N-1)g(0)/N$.

For that $x$, law $P_i$ chooses a uniform size-$m$ list containing $i$ with probability $x$. Otherwise it chooses a uniform size-$m$ list omitting $i$. For $i\ne j$ the masses on lists containing only $i$ of the pair are $A,B$ under $P_i,P_j$. On lists containing only $j$ they are $B,A$. On both and neither the two laws agree pointwise. Each exclusive class has a constant density ratio where defined. Since $A\ge B$, the upper testing polygon has vertices

$$(0,0),\quad(B,A),\quad(1-A,1-B),\quad(1,1).$$

The first interior vertex satisfies the proposed test. Symmetry handles the other vertex as in E1. The reverse test has the same polygon. This covers singular outputs at $x=1$ and a vanishing middle segment.

Use the exactly-one rule with $U=N^{-1}\sum_i P_i$ on all other datasets. By symmetry $U$ is uniform on size-$m$ lists. For a test $h$, average $P_i h\le g(P_j h)$ over $j$ and use concavity to get $P_i h\le g(Uh)$. Averaging in the other direction gives $Uh\le g(P_i h)$. This checks replacements involving no prefix, several prefix records, a changed secret and unchanged laws.

**Universal threshold.** Define $D_r(t)=t(1-r)-g(r(1-t))$. For $r<1$ this increases strictly in $t$ and decreases weakly in $r$. If $D_{\kappa_0}(\tau)\ge0$, the first bound forces $x\le\tau$. Equality is safe. If $D_{\kappa_0}(\tau)<0$, take $N\to\infty$ and $m=\lfloor N\kappa_0\rfloor$. The exact uniform constraint at $\tau$ converges to a strict inequality in the feasible direction. Continuity gives a feasible $x>\tau$ at some finite $N$. This proves necessity. The factor $N/(N-1)$ requires growing denominators even for rational $\kappa_0$.

This uses the variable budgets of [Che et al., Theorem 5.1(iii) and Appendix C.4](https://arxiv.org/html/2608.27782v1). With fixed $m$ the equivalence fails in general. Take $m=1$, $\varepsilon=0$, $\delta=1/5$, $\kappa_0=1/2$, $\tau=13/20$. E3 bounds all such risks by $3/5$. The proposed test compares $13/40$ with $15/40$ and fails. Fixing the alphabet can also invalidate necessity.

For $0<\kappa_0<1$, $\tau\le g(0)$ fails the test whenever $\tau<1$, including equality at the floor. The endpoint $\tau=1$ is always safe. At $\kappa_0=0$ positive budgets give an empty family. At $\kappa_0=1$ the worst risk is one. For pure DP, put $u=\kappa_0(1-\tau)$ and $v=\tau(1-\kappa_0)$. Since $u+v\le1$ and $v\ge u$ at the critical point, $v=e^\varepsilon u$ lies on the lower-level linear branch of $g$. The largest safe baseline is $\tau/(\tau+e^\varepsilon(1-\tau))$. Every smaller baseline is safe too.

## E3

Write $r=e^\varepsilon\ge1$ and $0\le\delta\le1$. Fill abstentions with a guess. Let $p_{ij}$ be the probability of reporting $j$ on input $i$ and $d_j=p_{jj}$. For $\delta<1$ set

$$t_j=(d_j-\delta)_+/(1-\delta).$$

Singleton events give $p_{ij}\ge(1-\delta)t_j/r$ for $j\ne i$. In every row with $d_i\ge\delta$ this yields $t_i+r^{-1}\sum_{j\ne i}t_j\le1$. In particular it holds at a largest $t_i$ if any entry is positive. That row maximizes the left side since $r\ge1$. Thus **every** row satisfies [Ghazi et al., LP2, Eqs. (4) and (5)](https://arxiv.org/html/2102.06062v2). The all-zero case is immediate. Also $d_i\le\delta+(1-\delta)t_i$, including when $d_i<\delta$.

For completeness, sort the $t_i$ in prior order to maximize the objective. Set $t_{N+1}=0$. The largest-row constraint gives $\sum_k(r+k-1)(t_k-t_{k+1})\le r$. Summation by parts bounds $\sum_i\pi_it_i=\sum_k\Pi_k(t_k-t_{k+1})$ by $\max_k r\Pi_k/(r+k-1)$. This includes $r=1$.

Reveal the true secret with probability $\delta$. Otherwise apply RRWithPrior at an optimizing $k$. Within the top $k$ the true label has weight $r$ and each other label weight one. Outside the top $k$ report a uniformly random top label. The latter branch is pure DP. The reveal branch costs at most $\delta$ on any event. A mixture of the input laws handles every background dataset by linearity. The achieved value is precisely E3. At $\delta=1$ direct release suffices.

If a positive-mass diagonal were below $\delta$, the objective bound would be strict. A zero-mass diagonal may be smaller. For $\pi=(1,0)$ the constant first guess is optimal with second diagonal zero. No decomposition of arbitrary approximate-DP channels into a common pure part is needed.

## E4

Take $n\ge1$ integral, $0<p\le1$ and a fixed public prefix. The probabilities $q_z$ concern disjoint exact completions, as for fixed-length suffixes or terminated strings. Condition on the released model. Independent sampling gives $1-(1-q_z)^n\ge p$ exactly when $q_z\ge q_0$. [Hayes et al., Definition 3.1 and Eq. (2)](https://arxiv.org/html/2410.19482v3) give this sampling calculation.

All qualifying secrets fit on one list since their masses sum to at most one. Include all ties. The cap is $\min(N,\lfloor1/q_0\rfloor)$. At $p=3/4,n=2$, two masses of $1/2$ both qualify. Rounding down after a strict comparison would lose both. At $p=1$ the cap is one. At $p=0$ all secrets qualify and the reciprocal formula is undefined.

Conversely, run the list attack once as post-processing. Pad its set to the cap and release a model uniform over that set. Every listed secret qualifies. Sampling must reuse this same model. Averaging list probabilities before testing the threshold would change the experiment. The upper direction uses access to exact probabilities, as in Definition 3.3. The lower direction needs the postprocessor to have the same public information and to be allowed to release these models.

Both directions give equal suprema. Whenever one maximum exists the other exists. Closure alone cannot guarantee existence. The union of all finite pure-DP budgets is closed under post-processing. On two uniform secrets with one guess under replacement its supremum is one, approached by randomized response. Perfect success would give disjoint supports and violate every finite budget. Overlapping prefix events would also break the counting proof. One deterministic string can start with several different shorter strings.

## E5

Fix $k\ge1$. Deleting the $k$ planted copies one at a time gives $P_z(E_z)\le g^{\circ k}(Q(E_z))$. This is the event form of [Dong, Roth & Su, Theorem 2.14](https://arxiv.org/html/1905.02383v3). Iteration preserves continuity, concavity and monotonicity. The E1 upper argument applies. [Che et al., Lemma 4.4](https://arxiv.org/html/2608.27782v1) already attain a scalar pure-DP optimum for the difference of two score expectations. Their objective is $\max_a(g^{\circ k}(a)-a)$. E5 couples the levels of many tests through one list.

Choose a maximizing vector for this $k$ and one common $Q$ from E1. Use the same $H_z,F_z$ at every depth. Define $P_{z,j}=R_z(g^{\circ j}(a_z))$ for $0\le j\le k$. All depth-zero laws equal $Q$. Successive depths form a private pair by the Bernoulli argument, even at a zero baseline or after saturation.

On an arbitrary dataset count the relevant records of each secret. At a tie for largest count output $Q$. At a unique leader $z$ output $P_{z,j}$, where $j$ is the lead over the second count capped at $k$. Include a zero competitor for a singleton alphabet. One insertion or deletion changes the lead by at most one. A unique leader cannot change directly to another unique leader. A step into a tie starts at lead one. This verifies every mixed dataset edge. With $k$ copies of $z$ the lead is $k$, as required.

This is one mechanism for all secrets for each fixed $k$. The same construction realizes the entire sequence for any fixed baseline vector. The optimizing vector can depend on $k$. For example, for two unequal positive masses under GDP, $m=1$ gives $a_1=\Phi(\log(\pi_1/\pi_2)/(2k\mu))$. A common list rule with fixed null marginals cannot maximize all those problems.

Copies may be different records if each is assignable to its secret by a fixed disjoint labeling. Arbitrary patient bundles need not have this property. Take two possible bundles $\{b,u\}$ and $\{b,v\}$ with a shared record $b$. The two laws have a common one-deletion neighbor $\{b\}$. With uniform secrets, one guess and $e^\varepsilon=2$, E1 gives at most $g(1/2)=3/4$. E5 with two copies predicts $g(g(1/2))=7/8$. The latter remains an upper bound for this broader setting.

## Independent checks

**E3.** I ran [check_e3.py](check_e3.py) against the full channel LP. Variables were all $N^2$ transition probabilities. Each row sums to one. For every ordered pair of distinct inputs and every nonempty proper output subset $S$, the LP imposed $P_i(S)-rP_j(S)\le\delta$. Its objective was the prior-weighted diagonal. There was no symmetry constraint, diagonal floor or mixture restriction.

I used $N=2,\ldots,6$. Priors were all distinct sorted normalizations of nonzero weight vectors with entries in $\{0,1,2,7\}$. I crossed $r\in\{1,5/4,2,7\}$ with $\delta\in\{1/1000,1/5,3/4,1\}$. SciPy HiGHS dual simplex used primal and dual tolerances of $10^{-10}$. Across 2,560 solves, the maximum absolute objective discrepancy was $2.78\cdot10^{-13}$ or less. In 1,408 solves a diagonal was below $\delta$ by more than $10^{-9}$. Each such coordinate had zero mass.

I also verified exact rational primal and dual certificates for every case. On the primal side the sum of positive differences tests all events. On the dual side put $c=\max_k\Pi_k/(r+k-1)$ and $w_i=(\pi_i-c)_+/(r-1)$ for $r>1$. For $r=1$ put $c$ on the first row. The code checks $\sum w_i=c$ and $0\le\pi_j-rw_j\le c-w_j$. Price row $i$ at $rw_i$. For each column $j$, distribute $\pi_j-rw_j$ over singleton inequalities $p_{jj}-rp_{ij}\le\delta$ with individual prices at most $w_i$, $i\ne j$. This covers every objective coefficient. The exact cost equals the primal value.

**E1, E2, E4 and E5.** I ran [check_lists.py](check_lists.py) with rational arithmetic. Six power curves covered identity, pure DP, total variation, intersecting constraints, a large singular mass and unrestricted release. For $2\le N\le8$ and every $1\le m<N$, 3,780 unordered pairs passed in both directions, including the background law. For each affine upper line $s a+b$ the check used $\sum_L(P(L)-sQ(L))_+\le b$. This tests all events and all randomized tests.

The count construction passed 12,000 edges in both directions. Four counts ranged from zero to four, with depth capped at three. The null marginals were $(1,2/3,1/3,0)$ with budget two. I also checked 80 exact reciprocal ties for E4, using $1\le n\le8$ and reciprocals from one through ten. These are finite checks. The proofs above cover general trade-offs.

## Source audit, 23 December 2026

Dates in the table are arXiv version dates. A partial verdict identifies some published components. I found no source stating the remaining full DP theorem in those rows. An easy deduction is a judgment about the proof needed to obtain the claim. It does not imply the source printed that claim.

### Source paper and citations

I checked the [submission history](https://arxiv.org/abs/2608.27782). It listed only v1. In the [HTML paper](https://arxiv.org/html/2608.27782v1) I read Definition 3.3, the group and extraction statements in Sections 4 and 5, the sampling discussion, Section 9, and the relevant proofs and remarks in Appendix C. In particular, Remark C.6 asks about attaining the scalar bound. Section 9 also asks for the fixed-profile extremum. Remark 5.4 and Remark C.5 leave the replacement threshold open. The paper distinguishes fixed emission protocols from optimal attacks. I found no reciprocal-floor theorem there.

The [OpenAlex citation query](https://api.openalex.org/works?filter=cites:W7204802916) returned two works. Separate searches for the arXiv number and the distinctive subtitle recovered the same two citing works. I searched both HTML texts and read the citing passages.

* [Che & Xu, 1 Sep 2026](https://arxiv.org/html/2609.01944v1), Section 1, cites it in a discussion of accountant assumptions. The paper studies dependent sampling.
* [Noor, Lyu & Jiang, 23 Nov 2026](https://arxiv.org/html/2611.31581v1), Sections 1 and 2, cites the distinction between memorization signals and recovery. It studies frequency-conditioned audits.

Neither passage supplies a proof of E1 to E5. Semantic Scholar returned HTTP 429. I could not verify that other indexes contain no additional citations.

### Reconstruction and replacement

* [Balle, Cherubin & Hayes, 2022](https://arxiv.org/html/2201.04845v2), Theorem 2 and Corollaries 3 and 4. I read the Rényi, pure and concentrated DP bounds using the best oblivious success probability.
* [Hayes, Mahloujifar & Balle, 2023](https://arxiv.org/html/2302.07225v3), Theorems 2 and 7, also [v1, Theorem 6](https://arxiv.org/html/2302.07225v1). The dominating pair acts on one baseline. [Kaissis et al., 2023](https://arxiv.org/html/2307.03928v1), Theorem 1, gives the testing-power version $g(\kappa)$.
* [Guo et al., 2023](https://arxiv.org/html/2210.13662v2), Theorem 1 and generalized Fano discussion. They bound Rényi information and use a multiple-hypothesis converse. [Kulynych et al., 4 Feb 2026](https://arxiv.org/html/2507.06969v4), Theorems C.1 and D.1, give baseline bounds for both adjacencies and a separate binary Bayes-risk result.
* [Swanberg et al., v2](https://arxiv.org/html/2507.08158v2), Theorems 3.2 and 3.3 and the appendix on worst-case priors. Use one target and the indicator of inclusion. Theorem 3.2 gives $r w/(1+(r-1)w)$ for list mass $w$. Taking $w\le\kappa$ gives E2's pure upper bound. The additive privacy-profile term in Theorem 3.3 does not give the two distinct-pair factors of E2.
* [Wang et al., 27 Jul 2016](https://arxiv.org/html/1607.08025v1), Definition 2.1, Eq. (5). Their subset law assigns lists containing the secret $r$ times the weight of the rest. Its hit probability is $rm/(rm+N-m)$. Combined with Swanberg this settles the uniform pure case and the pure threshold by density. I found no corresponding general symmetric-$f$ result in these works.
* I checked [Tudor Cebere's publications](https://tudorcebere.github.io/). I searched the HTML of [hidden-state auditing](https://arxiv.org/html/2405.14457v3), [causal membership inference](https://arxiv.org/html/2602.02819v6), [library auditing](https://arxiv.org/html/2602.17454v1) and [zero-run auditing](https://arxiv.org/html/2605.14591v3). I read the last paper's Theorems V.1 and VI.1. Its bounded guesses concern multiple membership decisions. The request gave no specific Cebere title.
* [Cairney-Leeming, Bombari & Mondelli, 29 Sep 2026](https://arxiv.org/abs/2609.37344) was **abstract only**. Both arXiv HTML addresses returned 404. The abstract describes a dimension-dependent zCDP transition. I could not check the proofs.
* Other inspected passages were [Guerra-Balboa et al., Theorems 4.2 and 4.3](https://arxiv.org/html/2603.12142v1) on risk differences, [Margaryan & Gupta, Proposition 4.1 and Theorem 4.5](https://arxiv.org/html/2607.04209v2) on Gaussian MAP and local balls, [Ganesh et al., Lemma 3.2](https://arxiv.org/html/2506.00201v1) on secret reconstruction, and [Su et al., Game 1 and Theorem 8](https://arxiv.org/html/2511.03213v1) on guessing a position after shuffling. I also screened the statements on [reconstruction from gradients](https://arxiv.org/html/2402.12861v2), [substitution auditing](https://arxiv.org/html/2511.21804v2), [inclusion belief](https://arxiv.org/html/2608.30473v1) and [posterior disclosure](https://arxiv.org/html/2507.09699v1).

### Information flow, list decoding and labels

* **The same optimization does occur.** In [Kurri, Sankar & Kosut, Definition 6, Eq. (12)](https://arxiv.org/html/2209.13862v2), fix the guessed variable to have law $\pi$. The denominator optimizes a gain of the chance of inclusion in $m$ guesses. Take that gain to be $1-f$. Padding costs nothing for nondecreasing gain. [Kurri, Kosut & Sankar, 19 Aug 2021](https://arxiv.org/html/2108.08774v1), Lemma 2 and Eqs. (18) and (19), give the exact inclusion polytope and multiplier calculation for a power gain. I also checked the [earlier general-gain version, Section V](https://arxiv.org/html/2209.13862v1). The DP step missing from this formulation is the simultaneous realization of the levels and powers by neighboring datasets.
* I read [Alvim et al., 2011, Theorems 4.1, 5.1 and 5.2](https://arxiv.org/html/1103.5188v3) and checked the [related graph treatment](https://arxiv.org/html/1109.6761v1). The complete graph yields the uniform one-guess pure value $r/(r+N-1)$. I read the abstract and indexed author-page excerpts for [Barthe & Köpf, 2011](https://doi.org/10.1109/CSF.2011.20) and the [2012 gain-function paper](https://doi.org/10.1109/CSF.2012.26), including the latter's $k$-tries passage. Those excerpts concern domain bounds and the list gain $1_{z\in L}$. The full papers were not read.
* [Cuff & Yu, Theorem 1](https://arxiv.org/html/1608.03677v1) relates mutual-information privacy to DP. [The QIF analysis of local DP, Theorems 1 to 3](https://arxiv.org/html/2210.12916v2) studies lift capacity. [Issa, Wagner & Kamath, Theorem 4](https://arxiv.org/html/1807.07878v1) allows multiple guesses in maximal leakage. Maximizing over auxiliary secrets removes the fixed prior of E1 and E3. I inspected [pointwise leakage and list gains](https://arxiv.org/html/2205.04935v2), [extremal pointwise mechanisms](https://arxiv.org/html/2310.07381v1) and [one-guess additive masks](https://arxiv.org/html/2611.16066v4). Their constraints differ from the replacement channel LP.
* [Asadi Kangarshahi & Guillén i Fàbregas, 2021, Theorem 1](https://arxiv.org/html/2110.14608v1) gives a binary-test converse for a given observation experiment. E2 optimizes over all pairwise private experiments. [Torkamani et al., Theorems 2 and 3](https://arxiv.org/html/2203.15429v1) solve binary path problems under pure DP. [Awan & Vadhan, Lemma 4.1](https://arxiv.org/html/2108.04303v4) supplies the binary edge criterion for E5. The simultaneous extension to mixed datasets is the extra step.
* I checked both [Ghazi et al., v1, Lemma 4](https://arxiv.org/html/2102.06062v1) and [v2, Theorem 3 and LP2](https://arxiv.org/html/2102.06062v2). They give E3 for $\delta=0$. [Kairouz, Oh & Viswanath, Section 5, Theorem 18](https://arxiv.org/html/1407.1338v3) gives the reveal-or-randomize experiment for **binary** approximate DP. Applying the Bayes decision rule gives E3 for $N=2$ and any prior. I found no explicit all-$N$ positive-$\delta$ formula.
* I inspected [label regression, Theorem 5](https://arxiv.org/html/2212.06074v3), the [2024 label mechanism](https://arxiv.org/html/2405.15150v1), [label learning limits, Theorems 1 and 2](https://arxiv.org/html/2502.14309v2), and [BlockRR, Sections 2 to 4](https://arxiv.org/html/2602.03277v1). The $\delta$ in BlockRR Definition 2.6 is a regression tolerance. I checked [Nam, Park & Lee, Eqs. (72) to (78)](https://arxiv.org/html/2605.02319v2) and [Ravi, 17 Dec 2026, related work and Definition 1](https://arxiv.org/html/2612.28090v1). Both use pure LDP for the relevant multiple-hypothesis problems.

### Recent public files and search limits

I searched file contents in memory on 23 Dec 2026. I read matching passages and statements. I did not review every proof line by line.

* [Continuable Intelligence](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems). All 184 problem READMEs and all 184 Lean READMEs. I also searched all 23 Markdown and Lean files in the subsampled Gaussian folder, counting its READMEs again. I did not read every Lean file in the other 183 folders.
* [mfine15](https://github.com/mfine15/dp-theory-verified). All 32 TeX manuscripts, 51 Lean files and 46 Markdown files. [Google DeepMind](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/InformationTheory/DifferentialPrivacy). All 48 Lean files under DifferentialPrivacy plus nine related InformationTheory files. I checked the matching pointwise leakage statements. [Drew Stone](https://drewstone.github.io/research/) and the [shuffling proof page](https://drewstone.github.io/research/shuffling-stronger-clones) were searched as rendered text. No matching extraction result surfaced.
* [Zenodo](https://zenodo.org/). The creation-date interval was 23 Sep through 23 Dec 2026. I searched differential privacy, differentially private, f-DP and randomized response. A targeted query combined differential privacy with extraction, guessing, reconstruction, vulnerability, Bayes, optimal or label. I also queried the arXiv identifier and the names Vats, Shvets, Rudd and Pouly. The five topical searches yielded 602 distinct complete metadata records, 542 with descriptions. Two more records, 25013309 and 25460191, were truncated. I searched their available text. I searched 27 standalone Markdown, TeX or Lean files from privacy-related records, and the source of [the extraction notebook](https://zenodo.org/records/23485342). It demonstrates a count model. I checked the descriptions of [TradeOff-Lean](https://zenodo.org/records/25511847), [ShuffleTradeOff-Lean](https://zenodo.org/records/25511848) and [categorical channel design](https://zenodo.org/records/24484163), plus [Shvets's related paper](https://arxiv.org/html/2603.21197v2). I searched 14 source and text files in [Rudd's repository](https://github.com/tavisrudd/private-multisampling). The two linked Vats repository API lookups returned 404. Zenodo archives and PDF attachments were not read.
* General web, arXiv full-text search and OpenAlex searches included the title, subtitle and identifier, with proof, resolved, counterexample and Lean. I repeated the search using tight, exact, extraction, replacement, nonuniform prior, list budget, f-DP, optimal guessing, Bayes vulnerability, water filling, multiple guesses, k-tries, RRWithPrior, approximate label DP, group privacy and discoverable extraction. The second pass connected E1 to the multiple-guess gain denominator and E2 to the subset mechanism.

**Not read.** I did not read eprint.iacr.org, OpenReview or Project Euclid. I saved no downloaded material and used no bot-check workarounds. Unindexed work, very recent citations and sources available only in unread formats remain possible collisions.
