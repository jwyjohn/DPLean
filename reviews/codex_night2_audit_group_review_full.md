> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

# Referee report on candidates 1, 2, 3 and corollary 4

| Claim | True? | New? | Fair? | Level |
| :--- | :--- | :--- | :--- | :--- |
| 1. Exact worst upper tail for a fixed cap on guesses | Yes, maximum attained for each threshold | Likely for the closed form and witness. The upper bound is implicit in published inequalities | Yes for a single DP pair and count statistic. Selection of the cap needs separate calibration | Main theorem of a workshop paper |
| 2. Algorithm 1 has an all-orders floor of $\rho/2$ | Yes, even for the stated one direction | Plausibly new application of known product-normal tails | Calling this a negative answer to the June 2023 question overstates it | Short note |
| 3(a). Group order and coefficient | Yes for $1<\beta\le\beta_k$ | Direct iteration of known weak triangle inequalities. Explicit formula may be new | Fair with the one-order qualification | Solid lemma |
| 3(b,c). Critical supremum and failure at every larger order | Yes for $\epsilon>0$ | Plausible. These are the main novelty of 3 | Fair for a universal conversion over unrestricted mechanisms with paths of length $k$ | Main theorem of a workshop paper together with 3(a) |
| 4. Exact ordered reconstruction of a uniform independent tuple | Yes | Pure case known. Approximate case possibly new | Corollary only. The data assumptions are decisive | Remark |

The grades concern the submitted claims. I would reject each as a standalone top-venue theory submission. Candidate 1 has the strongest immediate application. Candidate 3 has the cleanest optimality statement. The stronger result in the separate proof for Algorithm 1 changes the assessment of that problem substantially. The source review and independent computations document the basis for the novelty judgments and comparisons. Priority remains uncertain.

## Findings by severity

**Major, problem statement.** [Pujol and Desfontaines, 26 June 2023](https://differentialprivacy.org/open-problem-better-privacy-guarantees-for-larger-groups/) allow a nontrivial improvement for Algorithm 1 or another mechanism satisfying a relative-error requirement. A constant floor permits improvement. Section 2 below proves the floor. The additional proof shows that for fixed positive noise parameters the optimal bidirectional budget equals that floor for all sufficiently large counts. This gives a positive factor-of-two improvement and excludes a vanishing budget for Algorithm 1.

**Major, statistical validity.** In candidate 1 the cap $r$ is specified before observing the audit. A threshold may depend on the null parameters. The extremizer generally depends on that threshold. Conditioning on the reported count of guesses can consume privacy. Substituting the observed count for a fixed cap can give a false test even when the count is marginally independent of the secrets. Section 1.5 gives an exact replacement and a counterexample. Selecting the most favorable audit after scoring the true labels is a separate multiple-testing problem.

**Major, scope of optimality.** Candidate 3 requires a nonempty path, valid orders, finite input order, and positive budget for the two lower bounds. At a fixed positive budget the coefficient is exact at the endpoint. Below it the same bound is valid but strictly exceeds the supremum. A full RDP curve or a specific mechanism supplies extra information. The example comparing accounting methods measures the quality of two conversions.

**Moderate, proof obligations.** The bounded test must be independent of the changed secret after fixing the ordered comparison. It needs values at both endpoints. The privacy cost is paid once per coordinate after averaging. For 3 the common support and the zero Hölder weight at the critical order need explicit treatment. A sequence of mechanisms approaching the privacy constraint from an unspecified side cannot certify a supremum over feasible mechanisms. Section 3 gives feasible examples at every step.

**Moderate, comparisons.** The nearest upper-bound antecedent for 1 is [Mahloujifar, Melis and Chaudhuri, Theorem 9](https://arxiv.org/pdf/2410.22235). Their full family of subset constraints already implies the extremal value once optimized. The numerical gain is over their particular recursion. The comparison to [Steinke, Nasr and Jagielski](https://arxiv.org/pdf/2305.08846) concerns Corollary 5.4 within the more general Theorem 5.2. The sharp order for $\alpha=2k$ tends to $2.54149\ldots$ as $k\to\infty$. It depends on $k$.

## 1. Exact one-run audit

### 1.1 Model and statement

Let $I,A$ be finite sets, $|I|=m$, $|A|=K\ge2$, $1\le v\le r\le m$ integers. Write $E=e^\epsilon$ for finite $\epsilon\ge0$ and let $0\le\delta\le1$. The secret $U$ has probability $K^{-m}$ at every $u\in A^I$. For every ordered pair $u,u'$ differing only at one coordinate, including substitutions between any two distinct symbols, and every measurable event $S$, assume

$$M_u(S)\le E M_{u'}(S)+\delta.$$

An auditor is a Markov kernel from the observed output to $T\in(A\cup\{\bot\})^I$. It has no other access to $U$. Any side information seen by the auditor is included in the protected output, or fixed independently with the conditional assumptions satisfied. The entries of $T$ may have arbitrary dependence. Put $N=\#\{i:T_i\ne\bot\}$, $W=\#\{i:T_i=U_i\}$. Assume $N\le r$ almost surely. Uniform full support makes this equivalent to the same property under every input.

Put $p=E/(E+K-1)$, $q=p/(1-p)=E/(K-1)$, $b_j=\binom rj p^j(1-p)^{r-j}$, $B=\sum_{j=v}^r b_j$. Then

$$
\max_{M,T}\Pr(W\ge v)=\min\left(1,B+m\delta\,\frac{B(1-B)}{v b_v}\right). \tag{1}
$$

The maximum is over all output spaces, or any class allowing the finite guess channel constructed below. A fixed mechanism has the upper bound. All $b_j$ for $0\le j\le r$ are positive, and $0<B<1$. The trivial tail is one at $v=0$ and zero at $v>r$, covering $r=0$ separately. For a real threshold use its ceiling.

### 1.2 DP tests and the finite inequality

For probability rows $P,Q$ on a finite space, DP in one direction is equivalent to $\sum_y(P_y-EQ_y)_+\le\delta$, by taking the event of positive differences. Thus for any $0\le g\le H$,

$$\sum_y P_y g(y)\le E\sum_y Q_y g(y)+\delta H.$$

On a general space integrate the event inequality for $\{g>t\}$ over $0\le t\le H$. Taking $g$ equal to the kernel probability of any event of guesses proves DP of the composed finite channel. This handles private randomness of the auditor. Equivalently, adjoining an independent random seed preserves DP by integration over the seed. A hidden random choice shared with the mechanism need not be independent of the protected output and requires its own joint guarantee.

For the padding argument, fix an order on $I$ and a symbol in $A$. Map every admissible vector to one with exactly $r$ guesses by filling the first $r-N$ blanks. Define the map arbitrarily with $r$ guesses on impossible vectors. This deterministic postprocessing only increases the score on the support. Equality of the two optimization problems follows also from inclusion of the exact-count class. The proof below works directly with $N\le r$.

Let $h:\mathbb N\to[0,H]$ be zero outside $1,\ldots,r$, in particular $h(0)=h(r+1)=0$. Fix $i$, the other secrets $z$, and $a\ne b$ in $A$. Write $P_a$ for the guess law at $(z,a)$, and $W_{-i}$ for the score off $i$ computed from $z$ and the guesses. Apply the bounded inequality from $P_a$ to $P_b$ to

$$g_a(T)=\mathbf1_{\{T_i=a\}}h(1+W_{-i}).$$

This is the same test on both inputs. Average over the $K(K-1)$ ordered pairs. On the left each $a$ occurs $K-1$ times and $1+W_{-i}=W$ on a hit. On the right, for fixed $b$, exactly one $a\ne b$ contributes when $T_i$ is a wrong nonblank symbol. On that event $W_{-i}=W$. The error term stays $\delta H$. Averaging $z$ uniformly gives

$$
\mathbb E[\mathbf1_{\{T_i=U_i\}} h(W)]\le q\mathbb E[\mathbf1_{\{T_i\notin\{\bot,U_i\}\}} h(W+1)]+\delta H.
$$

Independence and uniformity are used in this reindexing. Summing over $i$ gives

$$
\mathbb E[W h(W)-q(r-W)h(W+1)]\le m\delta H, \tag{2}
$$

since $N-W\le r-W$ and $h\ge0$. There is no factorization of the law of guesses.

### 1.3 Explicit solution and maximum of the weights

Write $F_j=\sum_{\ell<j} b_\ell$ on $0\le j\le r+1$, $S_j=1-F_j$. For $1\le j\le r$ put

$$
h(j)=\begin{cases}
B F_j/(j b_j)&j\le v,\\
(1-B)S_j/(j b_j)&j\ge v .
\end{cases}
$$

Both expressions agree at $v$. Put $D_0=D_{r+1}=0$ and $D_j=j b_j h(j)$ otherwise. Then $D_j=B F_j-\sum_{v\le\ell<j}b_\ell$ including the endpoints. Subtract consecutive values and use
$(j+1)b_{j+1}=q(r-j)b_j$ for $j<r$. At $j=r$ the second term is zero. Dividing by $b_j$ gives

$$j h(j)-q(r-j)h(j+1)=\mathbf1_{\{j\ge v\}}-B,\qquad 0\le j\le r.$$

For explicit monotonicity, consecutive binomial ratios give

$$
\frac{F_j}{j b_j}=\sum_{t=1}^j
\frac{q^{-t}}{r-j+1}\prod_{s=1}^{t-1}\frac{j-s}{r-j+1+s},\qquad
\frac{S_j}{j b_j}=\sum_{t=0}^{r-j}
\frac{q^t}{j}\prod_{s=1}^{t}\frac{r-j-s+1}{j+s}.
$$

Empty products equal one. From $j$ to $j+1$, each shared summand on the left increases and a positive summand is added. On the right each shared summand decreases and one disappears. This includes the one-sided cases $v=1,r$. Hence $H=h(v)=B(1-B)/(v b_v)$. Taking expectations in the equation and applying (2) proves the upper bound.

The same proof starts directly from Theorem 9 of Mahloujifar et al. With $P_j=\Pr(W=j)$ their subset inequalities imply $\sum_{j\in J}(j P_j-q(r-j+1)P_{j-1})\le m\delta$ for every $J\subseteq\{1,\ldots,r\}$, by the affine DP testing bound. Use the set of positive summands, then multiply each signed summand by $h(j)\in[0,H]$ and sum. This is (2). Thus the optimal value of their relaxation for this tail also follows once the witness is exhibited.

### 1.4 Exact finite witness and both directions

Draw a uniform $r$-subset $R$ independently. For a word $y\in A^R$ let $j=j(u,y)$ be its score on $R$. On this subset the base mass is $L_u(y)=E^j/(E+K-1)^r$. Exactly $\binom rj(K-1)^{r-j}$ words have score $j$, by choosing the hit positions and then the wrong symbols. The normalization and score law follow by the binomial theorem. For $0\le\lambda\le1$ use the mass

$$
L_u(y)\left(1-\lambda+\frac{\lambda}{B}\mathbf1_{\{j\ge v\}}\right).
$$

This is normalized separately for every input and subset. Release $R$ and $y$, with blanks elsewhere. The tail is $B+\lambda(1-B)$ for every input.

Fix an ordered change $a\to b$ at $i$. If $i\notin R$, the rows agree. Otherwise, with $w$ hits off $i$, the possibilities are as follows.

| Symbol at $i$ | Base ratio old/new | Scores old, new | Positive part of old mixture mass minus $E$ times new |
| :--- | :--- | :--- | :--- |
| $a$ | $E$ | $w+1,w$ | $\lambda L_u(y)/B$ exactly when $w=v-1$, zero otherwise |
| $b$ | $1/E$ | $w,w+1$ | Zero since the multiplier is nondecreasing |
| neither | $1$ | $w,w$ | Zero since $E\ge1$ |

These comparisons of masses also cover zero probabilities at $\lambda=1$. In the reverse comparison exchange $a,b$, so the positive boundary consists of hits of $b$ with $w=v-1$. Both directed costs coincide. The conditional base mass of the boundary is $\binom{r-1}{v-1}(K-1)^{r-v}E^v/(E+K-1)^r=v b_v/r$. The published subsets are disjoint blocks and the fraction containing $i$ is $\binom{m-1}{r-1}/\binom mr=r/m$. Thus the exact directed privacy cost is $\lambda\delta_*$ where

$$
\delta_*=\frac{v b_v}{m B}\in(0,1],\qquad
\lambda=\min(1,\delta/\delta_*).
$$

This proves (1), including $\epsilon=0$, $\delta=0$, $\delta=\delta_*$ and all larger $\delta$. At saturation the mechanism always succeeds.

For a fixed cap, define the p-value at score $w$ by (1) with $v=w$, including value one at zero. It is nonincreasing as a maximum of upper tails. At level $t$ the rejection set is empty or an upper interval beginning at its smallest score $w_0$. Its probability is bounded by the value at $w_0$, hence by $t$. Every attainable cutoff has a witness for that upper tail. This is pointwise exact calibration for monotone count tests. Discreteness precludes equality at every nominal level.

### 1.5 Stronger forms and corollary 4

**Random guess count.** Let $\pi_j=\Pr(N=j)$, and specify a threshold $1\le v_j\le j$ for each $j\ge1$, with no rejection at zero. Write $B_j,H_j$ for the corresponding binomial tail and maximum weight with $r=j$. Put $s_j=\Pr(N=j,W\ge v_j)$. The sharp constraint for maximizing rejection is

$$
\sum_{j\ge1}\frac{(s_j-\pi_j B_j)_+}{H_j}\le m\delta,\qquad s_j\le\pi_j. \tag{3}
$$

Indeed in the bounded test take the weight $h_N/H_N$ if $N$ belongs to the fixed set of indices with positive excess, and zero otherwise. This is a single test of height one. Summation uses the exact $N-W$ and each separate Stein equation. For sufficiency in maximizing the sum, choose any nonnegative excesses $x_j\le\pi_j(1-B_j)$ satisfying $\sum x_j/H_j\le m\delta$. Sample $j$ independently with law $\pi$, then use the witness for cap $j$ with $\lambda_j=x_j/(\pi_j(1-B_j))$ for positive $\pi_j$. Its weighted privacy cost is $x_j/(mH_j)$. This attains the baseline plus those excesses. Thus the optimum at fixed $\pi$ fills the capacities in decreasing order of $H_j$, by exchanging equal amounts of privacy cost. With unspecified $\pi$, maximize the same finite linear objective jointly over $\pi,x$. This characterization concerns the upper frontier.

**A failed plug-in test.** Take $m=4,K=2,\epsilon=0,\delta=1/8$. With probability $1/2$ reveal one uniform coordinate and with probability $1/2$ issue four independent fair guesses. An ordered change costs $(1/2)(1/4)=1/8$. Using the realized cap, the p-value for one hit out of one is $3/4$. For two hits out of four it is $319/384$. At level $319/384$, the rejection probability is $(1+11/16)/2=27/32>319/384$. The event defining the count is observable. Its probability does not depend on the input.

**Lists of symbols.** Each nonblank guess may also be a set of exactly $L$ symbols, $1\le L<K$, with a hit for inclusion. Formula (1) remains exact with

$$
p=\frac{EL}{EL+K-L},\qquad m\delta\ \text{replaced by}\ m\delta\frac{K-1}{K-L}.
$$

For the ordered test insert the indicator that the list contains $a$ and excludes $b$. Summation over pairs counts each hit $K-L$ times and each miss $L$ times. Divide by $K(K-L)$, obtaining the new odds and error. For the witness assign each list weight $E$ on a hit and $1$ otherwise, dividing by $E\binom{K-1}{L-1}+\binom{K-1}L$. The score is binomial. Among lists hitting the old symbol, the fraction excluding the new one is $(K-L)/(K-1)$. This multiplies the two boundary costs by that factor. Lists of size at most $L$ can be filled deterministically.

**Corollary 4.** For an ordered tuple of $k\ge1$ independent uniform records with substitution DP per position, put $m=r=v=k$. Then $B=b_k=p^k$, $H=(1-p^k)/k$ and $\delta_*=1$. The optimum is $\delta+(1-\delta)p^k$. A public release of the whole tuple with probability $\delta$ and independent randomized response otherwise attains it. At least $v$ correct uses (1) with $m=r=k$. This concerns labeled positions with no correlated external information. For instance, if all $k$ records copy a single uniform symbol, even an input-independent constant guess succeeds with probability $1/K$ at $\epsilon=\delta=0$, exceeding $K^{-k}$ for $k>1$. In a comparison via ordinary group privacy the geometric sum at $\epsilon=0$ is $k$, and any resulting probability bound is capped at one.

## 2. Algorithm 1 for larger groups

### 2.1 Exact quantifiers

Fix real $n\ge0$, $\sigma>0$, $r>0$, and independent standard normals $Z,Z'$. Let $M(n)$ be the **law** of

$$Y=(n+\sigma Z)(1+rZ').$$

This has conditional mean $X=n+\sigma Z$ and conditional variance $r^2X^2$ given $X$, including the degenerate case $X=0$. The same $\sigma,r$ are used on the two inputs. Put $\rho=1/(2\sigma^2)$, $P=M(n+1)$, $Q=M(n)$. For every probability pair use

$$D_\alpha(P\Vert Q)=\frac{\log\int (dP/dQ)^\alpha\,dQ}{\alpha-1}\quad(\alpha>1),$$

with value $+\infty$ if absolute continuity fails or the moment diverges. Then

$$
\liminf_{\alpha\to\infty}D_\alpha(P\Vert Q)/\alpha\ge \rho/2,\qquad
\sup_{\alpha>1}\frac{\max(D_\alpha(P\Vert Q),D_\alpha(Q\Vert P))}{\alpha}\le\rho. \tag{4}
$$

In particular every real $v$ satisfying $D_\alpha(P\Vert Q)\le\alpha v$ for all $\alpha>1$ satisfies $v\ge\rho/2$. The upper bound $\rho$ applies to the minimal budget, or as an available choice of budget. An arbitrary valid budget can be larger.

### 2.2 Event proof

Write $a=n/\sigma$, $d=1/\sigma$, $b=1/r$, $c=a+b$. In scaled coordinates $Y/(\sigma r)=AB$ where $A$ has variance one and mean $a+d$ under $P$, $a$ under $Q$. The independent factor $B\sim N(b,1)$ is common. The two latent pair laws are equivalent. Their likelihood ratio in the forward direction is $\exp(d(A-a)-d^2/2)$ with $Q$-moment of order $\alpha$ equal to $\exp(\alpha(\alpha-1)d^2/2)$ by the Gaussian moment formula. Swapping the inputs gives the same moment. Equivalence survives taking images, and the output likelihood ratio is the conditional expectation of the latent ratio given the output. Jensen proves the upper bound in (4).

Use the **observable** event $S_s=\{Y\ge\sigma r s^2\}$ for $s\ge\max(1,a+d,b)$. It has strictly positive probability under both laws. Under $P$, requiring both factors to lie in $[s,s+1/s]$ suffices. Each decreasing density is bounded below by its right-endpoint value, giving

$$
\log P(S_s)\ge L_s=-\log(2\pi)-2\log s-
\tfrac12((s+1/s-a-d)^2+(s+1/s-b)^2).
$$

Under $Q$, $AB\le(A+B)^2/4$, so $S_s$ implies $|A+B|\ge2s$. Both signs matter. The sum has law $N(c,2)$. Applying the exponential moment bound to either centered tail at distances $2s-c$ and $2s+c$ (nonnegative since $2s\ge c\ge0$) gives

$$
\log Q(S_s)\le U_s=\log 2-(2s-c)^2/4.
$$

Hölder on the event gives

$$
P(S_s)^\alpha\le \left(\int (dP/dQ)^\alpha dQ\right)Q(S_s)^{\alpha-1}.
$$

Consequently

$$
(\alpha-1)D_\alpha(P\Vert Q)
\ge\alpha\log P(S_s)-(\alpha-1)\log Q(S_s)
\ge\alpha L_s-(\alpha-1)U_s. \tag{5}
$$

This uses a lower bound on the numerator probability and an upper bound on the denominator probability. The complement contribution to the binary Rényi moment is nonnegative and may be discarded.

For an explicit remainder let $C=3+\log(2\pi)+((a+d)^2+b^2)/2$. Expansion and $s\ge1$ give $L_s\ge-s^2+(c+d)s-2\log s-C$ and $U_s\le-s^2+cs+\log 2$. The right side of (5) is at least

$$
-s^2+cs+\alpha ds-2\alpha\log s-\alpha C-(\alpha-1)\log 2 .
$$

Only the $\alpha$-scaled common terms cancel. Take $s=\alpha d/2$, which eventually meets the threshold. Discard $cs\ge0$ and divide by $\alpha(\alpha-1)$ to get

$$
\frac{D_\alpha(P\Vert Q)}{\alpha}
\ge\frac{\alpha}{\alpha-1}\frac{d^2}{4}
-\frac{2\log(\alpha d/2)+C}{\alpha-1}-\frac{\log2}{\alpha}.
$$

The right side tends to $d^2/4$ since $\log\alpha/\alpha\to0$. This proves (4). To formalize only the budget implication one can use integer orders $\alpha=j+2$ and the assumed bound in (5). No density formula for a product is needed.

### 2.3 Limits, both directions, and the actual open problem

* For every edge the forward bound alone forces the same floor for any budget covering both orientations. For an independent histogram the other coordinates contribute moment one. Even without independence, projection to the affected coordinate suffices for the lower bound whenever its marginal laws are as stated. The blog's budget at an integer count must cover both incident edges when present, in both directions.
* The floor is uniform as a statement about the supremum. The order needed in this proof depends on $n,r,\sigma$. In particular $C$ grows quadratically in $n/\sigma$ and $1/r$. The displayed argument also works along changing $n,r$ with fixed $\sigma$ if $(n/\sigma)^2+r^{-2}=o(\alpha)$. A fixed cutoff on orders does not give (4). With fixed $r,\sigma$ every fixed-order divergence tends to zero as $n$ grows. The extension proves this and the exact eventual value of the all-orders budget. It also gives $\lim_{\alpha\to\infty}D_\alpha(P\Vert Q)/\alpha=d^2/4$ for each fixed pair. The opposite limit is $(|a-b|-|a+d-b|)_+^2/4$.
* At $r=0$ the output is the original Gaussian and the minimal budget is $\rho$. For fixed $n,\sigma$, as $r\downarrow0$ both fixed-order divergences tend to $\alpha\rho$ and the minimal budget tends to $\rho$. For a direct lower proof, $Y\to X$ almost surely in the common coupling. For any bounded continuous $g\ge0$, Hölder bounds the output moment below by $(\mathbb E_P g)^\alpha/(\mathbb E_Q g^{\alpha/(\alpha-1)})^{\alpha-1}$ for positive denominator. Take limits with $g=\min(L^{\alpha-1},M)$ where $L$ is the Gaussian likelihood ratio, then send $M\to\infty$ by monotone convergence. This recovers the Gaussian moment. The upper bound follows from postprocessing. The limits in $r$ and in the order therefore need separate treatment.
* A public $r$ chosen separately for each experiment can be arbitrarily small. Changing $r$ **between neighboring inputs** changes the channel. In fact for two different positive values and common $\sigma$ the larger value gives a heavier right tail. The two event estimates above give $\log\Pr(Y\ge y)=-y/(\sigma r)+O(\sqrt y+\log y)$ as $y\to\infty$. With the larger $r$ in the numerator, choose $\alpha$ so $(\alpha-1)/r_{\rm small}>\alpha/r_{\rm large}$. Equation (5) diverges with $y$. No finite bidirectional zCDP budget exists on that edge.

**Answer to the attribution question.** No. The [June 2023 problem, Definition, Problem and Goal](https://differentialprivacy.org/open-problem-better-privacy-guarantees-for-larger-groups/) concerns fixed disjoint groups, add/remove adjacency, both directions at every order, a count-only nonincreasing budget, and expected absolute error strictly below $rn$ for $0<r\le1$. The authors seek improved guarantees for larger counts and allow an analysis of their example or a different algorithm. They specify no target factor of two and no required rate for Algorithm 1.

At zero the strict inequality is impossible. [Fitzsimons, Theorem 1.1, Proposition 2.3 and §7, p. 16](https://arxiv.org/pdf/2607.14406) uses $r\max(n,1)$, gives the optimal inverse-square rate for fixed $0<r<1$ under that repair, handles $r=1$ separately, and explicitly leaves Algorithm 1 open. The unequal-variance Gaussian with variance $r^2n^2$ is a different channel. The comparison of rates is valid only with these qualifiers.

For Algorithm 1 the actual variance is $\sigma^2(1+r^2)+r^2 n^2$. At fixed $n$ arbitrary $\sigma$ need not meet the utility requirement. A direct sufficient choice even for the repaired problem is

$$
0<\sigma<\frac{r(1-\sqrt{2/\pi})}{\sqrt{2/\pi}(1+r\sqrt{2/\pi})}.
$$

Indeed, writing $u=\sqrt{2/\pi}$, the triangle inequality and independence give $\mathbb E|Y-n|\le rnu+\sigma u(1+ru)<r\max(n,1)$ for every integer $n\ge0$. Thus the eventual plateau proof furnishes a nonincreasing schedule with a genuine factor-of-two improvement under the repaired utility requirement. I rate the strengthened Algorithm 1 result as a main theorem of a workshop paper. Its quantitative limitation is the absence of a useful explicit onset count.

## 3. Sharp group privacy from one Rényi order

### 3.1 Universal statement

Let $1<\alpha<\infty$, $0\le\epsilon<\infty$, $k\ge1$ an integer. On a symmetric adjacency graph suppose $D_\alpha(M(x)\Vert M(y))\le\epsilon$ for all **ordered** adjacent pairs. Output laws are probabilities on one measurable space. A group change means endpoints connected by a path of at most $k$ edges, as in $k$ coordinate substitutions on a full product domain. Define

$$
c=\frac{\alpha}{\alpha-1},\quad
\beta_k=\frac{c^k}{c^k-1},\quad
\kappa_k=\sum_{j=0}^{k-1} c^j=(\alpha-1)(c^k-1).
$$

For every $1<\beta\le\beta_k$ both directed endpoint divergences are at most $\kappa_k\epsilon$. For $\epsilon>0$ the universal supremum at $\beta_k$ is exactly $\kappa_k\epsilon$. For every finite $\beta>\beta_k$ it is infinite. The supremum ranges over mechanisms and ordered endpoints, and already has those values on the binary $k$-cube with a binary output. Additional short paths or restrictions on a particular mechanism class may decrease it. At $\epsilon=0$, strict convexity of $t^\alpha$ and mean likelihood ratio one force equality of laws on each edge. All connected endpoint divergences then vanish. At distance zero the same conclusion is immediate. Order one can be added by the KL convention and monotonicity, separately from the formula with $\beta-1$ in the denominator.

### 3.2 Upper bound

Pad any shorter path by repetitions, whose directed divergences vanish. Call the laws $P_0,\ldots,P_k$, in the order from numerator to denominator. By finiteness in both directions the measures are mutually absolutely continuous. Use $\mu=(\sum_i P_i)/(k+1)$ and densities $p_i=dP_i/d\mu$, finite and strictly positive simultaneously almost everywhere. For finite alphabets delete the common null atoms. In fact for a directed path the same bound needs only $P_i\ll P_{i+1}$ with finite forward moments. Work on $\{p_0>0\}$ where all the densities are positive almost everywhere, using upper bounds on the restricted integrals.

Define $g_i=p_i^\alpha p_{i+1}^{1-\alpha}$ for $0\le i<k$ and $Z_i=\int g_i\,d\mu\le e^{(\alpha-1)\epsilon}$. Set

$$
w_i=\frac{\beta-1}{\alpha-1}c^{k-1-i},\qquad
\theta=\beta-\alpha w_0=\beta-(\beta-1)c^k.
$$

All $w_i>0$. Their sum is $(\beta-1)(c^k-1)=1-\theta$. Thus $\theta\ge0$ precisely up to $\beta_k$. The exponent on $p_0$ is $\theta+\alpha w_0=\beta$. At every internal vertex it is $(1-\alpha)w_{i-1}+\alpha w_i=0$, and at the last vertex $(1-\alpha)w_{k-1}=1-\beta$. Hence

$$
p_0^\beta p_k^{1-\beta}=p_0^\theta\prod_{i=0}^{k-1}g_i^{w_i}.
$$

At equality of orders $\theta=0$, omit the $p_0$ factor. There is no Hölder exponent $1/0$. For a finite-sum proof apply weighted arithmetic-geometric mean pointwise to the normalized factors $p_0,g_i/Z_i$ with those weights, integrate, and multiply by $\prod_i Z_i^{w_i}$. Each normalized integral is one, or at most one on the restricted support. This proves

$$
D_\beta(P_0\Vert P_k)
\le\sum_{i=0}^{k-1} c^{k-1-i}D_\alpha(P_i\Vert P_{i+1})
\le\kappa_k\epsilon. \tag{6}
$$

Apply the same calculation to $P_k,\ldots,P_0$ for the other direction. With unequal edge bounds the earliest edge **from the numerator** has the largest weight. For $k=1$ the endpoint reproduces the assumption. For $k=2$ this is the equal-input-order instance of [Mironov, Proposition 11](https://arxiv.org/pdf/1702.07476) and [Bun and Steinke, Lemma 5.2](https://arxiv.org/pdf/1605.02065).

### 3.3 Feasible lower witnesses at every scale

Let $\epsilon>0$, $C=e^{(\alpha-1)\epsilon}-1>0$. Choose

$$0<x<\min(C,1-e^{-\epsilon}),\qquad p_i=C(x/C)^{c^i},\quad 0\le i\le k.$$

In this subsection $p_i$ is a number. Output a Bernoulli draw with success probability $p_i$ on a binary word of Hamming weight $i$. Then $1>p_0=x>p_1>\cdots>p_k>0$, and $p_{i+1}=p_i(p_i/C)^{1/(\alpha-1)}$. Every single-coordinate change is between consecutive weights or leaves the weight unchanged.

* Forward, the success contribution to the order-$\alpha$ moment is exactly $p_i^\alpha p_{i+1}^{1-\alpha}=C$. The failure contribution is $(1-p_i)((1-p_i)/(1-p_{i+1}))^{\alpha-1}<1$. Their sum is strictly below $1+C$, and tends to $1+C$ as $x\downarrow0$.
* Reverse, the two likelihood ratios are $p_{i+1}/p_i<1$ and $(1-p_{i+1})/(1-p_i)\le1/(1-x)<e^\epsilon$. The moment is the reverse law's expectation of the likelihood ratio to power $\alpha-1$, hence at most $e^{(\alpha-1)\epsilon}$. This even gives a reverse max-divergence bound tending to zero.

For the all-zero and all-one words, in that order, the success contribution at any $\beta>1$ is

$$
p_0^\beta p_k^{1-\beta}=C (x/C)^{\beta-(\beta-1)c^k}.
$$

The failure contribution tends to one. At $\beta=\beta_k$ the exponent is zero, so the divergence tends to $\log(1+C)/(\beta_k-1)=\kappa_k\epsilon$. Above it the exponent is negative, so the divergence tends to infinity. This proves both supremum claims with exactly the requested budget. For any real target below the critical value, or any finite target in the supercritical case, sufficiently small $x$ supplies the required witness. Complementing every input bit exchanges the designated endpoints. The same adjacency hypothesis holds. The blowup also implies the order-infinity assertion under the usual max-divergence convention.

**Attainment.** For $k\ge2$ and positive $\epsilon$ the critical supremum cannot be attained. Equality in (6) requires all $Z_i=e^{(\alpha-1)\epsilon}$ and equality almost everywhere in the normalized weighted mean inequality. In particular $g_0=g_1$, so $p_2/p_0=(p_1/p_0)^{1+c}$ in density notation. Both sides integrate to one under $P_0$ and $\int(p_1/p_0)dP_0=1$. Strict Jensen forces $P_1=P_0$, contradicting $Z_0>1$. For $k=1$ the swapped Bernoulli laws with probabilities $u,1-u$ have identical directional divergences varying continuously from zero to infinity as $u$ runs from $1/2$ toward one. Thus equality can be achieved.

**A single infinite example.** A binary output shows unboundedness over mechanisms. For an actual infinite divergence, independently publish $j\ge1$ with probability $2^{-j}$ and use the above bit mechanism with $x_j=x_0 e^{-j^2}$ for any admissible $x_0$. The moments of the joint output are weighted sums of conditional moments. Each edge remains valid, and every $\beta>\beta_k$ gives an infinite endpoint moment since the success terms grow as a positive constant times $e^{((\beta-1)c^k-\beta)j^2}$. The same countable mechanism works for all such orders.

### 3.4 What is sharp below the critical order?

Fix $\epsilon>0$ and $1<\beta<\beta_k$. The supremum under bidirectional constraints is **strictly** less than $\kappa_k\epsilon$. Suppose a sequence approached that value. In (6) every edge moment must approach $Z=e^{(\alpha-1)\epsilon}$, and the integral of the normalized product must approach one. For nonnegative factors $f_j$ with weights $a_j$ summing to one,

$$
\sum_j a_j f_j-\prod_j f_j^{a_j}
\ \ge\ \sum_j a_j f_j-\left(\sum_j a_j\sqrt{f_j}\right)^2
=\sum_{i<j}a_i a_j(\sqrt{f_i}-\sqrt{f_j})^2.
$$

Use the positive pair of weights $\theta,w_0$. With $L=dP_1/dP_0$ this implies

$$\mathbb E_{P_0}(1-\sqrt{L^{1-\alpha}/Z_0})^2\to0.$$

Therefore $L\to Z^{-1/(\alpha-1)}=e^{-\epsilon}$ in probability under the respective $P_0$ laws. The reverse constraint gives $\mathbb E_{P_0} L^\alpha\le Z$, hence the expectation above a truncation level $R$ of $L$ is at most $Z R^{1-\alpha}$. Truncation now forces $\mathbb E_{P_0}L\to e^{-\epsilon}<1$, contradicting normalization. This is why the endpoint qualification matters.

The coefficient remains optimal **uniformly over budgets** for every fixed $1<\beta\le\beta_k$. In the feasible example take $x=1/2$ for sufficiently large $\epsilon$. The success contribution alone yields

$$
D_\beta\ge(c^k-1)\log C+
\frac{\beta-(\beta-1)c^k}{\beta-1}\log(1/2).
$$

Divide by $\epsilon$ and let $\epsilon\to\infty$ to obtain $\kappa_k$. This does not require knowledge of the optimum at a fixed smaller order and fixed budget.

### 3.5 Heterogeneous edge information

For edge orders $\alpha_i>1$, let $c_i=\alpha_i/(\alpha_i-1)$, $C_*=\prod_i c_i$, $t_i=\prod_{j>i}c_j$. The useful curve version is

$$
1<\beta\le C_* /(C_*-1)\quad\Longrightarrow\quad
D_\beta(P_0\Vert P_k)\le\sum_i t_i D_{\alpha_i}(P_i\Vert P_{i+1}).
$$

Indeed $w_i=(\beta-1)t_i/(\alpha_i-1)=(\beta-1)(c_i-1)t_i$ telescope to $(\beta-1)(C_*-1)$. The residual weight is $1-\sum_i w_i$. The same density exponents cancel since $t_{i-1}=c_i t_i$. Reverse the path together with its orders for a reverse bound. With a certified curve one may take an infimum over admissible orders. Sharpness at a single order does not establish sharpness of that optimization.

Even this heterogeneous order cutoff is sharp for arbitrary strictly positive edge budgets $\epsilon_i$. Take a common $0<C\le\min_i(e^{(\alpha_i-1)\epsilon_i}-1)$ and $x<\min(C,\min_i(1-e^{-\epsilon_i}))$, $x>0$. Replace $c^i$ in the Bernoulli formula by $\prod_{j<i}c_j$. The rare moment is $C$ on each edge, the same reverse check applies, and the supercritical exponent uses $C_*$. At the cutoff the sum bound is exact as a supremum when all $(\alpha_i-1)\epsilon_i$ are the same, by taking equality for $C$. Here the natural domain is a path with specified edge constraints.

## Lean 4 proof boundaries

* The finite model in OneRun.lean uses an option-valued vector. A randomized kernel is reduced to its finite guess row by §1.2, with an arbitrary admissible replacement on null outputs for the pointwise cap in <code>oneRun_audit_upper</code>. A choice of $r$-element extension suffices without a canonical enumeration. The law in <code>oneRun_audit_attained</code> can be supported on the subtype of exact-count vectors. Cast natural counts to reals before subtraction, and isolate $j=r$ before using consecutive ratios. The real algebra in <code>auditBound_all</code> needs $b_k>0$.
* Basic.lean defines <code>RenyiLE</code> by absolute continuity and a moment inequality. Its <code>RenyiLE.measure_rpow_le</code> is precisely the event step, with numerator $M(n+1)$. LargerGroups.lean has the product representation and <code>algOne_budget_lower</code>. The tail proof requires positivity before taking logs. Its only nonfinite ingredients are Gaussian interval masses, a Gaussian exponential moment and an elementary limit.
* GroupPrivacy.lean states <code>renyi_group</code>, <code>renyi_group_sharp</code> and <code>renyi_group_order_sharp</code>. An alternative to products with variable weights is induction at the endpoint with two-factor Hölder. For the lower statements it suffices to fix a target and use $x_j=x_0e^{-j}$ as a sequence of binary witnesses. Use real powers only on positive bases. The case $k=1$ and the zero residual weight require no limiting interpretation of Hölder.

These are source-level correspondences. No Lean command was run, and no formal verification is claimed.
