# codex review (corr check), 23 December 2026

> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review. The list of claims that the reviewer checked is `reviews/claims_scan3_corr.md`; its claim names differ from the theorem names of the final document. One reference to a preprint that this repository does not name was replaced by neutral words.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

## Summary (final message of the reviewer)

Referee report

All five claims pass the correctness checks. K1(a) has an analytic fixed maximum of **2.715651613**, compared with **2.804336226** adaptively.

K2 passed all 140 parameter triples at orders 2, 3 and 4. The higher orders remain unproved beyond the tested range.

The report records prior-art verdicts, collision risks, proofs and search limitations. Some PDF attachments and later monograph chapters remained unread.

## Full report

# Referee report on K1 to K3

23 December 2026

| Claim | Prior art verdict | Closest source with date | Correctness verdict | Collision risk |
| :--- | :--- | :--- | :--- | :--- |
| K1(a), adaptive advantage over every fixed sequence | NOT FOUND | [Che and Xu](https://arxiv.org/html/2609.01944v1), 1 Sep 2026, after Lemma 2.1 and Appendix A. [Mausberg](https://zenodo.org/records/23244258), 8 Oct 2026, for a related last query | Valid. The exact fixed maximum is 2.715651613. The adaptive policy gives 2.804336226. | Medium. Both the signed triangle and posterior switching have precedents. |
| K1(b), sign balance | FOLLOWS EASILY FROM A NAMED SOURCE | [Che and Xu](https://arxiv.org/html/2609.01944v1), 1 Sep 2026, Proposition 3.4, with the adaptive densities in [Choquette-Choo et al.](https://arxiv.org/html/2310.15526v2), 4 May 2024, proof of Lemma 4.5 | Valid for the specified moment at every integer order at least two. | High. One Gaussian identity extends the published fixed proof. |
| K2, circular versus Nested | PARTLY KNOWN | [McKenna and Ganesh v1](https://arxiv.org/html/2610.12712v1), 8 Oct 2026, Appendix B, and [v2](https://arxiv.org/html/2610.12712v2), 24 Nov 2026, Appendices B.1 and B.2 | Valid, with exactly the stated strict cases. Orders three and four pass the finite tests. | Medium. The samplers, count and moment formula are public. I found no inclusion bound or comparison theorem for this pair. |
| K3(a), plain Min Sep | FOLLOWS EASILY FROM A NAMED SOURCE | [McKenna and Ganesh](https://arxiv.org/html/2610.12712v1), 8 Oct 2026, §3.2 and Appendix B, with [Che and Xu](https://arxiv.org/html/2609.01944v1), 1 Sep 2026, Lemma 3.1 | Valid. Plain Min Sep is worse for $1<t<5/3$. | High. Endpoint bias alone implies the high noise reversal. |
| K3(b), banded counterexample | NOT FOUND | [McKenna and Ganesh](https://arxiv.org/html/2610.12712v2), 24 Nov 2026, Appendices B.2 and C, with [Che and Xu](https://arxiv.org/html/2609.01944v1), 1 Sep 2026, Lemma 3.1 | Valid. Circular minus Nested is $53/41472$. | Medium. The witness requires a choice of strategy. Its verification is a direct finite sum. |

## Experiment and scope

I use zeroing of one target. Its hidden set $S$ has a fixed law $\pi$ independent of the Gaussian noise and other assignments. The adversary knows the law. At step $c$ it sees exactly the past transcript $y_{<c}=(y_1,\ldots,y_{c-1})$. It chooses a measurable vector $x_c(y_{<c})$ of norm at most one. It receives no participation indicators, latent noise or current output before choosing. The policy is common to all possible sets. Independent policy coins can be fixed for an upper bound.

For a hypothetical set $s$, define the predictable shift

$$
h_{s,r}(y_{<r})=\sum_{c\le r} C_{rc} 1_{\{c\in s\}} x_c(y_{<c}).
$$

Under $P_s$, release $y_r=h_{s,r}(y_{<r})+z_r$ with fresh $z_r\sim N(0,\sigma^2 I_m)$. Under $Q$, release $y_r=z_r$. Take $P=\sum_s\pi(s)P_s$. This is the single target experiment. Common predictable contributions can be subtracted and reconstructed recursively. Independent background randomness can be conditioned on for an upper bound. Zero background attains the examples.

In correlated gradient coordinates the transcript is $C^{-1}Y=G+C^{-1}Z$ when $C$ is invertible. Each prefix determines the corresponding prefix in the other coordinates. The witness has unit diagonal. Its first two correlated outputs are $y_1$ and $y_1+y_2$. The rule uses only the first. For singular $C$ the definition directly uses $Y$.

Multiplying conditional densities gives

$$
R_h(y)=\exp\left(\frac{\sum_r \langle y_r,h_r\rangle-\frac12\sum_r\|h_r\|^2}{\sigma^2}\right),
\qquad L=\sum_s\pi(s)R_{h_s}.
$$

For any predictable shift in this finite experiment, $E_Q R_h=1$ by successive conditional Gaussian integration. All comparisons below concern $D_\alpha(P\Vert Q)=\log E_Q L^\alpha/(\alpha-1)$. A comparison in this direction alone gives no universal ordering of two sided privacy profiles, RMSE or Blackwell informativeness.

## K1(a)

### Fixed strategies

Direct multiplication gives $X_{11},X_{22},X_{33}=9/4,5/4,1$ and $X_{12},X_{13},X_{23}=-3/4,1/2,1/2$. For fixed inputs,

$$
9 E_Q L^2=\sum_{i,j=1}^3 \exp(X_{ij}\langle x_i,x_j\rangle).
$$

Holding two inputs fixed, the expression is strictly convex in the third. The positive diagonal term is strictly convex. The cross terms are exponentials of linear functions. An interior point lies between two sphere points. One endpoint strictly improves its value. This proves unit norms at the maximum in every dimension $m\ge1$.

Put $(a,d,g)=(-w_{12},w_{13},w_{23})$ with $w_{ij}=\langle x_i,x_j\rangle$. The squared norm of $x_1+x_2-x_3$ gives $a+d+g\le3/2$ even for the balls. The cube $[-1,1]^3$ cut by this half space is a relaxation. Unit Gram feasibility also requires $1-a^2-d^2-g^2-2adg\ge0$ and the dimension imposes a rank bound.

The relaxation has seven surviving cube corners and three permutations of $(1,1,-1/2)$. A convex objective is bounded by its maximum over these vertices. The increasing pair objective is $e^{3a/4}+e^{d/2}+e^{g/2}$. Its largest vertex value is $e^{3/4}+e^{1/2}+e^{-1/4}=4.544522070384$. With $D=e^{9/4}+e^{5/4}+e$, the resulting bound is **2.753933862561**. Rounding this bound down to 2.75393 does not prove the literal inequality. The sharper calculation below proves it.

### Exact maximum in every dimension

Write $u=\|x_1+x_2\|/2$. Then $a=1-2u^2$. The half sum and half difference are orthogonal with lengths $u$ and $\sqrt{1-u^2}$. Let $s$ be the absolute projection of $x_3$ on the unit sum direction. Take $s=0$ when $u=0$. The last two pair terms sum to at most

$$
2\exp(us/2)\cosh\left(\tfrac12\sqrt{(1-u^2)(1-s^2)}\right).
$$

The function $f(z)=\log\cosh(\sqrt z/2)$ is increasing and concave for $z\ge0$. Its derivative decreases because $\tanh(x)/x$ decreases for $x>0$. Replacing the argument of $f$ by $1-s^2$ and taking the tangent at one gives

$$
us/2+f((1-u^2)(1-s^2))
\le f(1)+us/2-\tfrac14\tanh(1/2)s^2
\le f(1)+c u^2,\qquad c=\frac{1}{4\tanh(1/2)}.
$$

The full pair sum is thus at most $F(u^2)$, where

$$
F(q)=e^{3/4-3q/2}+2\cosh(1/2)e^{cq}.
$$

This is convex on $[0,1]$. Here $2\cosh(1/2)(e^c-1)<2\sinh(3/4)$, so $F(1)<F(0)$. For instance, $\tanh(1/2)>0.462$, $\cosh(1/2)<1.128$, $c<0.542$ and $\exp(0.542)<1.72$. The left side is below 1.625 and the right side exceeds 1.644. These bounds follow by the exponential series through degree eight with the remaining positive terms bounded geometrically.

The choice $x_1=v,\ x_2=-v,\ x_3=\pm v$ for a unit vector $v$ attains $F(0)$. Thus

$$
\max_{\rm fixed} E_Q L^2=\frac{D+2(e^{3/4}+2\cosh(1/2))}{9}
=2.715651612925587\ldots .
$$

An independent planar angle optimization returned 2.715651612925582. The inequality above handles all ranks.

### Adaptive policy

The three shifts at a common transcript are $(1,-1,1/2)$, $(0,-1,-1/2)$ and $(0,0,s)$, where $s=1$ for $y_1\ge1/2$ and $s=-1$ otherwise. The diagonal sum is $D$ because each squared shift length is constant. Pair 12 gives $e^{3/4}$.

Integrating $y_3$ first gives the other two terms as $E_{P_1^{<3}}e^{s/2}+E_{P_2^{<3}}e^{-s/2}$. The prefix laws are $N((1,-1),I_2)$ and $N((0,-1),I_2)$. Their density ratio is $\exp(y_1-1/2)$. At each prefix the weighted expression is convex in $s\in[-1,1]$. Choosing the endpoint favored by the larger density maximizes it. Both endpoints also maximize the third diagonal term. This proves the best last response for these first two scalar choices.

With $\Phi$ the standard normal CDF, the pair sum is

$$
B=e^{3/4}+2\cosh(1/2)+2\sinh(1/2)(2\Phi(1/2)-1)
=4.771332706018103\ldots .
$$

The moment is $(D+2B)/9=2.804336226035069\ldots$. The displayed 2.80434 is rounded. The divergence is 1.031166871411 versus the fixed maximum 0.999031929350. One policy suffices for strict separation.

I used 20,000,000 draws per estimator with NumPy seed 20261223. Direct sampling from $Q$ gave 2.786704 with empirical standard error 0.011118. The weights have a long right tail. Importance sampling gave **2.804298** with standard error **0.000277**. I chose an ordered pair uniformly from the nine possibilities. I simulated the predictable sum of its two shifts with fresh Gaussian noise. The weight was $L^2/(9^{-1}\sum_{i,j}R_{h_i+h_j})$ at the resulting transcript. Both estimates use all three coordinates.

## K1(b)

Expand the integer power using independent draws $s_1,\ldots,s_\alpha$ from $\pi$. For each tuple put $h_i=h_{s_i}$ and $H=\sum_i h_i$. Completing squares at the same transcript gives

$$
\prod_i R_{h_i}=R_H\exp\left(\sigma^{-2}\sum_{i<j}\langle h_i,h_j\rangle_F\right).
$$

The predictable density $R_H$ has mean one. The cross term is random. Bound it pointwise before taking expectations. For each pair,

$$
\langle h_i,h_j\rangle_F
=\sum_{c\in s_i,\,d\in s_j} X_{cd}\langle x_c(y_{<c}),x_d(y_{<d})\rangle
\le\sum_{c\in s_i,\,d\in s_j}|X_{cd}|.
$$

This is Che and Xu's inequality (4) applied at each transcript. The remaining upper bound depends only on the tuple. Under sign balance, $x_c=\theta_c v$ attains every term, including repeated indices. Average over tuples. This proves equality of both suprema for every exogenous sampler, with no negative association assumption. It proves the extremal integer moments. It leaves general adaptive likelihood laws, noninteger orders and the reverse direction open here.

The fixed saturation is explicit in Proposition 3.4. For entrywise nonnegative $C$, the adaptive result already follows for arbitrary mixture weights from Lemma 4.5 of Choquette-Choo et al. Each row norm is bounded by the corresponding row of $C1_s$. Signs making all columns nonnegative can also be absorbed. Sign balance of $C^\top C$ alone need not make the row bounds tight. For example, the columns of the triangular matrix with rows $(1,0,0),(-1,1,0),(2,1,1)$ have positive mutual inner products. The first two columns have conflicting signs in row two. The joint density identity removes the need for separate row bounds. I found no explicit statement of the full K1(b).

## K2

Use the aligned scalar inputs. They attain the worst moment by K1(b) for $C=I$. The comparison concerns these worst moments. For arbitrary fixed rows, the intersection exponent would contain their squared norms.

Let $t=\exp(1/\sigma^2)>1$, $p_J=\Pr(J\subseteq S)$ and $S'$ be independent with the same law. Che and Xu's Lemma 3.1 and the binomial expansion give

$$
E_Q L^2=E t^{|S\cap S'|}
=1+\sum_{j=1}^K (t-1)^j \sum_{|J|=j}p_J^2.
$$

The empty set has inclusion probability one. All formulas for $c_j$ below start at $j=1$. Counting subsets of $S$ gives $\sum_{|J|=j}p_J=\binom Kj$. For Nested, exactly $b\binom Mj$ sets are supported. Each has

$$
c_j=\frac{\binom{M-j}{K-j}}{b\binom MK}=\frac{\binom Kj}{b\binom Mj}.
$$

### Circular count and injection

Set $A=T-K(b-1)$. Mark one participant as the start. There are $T$ choices for it. The $K$ clockwise gaps have minimum $b$ and sum $T$. Distributing $T-Kb$ excess units gives $\binom{A-1}{K-1}$ choices. Every unmarked set has exactly $K$ possible marks, including periodic sets. The count

$$
N=\frac TK\binom{A-1}{K-1}
$$

is Theorem 8 of McKenna and Ganesh in both versions.

Fix a nonempty $J$ of size $j$. Invalid $J$ has probability zero. Otherwise choose a deterministic starting member and orient the circle clockwise. Represent each selected site by the block of $b$ consecutive sites beginning there. Separation is equivalent to disjoint blocks.

Delete the $j$ required blocks. The remaining intervals have known lengths $d_i-b$, where $d_i$ are the gaps of $J$. For a singleton take $d_1=T$. Every additional selected block lies wholly in one interval. Concatenate the intervals in order, remembering their boundaries. The $r=K-j$ additional blocks give disjoint length $b$ blocks on a line of length $T-jb$. If their starts are $u_1<\cdots<u_r$ in one based coordinates, map them to

$$
v_i=u_i-(i-1)(b-1).
$$

These are strictly increasing in $[1,T-jb-r(b-1)]=[1,A-j]$. Undo the shifts and cut at the remembered boundaries to recover the original configuration. This proves injectivity. Some line configurations may cross a cut. Only an upper bound is needed. The empty list covers $j=K$.

Consequently there are at most $\binom{A-j}{K-j}$ completions. With $(n)_r$ denoting a falling factorial,

$$
p_J\le\frac{\binom{A-j}{K-j}}{N}
=\frac KT\frac{(K-1)_{j-1}}{(A-1)_{j-1}}
\le\frac KT\frac{(K-1)_{j-1}}{(M-1)_{j-1}}=c_j.
$$

Indeed $A-M=(b-1)(M-K)\ge0$ and every denominator factor is positive. Thus $\sum p_J^2\le c_j\sum p_J=c_j\binom Kj$ for each size. Nested attains equality. If $b>1$ and $2\le K<M$, the last product comparison is strict for every $j\ge2$ through $K$. Some $J$ has positive probability at each such size. Hence the moment inequality is strict for every finite $\sigma>0$. For $b=1$ both laws are uniform on all $K$ sets. For $K=1$ they are uniform on singletons. For $K=M$ every circular gap equals $b$. The laws coincide in all three boundary cases.

### Exact enumeration and higher orders

I tested every $1\le b\le5$, $1\le M\le7$ and $1\le K\le M$. I generated all size $K$ subsets and filtered the circular gaps, including the last gap. I separately generated Nested by residue. I counted every supported $J$ in both families. The total counts, inclusion caps and squared sums passed all 140 cases. The circular families had 42,440 members across the grid. For all 836,768 pairs $(S,J)$ with $\varnothing\ne J\subseteq S$, the compressed coordinates were valid and decoding recovered $S$ exactly.

For independent copies $S_1,\ldots,S_\alpha$ the exact integer moment is

$$
E t^W,\qquad W=\sum_{i<j}|S_i\cap S_j|.
$$

I enumerated the distribution of $W$ by a second method. Each circular set either starts at a position $i<b$ or avoids the first $b-1$ positions. In the first case the remaining interval is $[i+b,T-b+i]$. In the second it is $[b,T]$. This uses the split in Appendix B.2. A recursion visits the earliest available site. It chooses which eligible copies use it. If $h$ copies use it, the power increases by $\binom h2$. Each participating copy skips the next $b-1$ sites. Memoization identifies equal interval states. For Nested I enumerated residue assignments and multiplied the polynomials for their independent classes.

I checked that counts sum to the family size raised to order $\alpha$. The largest circular family had 7,140 members. Thus even the fourth power fits below $2^{64}$, the coefficient base in the program. I cross checked by direct ordered tuples whenever the circular tuple count was at most 50,000. This covered 114, 88 and 62 triples at orders two, three and four respectively.

After dividing by the exact tuple counts I expanded Nested minus circular in powers of $t-1$. At each order, 80 triples gave the zero polynomial. For all 60 interior triples the constant and linear coefficients vanished. Every coefficient from degree two through $K\binom{\alpha}{2}$ was positive. This verifies all noise levels on the grid. **Orders three and four remain unproved outside the grid.** The pair proof alone does not handle mixed overlaps. At order three the expansion already involves products of inclusion probabilities for three different unions of edge sets.

## K3

For nonnegative $C$ use the same aligned worst case. Put $m_S=C1_S$. Each ordered pair contributes $t^{m_S^\top m_{S'}}$. This follows directly from the Gaussian integral in Che and Xu's Lemma 3.1.

### Plain Min Sep

For $(T,K,b)=(4,2,2)$ the plain family consists of $13,14,24$, with digits denoting sites. Nested uses $13,24$. The ordered counts at exponents $0,1,2$ are $(2,4,3)$ and $(2,0,2)$. Therefore

$$
E_{\rm plain}=\frac{3t^2+4t+2}{9},\quad E_{\rm Nested}=\frac{t^2+1}{2},\quad
E_{\rm Nested}-E_{\rm plain}=\frac{(3t-5)(t-1)}{18}.
$$

The tie at $5/3$ is exact. At $t=5/4$ the values are $187/144$ and $41/32$. The general high noise deduction is short. Appendix B.2 documents the endpoint bias. The first coefficient is $\sum_i p_{\{i\}}^2$. Its unique minimum at fixed sum $K$ is attained by uniform marginals. Thus any such bias makes plain Min Sep worse than Nested for $t>1$ sufficiently close to one. I found no printed value for this crossing.

### Banded Toeplitz strategy

For $(9,2,3)$ I used $C=I+J$, where $J$ is the one step lower shift with no wrap. Column nine has just one unit entry. The circular constraint applies to the sampler. The matrix ends at row nine. The first column is $(1,1,0,0,\ldots,0)^\top$, allowed by bandwidth at most three. For a scale factor $\lambda$ the base is $\exp(\lambda^2/\sigma^2)$.

There are 18 circular and 9 Nested sets. The ordered counts at exponents zero through four are $(32,130,102,46,14)$ and $(4,38,30,2,7)$. Direct evaluation at $t=5/4$ gives

$$
\frac{32+130t+102t^2+46t^3+14t^4}{324}=\frac{61171}{41472},
\qquad
\frac{4+38t+30t^2+2t^3+7t^4}{81}=\frac{30559}{20736}.
$$

The difference is positive. This refutes extending K2 to all nonnegative banded strategies even with Toeplitz structure. Both fractions are exact.

## Prior art and scope of reading

### Che and Xu

I checked the [version history](https://arxiv.org/abs/2609.01944) and searched the full [v1 text](https://arxiv.org/html/2609.01944v1). It is the only listed version. I read the mechanism definitions, Lemmas 2.1 and 3.1, §3, the crossover and limitations passages, §9 and the relevant parts of Appendix A.

Lemma 2.1 fixes the gradient sequence and uses $G\circ W$ with $W$ its Gram matrix. The rank restriction depends on the dimension. Immediately afterwards the authors leave open the corresponding reduction with full feedback. They restrict their mechanism level results to fixed sequences. They distinguish the independent noise reduction from the correlated case. K1(a) rules out even equality of the general worst second moments. K1(b) recovers a restricted extremum.

Their sign balance means vertex signs whose product agrees with each nonzero edge sign. Equivalently, switching signs makes the Gram matrix entrywise nonnegative. A frustrated cycle has negative sign product. K1(a) has one negative edge. Switching the third vertex gives the all negative triangle used to illustrate frustration. Proposition A.4 studies equal off diagonal magnitudes and unit diagonal for fixed inputs. Lemma A.5 discusses interval certificates. This differs from the asymmetric witness here.

The seven open problems in §9 have the following scope.

1. **O1** asks for uniqueness of the allocation versus Poisson hockey stick crossover.
2. **O2** asks for uniform error control in the proposed laws (8) and (9) and a sharper crossover constant.
3. **O3** concerns divergence of the crossover in the dense regime and the intermediate low noise regime.
4. **O4** asks for a generalization beyond Gaussian noise, possibly using functional differential privacy.
5. **O5** asks about real orders from $3/2$ onward, general negatively associated sampling and finite parameter results in the add direction, including multiple participations.
6. **O6** asks how the proposed small signal coefficient $19/12$ relates to participation covariance.
7. **O7(a)** asks which practical strategies have balanced Gram signs. **O7(b)** conjectures that the fixed allocation supremum is bounded by the fixed Poisson supremum for every positive semidefinite Gram matrix and integer order at least two. Proposition 3.5 handles an optimizer with entrywise nonnegative effective Gram matrix.

K1 compares two policy classes for the same sampler. O7(b) compares two samplers within the fixed class. K1 leaves O7(b) unresolved. Likewise, the negative association comparison with independent sampling gives no ordering between the K2 samplers. Nested can have positive pair covariance within a class.

### McKenna and Ganesh

I checked the [version history](https://arxiv.org/abs/2610.12712), searched both complete HTML texts and read §§2, 3 and the comparative results in §5, the discussion, both Appendix B texts and the tradeoff passages.

* In [v1, 8 October](https://arxiv.org/html/2610.12712v1), Algorithms 1 and 2 specify Nested and ordinary linear Min Sep. Proposition 2 gives the linear schedule bijection. Remark 3 describes marginal bias. Appendix B already contains the circular correction, the uniform gap sampler, Theorem 8 and the likelihood recursion. Figure 5 shows numerical privacy tradeoff curves. It reports a small advantage for Min Sep with the reference strategy and a larger one after optimization.
* In [v2, 24 November](https://arxiv.org/html/2610.12712v2#A2.SS1), B.1 permits independent retention with probability $p$ after drawing the schedule. I checked the [Figure 5 label text](https://arxiv.org/pdf/2610.12712v2#page=18) and the [arrow paths in its SVG](https://arxiv.org/html/2610.12712v2/dag_9node_curved.svg). Solid arrows show specialization. Nested points to Balls in Bins. Cyclic RA points to Cyclic Poisson and Random Allocation. Min Sep RA points to Random Allocation and Poisson. Min Sep Poisson points to Poisson. Cyclic Poisson points to Deterministic and Poisson.
* The two dashed arrows run from Nested RA to Cyclic RA and from Balls in Bins to Deterministic. There is **no arrow between Min Sep and Nested**. The caption calls dashed edges Pareto dominance. The prose calls the RMSE ordering conjectural. It invokes Blackwell for the two modulus randomizations. It expressly limits its preference for Min Sep over Nested to practical evidence and explains why that randomization argument does not compare them.
* [B.2](https://arxiv.org/html/2610.12712v2#A2.SS2) adds the wrap constraint to correct endpoint bias. It gives the uniformity proof, count and $O(bKT)$ accounting recursion. The main definition remains linear. Section 5 reports RMSE differences below 3 percent for the standard choices and up to 10 percent after optimization. Appendix C compares example curves and discusses how column inner products affect amplification. Neither version gives the K2 inequality or either K3 witness. K3 does not refute the experimental observations.

### Gaussian mechanisms and adaptivity

I read the following statements and surrounding arguments. I searched the available texts for adaptivity, sign assumptions, allocation, separation and comparisons. Dates identify the versions used where relevant.

* [Denisov et al., 16 February 2022, v3 on 18 January 2023](https://arxiv.org/pdf/2202.08312), §2, Theorem 2.1 and its proof. The stream can depend on previous outputs. The Gaussian transfer uses a deterministic neighboring stream sensitivity bound. Conditioning on a hidden schedule gives such a component bound. Averaging those bounds discards the interactions of the mixture components.
* [Pillutla et al., 9 June 2025](https://arxiv.org/html/2506.08201v1), Chapter 1, especially Theorems 1.3.1 and 1.3.6, and Remark 2.4.3 in Chapter 2. States may use past privatized answers. The fixed sensitivity GDP guarantee carries over. The accessible HTML ended in Chapter 2. I did not read the later chapters of the 212 page monograph.
* [Choquette-Choo et al., 13 June 2023, v2 on 2 November](https://arxiv.org/pdf/2306.08153), Theorem 5 and Appendix F including Corollary F.1. A partition and disjoint band supports give a reduction to scalar adaptive queries with a column norm bound. This is the cyclic construction used in later work.
* [Choquette-Choo, Ganesh, Steinke and Thakurta, 24 October 2023, v2 on 4 May 2024](https://arxiv.org/html/2310.15526v2), model, Theorem 3.1, Lemma 4.5, its proof and the matrix application. The model allows the first $i-1$ outputs. Their vector mixture lemma even allows every mode's next row to be chosen after that prefix. Its comparator needs deterministic row norm envelopes. The matrix specialization uses nonnegative entries.
* [Choquette-Choo et al., ICLR 2025, arXiv v2 on 20 March 2025](https://arxiv.org/html/2410.06266v2), discussion, Lemmas 3.2 and 3.3 and all of Appendix A. For one epoch and rows $(1,0),(-1,1)$, opposite **fixed** signs improve on identical signs. This two vertex Gram is balanced. Appendix A raises sufficiency of an entrywise nonnegative Gram for identical inputs. K1(b) establishes that implication for the stated moments. The paper asks about a stronger distributional reduction.
* [Dong and Ganesh, 10 February 2026, v2 on 11 June](https://arxiv.org/html/2602.09338v2), setup, Algorithms 1 and 2, Theorem 5.1 and Appendix D, Lemma D.1. Eligible records are sampled with a probability after exclusion for the previous $b-1$ steps. The number of participations can vary. They assume a nonnegative triangular strategy. Their adaptive mixture comparison again uses deterministic row bounds.
* [Schuchardt and Kalinin, 29 January 2026, v4 on 6 November](https://arxiv.org/html/2601.21636v4), Lemmas 2.8 and 4.2 and the Gram computation. They derive the integer moment sum for a Gaussian mixture. Lemma 2.8 takes nonnegative triangular strategies. The cyclic band structure of their mode Gram concerns computation.
* [Andrew and Ganesh, 12 November 2026](https://arxiv.org/html/2611.17596v1), §§2 to 5 and the discussion of forward and reverse estimation. Their object is an aligned Gaussian mixture. Their second moment bounds concern importance weights for privacy accounting.

The information timing in K1 agrees with these adaptive query models. The map from target inputs to mode rows imposes additional consistency across modes. McKenna and Ganesh's Lemma 1 and Andrew and Ganesh's §2.1 state the aligned reduction in broad language. Their cited row norm argument justifies that application for nonnegative strategies. With a signed strategy it generally gives an envelope using absolute entries. These passages do not establish an unrestricted signed Gram reduction. A directional second moment comparison by itself also does not decide every two sided DP claim in those papers.

I checked [Chua et al., Theorem 3.1 and Algorithm 2](https://arxiv.org/html/2412.16802v2) and [Feldman and Shenfeld, Lemma 3.1 and its proof](https://arxiv.org/html/2502.08202). They handle adaptive queries through balls and bins or allocation of dominated steps. For independent Gaussian noise the canonical pair is already attainable by a constant direction. A past contribution under correlated noise can still shift a later released row. This is the source of the cross terms used in K1(a).

I also checked the conditional composition arguments in [Feldman and Zrnic](https://arxiv.org/pdf/2008.11193), proof of Theorem 3.1, [fully adaptive GDP composition](https://arxiv.org/html/2210.17520v1), Theorem 1, and [individual GDP accounting](https://arxiv.org/pdf/2209.15596), Theorems 11 and 12. They control adaptive expenditure of privacy parameters. They do not compute the hidden signed mixture optimum.

### Citation searches

I searched arXiv full text and the web by title, identifier and combinations of adaptive queries, Gaussian mixtures, fixed inputs, signed Gram matrices, random allocation, BandMF, wraparound separation, Nested RA and Pareto dominance. I repeated the search with citation strings, alternate sampler names and December 2026 date filters.

I queried OpenAlex citing works for the eight requested arXiv records and 2310.15526, 2412.16802, 2601.21636 and 2502.08202. The responses gave 363 links and 186 distinct work IDs. I screened titles and searched relevant texts. OpenAlex returned zero citing works for 2609.01944, 2610.12712 and 2611.17596. Its coverage is incomplete. The Continuable Intelligence note below already cites Che and Xu.

Additional reading was selective. I checked the sampling objectives in [2605.07072](https://arxiv.org/html/2605.07072), §3, the amplification argument in another 2026 preprint, and the separation model in [2603.11029](https://arxiv.org/html/2603.11029). I searched the accounting and related work passages of [2602.17284](https://arxiv.org/html/2602.17284), [2610.42117](https://arxiv.org/html/2610.42117), [2610.33333](https://arxiv.org/html/2610.33333), [2610.09651](https://arxiv.org/html/2610.09651), [2610.42139](https://arxiv.org/html/2610.42139), [2611.37850](https://arxiv.org/html/2611.37850) and [2401.10294](https://arxiv.org/html/2401.10294). I read the abstract of [2610.17120](https://arxiv.org/abs/2610.17120). I did not read all 186 works in full.

### Recent repositories and preprints

* [Continuable Intelligence](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/e18ec6c6a430dd85026b8e6f919210b4a71fa3b7). I checked the full tree and catalogue. I searched file contents in all 184 problem folders. This covered all 4,044 non-PDF paths, including 368 Markdown and 3,126 Lean files. Identical blobs were searched once. I checked the [subsampled Gaussian problem](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy) in detail, including the research note and extracted guide text. Some guide symbols decoded poorly. Its crossing compares deterministic and Poisson batches. Its directional result concerns composed Poisson sampling. It explicitly separates Che and Xu's allocation crossover. The sign balance hit in the neural network folder concerns LipSDP. I did not read the other 366 PDF attachments.
* [mfine15](https://github.com/mfine15/dp-theory-verified/tree/601fabc29b5dcb9395125017018ac05c60b8b650). I searched all 136 non-PDF files, including 32 TeX manuscripts. I inspected the schedule discussion in manuscript 09, the adaptive model and Gaussian covariance argument in 19, and the BandMF statements in the Paper17 ledger. In [manuscript 30](https://github.com/mfine15/dp-theory-verified/blob/main/papers/30-shuffled-banded-ftrl/paper.tex) I read the experiment, hidden order recursion, disclosure and collision arguments. It gives a general adaptive optimization and a fixed path sum. It explicitly distinguishes that expression from an adaptive upper bound. Its two position example changes the common record. I did not read duplicate PDFs or recheck Lean proofs.
* [Google DeepMind](https://github.com/google-deepmind/formal-papers). I read the repository guide and checked the [public catalogue](https://google-deepmind.github.io/formal-papers/) dated 23 December 2026. I searched all 16 catalogue shards, covering 24,831 titles and arXiv IDs. The root contains the shared library. Papers live in separate period repositories. No requested arXiv ID appeared. I did not inspect every proof or annotation.
* [Drew Stone](https://drewstone.github.io/research). I searched the research page and read the 15 December shuffle entry. It concerns adaptive local randomizers and a general shuffle bound. I did not read the linked proof files.
* I searched Zenodo records created from 23 September through 23 December 2026 inclusive. Five searches used privacy amplification, correlated noise, matrix mechanisms, BandMF, DP-FTRL, shuffled Gaussian queries, random allocation, sign balance, balls in bins and recent paper identifiers. They returned 42 distinct records. I screened the metadata and read relevant descriptions. These were targeted searches of the date range.
* [Mausberg, 8 October](https://zenodo.org/records/23244258) has a close precursor to the adaptive rule. I also read the final appendix of the [public TeX manuscript](https://github.com/SamMausberg/adaptive-shuffled-gaussian-accounting/blob/main/paper/main.tex). A prefix likelihood test changes the final sign to beat a proposed pair in shuffled fixed size batches. The target position affects both hypotheses. [Shmalo, 14 November](https://zenodo.org/records/24215419) reports a related switch and numerical Rényi comparisons. A [23 November manuscript](https://zenodo.org/records/24451490) uses posterior signs. These comparisons concern a conjectured shuffle pair. K1(a) has one pure Gaussian reference and optimizes against **all** fixed vectors.
* [Vats, 22 December](https://zenodo.org/records/25511848) explicitly reports an adaptive advantage over every fixed strategy for a finite alphabet example. This is a close precedent for the broad phenomenon. The record distinguishes the finite example from the Gaussian results. I found no signed triangular Gaussian example there. Its linked GitHub repository returned 404 when checked.
* I also read the Zenodo descriptions for [11 December](https://zenodo.org/records/25102316) and [12 December](https://zenodo.org/records/25130980) on adaptive shuffling, [bounded range feedback](https://zenodo.org/records/25136479), [three shuffled batches](https://zenodo.org/records/24635305), [fixed composition](https://zenodo.org/records/24094264) and [order two shuffle amplification](https://zenodo.org/records/25568877). The Zenodo PDF attachments were **not read**. The descriptions alone cannot exclude stronger results inside them.

**Not read** includes sources at eprint.iacr.org, OpenReview and Project Euclid. I used arXiv for the ICLR papers. I did not attempt to bypass access checks. A negative search verdict applies only to the material described here.

## Reproduction

The local checks are in [examples.py](examples.py) and [moments.py](moments.py). I ran both with Python and used NumPy, SciPy and mpmath for the numerical examples. The moment enumeration uses exact Python integers. The scripts read no external data. No project build was run.
