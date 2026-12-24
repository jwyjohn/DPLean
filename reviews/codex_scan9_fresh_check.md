# codex review (check of claims: recent papers), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan9.md`; its claim names differ from the theorem names of the final document `docs/归属上限与调参、合成文本、联邦训练与文本私有化.md`. Claims that are not in the final document were not used. Where a later audit report `reviews/codex_scan10_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| F1. Theorem 1 of the prompt paper, including its error floors | FULLY PROVED | KNOWN | [2612.07555v2](https://arxiv.org/html/2612.07555v2), 9 Dec 2026, Theorem 1 | High |
| F1. Exact recursion for arbitrary priors, budgets, \(K,T\) | FULLY PROVED | FOLLOWS EASILY | [1507.05766v2](https://arxiv.org/html/1507.05766v2), 9 Nov 2015, Corollary 12, and [1407.1338v3](https://arxiv.org/html/1407.1338v3), 19 Nov 2015, Theorem 4 | High |
| F1. Binary case | FULLY PROVED | KNOWN | [1311.0776v4](https://arxiv.org/html/1311.0776v4), 6 Dec 2015, Theorem 3.3 | High |
| F1. Pairwise testing curve upper bound | FULLY PROVED | KNOWN | [2410.22235v1](https://arxiv.org/html/2410.22235v1), 29 Oct 2024, Lemma 11 | High |
| F1. Strict gap from that curve for every \(K\ge3,T\ge2,\varepsilon>0\) with equal budgets | FULLY PROVED | NOT FOUND | [2410.22235v1](https://arxiv.org/html/2410.22235v1), 29 Oct 2024, and the binary composition theorem | Medium to low |
| F1. Exact two-turn formula for every \(K\), including unequal budgets | FULLY PROVED | FOLLOWS EASILY | [2102.06062v2](https://arxiv.org/html/2102.06062v2), 26 Oct 2021, Theorem 3 | Medium |
| F1. Five categories, five turns, \(\varepsilon=0.5\), including the worked example's floors | FULLY PROVED | NOT FOUND | [2612.07555v2](https://arxiv.org/html/2612.07555v2), 9 Dec 2026, §5.2 | Medium to low |
| F1. The other decimal values for budget allocations and thresholds | ONLY NUMERIC | NOT FOUND | [2612.07555v2](https://arxiv.org/html/2612.07555v2), 9 Dec 2026 | Medium |
| F2. Optimality for arbitrary positive level targets on complete trees | FULLY PROVED | FOLLOWS EASILY | [2305.08175v5](https://arxiv.org/html/2305.08175v5), 11 Jun 2026, Theorem 4.2, and [2612.28307v1](https://arxiv.org/html/2612.28307v1), 17 Dec 2026, Appendix C | High |
| F2. Node targets, \(19/12\) against \(5/3\) | FULLY PROVED | NOT FOUND | [2612.28307v1](https://arxiv.org/html/2612.28307v1), 17 Dec 2026, Figure 6 and Appendix C | Medium to high |
| F2. Exact unrestricted optimum for those four leaves | FULLY PROVED | NOT FOUND | [2612.28307v1](https://arxiv.org/html/2612.28307v1), 17 Dec 2026 | Medium |
| F3. Upper bound \(2(1-\beta)C/(n-2f)\) | FULLY PROVED | KNOWN | [2611.10898v1](https://arxiv.org/html/2611.10898v1), 7 Nov 2026, Appendix F.2 | High |
| F3. Attainment of that bound over the stated input domain | FULLY PROVED | FOLLOWS EASILY | [2611.10898v1](https://arxiv.org/html/2611.10898v1), 7 Nov 2026, Appendices F.1 and F.2 | High |
| F3. Proposition 1's printed equality | FALSE | KNOWN | [2611.10898v1](https://arxiv.org/html/2611.10898v1), 7 Nov 2026, Proposition 1 | High |
| F3. Validity of the printed upper bound and the noise calibration | FULLY PROVED | KNOWN | [2611.10898v1](https://arxiv.org/html/2611.10898v1), 7 Nov 2026, Theorem 2 | High |

## 1. F1. Exact success after adaptive private releases

### 1.1. What the paper assumes

I checked the version history and the HTML of [2612.07555v2](https://arxiv.org/abs/2612.07555v2).

The original submission was on 4 December 2026. Version 2 was submitted on 9 December 2026.

The relevant assumptions are as follows.

* One secret \(S\) remains fixed throughout the session.
* The set of possible secrets is finite.
* Every two secrets are adjacent.
* Each release obeys pure differential privacy conditional on the previous releases.
* The adversary knows the mechanism and the prior.
* The adversary makes one final guess.
* The external model's responses depend on the released prompts and carry no additional secret information conditional on those prompts.

There are three separate optimization problems.

1. The paper minimizes utility loss under privacy constraints.
2. The research note maximizes guessing success over all mechanisms satisfying the per-turn DP constraints.
3. One can also maximize guessing success subject to both the DP constraints and the paper's error floors.

I prove the exact answer to problem 2. For the worked example, I also prove the exact answer to problem 3.

The paper's full-horizon LP in §4.2 imposes a single sequence privacy constraint. An arbitrary mechanism satisfying that constraint need not admit a prescribed decomposition into private turns.

### 1.2. The printed Theorem 1

**Verdict: FULLY PROVED.**

Let \(V_t\) be the largest posterior mass after \(t\) releases. Write \(W_t=\mathbb E V_t\). Put

\[
g_E(v)=\frac{Ev}{1+(E-1)v}.
\]

Fix a history and a possible next output. Write \(p_i\) for its probability under secret \(i\), and \(u_i\) for the current posterior.

For every \(j\ne i\),

\[
p_j\ge p_i/E.
\]

Consequently,

\[
\frac{u_i p_i}{\sum_j u_jp_j}
\le
\frac{u_i}{u_i+(1-u_i)/E}
=g_E(u_i).
\]

This holds for every output of positive probability.

The function \(g_E\) is increasing and concave on \([0,1]\) for \(E\ge1\). Taking the maximum over \(i\), then averaging and applying Jensen's inequality, gives

\[
W_t\le g_{E_t}(W_{t-1}).
\]

The conditional error floor \(d_t\) gives \(W_t\le1-d_t\).

Finally,

\[
g_A(g_B(v))=g_{AB}(v).
\]

Induction gives

\[
W_T\le
\min\left\{
g_{\prod_{t=1}^T E_t}(W_0),
\min_{1\le j\le T}
g_{\prod_{t=j+1}^T E_t}(1-d_j)
\right\}.
\]

This proves the printed statement. The proof agrees with [Appendix A.3](https://arxiv.org/html/2612.07555v2#A1.SS3).

The distinction between a conditional expected error floor and an error bound for an individual transcript matters. The theorem uses the former.

**Attainment.** The DP term can be attained for a uniform prior and a single release. With several prescribed positive budgets, it can be strictly loose. The five-turn example gives a large strict gap.

### 1.3. Exact answer for arbitrary \(K,T\)

**Verdict: FULLY PROVED. Attained.**

Here is a complete finite statement suitable for formalization.

Let \(I\) be a finite nonempty set of cardinality \(K\). Let \(T\ge0\). Let \(E_1,\ldots,E_T\) be real numbers at least one.

A mechanism can use any finite output set at each history. Every conditional probability matrix \(P\) in turn \(t\) satisfies

\[
P_{io}\ge0,\qquad
\sum_oP_{io}=1,\qquad
P_{io}\le E_tP_{jo}
\]

for all \(i,j,o\).

For \(A\subseteq I\), define

\[
r_A(i)=
\begin{cases}
E_t&i\in A,\\
1&i\notin A.
\end{cases}
\]

Define recursively, for nonnegative vectors \(u\),

\[
H_{T+1}(u)=\max_i u_i,
\]

and

\[
H_t(u)=
\max_{w\in\mathcal W_t}
\sum_{A\subseteq I}w_AH_{t+1}(u\odot r_A),
\]

where

\[
\mathcal W_t=
\left\{
w\ge0:
\sum_A w_A r_A(i)=1\quad\text{for every }i
\right\}.
\]

For every prior \(\pi\), the largest possible final Bayes success is

\[
\boxed{H_1(\pi).}
\]

One can omit either of the two constant rays. The note's choice of proper subsets, including the empty subset, is valid.

#### Proof of the column decomposition

Let \(E>1\), and suppose a column \(x\) satisfies

\[
0\le x_i\le E x_j
\quad\text{for all }i,j.
\]

Put \(m=\min_i x_i\).

If \(m=0\), the column is zero.

Otherwise, define

\[
q_i=\frac{x_i/m-1}{E-1}.
\]

Then \(0\le q_i\le1\). For each subset \(A\), put

\[
c_A=m
\prod_{i\in A}q_i
\prod_{i\notin A}(1-q_i).
\]

Expanding the products gives

\[
\sum_A c_A=m,\qquad
\sum_{A\ni i}c_A=mq_i.
\]

Hence

\[
\sum_A c_A r_A(i)
=m+(E-1)mq_i=x_i.
\]

At least one \(q_i\) is zero. Thus \(c_I=0\).

For \(E=1\), every column is constant. The empty subset suffices.

This proves the decomposition using finite sums and products. It also handles ties between the entries of a column.

#### Proof of optimality

I use induction on the number of remaining turns.

The terminal function \(H_{T+1}\) is positively homogeneous and subadditive.

Assume the same properties for \(H_{t+1}\).

Fix a first conditional channel \(P\). The largest continuation value is

\[
\sum_o H_{t+1}(u\odot P_{\cdot o}).
\]

The identity follows from Bayes' rule and positive homogeneity. The unnormalized posterior after \(o\) is \(u\odot P_{\cdot o}\).

Decompose each column by the preceding construction:

\[
P_{\cdot o}=\sum_A c_{oA}r_A.
\]

Subadditivity and positive homogeneity yield

\[
H_{t+1}(u\odot P_{\cdot o})
\le
\sum_A c_{oA}H_{t+1}(u\odot r_A).
\]

Set \(w_A=\sum_o c_{oA}\).

The row sum conditions give

\[
\sum_Aw_Ar_A(i)=1
\]

for every \(i\). The resulting value is bounded by \(H_t(u)\).

Conversely, every feasible \(w\) defines a valid conditional channel,

\[
P(A\mid i)=w_A r_A(i).
\]

Its value is the displayed objective if each child uses an optimal continuation.

The feasible set is nonempty. It is closed. Since every \(r_A(i)\ge1\), every feasible vector satisfies \(\sum_Aw_A\le1\). Thus it is compact.

The objective is linear in \(w\). A maximizer exists.

The function \(H_t\) is positively homogeneous. For nonnegative \(u,v\),

\[
\begin{aligned}
H_t(u+v)
&\le
\max_w\sum_Aw_A
\left(H_{t+1}(u\odot r_A)+H_{t+1}(v\odot r_A)\right)\\
&\le H_t(u)+H_t(v).
\end{aligned}
\]

This completes the induction.

All maximizing mechanisms are finite constructions. A basic optimal solution uses at most \(K\) positive columns per history.

#### A finite expression without an LP oracle

There is a useful equivalent form.

For \(E>1\), consider nonnegative weights \(z_A\) on nonempty subsets satisfying

\[
\sum_{A\ni i}z_A=1
\quad\text{for all }i.
\]

Write \(s=\sum_Az_A\).

The associated channel has weights

\[
w_A=\frac{z_A}{E-1+s}.
\]

Conversely, a feasible channel using nonempty rays has a common total weight on the subsets containing each input. Dividing by that common total gives such a \(z\).

The constant ray can be replaced by a multiple of the full-set ray.

The one-step expression becomes

\[
\max_z
\frac{\sum_Az_AH_{t+1}(u\odot r_A)}
     {E-1+\sum_Az_A}.
\]

The feasible \(z\) form a bounded polytope independent of \(E\).

A linear-fractional objective with positive denominator attains its maximum at a vertex. Indeed, the value at a convex combination is a weighted average of the values at its constituent points, using the denominators as additional weights.

Consequently, one can enumerate the vertices of a fixed zero-one incidence matrix. Each vertex has at most \(K\) positive entries. All its entries are rational.

This gives an exact finite expression for general \(K,T\), arbitrary priors, and arbitrary prescribed budgets.

I have no comparably short elementary closed form for all \(K,T\).

### 1.4. Binary secrets

**Verdict: FULLY PROVED. KNOWN. Attained.**

For a binary secret, write the randomized-response matrix as

\[
R_E=\frac1{E+1}
\begin{pmatrix}
E&1\\
1&E
\end{pmatrix}.
\]

For any DP column \((a,b)\) with \(E>1\), define

\[
c=\frac{Ea-b}{E-1},
\qquad
d=\frac{Eb-a}{E-1}.
\]

Both numbers are nonnegative.

Direct multiplication gives

\[
R_E
\begin{pmatrix}c\\d\end{pmatrix}
=
\begin{pmatrix}a\\b\end{pmatrix}.
\]

Applied to every column of a channel, the two resulting rows of coefficients each sum to one.

Thus every binary DP channel is a post-processing of randomized response.

One can perform this simulation separately at each history. Independent randomized responses with the prescribed budgets therefore dominate the entire adaptive mechanism for the binary decision problem.

For a uniform prior and common \(E\),

\[
\boxed{
W_T=
\frac{\sum_{j=0}^T\binom Tj E^{\max(j,T-j)}}
     {2(1+E)^T}.
}
\]

This equals

\[
\frac12+
\frac12\operatorname{TV}
\left(
\operatorname{Bin}(T,E/(1+E)),
\operatorname{Bin}(T,1/(1+E))
\right).
\]

The formula includes \(E=1\) by direct substitution.

This is covered by the binary domination and composition arguments in [1311.0776v4](https://arxiv.org/html/1311.0776v4) and [1507.03113v2](https://arxiv.org/html/1507.03113v2).

### 1.5. Exact two-turn answer for every \(K\)

**Verdict: FULLY PROVED. Attained.**

The note's proposed formulas are correct. The general formula also gives exact answers for unequal budgets.

Let \(K\ge2\). Let \(a,b\ge1\) be the likelihood-ratio limits of the first and second turns. The prior is uniform.

Then

\[
\boxed{
W_2(K;a,b)=
\max_{1\le m\le K}
\frac{mab}{(b+m-1)(K+m(a-1))}.
}
\tag{1}
\]

#### One-turn lemma

For nonnegative unnormalized prior weights \(u_i\), the exact one-turn value at likelihood-ratio limit \(b\) is

\[
L_b(u)=
\max_{\varnothing\ne S\subseteq I}
\frac{b\sum_{i\in S}u_i}{b+|S|-1}.
\tag{2}
\]

This is the pure-DP specialization of `Extraction.isGreatest_oneGuess`.

Here is an elementary proof.

Replace the output by the resulting guess. Write \(p_{ij}\) for the probability of guessing \(j\) on input \(i\). Put \(x_i=p_{ii}\), and \(D=\sum_i x_i\).

Every row satisfies

\[
1\ge x_i+\frac1b\sum_{j\ne i}x_j.
\]

Therefore,

\[
D+(b-1)x_i\le b.
\]

Let \(M\) denote the right-hand side of (2).

For every nonempty \(S\),

\[
\sum_{i\in S}(bu_i-M)\le (b-1)M.
\]

Take \(S=\{i:bu_i>M\}\). The same inequality holds if \(S\) is empty.

For \(b>1\),

\[
\begin{aligned}
b\sum_i u_ix_i-MD
&\le\sum_i(bu_i-M)_+x_i\\
&\le\frac{b-D}{b-1}\sum_i(bu_i-M)_+\\
&\le(b-D)M.
\end{aligned}
\]

Hence \(\sum_i u_ix_i\le M\).

For \(b=1\), all rows coincide. Guessing a largest prior mass is optimal.

To attain (2), choose a maximizing subset \(S\). Use randomized response on its elements. On an input outside \(S\), output a uniform element of \(S\).

The resulting channel satisfies the DP inequalities. Its success is exactly the expression in (2).

#### Upper bound for two turns

Fix any first output. Let \(x_i\) be its probability under input \(i\).

For a subset \(S\) of size \(m\),

\[
(K-m)\sum_{i\in S}x_i
\le am\sum_{j\notin S}x_j.
\]

This follows by summing \(x_i\le ax_j\) over all \(i\in S,j\notin S\).

Consequently,

\[
\sum_{i\in S}x_i
\le
\frac{am}{K+m(a-1)}\sum_i x_i.
\]

Apply the one-turn lemma to the remaining release. For this first output, the continuation value is at most

\[
\left(
\max_{1\le m\le K}
\frac{mab}{(b+m-1)(K+m(a-1))}
\right)\sum_i x_i.
\]

Sum over first outputs. Divide by \(K\). This proves the upper bound in (1).

This also provides a dual certificate. If \(M_2\) is the right-hand side of (1), the first-turn LP has the feasible dual vector

\[
\lambda_i=M_2
\]

for the unnormalized all-ones prior. The preceding inequality verifies every column constraint.

#### Attainment

Fix a maximizing \(m\). Number the secrets cyclically.

For each cyclic interval \(S_j\) of length \(m\), release its index \(j\) with probability

\[
P(j\mid i)=
\frac{1+(a-1)\mathbf1_{i\in S_j}}
     {K+m(a-1)}.
\]

Each secret belongs to exactly \(m\) such intervals. Hence the rows sum to one.

After observing \(j\), use randomized response on \(S_j\) at parameter \(b\). On inputs outside \(S_j\), use the uniform distribution on \(S_j\).

The success of guessing that second output is

\[
\frac{ma}{K+m(a-1)}
\frac{b}{b+m-1}.
\]

This is the upper bound. Therefore the maximum is attained.

#### Equal budgets

Set \(a=b=E\), and write

\[
f_m=\frac{mE^2}{(E+m-1)(K+m(E-1))}.
\]

For \(E>1\), cross multiplication gives

\[
f_{m+1}\ge f_m
\quad\Longleftrightarrow\quad
K\ge m(m+1).
\]

An optimal integer \(m\) therefore satisfies

\[
m(m-1)\le K\le m(m+1).
\]

For \(E=1\), all choices give \(1/K\).

In particular,

\[
\boxed{W_2(3;E,E)=\frac{2E^2}{(E+1)(2E+1)}}
\]

and

\[
\boxed{W_2(4;E,E)=\frac{E^2}{(E+1)^2}.}
\]

Both have the attaining mechanism described in the note.

The maximizing subset size is determined entirely by \(K\) when the budgets are equal.

#### Unequal budgets and order

If \(a,b>1\), the adjacent comparison becomes

\[
f_{m+1}\ge f_m
\quad\Longleftrightarrow\quad
K(b-1)\ge m(m+1)(a-1).
\]

A small exact example establishes the significance of order.

\[
\boxed{
W_2(5;2,3)=\frac9{20}
>
\frac49=W_2(5;3,2).
}
\]

Both mechanisms have total privacy budget \(\log6\).

For \(a=2,b=3\), a maximizing subset size is three. For \(a=3,b=2\), it is two.

This is a short Lean statement with rational constants.

### 1.6. The pairwise testing bound and its strictness

#### The upper bound

Let \(F_T\) be the largest power at any specified test size for the product of \(T\) binary randomized responses.

For a guess event \(G_i\), write

\[
p_i=P_i(G_i),\qquad
q_i=\frac1{K-1}\sum_{j\ne i}P_j(G_i).
\]

Binary domination gives

\[
p_i\le F_T(P_j(G_i))
\]

for every \(j\ne i\).

The curve \(F_T\) is concave. Hence

\[
p_i\le F_T(q_i).
\]

For \(a=K^{-1}\sum_i p_i\),

\[
\frac1K\sum_iq_i=\frac{1-a}{K-1}.
\]

Another application of concavity gives

\[
a\le F_T\left(\frac{1-a}{K-1}\right).
\tag{3}
\]

The right-hand side decreases with \(a\). The equation obtained by replacing the inequality with equality has a unique solution \(a_*\).

The bound is \(W_T\le a_*\).

This is also the \(m=1\) specialization of the library's `Extraction.replace_uniform_iff`. The relevant published bound follows immediately from [2410.22235, Lemma 11](https://arxiv.org/html/2410.22235v1#S3).

#### Strictness theorem

**Verdict: FULLY PROVED. Prior art: NOT FOUND.**

For every integer \(K\ge3\), integer \(T\ge2\), common \(E>1\), and uniform prior,

\[
\boxed{W_T<a_*.}
\tag{4}
\]

The exact value \(W_T\) is attained. The quantity \(a_*\) is attained in the larger class of channels satisfying just the final curve constraint.

Here is a complete proof.

##### Step 1. Binary supporting inequalities

Let \(P_t,Q_t\) be the two laws of \(t\) independent binary randomized responses.

For an integer \(d\), define

\[
D_t(d)=\sum_z(P_t(z)-E^dQ_t(z))_+.
\]

The likelihood ratios are \(E^{2j-t}\), with \(0\le j\le t\).

For every ordered pair of secrets and every transcript event \(G\),

\[
P_i(G)-E^dP_j(G)\le D_T(d).
\tag{5}
\]

This follows from the explicit binary simulation in §1.4.

The testing curve is

\[
F_T(x)=
\min_{d\in\{-T,-T+2,\ldots,T\}}
\{E^dx+D_T(d)\}.
\tag{6}
\]

To see this, sort the binary output words by likelihood ratio. An optimal test accepts the largest ratios first. It can randomize on the final ratio class. Each segment has the corresponding slope and intercept in (6).

At \(a_*\), choose a supporting exponent \(d\) attaining the minimum in (6).

Suppose a mechanism attains \(a_*\). Average (5) for \(G=G_i\) over all ordered pairs \(i\ne j\). The result is

\[
a_*-\frac{E^d(1-a_*)}{K-1}\le D_T(d).
\]

Equality holds by the choice of \(d\).

Every summand satisfied its own upper bound. Thus every ordered pair satisfies equality in (5).

By the attained recursion, we can choose a maximizing mechanism whose nonzero columns at each history are proportional to staircase vectors.

##### Step 2. Two facts about equality

Consider one pair of inputs. Let their first-output probabilities be \(u_o,v_o\). Write \(r=T-1\).

For any event, decompose it according to its first output. Its value in (5) is bounded by

\[
\sum_o u_oD_r\left(d-\log_E(u_o/v_o)\right).
\tag{7}
\]

Expression (7) is at most \(D_T(d)\). It is the best test after the first channel followed by \(r\) independent binary randomized responses. The first channel itself is a post-processing of one binary randomized response.

Consequently, equality in (5) forces equality in each conditional testing inequality in (7) for every positive first output.

The second fact concerns a test on \(r\) remaining answers with a threshold \(E^d\), where

\[
|d|\le r-1,\qquad d\equiv r-1\pmod2.
\tag{8}
\]

There is no likelihood-ratio tie at that threshold in the \(r\)-fold binary experiment.

Define

\[
A=P_r\{P_r/Q_r>E^d\},
\qquad
B=Q_r\{P_r/Q_r>E^d\}.
\]

Every test attaining \(D_r(d)\) has probabilities exactly \((A,B)\). Indeed, its simulation on the binary experiment must accept every positive coefficient and reject every negative coefficient.

Moreover,

\[
A-E^{d-1}B=D_r(d-1),
\quad
A-E^{d+1}B=D_r(d+1).
\tag{9}
\]

The same test is optimal at both adjacent thresholds. The only changed decisions are permitted ties.

##### Step 3. Equality forbids an equal-probability output

In the setting (8), suppose a test on \(r\) remaining answers attains \(D_r(d)\).

I claim that its first conditional channel cannot have a positive output with equal probabilities under the two inputs.

Simulate this first channel by binary randomized response. For such an output \(o\), the two simulation probabilities are equal and positive. This follows directly from the formulas for \(c,d\) in §1.4.

Among the following \(r-1\) binary answers, there is a word whose likelihood ratio is \(E^d\). Condition (8) guarantees its existence.

Combined with the first randomized-response bit, the full likelihood ratios are then \(E^{d+1}\) and \(E^{d-1}\).

The optimal binary test must accept the first and reject the second.

Once both first bits produce \(o\), the subsequent test has the same conditional behavior for this suffix word. It cannot perform both decisions.

This contradicts equality.

##### Step 4. Excluding interior supporting exponents

Assume \(-T+2\le d\le T-2\).

Take any positive first output of the staircase mechanism. Its entries take at most two distinct values.

Since \(K\ge3\), two different inputs \(i,j\) have equal entries.

By Step 2, conditional on this output, the test \(G_i\) against \(j\) attains \(D_r(d)\).

The conditional probability of \(G_i\) under \(i\) is therefore \(A\), and under \(j\) it is \(B\).

Now take another input \(k\).

If its first entry equals that of \(i\), the same argument gives conditional probability \(B\) under \(k\).

Otherwise, their first likelihood ratio is \(E\) or \(E^{-1}\). Conditional equality therefore requires

\[
A-E^{d\pm1}P_k(G_i\mid o)=D_r(d\pm1).
\]

By (9), this forces \(P_k(G_i\mid o)=B\).

Thus \(G_i\) conditionally attains \(D_r(d)\) against every other input.

The same reasoning applies to \(G_j\).

At the next turn, Step 3 forces the likelihood entries for \(i\) and \(j\) to differ. It also forces the entry for any third input \(k\) to differ from each of them.

This requires three distinct entries in a staircase column. Such a column does not exist.

##### Step 5. Excluding the endpoint exponents

At \(d=T\), equality would imply

\[
a_*=\frac{E^T}{K-1+E^T}.
\]

Each positive transcript would attain the largest possible posterior mass.

For each such transcript, its winning secret must have likelihood ratio \(E^T\) against every other secret.

Each of the \(T\) factors is bounded by \(E\). Thus each turn must favor that same secret by exactly \(E\) against every competitor.

After the first output, the winning secret is already determined. Every positive continuation must continue favoring it by \(E\). Summing the second-turn probabilities contradicts row normalization.

At \(d=-T\), the supporting line is

\[
F_T(x)\le1-E^{-T}(1-x).
\]

At the fixed point of the \(d=T\) line, the \(d=-T\) line lies strictly above it. The difference is

\[
\frac{(K-2)(E^T-1)}
{E^T(K-1+E^T)}>0.
\]

Hence \(d=-T\) cannot determine the minimum fixed point.

All possibilities are excluded. This proves (4).

#### A short concrete version

Take \(K=3,T=2,E=2\).

The exact value is

\[
W_2=\frac8{15}.
\]

The binary curve is

\[
F_2(x)=\min\{4x,\ x+1/3,\ (3+x)/4\}.
\]

Its fixed point for three categories is

\[
a_*=\frac59.
\]

Thus

\[
\boxed{\frac8{15}<\frac59<\frac23.}
\]

The last quantity is the printed total-budget bound.

This example separates all three quantities using rational arithmetic.

### 1.7. Five categories, five releases, budget \(0.5\)

**Verdict: FULLY PROVED. Attained, including the worked example's error floors.**

The exact value is in the interval

\[
\boxed{
0.394478449009708
<
W_5
<
0.394478449009709.
}
\]

In particular,

\[
W_5<0.3945,\qquad D_5>0.6055.
\]

The number \(0.394\) in the note's introductory table is too small as an upper bound.

The paper's actual worked example uses error floors \(0.58\) on turns one through four and \(0.2\) on turn five. Its DP term is approximately \(0.7528193114\). Its strongest floor term bounds success by \(0.5441910451\). These parameters appear in [§5.2](https://arxiv.org/html/2612.07555v2#S5.SS2).

#### Exact expression

Write \(x=e^{1/2}\). Define

\[
\begin{aligned}
p&=\frac{x+2x/(x+1)}{x+1},\\
q&=\frac{x+(9/2)x/(x+2)}{x+3/2},\\
z&=\frac{x+6x/(x+2)}{x+2},\\
u&=\frac{2xp}{x+1},\\
v&=\frac{x(3q+z)}{x+3}.
\end{aligned}
\]

Then

\[
\boxed{
W_5=
\frac{x(xu+3v/2)}
     {(2x+3)(x+3/2)}.
}
\tag{10}
\]

I verified this expression throughout the rational interval

\[
L=\frac{164872}{100000}
\le x\le
\frac{164873}{100000}=U.
\]

The proof uses 41 states and 377 column inequalities.

#### State representation

At a history, normalize the greatest likelihood weight to one.

With \(r\) turns remaining, let \(n_j\) be the number of secrets with normalized weight \(x^{-j}\).

A secret at distance \(j\ge r\) can never strictly beat a current leader. Its likelihood can grow relative to that leader by at most \(x^r\).

It can be omitted from the optimization. In an attaining channel, assign it any row obtained as a convex combination of active rows. This preserves the per-turn DP inequalities.

The state is the tuple

\[
s=(n_0,\ldots,n_{r-1}).
\]

Trailing coordinates that cannot yet occur are omitted. Thus the root is \(5\). After one turn the possible states are \(14,23,32,41,50\).

The digits represent counts. For example, \(203\) means two current leaders and three secrets two powers below them.

Write \(V_r(s)\) for the unnormalized optimal value.

A column is specified by counts \(c_j\) of favored secrets in each nonempty group. Define

\[
f_j(c)=c_j/n_j.
\]

The corresponding averaged likelihood entries are

\[
a_j(c)=1+(x-1)f_j(c).
\]

For each group, distribute the column weight uniformly over the subsets having those counts.

The successor histogram is obtained by putting the favored members of group \(j\) into position \(j\), and the remaining members into position \(j+1\).

If \(c_0=0\), remove the empty first position. Otherwise the next maximum weight is multiplied by \(x\).

Delete positions whose distance reaches the new number of remaining turns.

Let \(s'\) denote the resulting histogram. The continuation coefficient is

\[
C_c=
\begin{cases}
V_{r-1}(s')&c_0=0,\\
xV_{r-1}(s')&c_0>0.
\end{cases}
\]

Use \(V_0=1\).

Symmetrizing the ray weights within each equal-weight group preserves the objective. Hence the reduced LP is exact.

#### Rational certificate for all states

The following table specifies a maximizing basis at every state.

Enumerate the count vectors \(c\) in increasing lexicographic order. Omit empty groups from the vector. Include the all-zero vector at index zero.

For example, at state \(23\), column number \(2\) is \((0,2)\), and column number \(8\) is \((2,0)\).

The entries in the right column are basis indices.

| Remaining turns | State | Basis indices |
|---:|---|---|
| 1 | 1, 2, 3, 4, 5 | 1 in each case |
| 2 | 10 | 1 |
| 2 | 11 | 1, 2 |
| 2 | 12 | 1, 3 |
| 2 | 13 | 2, 4 |
| 2 | 14 | 2, 5 |
| 2 | 20 | 1 |
| 2 | 21 | 1, 4 |
| 2 | 22 | 2, 6 |
| 2 | 23 | 2, 8 |
| 2 | 30 | 2 |
| 2 | 31 | 4, 5 |
| 2 | 32 | 2, 6 |
| 2 | 40 | 2 |
| 2 | 41 | 4, 5 |
| 2 | 50 | 2 |
| 3 | 104 | 3, 5 |
| 3 | 113 | 3, 6, 12 |
| 3 | 122 | 2, 5, 12 |
| 3 | 131 | 5, 6, 10 |
| 3 | 140 | 3, 6 |
| 3 | 203 | 5, 6 |
| 3 | 212 | 6, 7, 10 |
| 3 | 221 | 4, 5, 6 |
| 3 | 230 | 3, 5 |
| 3 | 302 | 3, 4 |
| 3 | 311 | 4, 5, 6 |
| 3 | 320 | 3, 4 |
| 3 | 401 | 2, 3 |
| 3 | 410 | 2, 3 |
| 3 | 500 | 1 |
| 4 | 14 | 2, 5 |
| 4 | 23 | 2, 8 |
| 4 | 32 | 5, 6 |
| 4 | 41 | 4, 5 |
| 4 | 50 | 2 |
| 5 | 5 | 2 |

Here are the exact verification rules.

Let \(B\) be the basis for one state. Form the square matrix \(F\) whose columns are \(f(c)\) for \(c\in B\).

Set

\[
t=F^{-1}\mathbf1,\qquad S=\mathbf1^\top t.
\]

Every listed matrix is invertible. Every listed vector \(t\) is nonnegative.

The proposed mechanism assigns total weight

\[
w_c=\frac{t_c}{x-1+S}
\]

to basis column \(c\).

It is feasible because

\[
\sum_{c\in B} t_c f(c)=\mathbf1.
\]

Its value is

\[
V=\frac{\sum_{c\in B}t_c C_c}{x-1+S}.
\tag{11}
\]

For any column \(c\), put \(z=F^{-1}f(c)\).

The dual inequality to check is

\[
\boxed{
\sum_{b\in B}z_b C_b+
\left(1-\sum_{b\in B}z_b\right)V
\ge C_c.
}
\tag{12}
\]

Indeed, define \(y\) by

\[
F^\top y=\frac{C_B-V\mathbf1}{x-1}.
\]

Using (11) gives \(\mathbf1^\top y=V\). Equation (12) is exactly \(a(c)^\top y\ge C_c\).

Thus (11) is both a feasible primal value and a feasible dual value.

#### Verification of the interval inequalities

All quantities in (12) are rational functions of \(x\).

I used the substitution

\[
x=\frac{L+Uh}{1+h},\qquad h\ge0.
\]

For a polynomial represented by its coefficient vector \(p\), multiplication by \(a+bh\) replaces it by

\[
p'_j=ap_j+bp_{j-1},
\]

with missing entries zero.

Start with numerator and common denominator equal to one at \(r=0\).

At each state, multiply the preceding numerator by \(L+Uh\) when \(c_0>0\). Otherwise multiply by \(1+h\).

Write the resulting numerators as \(N_c\). Define

\[
D_S=(L-1+S)+(U-1+S)h,
\qquad
N=\sum_{b\in B}t_bN_b.
\]

For each of the 377 columns, the polynomial

\[
D_S\left(\sum_bz_bN_b-N_c\right)
+(1-\sum_bz_b)(1+h)N
\tag{13}
\]

has nonnegative rational coefficients.

This is the finite arithmetic certificate for (12).

To propagate a common denominator to the next layer, take the product of the distinct \(D_S\) at that layer. Multiply the previous common denominator by this product and by \(1+h\).

For each state's numerator, multiply \(N\) by \(1+h\) and by all these distinct factors except its own \(D_S\).

The distinct values of \(S\), in increasing order, are

| Remaining turns | Values of \(S\) |
|---:|---|
| 1 | \(1,2,3,4,5\) |
| 2 | \(1,3/2,2,5/2,3\) |
| 3 | \(2,7/3,3,4,5\) |
| 4 | \(2,5/2,3\) |
| 5 | \(5/2\) |

The final common denominator has degree 24.

These instructions and the basis table determine every rational operation required to reproduce the certificate. I performed them using exact fractions.

The final unnormalized value is divided by five. Simplifying along the positive branches gives (10).

For a shorter certificate of the numerical upper bound, I independently rounded dual vectors upwards at \(x=164873/100000\). That calculation gave

\[
W_5\le\frac{1972409}{5000000}
=0.3944818<0.3945.
\]

Monotonicity in the permitted likelihood-ratio limit transfers this bound to \(e^{1/2}\).

#### Attaining mechanism and the error floors

The following smaller table gives all positive decisions on the attaining tree. Only active groups appear in the count vectors.

The displayed weights are \(t_c\). Divide them by \(x-1+S\) to obtain the actual column weights.

| Remaining turns | State | Favored counts and weights |
|---:|---|---|
| 5 | 5 | \((2)\) with \(5/2\) |
| 4 | 23 | \((0,2)\) with \(3/2\), \((2,0)\) with \(1\) |
| 3 | 203 | \((1,1)\) with \(1\), \((1,2)\) with \(1\) |
| 3 | 410 | \((1,0)\) with \(3\), \((1,1)\) with \(1\) |
| 2 | 11 | \((0,1)\) with \(1\), \((1,0)\) with \(1\) |
| 2 | 13 | \((0,2)\) with \(3/2\), \((1,0)\) with \(1\) |
| 2 | 14 | \((0,2)\) with \(2\), \((1,0)\) with \(1\) |
| 1 | \(m\) leaders | Choose one leader, with total weight \(m\) |

For each type, choose uniformly among the subsets of that type.

An inactive secret can be included independently with probability \(1/S\) in the favored subset when constructing the column distribution. This makes its row sum one. It preserves all likelihood-ratio inequalities. It also retains the histogram description.

For a full histogram \(n\), including inactive secrets, the conditional expected success after this turn is

\[
\frac{\sum_c t_c x^{\mathbf1_{c_0>0}}}
{(x-1+S)\sum_j n_jx^{-j}}.
\tag{14}
\]

An elementary upper bound throughout \([L,U]\) replaces \(x\) by \(U\) in the numerator and in the negative powers, and by \(L\) in the first denominator factor.

The exact rational checks gave the following bounds.

| Turn | Maximum conditional expected success, rounded upwards | Required maximum |
|---:|---:|---:|
| 1 | 0.262 | 0.42 |
| 2 | 0.262 | 0.42 |
| 3 | 0.402 | 0.42 |
| 4 | 0.414 | 0.42 |
| 5 | 0.538 | 0.80 |

For the fourth turn, the possible full histograms are \(1112,1121,1310,1400\).

For the fifth turn, the total-budget bound alone gives less than \(0.80\).

The choice of both columns at state \(203\) is important for meeting the fourth-turn floor.

Thus the mechanism attains the unrestricted optimum while satisfying every conditional Bayes-error floor in the paper's worked example.

The same optimum holds for those two classes of mechanisms.

This statement concerns the paper's zero-one error floors. A prescribed semantic distortion matrix can impose additional constraints. Fixed application-specific candidate sets can also impose restrictions.

#### Decimal enclosure

Define

\[
s=\sum_{j=0}^{20}\frac1{2^jj!}.
\]

The positive tail satisfies

\[
s<e^{1/2}<s+\frac2{2^{21}21!}.
\]

Both endpoints belong to \([L,U]\).

Evaluate (10) at the two rational endpoints. Monotonicity follows from inclusion of the feasible mechanism classes as \(x\) increases.

Exact rational evaluation gives

\[
0.394478449009708
<
W_5
<
0.394478449009709.
\]

This closes the numerical certification gap in the note.

### 1.8. Independent numerical checks

I implemented a separate rational simplex calculation. It uses groups of equal prior weights, exact basis inverses, and exact primal and dual feasibility checks.

I checked the two-turn formula for \(2\le K\le13\) with

\[
E\in\{6/5,2,7/2\}.
\]

I checked unequal budgets for \(2\le K\le9\), using every ordered pair from \(\{5/4,2,3\}\).

I checked the binary formula and the strict curve gap for \(2\le K\le5\), \(1\le T\le5\), at the three common rational parameters above.

For the five-turn case, the unreduced calculation visited 126 nonterminal states. The second certificate reduced that to 41.

I reproduced the note's main numerical table.

| \(K\) | \(T\) | \(\varepsilon\) | Adaptive optimum | Pairwise bound | Total-budget bound |
|---:|---:|---:|---:|---:|---:|
| 5 | 5 | 0.5 | 0.394478 | 0.475940 | 0.752819 |
| 5 | 3 | 1 | 0.529527 | 0.605753 | 0.833925 |
| 3 | 10 | 0.5 | 0.638711 | 0.704701 | 0.986703 |
| 3 | 2 | 1 | 0.617480 | 0.641411 | 0.786986 |
| 4 | 8 | 0.25 | 0.376472 | 0.428041 | 0.711235 |
| 2 | 10 | 0.5 | 0.778526 | 0.778526 | 0.993307 |
| 2 | 20 | 0.25 | 0.709309 | 0.709309 | 0.993307 |

I also obtained these values independently.

| Budgets | Success |
|---|---:|
| \(0.5,0.5,0.5,0.5,0.5\) | 0.394478449 |
| \(0.7,0.6,0.5,0.4,0.3\) | 0.399868235 |
| \(0.3,0.4,0.5,0.6,0.7\) | 0.409399941 |
| \(1.25,1.25\) | 0.543658646 |
| \(1.5,0.25,0.25,0.25,0.25\) | 0.528395822 |
| \(2.5\) | 0.752819311 |

For prior \((1/2,1/8,1/8,1/8,1/8)\), I obtained \(0.527795414\).

The numerical thresholds for common budgets were approximately \(0.557280\) at success \(0.42\), and \(0.830964\) at success \(0.544\).

At \(K=8,T=3,\varepsilon=0.5\), the difference from \((E/(1+E))^3\) was \(0.0011939604\).

I assign ONLY NUMERIC to these decimal checks outside the certified five-turn example. The exact general recursion applies to all of them.

### 1.9. Prior art

#### Adaptive quantitative information flow

The most important older source is [Boreale and Pampaloni, 1507.05766v2](https://arxiv.org/html/1507.05766v2).

Corollary 12 gives a Bellman equation for optimal finite strategies. Its action set consists of available channels. The uncertainty framework includes error entropy, which corresponds to the probability of an incorrect optimal guess.

The connection to F1 is direct.

1. Choose the uncertainty \(1-\max_i\pi_i\).
2. Allow every per-turn DP channel at the relevant history.
3. Write the continuation value on unnormalized priors.
4. Apply the staircase LP theorem to the resulting continuation utility.

The fourth step is exactly the mechanism optimization in [Kairouz, Oh and Viswanath, 1407.1338v3, Theorems 2 and 4](https://arxiv.org/html/1407.1338v3).

Their result applies because the continuation utility is positively homogeneous and subadditive.

I therefore classify the general recursion as FOLLOWS EASILY.

#### Repeated channels and min-entropy leakage

[Boreale, Pampaloni and Paolini, published online 10 November 2014](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/asymptotic-information-leakage-under-onetry-attacks/F7672D54238FC5AD2B8515A4FC18FFF3) study repeated independent observations with a fixed secret. The accessible abstract describes exponential convergence of leakage and error probabilities.

The same distinction applies to [2409.13003v2](https://arxiv.org/html/2409.13003v2), which studies conditionally independent repeated observations and asymptotic rates.

I read the accessible abstract of [Espinoza and Smith, Min-entropy as a resource, May 2013](https://www.sciencedirect.com/science/article/pii/S0890540113000230). I could not read the full article in HTML.

I checked the reproduced shared-input composition result in [Kawamoto, Chatzikokolakis and Palamidessi, 1611.00455v4](https://arxiv.org/html/1611.00455v4), especially §§3.4, 4.2 and 9.

Their Corollary 16 gives the min-capacity inequality

\[
C_\infty(C_1\parallel C_2)
\le C_\infty(C_1)+C_\infty(C_2).
\]

It is credited there to Espinoza and Smith.

Theorem 9 gives a corresponding bound for generalized gain functions with an additional prior-dependent term.

The bounds control composition of specified channels. They do not supply the exact finite optimum in F1.

I also checked the accessible HTML text of [Min-Entropy Leakage of Channels in Cascade, May 2012](https://www.researchgate.net/publication/260675958_Min-Entropy_Leakage_of_Channels_in_Cascade). Its cascade model gives the second channel an intermediate output. F1 permits the second release to depend on the original secret and the first output.

The identity-gain formulation of success is already in the accessible text of [Measuring Information Leakage Using Generalized Gain Functions, 2012](https://www.researchgate.net/publication/261463633_Measuring_Information_Leakage_Using_Generalized_Gain_Functions), Definitions 3.2, 3.3 and 3.5.

#### Pure DP composition and multiple hypotheses

I checked the following results.

* [1311.0776v4](https://arxiv.org/html/1311.0776v4), Theorem 3.3 and its proof. It gives exact binary composition.
* [1507.03113v2](https://arxiv.org/html/1507.03113v2), Theorem 1.5, Lemma 3.2 and Theorem 3.8. It gives the heterogeneous binary composition and simulation arguments.
* [2612.06617v1](https://arxiv.org/html/2612.06617v1), 3 December 2026. I checked its binary testing formulation, adaptive composition definition and domination framework.
* [2612.28090v1](https://arxiv.org/html/2612.28090v1), 17 December 2026. I checked its single-report hypothesis-testing model and Theorem 3. It optimizes a single locally private report for a decision problem.
* [2102.06062v2](https://arxiv.org/html/2102.06062v2), Theorem 3. It gives the one-turn optimum with arbitrary priors.
* [1109.6761v1](https://arxiv.org/html/1109.6761v1), Theorem 5.1 and the individual-secret specialization. It supplies the uniform one-turn leakage bound.
* [2410.22235v1](https://arxiv.org/html/2410.22235v1), Lemma 11. It directly supplies the pairwise curve bound after setting the event to the entire output space.
* [2608.27782v1](https://arxiv.org/html/2608.27782v1), §5 and Remark 5.4. Its replace-one question concerns a threshold over priors.
* [2307.03928v1](https://arxiv.org/html/2307.03928v1), reconstruction robustness and the testing bound.
* [Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing, ICML 2023](https://proceedings.mlr.press/v202/guo23e.html). I read the proceedings abstract concerning Rényi DP and Fano bounds.

I found no matching statement of the strictness theorem in §1.6 or the certified five-turn optimum in §1.7.

The exact two-turn formula requires only the one-turn prior result and the subset mass inequality. Its derivation is short enough to justify FOLLOWS EASILY.

The strongest F1 contribution is the strict impossibility of attaining the binary composition curve simultaneously for the multi-category guessing problem. The worked example quantifies the consequence.

## 2. F2. Hierarchical counts

### 2.1. The precise question in the paper

I checked [2612.28307v1](https://arxiv.org/html/2612.28307v1), dated 17 December 2026.

Theorem 3.2 gives optimality for complete trees with a uniform maximum variance criterion.

Appendix C introduces nonuniform targets. Figure 6 uses one positive weight per internal node. That weight applies to all its children. The root has weight one.

Lemma C.2 considers complete trees with weights depending only on the level. It optimizes the variances within the recursive construction.

The paragraph after that lemma also explains the lower convex hull solution when its monotonicity condition fails.

The final paragraph of [Appendix C](https://arxiv.org/html/2612.28307v1#A3) asks whether the top-down construction is optimal among factorization mechanisms for nonuniform targets.

The question occurs immediately after a discussion of general trees and convex optimization over node variances.

The level-dependent and node-dependent versions have different answers.

The top-down family in my negative result is the paper's equal-share recursive projection with fresh sibling noise. A larger family allowing arbitrary correlated conditional Gaussian splits needs its own definition. The counterexample below concerns Figure 6.

### 2.2. Factorizations and covariance matrices

Let \(N\) be the number of leaves. Let \(W\) have the subtree indicator vectors as rows.

A factorization mechanism has

\[
W=LR.
\]

Absorb the Gaussian scale into \(L,R\), so that the strategy noise has covariance \(I\).

The cost is

\[
2\rho=\max_j (R^\top R)_{jj}.
\]

Every leaf query is present. Thus \(W\) has full column rank. It follows that \(R\) has full column rank.

Set

\[
M=R^\top R,\qquad C=M^{-1}.
\]

For any subtree query \(q\), an unbiased linear estimator has coefficient vector \(l\) satisfying \(R^\top l=q\).

The minimum-norm such vector is

\[
l_0=RM^{-1}q.
\]

Indeed, \(R^\top(l-l_0)=0\), and \(l_0\) belongs to the column space of \(R\).

Orthogonality gives

\[
\|l\|^2\ge\|l_0\|^2=q^\top Cq.
\]

The whole set of estimates with these minimum variances can be released consistently, by releasing noisy leaves with covariance \(C\) and summing them.

Conversely, every positive definite \(C\) can be realized using strategy \(C^{-1/2}\) and reconstruction \(WC^{1/2}\).

The optimization is therefore exactly

\[
\min_{C\succ0}
\max_j(C^{-1})_{jj}
\quad\text{subject to}\quad
q^\top C q\le V_q.
\tag{15}
\]

The full-rank observation removes the need for a singular-matrix limit.

### 2.3. Complete trees and level targets

**Verdict: FULLY PROVED. Attained.**

Let the branching factors be integers \(d_1,\ldots,d_h\ge2\).

Define

\[
D_{-1}=0,\qquad D_0=1,\qquad
D_\ell=\prod_{i=1}^{\ell}d_i,
\]

and \(N=D_h\). Put

\[
m_\ell=D_\ell-D_{\ell-1}.
\]

Every node at level \(\ell\) has variance cap \(V_\ell>0\).

Then

\[
\boxed{
2\rho_*=
\min_{\substack{
0=t_{-1}<t_0<\cdots<t_h\\
t_\ell\le D_\ell^2V_\ell
}}
\sum_{\ell=0}^h
\frac{m_\ell^2}{t_\ell-t_{\ell-1}}.
}
\tag{16}
\]

An optimal mechanism belongs to Figure 6's family, with its actual level variances chosen by the lower convex hull.

I give a direct trace proof. It avoids averaging over the automorphism group.

#### Step 1. Orthogonal blocks

Let \(Q_\ell\) be the orthogonal projection onto the subspace of leaf vectors constant on level-\(\ell\) blocks.

Put \(Q_{-1}=0\) and

\[
P_\ell=Q_\ell-Q_{\ell-1}.
\]

The subspaces are nested. Thus the \(P_\ell\) are mutually orthogonal projections with

\[
\operatorname{rank}P_\ell=m_\ell,
\qquad
\sum_\ell P_\ell=I.
\]

Their diagonals are constant:

\[
(P_\ell)_{jj}=m_\ell/N.
\]

This follows because each level-\(\ell\) block has \(N/D_\ell\) leaves.

#### Step 2. A lower bound for arbitrary covariance

Take any feasible \(C\succ0\) in (15).

Define

\[
t_\ell=N\operatorname{tr}(Q_\ell C).
\]

For the indicator \(q_B\) of a level-\(\ell\) block,

\[
Q_\ell=\frac{D_\ell}{N}\sum_Bq_Bq_B^\top.
\]

Hence

\[
t_\ell
=D_\ell\sum_Bq_B^\top Cq_B
\le D_\ell^2V_\ell.
\]

Also,

\[
t_\ell-t_{\ell-1}
=N\operatorname{tr}(P_\ell C)>0.
\]

Apply matrix Cauchy–Schwarz to \(C^{1/2}P_\ell\) and \(C^{-1/2}P_\ell\). It gives

\[
m_\ell^2
\le
\operatorname{tr}(P_\ell C)
\operatorname{tr}(P_\ell C^{-1}).
\]

Consequently,

\[
\begin{aligned}
\max_j(C^{-1})_{jj}
&\ge\frac1N\operatorname{tr}(C^{-1})\\
&=\frac1N\sum_\ell\operatorname{tr}(P_\ell C^{-1})\\
&\ge\sum_\ell\frac{m_\ell^2}{t_\ell-t_{\ell-1}}.
\end{aligned}
\]

This proves the lower bound for every Gaussian factorization.

#### Step 3. Constructing equality

For any feasible \(t\), set

\[
C_*=
\sum_{\ell=0}^h
\frac{t_\ell-t_{\ell-1}}{Nm_\ell}P_\ell.
\]

This matrix is positive definite.

Its inverse is

\[
C_*^{-1}=
\sum_{\ell=0}^h
\frac{Nm_\ell}{t_\ell-t_{\ell-1}}P_\ell.
\]

Every diagonal entry equals the objective in (16).

For a level-\(\ell\) node indicator \(q\),

\[
q^\top P_iq=
\begin{cases}
Nm_i/D_\ell^2&i\le\ell,\\
0&i>\ell.
\end{cases}
\]

Therefore,

\[
q^\top C_*q=\frac{t_\ell}{D_\ell^2}.
\]

All variance caps hold.

Write \(v_\ell=t_\ell/D_\ell^2\).

The top-down construction releases the root with variance \(v_0\). At each level-\((\ell-1)\) node it uses the paper's centered fresh Gaussian split with variance parameter

\[
\tau_\ell^2=
\frac{d_\ell^2v_\ell-v_{\ell-1}}
{d_\ell(d_\ell-1)}.
\]

This is positive by strict increase of \(t\).

The children inherit \(1/d_\ell\) of the parent noise. The centered fresh noise has coordinate variance \((1-1/d_\ell)\tau_\ell^2\).

Thus the child variance is

\[
v_{\ell-1}/d_\ell^2+
(1-1/d_\ell)\tau_\ell^2
=v_\ell.
\]

The independent centered contrasts give precisely the eigenspaces \(P_\ell\) with the coefficients above.

This realizes equality in the lower bound.

#### Step 4. Exact minimizer

Let

\[
U_\ell=D_\ell^2V_\ell.
\]

Take the lower convex hull of \((0,0)\) and all the points \((D_\ell,U_\ell)\).

Let \(\widehat t_\ell\) be its ordinate at \(D_\ell\).

The successive slopes

\[
s_\ell=
\frac{\widehat t_\ell-\widehat t_{\ell-1}}{m_\ell}
\]

are positive and nondecreasing. Positivity follows from the positivity of every cap and the origin being the left endpoint.

For \(a,b,s>0\),

\[
\frac{a^2}{b}\ge\frac{2a}{s}-\frac b{s^2}.
\]

The difference is \((as-b)^2/(bs^2)\).

Apply this with \(a=m_\ell\), \(b=t_\ell-t_{\ell-1}\) and \(s=s_\ell\).

After summing,

\[
\sum_\ell\frac{m_\ell^2}{t_\ell-t_{\ell-1}}
\ge
2\sum_\ell\frac{m_\ell}{s_\ell}
-
\sum_\ell t_\ell
\left(\frac1{s_\ell^2}-\frac1{s_{\ell+1}^2}\right),
\]

with \(1/s_{h+1}=0\).

All coefficients in the last sum are nonnegative.

A coefficient can be positive only at a hull vertex or at the last point. At those indices, \(\widehat t_\ell=U_\ell\ge t_\ell\).

Replacing \(t_\ell\) by \(\widehat t_\ell\) decreases the right-hand side. Every scalar inequality becomes an equality for \(\widehat t\).

This proves optimality and attainment.

The formulation allows arbitrary positive upper bounds. Some caps may be slack at the solution.

### 2.4. Four-leaf counterexample for node targets

**Verdict: FULLY PROVED.**

Use a binary tree with leaves \(a_1,a_2,b_1,b_2\). Let their parents be \(A,B\).

The caps are

\[
V_{\rm root}=V_A=V_B=V_{b_1}=V_{b_2}=1,
\qquad
V_{a_1}=V_{a_2}=13.
\]

Figure 6 permits these weights,

\[
w_{\rm root}=1,\qquad
w_A=1/13,\qquad
w_B=1.
\]

They satisfy all its strict feasibility inequalities.

#### Exact lower bound for the recursive family

Write \(r\) for root variance, \(v\) for the common variance of \(A,B\), and \(b\) for the common variance of \(b_1,b_2\).

The equal-share split forces \(A,B\) to have the same variance.

The cost along the path to \(b_1\) is

\[
F(r,v,b)=
\frac1r+\frac1{4v-r}+\frac1{4b-v}.
\]

All denominators are positive. The caps imply \(r,v,b\le1\).

For \(z>0\),

\[
\frac1z\ge2-z,
\qquad
\frac1z\ge\frac23-\frac z9.
\]

Apply the first inequality to \(r\), and the second to the remaining denominators.

Then

\[
\begin{aligned}
F(r,v,b)
&\ge
2-r+\frac43-\frac{4v-r+4b-v}{9}\\
&=\frac{10}3-\frac89r-\frac13v-\frac49b\\
&\ge\frac53.
\end{aligned}
\]

Equality holds at \(r=v=b=1\).

The other branch may use leaf variance \(13\). Its cost is then \(1+1/3+1/51<5/3\).

The optimum in the recursive family is exactly

\[
\boxed{2\rho_{\rm TD}=5/3.}
\]

#### A consistent Gaussian factorization with smaller loss

Release \(A,B\) with covariance

\[
K=
\begin{pmatrix}
4/5&-2/5\\
-2/5&1
\end{pmatrix}.
\]

The determinant is \(16/25>0\).

The root is their sum. Its variance is

\[
4/5+1-4/5=1.
\]

Independently introduce centered Gaussian noises \(D_A,D_B\) with variances

\[
\operatorname{Var}D_A=64/5,\qquad
\operatorname{Var}D_B=3/4.
\]

The four leaf noises are

\[
A/2+D_A,\quad A/2-D_A,\quad
B/2+D_B,\quad B/2-D_B.
\]

Their covariance is

\[
C=
\begin{pmatrix}
13&-63/5&-1/10&-1/10\\
-63/5&13&-1/10&-1/10\\
-1/10&-1/10&1&-1/2\\
-1/10&-1/10&-1/2&1
\end{pmatrix}.
\]

It is positive definite because it is an invertible linear transformation of independent Gaussian blocks with positive definite covariance.

The inverse of the parent covariance is

\[
K^{-1}=
\begin{pmatrix}
25/16&5/8\\
5/8&5/4
\end{pmatrix}.
\]

Adding one record to \(a_1\) shifts the independent coordinate representation \((A,B,D_A,D_B)\) by

\[
(1,0,1/2,0).
\]

The squared whitened shift is

\[
\frac{25}{16}+\frac1{4(64/5)}
=\frac{405}{256}.
\]

The same value holds for \(a_2\).

For \(b_1,b_2\), the squared whitened shift is

\[
\frac54+\frac1{4(3/4)}
=\frac{19}{12}.
\]

Thus

\[
\boxed{
2\rho=\max\{405/256,19/12\}
=\frac{19}{12}<\frac53.
}
\]

Every variance cap is satisfied. All released nodes are consistent and unbiased.

The ratio of the best recursive cost to this witness is exactly

\[
\frac{5/3}{19/12}=\frac{20}{19}.
\]

The witness is attained. Its cost is strictly above the unrestricted optimum.

### 2.5. Exact unrestricted optimum

**Verdict: FULLY PROVED. Attained.**

The numerical optimum in the note also admits an exact characterization.

Let \(\alpha\) be the unique root in \((0.799298,0.799299)\) of

\[
\frac1\alpha-\frac3{4-\alpha}
+\frac1{52-\alpha}-\frac13=0.
\tag{17}
\]

Then the unrestricted optimum in (15) for the four-leaf instance is

\[
\boxed{
2\rho_*=\frac4{4-\alpha}+\frac13
=1.583059407226\ldots
}
\]

The attaining mechanism has

\[
\operatorname{Var}A=\alpha,\qquad
\operatorname{Var}B=1,\qquad
\operatorname{Cov}(A,B)=-\alpha/2.
\]

The leaf split noises have variances \(13-\alpha/4\) and \(3/4\).

#### Proof

Average a feasible leaf covariance over the two sibling swaps.

This preserves every variance constraint.

The function \(C\mapsto e_j^\top C^{-1}e_j\) is convex. For example,

\[
e_j^\top C^{-1}e_j
=
\max_y(2e_j^\top y-y^\top Cy).
\]

The maximum over \(j\) is also convex. Averaging cannot increase the objective.

Every invariant covariance decomposes into the parent pair and two independent sibling contrasts.

Write

\[
a=\operatorname{Var}A,\quad
b=\operatorname{Var}B,\quad
r=\operatorname{Var}(A+B),
\]

and

\[
K(a,b,r)=
\begin{pmatrix}
a&(r-a-b)/2\\
(r-a-b)/2&b
\end{pmatrix}.
\]

Increasing either contrast variance decreases its corresponding precision cost. Thus both leaf caps can be filled.

The two branch costs are

\[
F_A=(K^{-1})_{11}+\frac1{52-a},
\qquad
F_B=(K^{-1})_{22}+\frac1{4-b}.
\]

At \(a=\alpha,b=r=1\),

\[
F_A=\frac1\alpha+\frac1{4-\alpha}+\frac1{52-\alpha},
\]

and

\[
F_B=\frac4{4-\alpha}+\frac13.
\]

Equation (17) equates them.

The left side of (17) is strictly decreasing on \((0,1)\). Its derivative is

\[
-\frac1{\alpha^2}
-\frac3{(4-\alpha)^2}
+\frac1{(52-\alpha)^2}<0.
\]

Exact rational substitution gives opposite signs at the displayed endpoints. The root exists and is unique.

It remains to prove the global lower bound.

At the proposed point write

\[
K_*^{-1}=
\begin{pmatrix}
u&v\\
v&2v
\end{pmatrix},
\]

where

\[
u=\frac4{\alpha(4-\alpha)},
\qquad
v=\frac2{4-\alpha}.
\]

Let

\[
M=F_A(\alpha,1,1)=F_B(\alpha,1,1).
\]

The functions \(F_A,F_B\) are convex in \(a,b,r\). Their first-order supporting inequalities follow from the variational representation of the inverse quadratic form and the scalar reciprocal tangent inequality.

Put

\[
P=u(u-v)-\frac1{(52-\alpha)^2},
\qquad
Q=v(u-v).
\]

The inequalities are

\[
F_A-M\ge
-P(a-\alpha)+Q(b-1)-uv(r-1),
\]

and

\[
F_B-M\ge
v^2(a-\alpha)
-\left(2v^2-\frac19\right)(b-1)
-2v^2(r-1).
\]

Since \(r\le1\), the last terms in both inequalities are nonnegative.

Also,

\[
P-Q=(u-v)^2-\frac1{(52-\alpha)^2}>0
\]

and \(v^2>1/9\).

Suppose \(F_B<M\). Write \(d=1-b\ge0\).

The second supporting inequality implies

\[
a-\alpha<
-\left(2-\frac1{9v^2}\right)d
\le-d.
\]

Substitution into the first gives

\[
F_A-M>Pd-Qd\ge0.
\]

Thus both costs cannot be smaller than \(M\).

The proposed covariance attains \(M\). This proves global optimality.

The same argument applies when the loose leaf cap is \(1000\), with \(52\) replaced by \(4000\). I obtained

\[
2\rho_*=1.579062517761\ldots.
\]

### 2.6. Independent tests

My checks used rational covariances, principal minors, determinants, and cofactor formulas for inverse diagonals.

| Branching factors | Level caps | Hull slopes | Certified \(2\rho\) |
|---|---|---|---:|
| \(2,2\) | \(1,1,1\) | \(1,3,6\) | \(5/3\) |
| \(2,3\) | \(1,9,1\) | \(1,7,7\) | \(12/7\) |
| \(3,2\) | \(4,2,1/2\) | \(3,3,3\) | \(2\) |
| \(2,2\) | \(2,1,1/4\) | \(1,1,1\) | \(4\) |

I checked positive definiteness and every subtree variance in all four cases.

For the node-target example, the exact inverse diagonals were

\[
405/256,\quad405/256,\quad19/12,\quad19/12.
\]

I also minimized the recursive cost on a rational grid with denominator 16. The minimum was \(5/3\).

For the unrestricted optimum I isolated the roots with 70 rational bisection steps.

### 2.7. Prior art

The relevant older result is [ResidualPlanner, 2305.08175v5](https://arxiv.org/html/2305.08175v5).

I checked Definition 3 and Theorem 4.2.

Definition 3 requires a convex continuous loss invariant under permutations of cells within each marginal. The text explicitly includes maximum weighted variance.

Theorem 4.2 gives an optimal Gaussian linear mechanism assembled from residual components.

The steps connecting it to F2 are short.

1. Represent leaves as tuples of \(h\) categorical attributes.
2. Represent level \(\ell\) by the marginal on the first \(\ell\) attributes. This is Lemma 3.3 of the tree paper.
3. Use the loss \(\max_{\ell,q}\operatorname{Var}(q)/V_\ell\).
4. Group the marginal residual spaces according to the largest attribute index present.
5. Within a group, average equal-cost directions. Their sum is the projection \(P_\ell\) used above.
6. Apply the hull optimization of Appendix C.

The residual spaces having greatest attribute index \(\ell\) span the functions constant on level-\(\ell\) blocks and mean zero on level-\((\ell-1)\) blocks.

This explains why the hierarchical construction is optimal for level-dependent caps.

I also checked the marginal maximum-variance result in [Weighted Fourier Factorizations, 2512.21499v1](https://arxiv.org/html/2512.21499v1), especially Theorem 3.11.

For the four-leaf counterexample, the two leaf pairs have unequal caps. Permuting all cells of the leaf marginal changes the loss. The regular-loss theorem does not establish optimality of the recursive family in this case.

I found no published version of the rational four-leaf separation or the algebraic optimum.

The paper explicitly identifies this question. That raises the collision risk.

## 3. F3. Coordinate-wise trimmed mean

### 3.1. The paper's actual sensitivity definition

I checked [2611.10898v1](https://arxiv.org/html/2611.10898v1), dated 7 November 2026.

Definition 4 takes a supremum over Byzantine input collections and neighboring honest input collections.

The Byzantine inputs are identical on both sides of the comparison.

Definition 1 permits adaptive Byzantine strategies. Their dependence on honest data is through previously published information.

At a fixed public history, using the same Byzantine messages is therefore the appropriate conditional sensitivity model.

The server computes

\[
x_i=\beta_t\widetilde R^{t-1}
+(1-\beta_t)m_i.
\]

The honest momentum vectors obey \(\|m_i\|_2\le C\).

The common translation \(\beta_t\widetilde R^{t-1}\) is fixed at a given history.

Hence the exact sensitivity over the aggregator input domain has the factor \(1-\beta_t\).

### 3.2. Complete sensitivity theorem

**Verdict: FULLY PROVED. Attained.**

Let \(d\ge1\), \(f\ge0\), \(n>2f\), and \(C>0\).

Let \(0\le\beta<1\). Fix \(z\in\mathbb R^d\).

There are \(n\) input vectors. At most \(f\) are arbitrary Byzantine vectors. These are fixed in both inputs.

Every honest vector has the form

\[
z+(1-\beta)m_i,\qquad \|m_i\|_2\le C.
\]

Two inputs differ in exactly one honest vector.

Define \(\operatorname{TM}_f\) coordinate by coordinate. In each coordinate, remove the \(f\) largest and \(f\) smallest entries. Average the remaining \(n-2f\).

Then

\[
\boxed{
\max_{X\simeq X'}
\|\operatorname{TM}_f(X)-\operatorname{TM}_f(X')\|_2
=
\frac{2(1-\beta)C}{n-2f}.
}
\tag{18}
\]

For raw clipped vectors, take \(\beta=0\).

#### Scalar proof

Fix one coordinate and sort the other \(n-1\) values,

\[
a_1\le\cdots\le a_{n-1}.
\]

Assume first that \(f\ge1\).

If the changed value is \(h\), the trimmed sum is

\[
\sum_{j=f+1}^{n-f-1}a_j
+\min\{\max\{h,a_f\},a_{n-f}\}.
\tag{19}
\]

For \(h<a_f\), the retained values are \(a_f,\ldots,a_{n-f-1}\).

For \(a_f\le h\le a_{n-f}\), the retained values are \(h\) and \(a_{f+1},\ldots,a_{n-f-1}\).

For \(h>a_{n-f}\), they are \(a_{f+1},\ldots,a_{n-f}\).

The formulas agree at ties.

The clipping map in (19) is one-Lipschitz. Therefore,

\[
|\operatorname{TM}_f(h)-\operatorname{TM}_f(h')|
\le\frac{|h-h'|}{n-2f}.
\]

For \(f=0\), this is the elementary mean identity.

#### Vector proof

Apply the scalar inequality in every coordinate:

\[
\begin{aligned}
\|\operatorname{TM}_f(X)-\operatorname{TM}_f(X')\|_2^2
&\le
\frac{(1-\beta)^2}{(n-2f)^2}
\sum_r|m_r-m'_r|^2\\
&=
\frac{(1-\beta)^2}{(n-2f)^2}
\|m-m'\|_2^2\\
&\le
\frac{4(1-\beta)^2C^2}{(n-2f)^2}.
\end{aligned}
\]

Take square roots.

#### Attainment

Translation equivariance allows \(z=0\).

Write \(u=(1-\beta)Ce_1\).

Choose the other \(n-1\) vectors as follows.

* \(f\) fixed Byzantine vectors equal to \(2u\).
* \(f\) honest vectors equal to \(-u\).
* \(n-2f-1\) honest zero vectors.

Change the distinguished honest vector from \(-u\) to \(u\).

The \(f\) largest first coordinates are the Byzantine entries in both inputs.

After removing the \(f\) smallest entries, the two retained sums differ by \(2u\).

All other coordinates vanish.

Thus the distance is exactly \(2(1-\beta)C/(n-2f)\).

The construction works at \(n=2f+1\). It also works for \(f=0\).

The resulting value is a maximum.

### 3.3. What the paper already proves

The important prior-art finding is in [Appendix F.1 and Appendix F.2](https://arxiv.org/html/2611.10898v1#A6).

Appendix F.1 explicitly derives the three scalar cases in (19).

It also derives the intermediate scalar inequality with denominator \(n-2f\).

Appendix F.2 explicitly derives

\[
\|\operatorname{Diff}(\operatorname{CWTM})\|_2^2
\le
\frac{4(1-\beta_t)^2C^2}{(n-2f)^2}.
\]

It subsequently enlarges this expression using Claim 1 of Appendix F.

Therefore, the sharper sensitivity upper bound is already printed in the source.

The additional mathematical content of the note is the attaining input construction and the resulting correction of the equality claim.

An older related scalar source is [Average-Case Averages, 1906.02830v1](https://arxiv.org/html/1906.02830v1), 6 June 2019, Proposition 40. It computes the local sensitivity of the scalar trimmed mean in terms of its order statistics.

### 3.4. Exact counterexample to Proposition 1's equality

**Verdict: FALSE.**

Take

\[
n=3,\quad f=1,\quad \nu=1,\quad
d=1,\quad C=1,\quad\beta=1/2.
\]

These satisfy \(n=(2+\nu)f\).

The exact sensitivity from (18) is

\[
\Delta=1.
\]

A concrete pair of scalar aggregator inputs is

\[
X=(-1/2,-1/2,1),
\qquad
X'=(-1/2,1/2,1).
\]

The last entry is the fixed Byzantine input.

The trimmed mean is the median. The two medians are \(-1/2\) and \(1/2\).

The printed expression is

\[
\Delta_{\rm printed}
=
\frac13\sqrt{1+12}
=
\frac{\sqrt{13}}3>1.
\]

The universal upper bound in §3.2 excludes any larger change.

Thus the printed equality is false even in one dimension, with the smallest nontrivial admissible client count.

### 3.5. Exact size of the overestimate

The printed value is

\[
B=
\frac{2(1-\beta)C}{n}
\sqrt{1+\frac{4(2+\nu)^2f}{\nu^2n}}.
\]

For \(f>0\) and \(n\ge(2+\nu)f\),

\[
0<\nu\le n/f-2.
\]

Set \(s=f/n\).

The ratio is

\[
\frac B\Delta
=
(1-2s)
\sqrt{1+4s\left(\frac{2+\nu}{\nu}\right)^2}.
\]

The ratio decreases as \(\nu\) increases. Thus the smallest printed bound is obtained at

\[
\nu=n/f-2.
\]

Substituting gives

\[
\boxed{
\frac{B_{\min}}{\Delta}=\sqrt{1+4(f/n)^2}.
}
\tag{20}
\]

This proves the upper bound for every admissible \(\nu\).

It also gives the exact relative overestimate.

| \(n\) | \(f\) | Exact sensitivity at \(C=1,\beta=0\) | Printed/exact at largest \(\nu\) | Excess |
|---:|---:|---:|---:|---:|
| 5 | 1 | \(2/3\) | 1.077033 | 7.70% |
| 7 | 2 | \(2/3\) | 1.151751 | 15.18% |
| 10 | 1 | \(1/4\) | 1.019804 | 1.98% |
| 10 | 3 | \(1/2\) | 1.166190 | 16.62% |
| 20 | 4 | \(1/6\) | 1.077033 | 7.70% |
| 100 | 10 | \(1/40\) | 1.019804 | 1.98% |
| 100 | 30 | \(1/20\) | 1.166190 | 16.62% |

The note's range of approximately two to seventeen percent is correct for its seven instances.

For the largest admissible \(\nu\), the ratio is strictly below \(\sqrt2\) and approaches \(\sqrt2\) as \(f/n\) approaches \(1/2\).

For unrestricted admissible \(\nu\), the ratio is unbounded as \(\nu\) tends to zero. The note's statement about a maximum gain of \(\sqrt2\) requires the largest admissible \(\nu\).

For example, take \(n=10,f=1,\nu=1/10\). The ratio is

\[
\frac45\sqrt{1+\frac25\,21^2}
>10.
\]

### 3.6. Theorem 2's noise calibration

**Verdict: FULLY PROVED under the bounded conditional input assumptions.**

Write \(L=\log(1/\delta)\). Let \(B_t\) denote the printed sensitivity bound.

The paper's noise variance is

\[
\sigma_t^2=\frac{8B_t^2TL}{\varepsilon^2}.
\]

For a Gaussian release with actual sensitivity \(\Delta_t\le B_t\), the order-\(\alpha\) Rényi cost is at most

\[
\frac{\alpha\Delta_t^2}{2\sigma_t^2}
\le
\frac{\alpha\varepsilon^2}{16TL}.
\]

Condition on the public history and on the data-independent randomness of the Byzantine strategy.

The neighboring executions then have identical Byzantine inputs. The same conditional argument applies to the other honest clients' private randomness by coupling their random seeds.

Adaptive composition gives

\[
\varepsilon_{\rm RDP}(\alpha)
\le\frac{\alpha\varepsilon^2}{16L}.
\]

The standard conversion gives the DP parameter

\[
\frac{\alpha\varepsilon^2}{16L}
+\frac L{\alpha-1}.
\]

Choose

\[
\alpha=1+\frac{4L}{\varepsilon}.
\]

The resulting value is

\[
\frac{\varepsilon^2}{16L}+\frac{\varepsilon}{2}
\le\varepsilon
\]

whenever \(\varepsilon\le8L\).

This proves the stated calibration.

The sharper value in (18) can replace \(B_t\) throughout the same argument.

At the largest admissible \(\nu\), the ratio of the printed noise variance to the variance obtained from the exact aggregator sensitivity is

\[
1+4(f/n)^2.
\]

#### Scope of attainment

The equality in (18) concerns the input domain of Proposition 1.

For a particular training trajectory, the possible honest momentum vectors may occupy a smaller set.

For example, a momentum update initialized at zero and using \(0<\alpha_t<1\) may have a norm bound strictly below \(C\) during a finite prefix of training.

There is also an indexing ambiguity in the paper's Algorithm 1. The input line initializes \(m_i^0\), while the loop starts at \(t=0\) and the update refers to \(m_i^{t-1}\).

The privacy derivation needs bounded, data-independent initial states and the conditional norm bound. It does not need attainment during a particular training execution.

I did not establish exact end-to-end sensitivity for every specified loss, initialization, or learning-rate schedule.

### 3.7. Independent tests

I checked the scalar clipping inequality on 45,664 exact rational comparisons.

The grid covered \(1\le n\le8\), every admissible trimming count, all sorted collections of the other \(n-1\) inputs drawn from \(\{-2,-1,0,1,2\}\), and changed values in

\[
\{-1,-1/3,0,1\}.
\]

Every comparison satisfied the one-coordinate inequality.

Every tested pair \((n,f)\) attained the predicted maximum.

I also tested vector attainment using the unit vector \((3/5,4/5)\). This exercises two coordinates with exact rational arithmetic.

For every parameter pair in the note, the squared ratio in (20) agreed exactly with the squared ratio obtained by substituting into Proposition 1.

## 4. Ranking for Lean formalization

The ranking weighs relevance to private language-model use or training, collision risk, and proof length.

| Rank | Formalization target | Relevance | Collision risk | Estimated Lean difficulty |
|---:|---|---|---|---|
| 1 | F1, exact two-turn theorem and strict three-category separation | High for patient and clinician sessions | Medium | Low |
| 2 | F1, impossibility of attaining the pairwise curve for \(K\ge3,T\ge2\) | High for multi-turn privacy accounting | Medium to low | Medium to high |
| 3 | F1, certified five-turn worked example | High for the paper's application | Medium to low | Medium after the recursion |
| 4 | F2, rational four-leaf counterexample | Medium for hierarchical hospital statistics | Medium to high | Low |
| 5 | F1, general finite recursion | High as supporting infrastructure | High | Medium |
| 6 | F3, exact aggregator sensitivity and Proposition 1 counterexample | Medium for federated training | High | Very low to low |
| 7 | F2, exact unrestricted four-leaf optimum | Medium | Medium | Medium |
| 8 | F2, general complete-tree level theorem | Medium | High | Medium to high |

The general recursion is a prerequisite for the full five-turn certificate. The rank concerns standalone research value.

### 4.1. First Lean target

Use finite channels directly.

Let \(I\) be `Fin K`, with \(K\ge2\). Let \(a,b\ge1\).

Quantify over first channels \(P:I\to O\to\mathbb R\) and conditional guess channels \(Q:O\to I\to I\to\mathbb R\).

Assume \(O\) is finite and nonempty. Assume all rows are nonnegative and sum to one. Assume

\[
P(i,o)\le aP(j,o),
\qquad
Q(o,i,k)\le bQ(o,j,k).
\]

Define the performance

\[
\operatorname{success}(P,Q)=
\frac1K\sum_{i,o}P(i,o)Q(o,i,i).
\]

Prove that every such performance is at most the right side of (1). Prove that equality holds for some \(O,P,Q\).

One can take \(O=\operatorname{Fin}K\) in the construction.

The complete proof is in §1.5. The only new upper-bound ingredient beyond the existing one-guess library is the subset mass inequality.

The concrete corollaries with especially short statements are

\[
\operatorname{IsGreatest}(\mathcal V_{3,2,2},8/15),
\]

\[
\operatorname{IsGreatest}(\mathcal V_{4,2,2},4/9),
\]

and

\[
\operatorname{IsGreatest}(\mathcal V_{5,2,3},9/20),
\quad
\operatorname{IsGreatest}(\mathcal V_{5,3,2},4/9).
\]

Here \(\mathcal V_{K,a,b}\) is the set of performances defined above.

The strict curve separation at \(K=3,E=2\) follows by evaluating the three affine functions in §1.6.

### 4.2. Second Lean target

For integers \(K\ge3,T\ge2\) and \(E>1\), define

\[
\delta_d=
\frac1{(1+E)^T}
\sum_{j=0}^T
\binom Tj
\left(E^j-E^{d+T-j}\right)_+
\]

for integer \(d\in\{-T,-T+2,\ldots,T\}\).

Define

\[
B_{K,T,E}=
\min_d
\frac{E^d+(K-1)\delta_d}
     {K-1+E^d}.
\]

Then the exact maximum over all finite adaptive per-turn \(E\)-DP channels satisfies

\[
\boxed{\max\mathcal V_{K,T,E}<B_{K,T,E}.}
\]

All probabilities use the uniform prior.

The completed proof is in §1.6.

This formulation eliminates the need to formalize the continuous testing curve or solve a fixed-point equation. It uses a finite minimum of explicit expressions.

The library already contains the binary positive-part sum underlying \(\delta_d\) in `Literature/LabelProfile.lean`.

### 4.3. Third Lean target

For five secrets, five turns and uniform prior, assume every conditional column satisfies

\[
P(i,o)\le\frac{164873}{100000}P(j,o).
\]

Then

\[
\boxed{
W_5\le\frac{1972409}{5000000}<\frac{789}{2000}.
}
\]

For the exact value with \(E=e^{1/2}\), the stronger statement is (10), with the certificate of §1.7.

The finite inequality can be stated using likelihood-ratio limits alone. This removes exponentials from the main arithmetic proof.

The transfer to \(\varepsilon=1/2\) needs the elementary exponential enclosure given in §1.7.

The paper's application requires the upper bound. The exact-value theorem additionally establishes that the specified error floors leave this maximum unchanged.

### 4.4. Fourth Lean target

Let \(r,v,b\) be real numbers satisfying

\[
0<r\le1,\quad 0<v\le1,\quad 0<b\le1,
\quad r<4v,\quad v<4b.
\]

Prove

\[
\frac1r+\frac1{4v-r}+\frac1{4b-v}
\ge\frac53.
\]

Define the rational covariance matrix \(C\) in §2.4.

Prove that it is positive definite, that its seven query variances are

\[
1,\ 4/5,\ 1,\ 13,\ 13,\ 1,\ 1,
\]

and that

\[
\max_i(C^{-1})_{ii}=\frac{19}{12}.
\]

Conclude

\[
\frac{19}{12}<\frac53.
\]

The scalar lower bound uses two completed squares.

The matrix certificate can use the independent-coordinate factorization from §2.4. That reduces inversion to a \(2\times2\) matrix and two positive scalars.

The theorem concerns exactly the Gaussian factorization cost convention of the paper.

### 4.5. F3 as a library lemma

The complete statement is (18).

A particularly short scalar statement fixes \(n>2f\) and a sorted list of the other \(n-1\) values. It proves that changing the remaining value from \(h\) to \(h'\) changes the trimmed sum by at most \(|h-h'|\).

The clipping identity (19) proves this statement directly.

The vector theorem follows by coordinate summation. The one-dimensional example in §3.4 gives the printed-equality counterexample.

The published appendix already supplies almost the entire upper-bound proof. The collision risk is correspondingly high.

## 5. Reading and verification record

### 5.1. Local material read

I read the full research note `scan9_fresh_sweep4.md`.

I inspected the requested README sections 3.1 through 3.10. I concentrated on the extraction, auditing, correlated-noise and label-privacy results.

I read the specified sections of the earlier reviews.

* `reviews/codex_scan8_fresh_check.md`, §3.1.
* `reviews/codex_scan8_infer_check.md`, §§2.1 and 2.3.

I inspected the following library files, principally their module documentation and relevant theorem statements.

* `DPLean/Extraction/Basic.lean`
* `DPLean/Extraction/Attain.lean`
* `DPLean/Extraction/Gaussian.lean`
* `DPLean/Extraction/Replace.lean`
* `DPLean/Extraction/Maximum.lean`
* `DPLean/Extraction/OneGuess.lean`
* `DPLean/Literature/LabelProfile.lean`
* `DPLean/Literature/MatrixMechanism.lean`
* `DPLean/Correlated/Existence.lean`
* `DPLean/Correlated/CyclicOptimal.lean`
* `DPLean/PostTraining/RankingRelease.lean`

The relevant existing theorems include `replace_uniform_iff`, `replace_uniform_le`, `oneGuess_le`, `exists_oneGuess`, and `isGreatest_oneGuess`.

I read these scripts from the research note.

* `session.py`
* `session2.py`
* `session3.py`
* `closed.py`
* `table.py`
* `tree_opt.py`
* `tree_node.py`
* `cwtm.py`

I did not review the remaining harvesting and search scripts. I did not inspect every Lean proof body or every module in the library.

### 5.2. Primary papers read

| Paper | Material I read |
|---|---|
| [2612.07555v2](https://arxiv.org/html/2612.07555v2) | Version history, §§3 to 5 relevant definitions and mechanisms, Theorem 1, worked example, error floors, early stopping, Appendix A.3, related portions of Appendix A |
| [2612.28307v1](https://arxiv.org/html/2612.28307v1) | Abstract and problem setting, recursive mechanism, §3 factorization formulation, Theorem 3.2, Lemma 3.3, marginal lower bound, relevant Appendix B material, Appendix C including Figure 6, centered split in Appendix D |
| [2611.10898v1](https://arxiv.org/html/2611.10898v1) | Threat model, Definitions 1 and 4, Algorithm 1 and surrounding explanation, CWTM definition, Lemma 4, Proposition 1, Theorem 2, Claim 1, Appendices F.1 to F.4, selected supporting material on momentum and aggregation |

I read the third paper through its public arXiv HTML. I used in-memory HTTP range requests to inspect Appendix F because the whole-page tool output omitted the middle of the document.

### 5.3. Earlier work read

| Source | Reading extent |
|---|---|
| [1507.05766v2](https://arxiv.org/html/1507.05766v2) | Uncertainty model, adaptive strategies, error entropy, Corollary 12, backward induction |
| [1407.1338v3](https://arxiv.org/html/1407.1338v3) | Sublinear utility, staircase mechanisms, Theorems 2 and 4, LP constraints |
| [1311.0776v4](https://arxiv.org/html/1311.0776v4) | Hypothesis testing regions, Theorem 3.3, domination and randomized-response arguments |
| [1507.03113v2](https://arxiv.org/html/1507.03113v2) | Heterogeneous composition, binary simulation and adaptive equivalence |
| [1611.00455v4](https://arxiv.org/html/1611.00455v4) | Shared-input composition, Theorem 9, min-entropy specialization, Corollary 16, related work |
| [1109.6761v1](https://arxiv.org/html/1109.6761v1) | Uniform and individual min-entropy leakage results |
| [2102.06062v2](https://arxiv.org/html/2102.06062v2) | Prior-dependent randomized response and Theorem 3 |
| [2410.22235v1](https://arxiv.org/html/2410.22235v1) | Guessing game definitions, Lemma 11, related curve bounds |
| [2409.13003v2](https://arxiv.org/html/2409.13003v2) | Abstract, introduction, independent-observation model |
| [2612.06617v1](https://arxiv.org/html/2612.06617v1) | Binary testing formulation, adaptive composition, binary hypothesis domination |
| [2612.28090v1](https://arxiv.org/html/2612.28090v1) | Single-report formulation, related work, decision utilities and Theorem 3 |
| [2608.27782v1](https://arxiv.org/html/2608.27782v1) | Extraction bounds and replace-one question |
| [2307.03928v1](https://arxiv.org/html/2307.03928v1) | Reconstruction testing formulation and relevant upper-bound derivation |
| [2305.08175v5](https://arxiv.org/html/2305.08175v5) | Definition 3, regular weighted losses, residual mechanisms, Theorem 4.2 |
| [2512.21499v1](https://arxiv.org/html/2512.21499v1) | Marginal workload setting, relation to ResidualPlanner, maximum-variance result |
| [1906.02830v1](https://arxiv.org/html/1906.02830v1) | Sensitivity definitions, scalar trimmed mean, Proposition 40 |
| [2205.11765](https://arxiv.org/html/2205.11765), [2407.19703](https://arxiv.org/html/2407.19703), [2503.03684](https://arxiv.org/html/2503.03684) | Selected HTML passages concerning trimmed means and Byzantine aggregation |

I also read the accessible HTML text of the 2012 cascade and generalized gain-function papers cited in §1.9.

### 5.4. Material not read

* **Espinoza and Smith, Min-entropy as a resource, 2013.** Abstract read. Full article not read. I checked its shared-input min-capacity result through the later paper that reproduces it.
* **Asymptotic Information Leakage under One-Try Attacks.** Cambridge publisher abstract read. Full proof not read.
* **Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing.** PMLR abstract read. Full proof not read.
* **Foundations of Quantitative Information Flow: Channels, Cascades, and the Information Order.** Full dissertation not read.
* **Tight Bounds on Information Leakage from Repeated Independent Runs.** Full paper not read.
* **OpenReview.** Not read.
* **eprint.iacr.org.** Not read.
* **Project Euclid.** Not read.
* PDF-only material was not opened or saved.
* I did not perform an exhaustive forward-citation search or an exhaustive search of formal-proof repositories.
* I did not inspect the latest unrelated research notes or verify the papers' experimental implementations.

The NOT FOUND verdicts are limited by this reading record. In particular, I cannot exclude a more precise result in the inaccessible full text of the older information-flow literature.

### 5.5. Independent work performed

I wrote and executed five small Python scripts under `scratch/night9/codex_s9_fresh/`.

| Script | Verification |
|---|---|
| `turns.py` | Exact rational primal and dual optimization, binary cases, two-turn formulas, strict gaps, five-turn endpoints |
| `certificate.py` | Independent rational upper certificate with rounded dual vectors |
| `interval.py` | Exact polynomial certificate over the interval containing \(e^{1/2}\), closed-form verification and conditional error floors |
| `splits.py` | Unequal budget allocations, skewed prior and numerical threshold calculations |
| `trees_and_trim.py` | Rational covariance checks, hull examples, unrestricted optimum isolation, trimmed-mean comparisons and attainment |

All five completed successfully on the final execution.

I used Python's standard-library rational arithmetic for the exact checks. I used floating-point arithmetic for the additional budget-allocation calculations.

I made no project edits outside the designated scratch directory. I did not run `lake build`. I did not terminate any processes. I did not save downloaded papers or other external material to disk.

The FULLY PROVED verdicts refer to the mathematical proofs and the specified finite arithmetic certificates. I did not compile Lean formalizations of these results.