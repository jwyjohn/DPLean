# codex review (user-level audit check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan5_*.md`, `scan4_*.md`), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan5.md`; its claim names differ from the theorem names of the final document `docs/离散高斯、解码、抽样率与审计.md`. Claims that are not in the final documents were not used.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| 1. Exact two-user tail | **Fully proved.** The single-threshold reduction is correct. | **NOT FOUND** for the general formula. Some endpoints are known. | [Xu and Zhao, 13 November 2025](https://arxiv.org/abs/2511.10226) and [Mahloujifar et al., 29 October 2024](https://arxiv.org/abs/2410.22235) | Low |
| 2. Overlapping \(2\times2\) units | **Fully proved.** All five formulas and all strict-improvement conditions hold in the stated region. | **NOT FOUND** for the five formulas together. The adjacency model and one special case are known. | [Ganesh et al., March 2025](https://arxiv.org/abs/2503.03622) and [Alvim et al., September 2011](https://arxiv.org/abs/1109.6761) | Low |
| 3. Integer likelihood levels | **Fully proved** under the hypotheses in Section 2. The unrestricted wording needs qualifications. | **FOLLOWS EASILY FROM A NAMED SOURCE.** The underlying extreme-point theorem is known. The explicit common rounding formula was not found. | [Xu and Zhao, 13 November 2025, Lemma 3 and Theorem 1](https://arxiv.org/html/2511.10226) | High for the structural result. Medium for the explicit formula. |
| 4. Exactness of L2 | **Fully proved** for \(E>1\) and \(1\leq v\leq2k\). All four exceptional triples are correct. | **NOT FOUND** | [Keinan et al., March 2025](https://arxiv.org/abs/2503.07199), with a different tightness question | Very low |
| 5. Many-user minimum cut | **Fully proved** as a parametric minimum-cut algorithm. The literal assertion of one integer cut value is false. | **FOLLOWS EASILY FROM A NAMED SOURCE** for the algorithmic reduction. The auditing application was not found. | [Xu and Zhao, November 2025](https://arxiv.org/abs/2511.10226), [Picard’s 1976 reduction described by Hochbaum](https://hochbaum.ieor.berkeley.edu/html/pub/Hochbaum-OR.pdf), [Hochbaum, 2009](https://hochbaum.ieor.berkeley.edu/html/pub/evolution-EJOR2009.pdf) | Low for this application. High for the general optimization technique. |

## Part A. Correctness

### A.1. Model and reduction to likelihood vectors

The reduction is valid. It preserves both privacy guarantees in the grid.

Let \(n=Uk\). Write \(S\) for the uniform secret vector and \(G\) for the guessed vector. Absorb all randomized postprocessing into the guessing channel.

Define the correctness pattern

\[
P=\mathbf 1\oplus S\oplus G.
\]

Thus \(P_i=1\) means that guess \(i\) is correct.

For a fixed guess \(g\), define

\[
x_g(p)=\Pr[G=g\mid S=\mathbf1\oplus g\oplus p].
\]

Changing one user's secret changes only the corresponding user's coordinates of \(p\). Therefore

\[
x_g(p)\leq E x_g(q)
\]

whenever \(p,q\) differ within one user.

The same argument applies separately to every hospital.

Let \(h(p)\) be any score depending only on the correctness pattern. Then

\[
\mathbb E[h(P)]
=2^{-n}\sum_g\sum_p h(p)x_g(p).
\]

Also,

\[
\sum_g\sum_p x_g(p)=2^n.
\]

Consequently, the expected score is a weighted average of the individual likelihood ratios

\[
\frac{\sum_p h(p)x_g(p)}{\sum_p x_g(p)}.
\]

Zero columns can be discarded.

Conversely, take any feasible nonzero vector \(x\). Put

\[
Z=\sum_p x(p),
\qquad
K(g\mid s)=\frac{x(\mathbf1\oplus s\oplus g)}{Z}.
\]

For each fixed \(s\), the map from \(g\) to \(p\) is a bijection. Thus \(K\) is stochastic.

Every required pointwise privacy inequality holds. Summing over an output event gives the corresponding event inequality.

Moreover,

\[
\Pr[P=p]=x(p)/Z.
\]

This proves exact equivalence between the mechanism optimization and the likelihood optimization.

The argument uses the following assumptions.

* The secret bits are independent and uniform.
* The auditor guesses every bit.
* The score is a function of the correctness pattern.
* The relevant adjacency relations are invariant under XOR translations.
* Approximate privacy is excluded from this pointwise likelihood argument.

The Lean definitions in `UserLevel.lean` use the required replacement adjacency. The probability assumptions occur separately in the theorems. The modelling agrees with Section 5 of the background document.

**Verdict: fully proved.**

### A.2. Independent numerical and symbolic checks

I implemented a rational simplex solver using `Fraction` and Bland's pivot rule.

For every solved LP, I checked primal feasibility, dual feasibility, complementary slackness, coefficient identities and equality of objective values.

The solver uses the normalization \(\sum m_i x_i\leq1\). Its optimum has equality for the objectives considered here.

| Check | Cases | Result |
|---|---:|---|
| Two-user rational LP, \(k=1,\ldots,4\), every threshold | 180 | All agree |
| Symbolic two-user dual cut inequalities | 6,508 | All verified |
| Grid rational LP, 46 parameter pairs and five objectives | 230 | All agree |
| Symbolic grid primal mechanisms | 5 | All verified |
| Symbolic grid dual certificates | 5 | All verified |
| Exceptional triples, direct rational LP | 4 | All agree |
| Search for additional interior L2 equality cases | 17,640 | Exactly the four listed triples |
| Rational integer-level decompositions | 500 | All verified |
| Independent minimum cut against rational LP | 46 | All agree |
| Larger many-user minimum cuts | 4 | All agree with the note |

The two-user LP parameters were

\[
E\in
\left\{1,\frac{11}{10},\frac32,2,3,5,\frac{121}{9},20,169\right\}.
\]

For the grid I used \(a\in\{1,5/4,3/2,2,3,10\}\), with \(b\) drawn from

\[
1,\quad a,\quad (a+a^2)/2,\quad a^2,\quad a^2+1,
\]

and also exchanged the two parameters. Removing duplicates gives 46 pairs.

The grid LP retained all 16 correctness patterns and all 192 directed privacy constraints, including repeated constraints from different privacy units.

I also checked both larger grids mentioned in the note. At \(a=b=3\), their exact maximal means are

\[
\frac{372}{101}=3.683168\ldots,
\qquad
\frac{4257}{782}=5.443734\ldots.
\]

These agree with the reported numerical values.

### A.3. Claim 3. Integer levels

I address this first because it supplies the finite optimization used in Claims 1 and 5.

Let \(E>1\), and suppose \(x(p)>0\). Define

\[
f(p)=\log_E x(p).
\]

The two directed privacy inequalities along every edge give

\[
|f(p)-f(q)|\leq1.
\]

For any common \(\theta\in[0,1)\),

\[
f_\theta(p)=\lfloor f(p)+\theta\rfloor
\]

still satisfies that inequality.

The proposed density is

\[
\rho(\theta)=\frac{\log E}{E-1}E^{1-\theta}.
\]

Its integral is exactly one:

\[
\int_0^1\rho(\theta)\,d\theta
=\frac{E-1}{E-1}=1.
\]

Write \(f(p)=j+r\), with \(j\in\mathbb Z\) and \(0\leq r<1\).

The probability of rounding upward is

\[
\Pr[\theta\geq1-r]
=\frac{E^r-1}{E-1}.
\]

Therefore

\[
\begin{aligned}
\mathbb E[E^{f_\theta(p)}]
&=E^j\left(1+(E-1)\frac{E^r-1}{E-1}\right)\\
&=E^{j+r}\\
&=x(p).
\end{aligned}
\]

The density and mixing probabilities are correct.

#### A finite certificate without integration

There is an equivalent finite construction. It is especially suitable for proof checking.

For each vertex \(p\), choose an integer \(j_p\) satisfying

\[
E^{j_p}\leq x(p)<E^{j_p+1}.
\]

Define

\[
r_p=\frac{x(p)-E^{j_p}}{E^{j_p}(E-1)}.
\]

Then \(0\leq r_p<1\).

Sort the distinct numbers in \(\{0,1\}\cup\{r_p:p\in V\}\):

\[
0=q_0<q_1<\cdots<q_m=1.
\]

For \(0\leq l<m\), set

\[
\alpha_l=q_{l+1}-q_l,\qquad
y_l(p)=E^{j_p+\mathbf1[q_l<r_p]}.
\]

These weights satisfy

\[
\alpha_l>0,\qquad
\sum_l\alpha_l=1,\qquad
x(p)=\sum_l\alpha_l y_l(p).
\]

There are at most \(|V|+1\) components.

To verify privacy, consider adjacent vertices with \(j_p=j_q+1\). Their original inequality implies \(r_p\leq r_q\). Hence rounding \(p\) upward forces \(q\) upward as well.

Equal integer parts are immediate. The reverse ordering follows by symmetry.

This construction uses rational operations whenever \(E\) and the entries of \(x\) are rational.

#### Qualifications

The precise hypotheses matter.

* At \(E=1\), the formula for the density is undefined. On a connected graph every feasible vector is constant. A vector with every entry \(1/2\) cannot literally be a convex mixture of integer powers of \(1\).
* A zero likelihood column cannot be expressed as a probability mixture of strictly positive powers.
* On a disconnected graph an entire connected component can have zero likelihood. Positive vectors on disconnected graphs still admit the stated rounding.
* Integer-power components need not themselves be stochastic channels. They are feasible likelihood vectors.
* For normalized likelihood vectors, component normalization changes the mixing weights.

For the last point, write \(Z_l=\sum_p y_l(p)\) and \(Z=\sum_p x(p)\). The normalized mixture has coefficients

\[
\beta_l=\frac{\alpha_lZ_l}{Z}.
\]

For every linear-fractional score with strictly positive denominator, its value at \(x\) lies between its component values.

For the finite connected user graph, subtracting the minimum level gives an integer function taking values in \(\{0,\ldots,U\}\).

**Verdict: fully proved as written in Section 2. The unrestricted headline needs the positivity and \(E>1\) qualifications.**

### A.4. Claim 1. Exact two-user tail

Let

\[
m_i=\binom{k}{i},\qquad
s_{ij}=\mathbf1[i+j\geq v].
\]

Averaging a feasible likelihood over permutations of the bit positions within each user preserves feasibility and the objective.

The resulting optimization has variables \(x_{ij}\), with multiplicities \(m_im_j\). Its constraints are

\[
x_{ij}\leq E x_{i'j},
\qquad
x_{ij}\leq E x_{ij'}.
\]

The count graph is the product of two complete graphs. Its diameter is two.

By Claim 3 there exists an optimal likelihood of the form \(E^{\phi_{ij}}\), with integer levels from zero to two.

#### Proof of the threshold reduction

Let \(\lambda\) denote the optimal tail probability. For a feasible level function define

\[
F(\phi)=
\sum_{i,j}m_im_j(s_{ij}-\lambda)E^{\phi_{ij}}.
\]

Every feasible level function satisfies \(F(\phi)\leq0\). Equality characterizes optimality.

Let \(R\) and \(C\) be the rows and columns containing a level-two cell.

A level-two cell and a level-zero cell cannot share a row or column. Hence:

* On \(R^c\times C^c\), the allowed levels are zero and one.
* On the two mixed rectangles, the level is one.
* On \(R\times C\), the allowed levels are one and two.

For fixed \(R,C\), the optimal choice increases each success cell whenever it can do so. It decreases each failure cell whenever it can do so.

This gives exactly the proposed rectangular construction.

The argument remains valid if the new choice removes all level-two cells from a previously designated row. The resulting function is still feasible.

The omitted calculation in Step 4 of the note is important. The change in \(F\), divided by \(m_i\), from declaring row \(i\) high is

\[
\Delta_i=(E-1)\left[
E(1-\lambda)\sum_{\substack{j\in C\\i+j\geq v}}m_j
-\lambda\sum_{\substack{j\notin C\\i+j<v}}m_j
\right].
\]

This is nondecreasing in \(i\).

Thus, with the column set fixed, an upper interval of rows is optimal.

The same argument applies to columns.

The symmetry step is also correct, with one detail worth making explicit. For any two feasible integer level functions,

\[
F(\phi\vee\psi)+F(\phi\wedge\psi)
=F(\phi)+F(\psi).
\]

Both pointwise maximum and minimum remain feasible.

Taking \(\psi=\phi^\mathsf T\) gives a symmetric optimum. To ensure an upper interval simultaneously on both axes, one can first choose optimal upper intervals on the two axes successively. Their pointwise maximum with their transpose yields the common high set given by their union.

Equivalently, take a symmetric optimum with the largest possible high sets and use the nonnegative row gains, including ties.

This resolves the tie issue in the proof sketch.

For an optimum using only two levels, the pointwise choice \(s_{ij}\) is optimal among those functions. It is represented by \(t=k+1\).

The case \(E=1\) follows directly from uniformity.

#### Primal certificate

For \(t=0,\ldots,k+1\), define

\[
\phi_t(i,j)=
\begin{cases}
s_{ij},&i,j<t,\\
1,&\text{exactly one of }i,j\geq t,\\
1+s_{ij},&i,j\geq t.
\end{cases}
\]

Each row and each column has level range at most one.

The attaining mechanism is

\[
K_t(g\mid s)=
\frac{E^{\phi_t(C_1(s,g),C_2(s,g))}}{Z_t},
\qquad
Z_t=\sum_{i,j}m_im_j E^{\phi_t(i,j)}.
\]

The maximizing threshold is any \(t\) attaining the largest ratio.

There is a useful simplified expression. Define

\[
S=\sum_{c=v}^{2k}\binom{2k}{c},
\qquad B=4^k-S,
\]

\[
P_t=\sum_{\substack{i,j\geq t\\i+j\geq v}}m_im_j,
\qquad
Q_t=\sum_{\substack{i,j<t\\i+j<v}}m_im_j.
\]

Then

\[
\boxed{
T_t=
\frac{E[S+(E-1)P_t]}
{E[S+(E-1)P_t]+B+(E-1)(B-Q_t)}
}.
\]

The maximum is \(\max_tT_t\).

For comparing two thresholds, the common factor \(E\) cancels from their odds. After cross multiplication and removing the factor \(E-1\), the comparison is affine in \(E-1\).

This gives an exact way to calculate every threshold transition.

#### Complete symbolic results through \(k=4\)

The following table gives an optimal threshold. At a boundary, both adjacent choices attain the maximum. At \(E=1\), every threshold has the same value.

| \(k\) | \(v\) | Optimal \(t\) for \(E>1\) |
|---:|---:|---|
| 1 | 1, 2 | 1 |
| 2 | 1 | 1 |
| 2 | 2 | 2 |
| 2 | 3 | 1 |
| 2 | 4 | 2 |
| 3 | 1 | 1 |
| 3 | 2 | 2 |
| 3 | 3 | 2 through \(E=14\), then 3 |
| 3 | 4, 5 | 2 |
| 3 | 6 | 3 |
| 4 | 1 | 1 |
| 4 | 2 | 2 |
| 4 | 3 | 2 through \(E=102/25\), then 3 |
| 4 | 4 | 3 through \(E=117\), then 4 |
| 4 | 5 | 2 |
| 4 | 6, 7 | 3 |
| 4 | 8 | 4 |

For example, the exact transition omitted from the note is

\[
T_{3,3}(E)=
\begin{cases}
\dfrac{E(8E+13)}{8(E+1)^2},&1\leq E\leq14,\\[5pt]
\dfrac{E(E+41)}{E^2+41E+22},&E\geq14.
\end{cases}
\]

At \(E=3\), the exact LP values were:

| \(k\) | Maximal tails in increasing order of \(v\) |
|---:|---|
| 1 | \(15/16,\ 9/16\) |
| 2 | \(99/100,\ 39/44,\ 45/76,\ 1/4\) |
| 3 | \(483/484,\ 267/274,\ 111/128,\ 81/128,\ 63/202,\ 9/100\) |
| 4 | \(2115/2116,\ 163/164,\ 1383/1444,\ 639/748,\ 789/1228,\ 261/676,\ 81/580,\ 1/36\) |

All seven closed forms in Section 3 of the note agree symbolically.

In particular,

\[
\boxed{
\max\Pr[W\geq2]
=\frac{E^2+10E}{E^2+10E+5}
}
\]

for two users with two bits each.

The explicit six-multiplier certificate for this particular formula appears in A.5.

#### General dual certificate

The following finite construction gives piecewise rational multipliers for every \(k,v,t\). It also applies to Claim 5.

Index the reduced states by \(p\). Write \(m_p\) for the multiplicity, \(h_p\) for the score and \(w_p=E^{\phi(p)}\) for the proposed primal likelihood.

Set

\[
\lambda=\frac{\sum_p m_ph_pw_p}{\sum_p m_pw_p},
\qquad
d_p=m_p(h_p-\lambda)w_p.
\]

Construct the directed graph of tight constraints:

\[
p\longrightarrow q
\quad\Longleftrightarrow\quad
p\sim q,\quad w_p=Ew_q.
\]

A dual certificate consists of nonnegative flows on these edges satisfying

\[
\sum_q f_{pq}-\sum_q f_{qp}=d_p.
\]

The original LP multipliers are explicitly

\[
\boxed{y_{pq}=f_{pq}/w_p.}
\]

Indeed,

\[
\sum_{p\to q}y_{pq}(x_p-Ex_q)
=\sum_p m_p(h_p-\lambda)x_p.
\]

An explicit rational formula for the flow uses a spanning forest of its support.

For every oriented forest edge \(e=(p,q)\), delete that edge. Let \(A_e\) be the component containing \(p\) within its original tree. Then

\[
\boxed{
y_e=
\frac{\sum_{r\in A_e}m_r(h_r-\lambda)w_r}{w_p}
}.
\]

All other multipliers are zero.

The required sign conditions are exactly

\[
\sum_{r\in A_e}d_r\geq0
\]

for every forest edge, together with zero total \(d\) in every tree.

A completely deterministic choice is the first forest in a fixed enumeration satisfying these conditions.

Such a forest exists at an optimum. A feasible flow exists by the successor-closed-set criterion

\[
\sum_{p\in A}d_p\leq0
\]

for every successor-closed subset \(A\) of the tight graph. Otherwise, multiplying the likelihoods in \(A\) by a sufficiently small common factor greater than one improves the objective while preserving feasibility. A basic feasible flow has forest support.

This supplies an exact finite certificate with rational functions of \(E\). Its support can change at parameter boundaries.

I verified the successor-closed-set inequalities independently for every optimal branch through \(k=4\). The verification used polynomial signs on the complete parameter intervals.

#### Product-channel corollary

The criterion in Section 3 is also correct.

For threshold channels \(t,s\), the product likelihood has level

\[
\mathbf1[i\geq t]+\mathbf1[j\geq s].
\]

It can be globally optimal only when every low-low cell fails and every high-high cell succeeds.

For nonconstant optimal threshold channels, these conditions give

\[
t+s-2<v\leq t+s,
\]

or equivalently

\[
v\leq t+s\leq v+1.
\]

The one-user extremal argument ensures an optimal product pair can be chosen from threshold channels.

My independent product enumeration gave:

| \(k,v,E\) | Product optimum | Unrestricted optimum |
|---|---:|---:|
| \(2,2,3\) | \(87/100\) | \(39/44\) |
| \(3,3,3\) | \(111/128\) | \(111/128\) |
| \(3,5,3\) | \(9/32\) | \(63/202\) |

**Verdict: fully proved.**

### A.5. Claim 2. Overlapping privacy units

Use the seven orbits

\[
(0,1,R,C,D,3,4),
\]

where \(R\) denotes a full user, \(C\) a full hospital and \(D\) a diagonal pair.

Their multiplicities and scores are

\[
m=(1,4,2,2,2,4,1),
\qquad
c=(0,1,2,2,2,3,4).
\]

Averaging over row permutations and column permutations preserves the two privacy constraints separately.

The orbit-level user inequalities are the pairwise inequalities with factor \(a\) inside each of the following sets:

\[
\{0,1,R\},\quad
\{1,C,D,3\},\quad
\{R,3,4\}.
\]

The hospital inequalities exchange \(R,C\) and replace \(a\) by \(b\).

This gives a short, exhaustive primal feasibility check.

#### Primal certificates

The following entries are unnormalized likelihoods in the stated orbit order.

| Objective | \(0\) | \(1\) | \(R\) | \(C\) | \(D\) | \(3\) | \(4\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Mean | 1 | 1 | \(a\) | \(a^2/b\) | 1 | \(a\) | \(a^2\) |
| \(v=1\) | 1 | \(a\) | \(a\) | \(b\) | \(a^2\) | \(a^2\) | \(a^2\) |
| \(v=2\) | 1 | 1 | \(a\) | \(a\) | \(a\) | \(a\) | \(a^2\) |
| \(v=3\) | \(1/a\) | 1 | 1 | 1 | 1 | \(a\) | \(a\) |
| \(v=4\) | 1 | 1 | \(a\) | \(a^2/b\) | 1 | \(a\) | \(a^2\) |

Normalize using \(\sum_i m_i x_i\), and use the XOR mechanism in A.1.

Every inequality follows from

\[
1\leq a\leq b\leq a^2.
\]

The two middle-tail mechanisms require only \(1\leq a\leq b\).

I checked every orbit constraint symbolically. Each feasibility comparison reduces to a monomial inequality \(a^i b^j\geq1\). Its necessary and sufficient conditions throughout the region are

\[
i+j\geq0,\qquad i+2j\geq0.
\]

#### Exact values

Define

\[
\begin{aligned}
D&=a^2b+2a^2+6ab+7b,\\
L&=a^2b+a^2+4ab+2b,\\
D_1&=1+6a+2b+7a^2,\\
D_2&=a^2+10a+5,\\
D_3&=5a^2+10a+1.
\end{aligned}
\]

The five optima are

| Objective | Exact maximum |
|---|---:|
| Mean | \(4L/D\) |
| \(v=1\) | \(1-1/D_1\) |
| \(v=2\) | \(a(a+10)/D_2\) |
| \(v=3\) | \(5a^2/D_3\) |
| \(v=4\) | \(a^2b/D\) |

Each value agrees with the corresponding primal objective.

#### Complete dual certificates

Use the notation \(p\xrightarrow{r}q\) for the inequality

\[
x_p-rx_q\leq0.
\]

For each objective \(h\), the listed multipliers satisfy the identity

\[
\sum_e y_e(x_{p_e}-r_e x_{q_e})
=\sum_i m_i(h_i-\lambda)x_i.
\]

I verified all 35 coefficient identities symbolically. I also verified complementary slackness.

**Mean and \(v=4\).**

Define

\[
J=a^2b-2a^2+3ab+2b.
\]

The table gives the numerators of the multipliers. Divide both columns by \(D\).

| Constraint | Mean numerator | \(v=4\) numerator |
|---|---:|---:|
| \(R\xrightarrow a0\) | \(4L/a\) | \(ab\) |
| \(3\xrightarrow a1\) | \(4(3a^2b+2a^2+10ab+b)/a\) | \(4ab\) |
| \(3\xrightarrow aD\) | \(4b(a-1)(a+3)/a\) | \(2ab\) |
| \(4\xrightarrow aR\) | \(4(a^3b+3a^2b+a^2+ab+2b)/a^2\) | \(b(2a+1)\) |
| \(4\xrightarrow bC\) | \(4(a-1)(a+3)\) | \(2a^2\) |
| \(4\xrightarrow a3\) | \(4(a-1)J/a^2\) | \(2b(2a+3)\) |

Here the \(D\) appearing as an orbit in the third row denotes a diagonal pair.

All numerators are nonnegative. In particular,

\[
J\geq a^3+a^2+2a>0
\]

when \(b\geq a\geq1\).

**Tail \(v=1\).**

Divide every numerator by \(D_1\).

| Constraint | Numerator |
|---|---:|
| \(1\xrightarrow a0\) | \(2(3a+2)\) |
| \(R\xrightarrow a0\) | \(a+2\) |
| \(C\xrightarrow b0\) | \(2\) |
| \(D\xrightarrow a1\) | \(2\) |
| \(3\xrightarrow a1\) | \(4\) |
| \(4\xrightarrow aR\) | \(1\) |

**Tail \(v=2\).**

Divide every numerator by \(D_2\).

| Constraint | Numerator |
|---|---:|
| \(R\xrightarrow a0\) | \(a+10\) |
| \(C\xrightarrow a1\) | \(10\) |
| \(D\xrightarrow a1\) | \(10\) |
| \(3\xrightarrow a1\) | \(4(a+5)\) |
| \(4\xrightarrow aR\) | \(1\) |
| \(4\xrightarrow a3\) | \(4\) |

All six constraints follow from user privacy alone. In particular, one can pass from a full hospital pair to a singleton by changing one user's bit.

This is also the promised certificate for the \(k=2,v=2\) formula of Claim 1.

**Tail \(v=3\).**

Divide every numerator by \(D_3\).

| Constraint | Numerator |
|---|---:|
| \(1\xrightarrow a0\) | \(4a\) |
| \(R\xrightarrow a0\) | \(a\) |
| \(3\xrightarrow a1\) | \(4(5a+1)\) |
| \(3\xrightarrow aC\) | \(10a\) |
| \(3\xrightarrow aD\) | \(10a\) |
| \(4\xrightarrow aR\) | \(10a+1\) |

Again, user privacy supplies every constraint.

All omitted multipliers are zero.

#### Strict improvement

Subtract the user-only maximum from the joint maximum.

For the mean the difference is

\[
-\frac{4(a-1)(a^2-b)}{(a+3)D}.
\]

For \(v=1\) it is

\[
-\frac{2(a^2-b)}{(3a+1)^2D_1}.
\]

For \(v=4\) it is

\[
-\frac{2a^2(a^2-b)}{(a+3)^2D}.
\]

For \(v=2,3\) it vanishes identically.

Within the stated region, \(b<a^2\) implies \(a>1\). Hence all three claimed strict inequalities hold exactly under that condition.

At \(a=b=3\), the mean is \(13/5\), and the four tail probabilities are

\[
\frac{87}{88},\quad
\frac{39}{44},\quad
\frac{45}{76},\quad
\frac9{40}.
\]

#### Complete region of validity

There is a simple expression covering every \(a,b\geq1\).

Define

\[
c=\min(a,b),\qquad
d=\min\{\max(a,b),c^2\}.
\]

Evaluate the five displayed formulas at \((c,d)\).

If \(b<a\), transpose the grid when constructing the primal and dual certificates.

This works for the following reasons.

* If \(b\geq a^2\), every hospital replacement is a sequence of two user replacements. Hospital privacy is redundant.
* If \(a\geq b^2\), the reverse argument applies.
* In the remaining region the two privacy units can be ordered and renamed.

For the certificates outside the original region, a derived constraint \(x_p\leq c^2x_q\) can be replaced by two original constraints through an intermediate state \(r\):

\[
x_p-c^2x_q=(x_p-cx_r)+c(x_r-cx_q).
\]

Thus the multipliers remain explicit and nonnegative.

Across the entire parameter space, the hospital guarantee improves the user-only bound under exactly these conditions:

| Objective | Strict improvement over user privacy alone |
|---|---|
| Mean | \(b<a^2\) |
| \(v=1\) | \(b<a^2\) |
| \(v=2\) | \(b<a\) |
| \(v=3\) | \(b<a\) |
| \(v=4\) | \(b<a^2\) |

The two middle tails improve when the hospital guarantee is stronger than the user guarantee.

**Verdict: fully proved.**

### A.6. Claim 4. Exactness of the recursion

The classification is correct. The proof in the note is a sketch. The argument below supplies its missing details.

Assume \(E>1\).

Write

\[
N=2^k,\qquad m_i=\binom{k}{i},
\]

and define

\[
A_i=\sum_{j\geq v-i}m_j,\qquad
Z_i=N+(E-1)A_i,\qquad
h_i=\frac{EA_i}{Z_i}.
\]

The inner one-user optimization has value \(h_i\).

Call row \(i\) active when \(0<A_i<N\). The active rows form the interval

\[
I=[\max(0,v-k),\min(k,v-1)].
\]

The values \(h_i\) are strictly increasing on this interval.

Let

\[
r_i=\sum_jm_jx_{ij}
\]

be the total likelihood of row \(i\), before multiplication by \(m_i\).

The column privacy constraints imply

\[
r_i\leq E r_{i'}.
\]

The recursion is precisely the successive application of

\[
\sum_{i,j}m_im_j s_{ij}x_{ij}
\leq
\sum_i m_i h_i r_i
\leq
R_2(0)\sum_i m_i r_i.
\]

Equality requires equality in both inequalities.

#### Inner equality

For every active row there is a positive \(c_i\) with

\[
x_{ij}=c_i E^{\mathbf1[i+j\geq v]}.
\]

This follows because the objective coefficients are strictly positive on all successes and strictly negative on all failures after subtracting \(h_i\).

For an inactive row the conditional distribution is unrestricted by the inner optimization.

#### Outer equality

Put \(\lambda=R_2(0)\), and let \(r_*=\min_i r_i\).

Equality in the outer optimization requires

\[
r_i=
\begin{cases}
r_*,&h_i<\lambda,\\
Er_*,&h_i>\lambda,
\end{cases}
\]

with any value in \([r_*,Er_*]\) permitted when \(h_i=\lambda\).

There is at most one active tied row.

If two rows have totals \(r_i=Er_j\), then the pointwise inequalities force

\[
x_{il}=Ex_{jl}
\]

for every column \(l\). Their normalized conditional laws must therefore coincide.

Distinct active rows have different threshold laws. Consequently, two active rows cannot occupy opposite outer extremes.

#### Counting the active rows

For \(v\leq k\), there is at least one inactive success row. All such rows have upper-extreme likelihood.

At most one active row can have lower-extreme likelihood. Otherwise two different active conditional laws would both have to equal the conditional law of the same inactive success row.

An active upper-extreme row is also impossible because there must be some lower-extreme row, and every lower-extreme row is active.

There can therefore be at most two active rows. If there are two, the larger one must be tied.

For \(v\geq k+1\), interchange successes and failures in this argument. An inactive failure row supplies the lower extreme. Again there can be at most two active rows. If there are two, the smaller one must be tied.

For \(k\geq2\), the only possible thresholds are consequently

\[
v=1,\quad 2,\quad 2k-1,\quad 2k.
\]

#### The two tie equations

Let

\[
H=2^k-1-k.
\]

When \(v=2\), the tie condition is \(h_1=\lambda\). The outer balance equation becomes

\[
h_1-h_0=EH(1-h_1).
\]

Substitution gives

\[
EH^2=(k+1)^2-2^k.
\]

When \(v=2k-1\), the tie condition is \(h_{k-1}=\lambda\). The corresponding equation becomes

\[
Hh_{k-1}=E(h_k-h_{k-1}),
\]

giving

\[
E\big((k+1)^2-2^k\big)=H^2.
\]

Thus the candidates are reciprocal.

| \(k\) | Candidate for \(v=2\) | Candidate for \(v=2k-1\) |
|---:|---:|---:|
| 2 | \(5\) | \(1/5\) |
| 3 | \(1/2\) | \(2\) |
| 4 | \(9/121\) | \(121/9\) |
| 5 | \(1/169\) | \(169\) |

For \(k\geq6\),

\[
2^k>(k+1)^2.
\]

This holds at \(k=6\) and follows by induction thereafter. Neither tie equation gives a positive solution.

#### Attainment and exact values

For each surviving exceptional triple, a threshold mechanism from Claim 1 attains the recursion.

| \(k\) | \(v\) | \(E\) | Attaining \(t\) | Exact common value |
|---:|---:|---:|---:|---:|
| 2 | 2 | 5 | 2 | \(15/16\) |
| 3 | 5 | 2 | 2 | \(2/9\) |
| 4 | 7 | \(121/9\) | 3 | \(121/256\) |
| 5 | 9 | 169 | 4 | \(169/200\) |

Each value was independently certified by rational LP.

For \(v=1\), take \(t=1\). The value is

\[
1-\frac1{(1+(2^k-1)E)^2}.
\]

For \(v=2k\), take \(t=k\). The value is

\[
\frac{E^2}{(2^k-1+E)^2}.
\]

For \(k=1\), independent randomized response attains both tails.

#### Explicit dual certificate for L2

There is also a direct certificate requiring no LP search.

For a one-user score \(u_i\) with optimum \(M\), write

\[
d_i=m_i(u_i-M).
\]

Define the positive and negative index sets by the sign of \(d_i\). Put

\[
P=\sum_{d_i>0}d_i,\qquad
Q=\sum_{d_i<0}(-d_i).
\]

The threshold optimum gives \(Q=EP\).

For every positive index \(i\) and negative index \(j\), use

\[
y_{ij}=\frac{d_i(-d_j)}{Q}.
\]

Then

\[
\sum_{i,j}y_{ij}(z_i-Ez_j)=\sum_i d_i z_i.
\]

Every multiplier is nonnegative. For a constant score all multipliers can be zero.

Apply this formula first to each active inner row with score \(s_{ij}\) and optimum \(h_i\). Multiply the resulting certificate by \(m_i\).

Apply it again to the outer score \(h_i\) with optimum \(\lambda\). Expand each row-total inequality into its column inequalities using the factors \(m_j\).

The sum of these certificates is the L2 upper bound. All quantities are explicit rational functions on each threshold branch.

Together with the primal mechanisms above, this certifies every equality case.

I searched the interior thresholds for \(2\leq k\leq15\) using 90 distinct rational values of \(E>1\) per threshold. The search found exactly the four surviving triples.

At \(E=1\), both the recursion and the true optimum equal the ordinary binomial tail for every \(k,v\). Thresholds outside \(1\leq v\leq2k\) also give trivial equality.

**Verdict: fully proved with the stated domain restrictions.**

### A.7. Claim 5. Many users

The optimization has a correct minimum-cut formulation. There are three distinct mathematical statements here.

1. The optimal likelihood may be chosen from integer levels.
2. A proposed tail value can be checked by one maximum-closure computation.
3. The exact tail can be recovered by a sequence of such computations.

All three hold.

The literal value of an integer minimum cut is an integer. For example, \(39/44\) cannot itself be such a value.

#### Symmetry reduction

Average over the permutations of users and the permutations of bit positions within users.

A state is a histogram

\[
n=(n_0,\ldots,n_k),\qquad
\sum_{j=0}^k n_j=U.
\]

Its multiplicity is

\[
m(n)=\frac{U!}{\prod_j n_j!}
\prod_{j=0}^k\binom{k}{j}^{n_j}.
\]

Two states are adjacent when one user moves from one count class to another.

The number of states is

\[
M=\binom{U+k}{k}.
\]

The quotient graph has diameter at most \(U\). Claim 3 applies directly to this graph.

Therefore an optimal likelihood has the form

\[
x(n)=E^{\phi(n)},
\qquad
0\leq\phi(n)\leq U,
\]

where adjacent levels differ by at most one.

The attaining channel is again the XOR channel of A.1.

#### The closure network

Fix a proposed value \(\lambda\). Define

\[
h(n)=\mathbf1\left[\sum_j jn_j\geq v\right],
\qquad
c_n=m(n)(h(n)-\lambda).
\]

Introduce binary variables

\[
z_{n,l}=\mathbf1[\phi(n)\geq l],
\qquad 1\leq l\leq U.
\]

Their implications are

\[
z_{n,l}\Rightarrow z_{n,l-1},
\qquad
z_{n,l}\Rightarrow z_{q,l-1}
\]

for \(l\geq2\) and every adjacent state \(q\).

The objective becomes

\[
\sum_n c_n+
\sum_{n,l}c_n(E^l-E^{l-1})z_{n,l}.
\]

This is maximum-weight closure.

Connect the source to nodes of positive weight. Connect negative-weight nodes to the sink. Add sufficiently large capacity to every implication edge.

Let

\[
B=\sum_n c_n,\qquad
P=\sum_{n,l}\max\{0,c_n(E^l-E^{l-1})\}.
\]

If the minimum cut has value \(K\), then

\[
\boxed{F_{\max}(\lambda)=B+P-K.}
\]

The optimal probability exceeds \(\lambda\) exactly when this expression is positive. It equals \(\lambda\) exactly when this expression vanishes.

#### Integer capacities and exact arithmetic

Write

\[
E=A/B_0,\qquad \lambda=C/D_0,
\]

with positive denominators.

Multiply the whole objective by \(D_0B_0^U\). The node weights become the integers

\[
m(n)(D_0h(n)-C)
\left(A^lB_0^{U-l}-A^{l-1}B_0^{U-l+1}\right).
\]

The constant term becomes

\[
B_0^U\sum_n m(n)(D_0h(n)-C).
\]

One plus the sum of the absolute finite node weights is a sufficient implication capacity.

For an arbitrary real \(E\), the same construction uses real capacities. Integer arithmetic requires an appropriate representation of the parameters.

#### Polynomial-time recovery

An exact ratio-improvement iteration terminates because there are finitely many level functions. That fact alone does not establish a polynomial iteration bound.

For rational \(E=A/B_0\geq1\), every candidate probability has denominator at most

\[
Q=2^{Uk}A^U
\]

after scaling and reduction.

Distinct candidates differ by at least \(1/Q^2\).

Exact binary search with the cut decision procedure determines the optimum to an interval narrower than that separation. Rational reconstruction then determines it uniquely.

This gives a polynomial-time algorithm for fixed \(k\), including the bit complexity of rational parameters.

The basic network has \(UM\) level nodes. The figure of roughly 4.6 million for \(U=100,k=4\) counts histogram states. The basic construction has approximately 460 million level nodes before auxiliary nodes.

#### Independent numerical certificates

I used a separate NetworkX integer maximum-flow implementation. I initialized the ratio at zero. Every iteration checked the graph inequalities and the exact scaled objective identity.

| \(U\) | \(k\) | \(v\) | Exact maximum at \(E=3\) |
|---:|---:|---:|---:|
| 3 | 2 | 4 | \(2/3\) |
| 4 | 2 | 6 | \(23/48\) |
| 8 | 2 | 13 | \(1363/6912\) |
| 8 | 4 | 22 | \(56662216821/208827064576\) |
| 8 | 4 | 24 | \(17855447301/208827064576\) |
| 12 | 2 | 20 | \(9173/110592\) |

For \((U,k)=(3,2),(4,2),(3,3)\), every threshold agreed with the independent rational simplex solver at both \(E=3/2\) and \(E=3\).

The general LP dual multipliers are given by the forest formula in A.4. Alternatively, an integer feasible flow whose value equals the displayed cut capacity is a directly checkable network certificate.

**Verdict: fully proved for the parametric algorithm. False under the literal single-integer-value interpretation.**

## Part B. Prior art

### B.1. Claim 3 has a substantially closer source than the note identifies

**Zhang Xu and Wei Zhao, [Privacy Structure and Blackwell Frontier](https://arxiv.org/abs/2511.10226), 13 November 2025.**

This is the most important prior-art finding.

The paper studies exactly the multiplicative likelihood constraints on a finite connected graph, expressed through posterior distributions relative to a prior.

I read the graph definitions, their extreme-point characterization, the differential-privacy specialization, the two-dimensional discussion and the relevant proof material.

Their Lemma 3 characterizes extreme feasible posteriors by a spanning tree of binding privacy constraints.

Their Theorem 1 describes the corresponding integer levels. Immediately after that theorem, they give the posterior formula

\[
\mu(\theta_i)=
\frac{e^{l\varepsilon}\mu_0(\theta_i)}
{\sum_{l'}e^{l'\varepsilon}\mu_0(\Theta_{l'})}
\]

for a state in level \(l\).

Their Proposition 1 gives the bound of \(K+1\) levels on the \(K\)-coordinate replacement graph.

The deduction of the structural part of Claim 3 is short.

1. Choose a uniform prior.
2. Normalize the feasible likelihood vector.
3. Decompose this posterior into extreme feasible posteriors.
4. Apply their Theorem 1 to every component.
5. Absorb normalizing constants into the coefficients.

This proves the conic integer-power representation. A positive scalar multiple of an integer-power vector can itself be expressed using the two adjacent integer rescalings that bracket the scalar.

That last observation converts the conic representation into an ordinary convex mixture of unnormalized powers.

I found no formula in this paper for the note's shared random shift or its density.

There is also an issue in their Section 4.2. Its opening assertion about two-dimensional datasets having only two levels conflicts with their Proposition 1 and its construction. The elementary \(2\times2\) level array with \(\phi(i,j)=i+j\), for binary \(i,j\), already has three levels and a connected tight-edge graph.

Their general extreme-point theorem remains applicable. I found no single-threshold optimization of the auditing score in their treatment.

I retrieved both citing records returned by OpenAlex for this paper. I checked the relevant ex-post privacy discussion in [Privacy-Constrained Signals, November 2025](https://arxiv.org/abs/2511.21196). The other work, *The Value of Information under Local Differential Privacy*, was checked at bibliographic-record level only.

#### Earlier structural sources

[**Fernandes, McIver, Palamidessi and Ding, May 2022**](https://arxiv.org/abs/2205.01258), *Universal Optimality and Robust Utility Bounds for Metric Differential Privacy*.

I read their posterior-polytope representation, vertex mechanisms, Theorem 3 and the examples for discrete metrics.

Their representation already gives a general route from private channels to extreme posterior distributions. The tight spanning-tree argument supplies integer powers on a shortest-path graph.

[**Kairouz, Oh and Viswanath, July 2014, JMLR 2016**](https://www.jmlr.org/papers/v17/15-135.html), *Extremal Mechanisms for Local Differential Privacy*.

I checked Lemma 22 and the proof of Theorems 2 and 4, including the [published proof](https://jmlr.org/papers/volume17/15-135/15-135.pdf).

For complete adjacency, each scaled column belongs to \([1,E]^k\). Their decomposition into corner columns gives the two-level special case directly.

[**Holohan, Leith and Mason, May 2016**](https://arxiv.org/abs/1605.05510), *Extreme Points of the Local Differential Privacy Polytope*.

I checked their matrix definition, extreme-point conditions and classifications. Their object is the entire stochastic matrix. This is a different polytope from an individual normalized likelihood column.

[**Geng and Viswanath, December 2012**](https://arxiv.org/abs/1212.1186), *The Optimal Mechanism in Differential Privacy*.

I checked the staircase optimality statements and proof structure for additive noise.

[**Melbourne, Diaz and Asoodeh, January 2026**](https://arxiv.org/abs/2601.14597), *Staircase Mechanisms: Optimal Additive Noise for Differential Privacy in Any Dimension*.

I checked the staircase approximation and general optimality discussion. It concerns additive noise and geometric rearrangement.

[**Delbaen, 22 July 2013**](https://arxiv.org/abs/1307.5881), *A Remark on the Structure of Expectiles*.

I checked Theorems 2 through 5. Theorem 3 supplies the two-density extreme laws. Theorem 4 gives the quantile threshold optimization. These directly explain the one-user extremal calculation after handling finite atoms.

Finally, the scalar rounding probability in Claim 3 is ordinary unbiased stochastic rounding on a geometric grid. The general neighboring-grid-point probability occurs in [Connolly, Higham and Mary, 2020 manuscript](https://www.lip6.fr/Theo.Mary/doc/StochRound.pdf).

The additional observation is that using one uniform random variable simultaneously across vertices preserves the graph constraints.

**Prior-art verdict: FOLLOWS EASILY FROM A NAMED SOURCE.** The exact density and finite shared-rounding recipe remain an independently useful proof detail.

### B.2. Claim 1. Two users and several bits

**Steinke, Nasr and Jagielski, [Privacy Auditing with One (1) Training Run](https://arxiv.org/abs/2305.08846), May 2023.**

I read Sections 1 through 7 and Appendices A through D. I checked the full HTML text and consulted the online paper text for the relevant arguments.

The important findings are:

* Sections 1 and 2 introduce independent inclusion decisions for individual examples.
* Section 3 discusses simultaneous membership testing and dependence between observations.
* Section 4 specifies single-bit adjacency in the formal auditing game.
* Proposition 5.1 proves the pure-DP stochastic domination by conditioning on the output and earlier bits.
* Proposition 5.7 allows biased independent inclusion decisions.
* The approximate-DP analysis introduces a separate failure-count optimization.
* Section 6 studies experimental attack construction.
* Section 7 explicitly discusses dependence between the privacy losses of examples. Algorithm 4 gives a mechanism using a common random event.
* Appendix A obtains fixed dataset size using independently selected replacement pairs.
* Appendix B handles general input alphabets through ghost samples and randomized rounding.
* Appendix C studies mutual information.
* Appendix D implements the threshold tests.

The reference to group privacy in the introduction explains why independently sampling many examples avoids a group-privacy penalty.

Section 7 is relevant to the danger of assuming independent guesses. It does not supply the likelihood optimization for multiple independent secret bits under one whole-user replacement guarantee.

Appendix A still associates one secret bit with each replacement pair.

Appendix B permits arbitrary data values. Its generalization argument does not retain the exact within-user Hamming-score distribution.

Their Proposition 5.1 gives Claim 1 when \(k=1\).

**Mahloujifar, Melis and Chaudhuri, [Auditing \(f\)-Differential Privacy in One Run](https://arxiv.org/abs/2410.22235), 29 October 2024.**

I checked the guessing-game definition, main theorem, numerical procedure, proof outline, Appendix A and the additional simulation material in the online paper.

Definition 8 uses a secret from a finite alphabet for each input position. The score is the number of positions guessed exactly.

Setting the alphabet size to \(2^k\) represents the whole secret of one user. Correctly recovering three of four bits still receives zero credit for that position.

Theorem 9 gives inequalities for this whole-symbol score. Theorem 10 gives a numerical upper-bound procedure.

This supplies a close statistical model. It leaves the partial-credit optimization open.

#### A known endpoint

[**Alvim et al., September 2011**](https://arxiv.org/abs/1109.6761), *On the Relation between Differential Privacy and Quantitative Information Flow*, is relevant to both Claims 1 and 2.

I checked Definition 3 and Theorems 1 through 4.

Their exact-reconstruction utility theorem applies to distance-regular graphs and graphs with an appropriate transitive family of automorphisms.

The user replacement graph has this symmetry. At distance \(d\), the number of secrets is

\[
\binom Ud(2^k-1)^d.
\]

Their exact-reconstruction formula therefore gives

\[
\max\Pr[W=Uk]
=
\left(\frac{E}{E+2^k-1}\right)^U.
\]

Thus the all-correct endpoint predates the one-run auditing literature.

I also checked their earlier [March 2011 paper on utility and information leakage](https://arxiv.org/abs/1103.5188).

The opposite endpoint follows easily by applying the distance inequalities to the single all-incorrect pattern:

\[
\max\Pr[W\geq1]
=
1-\left(1+(2^k-1)E\right)^{-U}.
\]

The intermediate thresholds require a different optimization.

#### Other close papers

[**Xiang, Wang and Wang, January 2025**](https://arxiv.org/abs/2501.17750), *Privacy Audit as Bits Transmission*.

I checked the information-transmission model, binary encoding, conditional inequalities and the discussion of one-run limitations.

[**Xiang et al., September 2025**](https://arxiv.org/abs/2509.08704), *Tight Privacy Audit in One Run*.

I checked the original and updated HTML texts for the transmission model, Theorems 1 and 2, and the independent-channel reduction. Their channel coordinates correspond to separately protected input bits.

[**Keinan et al., March 2025**](https://arxiv.org/abs/2503.07199), *How Well Can Differential Privacy Be Audited in One Run?*

I checked the original and updated versions. The updated Theorems 5.1 through 5.3 characterize optimal efficacy and asymptotic tightness for a given algorithm. The XOR example is particularly relevant to the limits of inference from individual coordinates.

These papers distinguish several kinds of tightness. None of the checked statements gives the maximum Hamming tail over mechanisms with two whole-user replacement constraints.

[**Panda et al., March 2025**](https://arxiv.org/abs/2503.06808), *Privacy Auditing of Large Language Models*.

I checked the canary construction, scoring procedures and experimental discussion. Their contribution is principally the design of powerful language-model canaries and attacks.

**Prior-art verdict: NOT FOUND for the general threshold formula.** The graph structure, binary special case and endpoint formulas have identifiable predecessors.

### B.3. Claim 2. Overlapping units

The closest direct modelling source is [Ganesh, McKenna and McMahan, March 2025](https://arxiv.org/abs/2503.03622), *It's My Data Too: Private ML for Datasets with Multi-User Training Examples*.

Definition 2.1 fixes a hypergraph. Each example is a hyperedge. Replacing the examples incident to one vertex defines adjacency.

Take four vertices representing the two users and two hospitals. Take four hyperedges representing the cells. At equal privacy parameters, this is exactly the grid's replacement adjacency.

The paper studies training algorithms, contribution bounding and privacy accounting under that model.

The different privacy factors \(a,b\) amount to assigning different privacy costs to the two vertex classes.

I also checked the relevant contexts in:

* [Ganesh, McMahan and Nasr, June 2025](https://arxiv.org/abs/2506.00201), on protection of shared secrets during model training.
* [Kiani, Boenisch and Draper, March 2025 arXiv release](https://arxiv.org/abs/2503.04054), on privacy leakage across overlapping learning groups.
* [Liu et al., October 2026](https://arxiv.org/abs/2610.05561), on heterogeneous metric privacy for multiple attributes.
* [A Graph-Based Framework for Extending Metric Differential Privacy Mechanisms, September 2026](https://arxiv.org/abs/2609.14125), on constructing privacy mechanisms over structured domains.

I found no joint user-and-hospital audit optimization in these works.

#### Equal-budget all-correct probability

The all-correct formula at \(a=b\) follows from Alvim et al.'s 2011 result.

The grid is a Cayley graph under XOR. Its distance shells around one pattern have sizes

\[
1,\quad 8,\quad 7.
\]

Therefore

\[
\max\Pr[W=4]
=\frac1{1+8/a+7/a^2}
=\frac{a^2}{a^2+8a+7}.
\]

This is the note's formula at equal budgets.

The weighted extension follows from the same distance argument. The shortest multiplicative costs from a fixed pattern are

\[
1,\quad a\text{ six times},\quad b\text{ twice},\quad a^2\text{ seven times}.
\]

Using reciprocal costs gives the exact all-correct probability. Using the costs themselves gives the exact complement of the all-incorrect probability.

The fact that the same primal likelihood maximizes the mean and the all-correct probability is more specific. Its mean optimality requires the dual certificate.

#### STRATA

I read the full HTML text of [Shanmugam et al., STRATA, 9 December 2026](https://arxiv.org/html/2612.14300v1), including Sections 1 through 7 and Appendices A through C.

Definition 1 restricts an adjacent change to one example from a particular stratum.

Algorithm 1 pools individual inclusion-bit guesses within a stratum. Theorem 1 combines the resulting confidence statements by Bonferroni correction. Appendix B.2 explains validity under pooling and dependence across strata.

The paper handles several reported privacy bounds simultaneously. Its adjacency remains a change to one record, and its strata form a partition.

The detection-floor and proxy results address statistical power and memorization. They do not implement the overlapping whole-unit adjacency of Claim 2.

**Prior-art verdict: NOT FOUND for the joint five-objective theorem.** The privacy model has a direct predecessor. The two endpoint arguments have substantial prior art.

### B.4. Claim 4. Classification of recursion equality

I searched for exactness of recursive one-run audit bounds, equality in conditional posterior domination, optimal canary guessing, and tightness for grouped secrets.

The closest conceptual reference is [Keinan et al.](https://arxiv.org/abs/2503.07199).

Their tightness criteria concern the ability of a fixed algorithm to exhibit its true privacy loss through a specified auditing protocol. Claim 4 concerns equality between two extremal optimizations over an entire class of mechanisms.

The conditions are mathematically distinct.

The outer tie equations depend on the binomial multiplicities of partial Hamming scores. They do not occur in the checked statements of Steinke et al., Mahloujifar et al., Keinan et al. or either Xiang paper.

The four exceptional rational values appear specific to this model.

**Prior-art verdict: NOT FOUND.**

### B.5. Claim 5. Exact optimization by cuts

The underlying optimization machinery is established.

[Hochbaum's description of maximum closure, Section 3.1](https://hochbaum.ieor.berkeley.edu/html/pub/Hochbaum-OR.pdf), credits Picard's 1976 construction.

It gives precisely the source arcs, sink arcs and implication arcs used in the note.

[Hochbaum, 2009](https://hochbaum.ieor.berkeley.edu/html/pub/evolution-EJOR2009.pdf), discusses ratio objectives, parameterized cut questions, breakpoints and polynomial-time recovery.

The deduction of Claim 5 consists of:

1. Apply Xu and Zhao's integer-level characterization.
2. Take the histogram quotient under the symmetry group.
3. Express each level by its nested binary indicators.
4. Translate the adjacent-level condition into implications.
5. Apply maximum closure to the objective at fixed \(\lambda\).
6. Recover the optimal ratio by parametric optimization.

I found no previous paper carrying this construction through for the grouped one-run auditing problem.

The resulting algorithm is a direct application of known structural and optimization results. Its particular state representation and audit objective are the application-specific contributions.

**Prior-art verdict: FOLLOWS EASILY FROM A NAMED SOURCE.**

## Part C. User-level auditing and citation searches

### C.1. User-level and patient-level work

I read the full HTML text of [Aketi et al., Canaries in the Bank, 11 September 2026](https://arxiv.org/html/2609.13499v1), including Appendices A through E.

This paper uses multiple records and multiple probes for a canary user.

The protected hypothesis is whether the user belongs to the eligible population. The experiment subsequently accounts for hidden participation.

Each canary contributes 64 records. The audit uses likelihood-ratio scores and repeated trials. The principal experiments use one million trials per hypothesis. The conclusion identifies one-run auditing as future work.

It demonstrates a genuine motivation for user-level auditing. It does not study independent secret bits for every record of one user.

I checked the following additional work.

| Source | Material checked | Relation to the claims |
|---|---|---|
| [Chua et al., June 2024](https://arxiv.org/abs/2406.14322) | User-level training setup, group privacy and user-wise training, full-text terminology search | Whole-user training protection |
| [Andrew et al., February 2023](https://arxiv.org/abs/2302.03098) | Canary-client construction, participation statistic, empirical estimation and appendices searched | Several canary clients, one participation question per client |
| [Maddock et al., October 2022](https://arxiv.org/abs/2210.02912) | Canary construction and repeated attack protocol | Federated empirical privacy measurement |
| [Charles et al., July 2024](https://arxiv.org/abs/2407.07737) | User-level accounting and membership-audit discussion | User contribution bounds and training |
| [Yang et al., October 2025](https://arxiv.org/abs/2510.09114) | Group-risk definition and membership inference game | Worst-case record risks within demographic groups |
| [Stibbe et al., November 2026](https://arxiv.org/abs/2611.15578) | Patient-level canary construction and recovery statistic | One balanced binary canary label per patient |
| [User-Level Differentially Private Synthesis of Question-Answering Data, December 2026](https://www.mdpi.com/2076-3417/16/24/12558) | Section 6.4.3 | One synthetic user contributing multiple units, repeated inclusion experiments |
| [Auditing Differential Privacy in Healthcare Machine Learning, November 2026](https://repositorio-aberto.up.pt/items/ab758534-583c-4f9b-925b-cc694ad746ad) | Abstract and relevant online thesis passages concerning adjacency, patient records and membership evaluation | Record-level DP and patient-disjoint membership evaluation |

The healthcare thesis explicitly recognizes that multiple records from one patient complicate adjacency. Its experiment separates patients between member and nonmember populations.

The literature supports the practical distinction between records and people.

I found limited evidence that assigning several independent fair auditing secrets to every protected user is already a standard empirical protocol. The inclusion of multiple records belonging to one canary user is common in the sources I checked.

### C.2. OpenAlex citing works

I successfully retrieved the citing-work lists that the original scout could not inspect.

The two OpenAlex records are:

| Target | OpenAlex record | Retrieved citing works |
|---|---|---:|
| Steinke et al. | [W7133219637](https://openalex.org/W7133219637) | 236 |
| Mahloujifar et al. | [W4404341737](https://openalex.org/W4404341737) | 45 |

The two lists contain 241 distinct works. Forty appear in both.

I checked all 241 titles. OpenAlex supplied 231 abstracts. I searched the available titles and abstracts for user-level variants, groups, patients, multi-attribution and canary terminology.

There were 18 matches for the requested principal terms.

I searched separately for the ten titles missing OpenAlex abstracts. I obtained supplementary search-result information for those works. I did not establish complete abstract coverage for every missing item.

The strongest relevant matches were Aketi et al., STRATA, the Porto healthcare thesis, Yang et al., the EHR memorization paper, the user-level question-answer synthesis paper and the two Charles et al. records.

I additionally examined relevant full-text passages or searchable text in:

* [RecPS, July 2025](https://arxiv.org/abs/2507.18365), on interaction-level and user-level privacy risk.
* [Underestimated Privacy Risks for Minority Populations, December 2024](https://arxiv.org/abs/2412.08559), on unlearning and minority groups.
* [PrivMedChat, March 2026](https://arxiv.org/abs/2603.03054), on medical dialogue training and canary exposure.
* [Privacy-Preserving EHR Data Transformation, March 2026](https://arxiv.org/abs/2603.22954), on protected patient attributes.
* [Reward-Driven Learning under Prompt-Level Differential Privacy, October 2026](https://arxiv.org/abs/2610.07212), on several responses belonging to one protected prompt.
* [SynTrustBench, August 2026](https://www.medrxiv.org/content/10.64898/2026.08.05.26359803v2.full), on synthetic clinical-data auditing.
* The BST-NS federated ECG paper, through the online journal text and targeted searches.

The patient-centered healthcare vision paper, the anti-money-laundering disparity paper and the Zenodo *In-depth Differential Privacy* book were screened through abstracts, metadata or descriptions. I did not read those publications in full.

The fixed-compute-budget user-level paper was checked through its publication record and the closely corresponding Charles et al. arXiv text.

The retrieved citing-work counts were slightly smaller than the headline counts of 244 and 48 displayed on the two OpenAlex work records. I cannot establish whether this difference reflects indexing, merged records or another cause.

Further OpenAlex search requests eventually encountered rate limiting. The two citing lists had already been retrieved.

### C.3. Additional recent literature

I queried the arXiv API directly. The searches covered user-level privacy auditing, patients, canaries, overlapping groups, multi-attribution, privacy units and recent one-run auditing.

I also used full-text literature search and ordinary web search.

Additional relevant checks included:

* [Advancing the State-of-the-Art in Empirical Privacy Auditing, June 2026](https://arxiv.org/abs/2606.10481). I checked the discussion of repeated canaries and group privacy.
* [Let's Ask Gauss, June 2026](https://arxiv.org/abs/2606.12733). I checked the first-version analysis and its discussion of independence among canary scores.
* [Detectability without Interference, May 2026](https://arxiv.org/abs/2605.27292). I checked the canary-design objective and one-run protocol.
* [Observational Auditing of Label Privacy, November 2025](https://arxiv.org/abs/2511.14084). I checked the protected-attribute setting.
* [Memorization Is Not Extraction, August 2026](https://arxiv.org/abs/2608.27782). I checked the duplicated-canary discussion and extremal group trade-off result.
* [Optimal Guarantees for Auditing Rényi Differentially Private Machine Learning, May 2026](https://arxiv.org/abs/2605.21938). I checked the hypothesis-testing formulation.
* [\(f\)-Differential Privacy Auditing without Distributional Assumptions, December 2026](https://arxiv.org/abs/2612.15603). I checked the auditing formulation and searched the full HTML text for the relevant adjacency and group terminology.

Duplicating the same secret across several records leads to a different privacy experiment from independently scoring several secrets under one replacement constraint.

I found no exact collision with Claims 1, 2 or 4 in these checks.

## Part D. AI-assisted and formalized results

### D.1. Repositories and research pages

| Source | Coverage | Finding |
|---|---|---|
| [Continuable Intelligence mathematical results](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results) | Root README, complete list of 202 problem folders, successful retrieval and terminology screening of all 202 individual READMEs | One subsampled Gaussian privacy result. No grouped auditing statement found. |
| [mfine15/dp-theory-verified](https://github.com/mfine15/dp-theory-verified) | README, full recursive file inventory, paper and specification names, `Audit.lean` | Thirty-two manuscripts. `Audit.lean` checks proof axioms. No relevant one-run auditing theorem found. |
| [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers) | README, top-level structure, 25,526 retrieved PaperLib paths, full DifferentialPrivacy directory inventory and selected Lean texts | Relevant foundations exist. No matching auditing result found in the inspected material. |
| [Drew Stone research page](https://drewstone.github.io/research) | Full page text and its eleven research entries | A shuffling privacy result. No grouped audit result found. |

For DeepMind, I inspected the available source text of `GraphPrivacy`, `GroupPrivacy`, `MetricPrivacy`, `PureDecomposition`, `LocalDifferentialPrivacy/PureProtocols` and `PointwiseMaximalLeakage`.

`PureDecomposition` concerns decomposition of an approximately indistinguishable pair of measures into a pure core and residual measures.

The graph privacy material concerns private extensions. The group privacy material concerns composition along changes.

Three large directory listings, `Analysis`, `Combinatorics` and `Probability`, exceeded the command-output limit. Subsequent GitHub API requests were rate limited. The repository-wide check therefore remains incomplete outside the inspected areas.

I did not read all Lean proofs or all individual mathematical manuscripts from these repositories.

### D.2. Zenodo

I searched the period from 24 September through 24 December 2026.

The direct Zenodo search returned 19 records for the targeted privacy-auditing, one-run auditing, and multi-attribution terms. I also retrieved 125 records from a broader title search before direct API rate limiting.

I then queried DataCite for the Zenodo client over the same period.

* The title query returned 350 DOI records, representing 170 distinct titles.
* A second query combining differential privacy with canaries, user-level privacy, staircase mechanisms, one-run auditing, privacy audits, multiple attribution, privacy units and Lean returned 50 DOI records, representing 26 distinct titles.

I screened those title sets.

Relevant subjects included formalized trade-off functions, shuffled privacy accounting, Gaussian privacy auditing and graph-based metric privacy.

I examined the corresponding graph-mechanism paper. I also read the record descriptions for [Auditing and Repairing Gaussian Privacy](https://zenodo.org/records/24591897) and [In-depth Differential Privacy](https://zenodo.org/records/23650896).

I found no matching result in this material.

This was a metadata and targeted-text search. It was not a full-text review of every Zenodo deposit.

### D.3. Reading limits

The following were **not read** through the restricted sites:

* eprint.iacr.org.
* OpenReview.
* Project Euclid.

I did not attempt to bypass access checks.

Where a requested paper had a public arXiv version, I used that version.

I did not read every citation of every retrieved publication. I did not obtain a second complete citation inventory from Semantic Scholar. I did not establish coverage of manuscripts absent from the searched indexes, private repositories or unpublished submissions.

The results marked **NOT FOUND** remain search findings. They provide no guarantee of priority.

### D.4. Local review and reproducibility

I read the complete `scan5_group_audit.md`, all of Section 5 of the background document, and all three requested Lean files.

I also read the existing grid dual generator and closure implementation.

My independent checking scripts are under `scratch/night6/codex_audit/`:

| File | Purpose |
|---|---|
| `audit.py` | Rational simplex, exact LP certificates, recursion and exceptional-case search |
| `symbols.py` | Symbolic grid identities and threshold intervals |
| `dual.py` | Symbolic dual cut inequalities for every two-user branch through \(k=4\) |
| `cuts.py` | Independent integer minimum cuts and finite mixture checks |
| `extra.py` | Product-channel examples and larger-grid rational LPs |
| `page.rb` | In-memory extraction of online HTML text using Nokogiri |

I used an existing Python environment from the local uv cache. The requested `uv run` invocation could not access its cache under the sandbox, and its escalation request failed.

No project files outside the permitted scratch directory were changed. I did not run `lake build`. I did not save papers or downloaded research files to disk.

The mathematical certificates above have been checked with rational arithmetic and symbolic algebra. I did not formalize them in Lean.

I did not independently certify the approximate-DP numerical claims in Section 5, candidate 6. They fall outside the five requested claims.

## Part E. Value for private language-model training and publication risk

The two-user theorem gives an exact calibration benchmark for audits in which one protected language-model user contributes several independently randomized secrets.  
The many-user algorithm extends that benchmark to practical experimental designs with small \(k\), although its memory requirements grow quickly.  
The overlapping-unit result gives a precise example of when simultaneous patient and hospital guarantees improve an audit.  
The immediate practical limitation is the restriction to pure replacement DP, since many language-model training systems use approximate DP and participation-based adjacency.  
I judge the risk of another group publishing the three specific results in Claims 1, 2 and 4 within weeks to be low, while the structural contribution of Claim 3 already has close published prior art and the optimization method of Claim 5 is readily rediscoverable.