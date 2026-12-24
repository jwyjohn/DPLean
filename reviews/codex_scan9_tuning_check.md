# codex review (check of claims: private tuning), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan9.md`; its claim names differ from the theorem names of the final document `docs/归属上限与调参、合成文本、联邦训练与文本私有化.md`. Claims that are not in the final document were not used. Where a later audit report `reviews/codex_scan10_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| H1. Exact patient-level pure DP parameter | **FULLY PROVED** | **PARTLY KNOWN** | [Dong et al., Theorem 2.14](https://arxiv.org/html/1905.02383v3), May 2019. [Xiang et al., Theorem 3](https://arxiv.org/html/2402.13087v2), June 2024. [Che et al., Lemma 4.4](https://arxiv.org/html/2608.27782), August 2026 | Medium |
| H1. Upper bound and bounded additive cost | **FULLY PROVED** | **FOLLOWS EASILY** | Dong et al., Theorem 2.14, and Xiang et al., Theorem 3 | High |
| H1. Sharpness for every group size | **FULLY PROVED** | **NOT FOUND** | [Papernot and Steinke, Appendix D.3](https://arxiv.org/html/2110.03620v2), March 2022. Che et al., Appendix B.5, August 2026 | Medium |
| H1. Conjectured nonattainment by a single mechanism | **FALSE** | **NOT FOUND** | Che et al., Lemma 4.4, August 2026, for the related geometric count mechanism | Low to medium |
| H2. Reduction to leaky randomized response | **FULLY PROVED** | **KNOWN** | [Kairouz et al., Sections 6.1 and 6.2](https://arxiv.org/html/1311.0776), December 2015. [Murtagh and Vadhan, Lemma 3.2](https://arxiv.org/html/1507.03113), May 2016 | Already published |
| H2. Exact three-regime privacy curve | **FULLY PROVED** | **NOT FOUND** | [Xiang et al., Theorem 3 and Section VI-C](https://arxiv.org/html/2402.13087v3), August 2025 | Medium |
| H2. Optimal interleaving in the ray regime | **FULLY PROVED** | **NOT FOUND** | Xiang et al., Section VI-C, August 2025 | Medium |
| H2. The six numerical comparisons in the note | **ONLY NUMERIC** | **NOT FOUND** | Xiang et al., Theorem 3, August 2025 | Medium |
| H2. A universal five percent limit on improvement | **FALSE** | **NOT FOUND** | Xiang et al., Theorem 3, August 2025 | Low |
| H3. Revealing the number of runs invalidates the usual amplification argument | **FULLY PROVED** | **KNOWN** | [DP-Hype v3, Section II-A](https://arxiv.org/html/2510.04902v3), June 2026 | Already published |
| H3. Exact pure DP cost with public \(K\) | **FULLY PROVED** | **FOLLOWS EASILY** | [Papernot and Steinke, Proposition 17](https://arxiv.org/html/2110.03620v2), March 2022 | High |
| H3. Geometric example with cost greater than 23.9 | **FULLY PROVED** | **FOLLOWS EASILY** | Papernot and Steinke, Proposition 17, March 2022 | Medium to high |
| H4. A step of the printed proof of Corollary 5.4 | **FULLY PROVED** | **NOT FOUND** | [Koskela et al., Appendix C.2](https://arxiv.org/html/2402.06701v1), February 2024 | High |
| H4. The statement and the stronger guarantee without \(\delta/\gamma\) | **FULLY PROVED** | **FOLLOWS EASILY** | Kairouz et al., December 2015, and Papernot and Steinke, Corollary 3, March 2022 | High |

## 1. Setting and conventions

I use symmetric record adjacency. Every adjacent pair satisfies both directions of differential privacy.

One execution includes everything used to determine its score. This includes the model, its hyperparameters and any private validation result used by the selection rule.

Executions are independent and identically distributed conditional on the dataset. The positive integer \(K\) is independent of the data and all executions.

The score is a fixed measurable function of an execution's output. Independent uniform tie-breaking is allowed. The observer receives the winning execution. H3 additionally releases \(K\).

For probability laws \(P,Q\), write

\[
H_c(P,Q)=\sup_E\{P(E)-cQ(E)\},\qquad c\geq1.
\]

The worst-case profile takes the supremum over ordered neighboring pairs. It therefore covers both directions.

### The repetition law

Put

\[
h=1-\gamma,\qquad d=1+\eta,
\qquad 0<\gamma<1,\qquad \eta>-1.
\]

The probability generating function of the truncated negative binomial distribution is

\[
\phi(x)=
\begin{cases}
\displaystyle
\frac{(1-hx)^{-\eta}-1}{\gamma^{-\eta}-1},
&\eta\ne0,\\[6pt]
\displaystyle
\frac{\log(1-hx)}{\log\gamma},
&\eta=0.
\end{cases}
\]

Consequently,

\[
\omega(1-z)=\phi'(1-z)=\kappa(\gamma+hz)^{-d},
\]

where

\[
\kappa=
\begin{cases}
\displaystyle\frac{\eta h}{\gamma^{-\eta}-1},&\eta\ne0,\\[5pt]
\displaystyle\frac{h}{\log(1/\gamma)},&\eta=0.
\end{cases}
\]

In particular,

\[
m=\mathbb E[K]=\kappa\gamma^{-d}.
\]

I checked these formulas against Definition 1 and the proof of Theorem 2 in [Papernot and Steinke v2](https://arxiv.org/html/2110.03620v2).

The geometric case is \(\eta=1\). Then

\[
\phi(x)=\frac{\gamma x}{1-hx},
\qquad m=\frac1\gamma.
\]

### The selection identity

Suppose an outcome has probability \(w\). Let \(z\) be the probability of a strictly better outcome.

Its probability of winning is

\[
\phi(1-z)-\phi(1-z-w)
=
w\int_0^1\omega(1-z-tw)\,dt.
\tag{1}
\]

This follows by conditioning on \(K=k\). The winning probability is the difference between the probabilities that all \(k\) outputs are at most the given outcome and that all are strictly worse.

For geometric \(K\), equation (1) becomes

\[
\boxed{
\frac{\gamma w}
 {(\gamma+hz)(\gamma+h(z+w))}.
}
\tag{2}
\]

This precise two-denominator identity already occurs in the proof of Theorem 3.2 of [Liu and Talwar](https://arxiv.org/html/1811.07971v1), November 2018, STOC 2019.

For arbitrary output laws, attach an independent uniform variable to each output. Order by score and then by that variable. The refined order has no ties.

If \(z(y)\) is the mass above the refined outcome \(y\), the selected measure is

\[
dP_{\mathrm{sel}}(y)=\omega(1-z(y))\,dP(y).
\tag{3}
\]

Indeed, conditional on one of \(k\) observations being \(y\), all other observations must rank below it. Sum over the \(k\) possible winning positions. Then average over \(K\).

Forgetting the auxiliary variable is post-processing.

This also gives a direct justification of the extensions from finite ordered outputs used below.

## 2. H1. Exact patient-level pure DP

### 2.1 Complete statement

Let \(n\geq1\), \(\varepsilon_0>0\), and

\[
A=e^{\varepsilon_0},\qquad q=\frac1{1+A}.
\]

Suppose the base laws \(P_0,\ldots,P_n\) satisfy

\[
P_i(E)\leq A P_{i+1}(E),
\qquad
P_{i+1}(E)\leq A P_i(E)
\]

for every measurable event \(E\) and \(0\leq i<n\).

Let \(S_i\) be the corresponding selected laws for the truncated negative binomial repetition rule.

Define

\[
u_j=qA^{-j},
\qquad
v_j=1-qA^{-(n-1-j)}
\qquad (0\leq j<n),
\]

and

\[
R_n=\max_{0\leq j<n}
\frac{\gamma+hv_j}{\gamma+hu_j}.
\]

Then

\[
\boxed{
S_0(E)\leq A^nR_n^d S_n(E)
}
\tag{4}
\]

for every measurable event. The reverse inequality holds with the same multiplier.

The smallest universal pure DP parameter is

\[
\boxed{
T_n=n\varepsilon_0+(1+\eta)\log R_n.
}
\tag{5}
\]

This holds for any protected unit that admits a chain of \(n\) record changes. The unit may be a patient, a clinician or an institution.

The sharpness assertion is over all eligible base mechanisms and datasets. A particular training algorithm can have a substantially smaller parameter.

### 2.2 Complete upper-bound proof

Define

\[
g(x)=\min\{Ax,\ 1-A^{-1}(1-x)\}.
\]

For an event with probabilities \(x\) and \(y\) on consecutive datasets, the forward DP inequality gives \(y\leq Ax\).

The reverse DP inequality for the complement gives

\[
1-x\leq A(1-y).
\]

Therefore \(y\leq g(x)\).

The function \(g\) is increasing. Induction gives

\[
P_n(E)\leq g^{\circ n}(P_0(E)).
\tag{6}
\]

This is precisely the group operation in [Dong, Roth and Su, Theorem 2.14](https://arxiv.org/html/1905.02383v3). Their Appendix A, Lemma A.5, proves the corresponding composition of trade-off functions.

For pure DP, \(g=1-f_{\varepsilon_0,0}\).

Also,

\[
P_0\leq A^nP_n
\]

as measures.

Apply equation (3). Let \(x\) and \(y\) be the masses above a refined outcome under \(P_0\) and \(P_n\).

We have \(y\leq g^{\circ n}(x)\). Hence

\[
\frac{dS_0}{dS_n}
\leq
A^n
\left(
\frac{\gamma+h g^{\circ n}(x)}
     {\gamma+hx}
\right)^d.
\tag{7}
\]

It remains to maximize the scalar quotient.

#### The breakpoints

The two branches of \(g\) meet at \(q\).

For \(x\leq q\), the map multiplies \(x\) by \(A\). For \(x\geq q\), it divides \(1-x\) by \(A\).

The orbit is nondecreasing. It can switch from the first branch to the second branch at most once.

The preimages of \(q\) that matter during \(n\) iterations are exactly

\[
q,\ q/A,\ldots,q/A^{n-1}.
\]

At \(x=u_j\), the first \(j\) iterations reach \(q\).

The next iteration reaches \(1-q\). The remaining \(n-1-j\) iterations divide the complementary mass by \(A\).

It follows that

\[
g^{\circ n}(u_j)=v_j.
\tag{8}
\]

On every interval between consecutive breakpoints, including the two exterior intervals, \(g^{\circ n}\) is affine.

A quotient

\[
\frac{\alpha+\beta x}{\gamma+hx}
\]

has derivative of constant sign wherever its denominator is positive. Its maximum on a closed interval occurs at an endpoint.

The two exterior endpoints \(0\) and \(1\) give quotient one. Every \(u_j\) gives a quotient greater than one.

The maximum in equation (7) is therefore \(R_n\).

Interchanging the endpoint datasets proves the reverse direction.

This proves equation (4).

### 2.3 Complete finite sharpness proof

Fix a maximizing index \(j\).

Choose any \(0<b\leq q\). Define

\[
t_0=u_j,\qquad t_{i+1}=g(t_i),
\qquad b_i=bA^{-i}.
\]

Use three outcomes in descending score order.

| Outcome | Probability on dataset \(i\) |
|---|---:|
| Highest | \(t_i\) |
| Middle | \(b_i\) |
| Lowest | \(1-t_i-b_i\) |

I verify every record-level constraint.

The highest mass is nondecreasing and satisfies

\[
t_i\leq t_{i+1}\leq At_i.
\]

The middle mass satisfies \(b_i=Ab_{i+1}\).

Write \(\ell_i=1-t_i-b_i\).

The second branch bound on \(g\) gives

\[
\ell_{i+1}
=1-g(t_i)-b_i/A
\geq
\frac{1-t_i-b_i}{A}
=\ell_i/A.
\tag{9}
\]

In particular, all masses are nonnegative.

When \(t_i\geq q\), equality holds in equation (9).

When \(t_i\leq q\),

\[
A\ell_i-\ell_{i+1}
=A-1-(A-A^{-1})b_i.
\]

This is nonnegative because

\[
b_i\leq q\leq\frac{A}{A+1}
=\frac{A-1}{A-A^{-1}}.
\]

Thus \(\ell_{i+1}\leq A\ell_i\) in both cases.

All three singleton inequalities hold in both directions. Summation proves record-level pure DP.

The mechanism can be defined globally. Take a count of records satisfying a fixed property, clipped to \(\{0,\ldots,n\}\). Use the corresponding row of the construction. A record change moves the count by at most one.

By equation (1), the selected middle-outcome ratio is

\[
\frac{\phi(1-u_j)-\phi(1-u_j-b)}
{\phi(1-v_j)-\phi(1-v_j-bA^{-n})}.
\]

As \(b\downarrow0\), this converges to

\[
A^n\frac{\omega(1-u_j)}{\omega(1-v_j)}
=A^nR_n^d.
\]

Consequently every smaller multiplier fails for a finite three-outcome mechanism.

This proves sharpness without assuming that an arbitrary endpoint pair extends to a DP chain.

### 2.4 Attainment by a single mechanism

The note's nonattainment conjecture is false.

There is a countable-output mechanism with exact pure DP parameter \(T_n\).

Use the same three components as above, with \(b=q\). Split the middle component into countably many distinct outcomes \(M_1,M_2,\ldots\).

Give \(M_k\) mass

\[
P_i(M_k)=qA^{-i}2^{-k}.
\]

Rank the highest component above every \(M_k\). Rank \(M_{k+1}\) above \(M_k\). Rank the lowest component below every \(M_k\).

This is an ordinary real-valued score order. For example, assign scores \(2\), \(1-2^{-k}\), and \(0\).

The split uses a common conditional law on every dataset. It preserves record-level DP.

Under \(P_i\), the mass above \(M_k\) is

\[
t_i+qA^{-i}2^{-k}.
\]

The mass of \(M_k\) tends to zero, and its base ratio is exactly \(A^n\).

Equation (1) gives

\[
\lim_{k\to\infty}
\frac{S_0(M_k)}{S_n(M_k)}
=A^nR_n^d.
\]

Thus this one mechanism has exact privacy parameter \(T_n\).

There is also a familiar implementation using integer noise.

#### A discrete Laplace construction

On count \(i\), release

\[
X=i+N,\qquad
\Pr(N=k)=\frac{A-1}{A+1}A^{-|k|}.
\]

Choose the maximizing \(j\).

Use the following score order.

1. All \(X\geq j+1\) receive the highest score.
2. All \(X\leq0\) receive intermediate scores. Smaller integers receive higher scores.
3. All \(1\leq X\leq j\) receive the lowest score.

The high component has probability

\[
\Pr_i(X\geq j+1)=
\begin{cases}
qA^{i-j},&i\leq j,\\
1-qA^{j+1-i},&i\geq j+1.
\end{cases}
\]

These are exactly \(t_i\).

Every integer \(X\leq0\) has endpoint likelihood ratio \(A^n\).

As \(X\to-\infty\), the additional mass ranked above \(X\) within the intermediate component tends to zero. Equation (1) gives the desired limiting ratio.

The discrete Laplace law is already present in `DPLean/Lattice/Criterion.lean` as `dlapMass`.

The related noisy-count construction appears in [Che et al., Lemma 4.4 and Appendix B.5](https://arxiv.org/html/2608.27782). Their objective is total variation across a group.

### 2.5 What is attained

There are three distinct claims.

| Attainment question | Answer |
|---|---|
| Can one fixed pair of finite output laws have exact pure parameter \(T_n\)? | No |
| Is \(T_n\) the least upper bound over finite output laws? | Yes |
| Can one fixed countable-output mechanism have exact pure parameter \(T_n\)? | Yes |

There is a stronger fact. No positive-probability event realizes the full ratio \(A^nR_n^d\).

Here is a proof.

Use the tie-refined order. Under \(P_0\), the mass-above rank \(x\) is uniform on \([0,1]\).

Equality in equation (7) requires both

\[
\frac{dP_0}{dP_n}=A^n
\]

and

\[
\frac{\gamma+hy}{\gamma+hx}=R_n.
\]

For \(x>q\), the orbit of \(g\) stays on the complementary branch. The quotient is strictly decreasing there. Such ranks cannot maximize it.

The single rank \(q\) has zero probability.

For \(x<q\), equality requires \(P_n\) to achieve \(g^{\circ n}(x)\). Strict monotonicity of \(g\) then requires the first step to achieve \(P_1=A P_0\) on the upper-rank prefix of mass \(x\).

Since \(P_1\leq AP_0\) as measures, equality of total prefix masses implies equality of the measures on that prefix.

Every outcome strictly above that rank therefore has first-step likelihood ratio \(1/A\) in the direction from \(P_0\) to \(P_1\).

Its endpoint likelihood ratio is at most \(A^{n-2}\).

Take an increasing sequence of maximizing ranks approaching the supremum of the maximizing ranks below \(q\). Their prefixes cover that set up to a null set.

The two equality requirements are incompatible almost everywhere.

Integrating gives strict inequality for every event of positive probability.

A finite-output pair has a largest singleton ratio. Hence its pure parameter is strictly smaller. An infinite-output pair can have the required essential supremum.

### 2.6 The two orders of calculation

For one step, put

\[
T(x)=x+d\log\frac{e^x+\gamma}{1+\gamma e^x}.
\]

Then

\[
T_n\leq T(n\varepsilon_0)\leq nT(\varepsilon_0).
\]

Both comparisons are strict for \(n\geq2\) under the stated nondegenerate hypotheses.

For the first comparison, endpoint group privacy alone gives the scalar envelope

\[
G(x)=\min\{A^nx,\ 1-A^{-n}(1-x)\}.
\]

We have \(g^{\circ n}\leq G\).

The ratio associated with \(G\) has a unique maximum at

\[
x_*=\frac1{1+A^n}.
\]

At this point the two endpoint inequalities would both need equality.

The first requires all \(n\) steps to multiply the event probability by \(A\). The second requires all \(n\) steps to divide the complementary probability by \(A\).

Both equalities in one step require its starting probability to equal \(q\). They cannot hold at consecutive steps because the next probability is \(1-q>q\).

Thus \(g^{\circ n}(x_*)<G(x_*)\).

Continuity and compactness give strict inequality of the maxima.

For the second comparison, define

\[
L(x)=\log\frac{e^x+\gamma}{1+\gamma e^x}.
\]

Then

\[
L'(x)=
\frac{1-\gamma^2}
{1+\gamma^2+2\gamma\cosh x}.
\]

This is strictly decreasing for \(x>0\), and \(L(0)=0\).

Therefore \(L(nx)<nL(x)\) for \(x>0\) and \(n\geq2\).

Finally,

\[
R_n<\frac1\gamma,
\]

because every numerator is at most one and every denominator is at least \(\gamma\), with strictness at the relevant breakpoints.

Hence

\[
\boxed{
T_n<n\varepsilon_0+(1+\eta)\log(1/\gamma).
}
\]

The additive constant is optimal uniformly in \(n\). Choose \(j=\lfloor(n-1)/2\rfloor\). Then \(u_j\to0\) and \(v_j\to1\).

It follows that

\[
\lim_{n\to\infty}(T_n-n\varepsilon_0)
=(1+\eta)\log(1/\gamma).
\]

### 2.7 Numerical reproduction

All entries below use geometric \(K\).

| \(\gamma\) | \(\varepsilon_0\) | \(n\) | Maximizing \(j\) | \(nT(\varepsilon_0)\) | \(T(n\varepsilon_0)\) | Exact \(T_n\) |
|---:|---:|---:|---:|---:|---:|---:|
| 0.1 | 0.5 | 5 | 4 | 6.562735 | 5.922913 | 5.518117 |
| 0.1 | 0.5 | 10 | 7 | 13.125470 | 9.476104 | 9.142752 |
| 0.01 | 0.5 | 10 | 8 | 14.793884 | 13.180288 | **12.653137** |
| 0.01 | 1 | 5 | 4 | 14.768521 | 13.180288 | 12.796756 |
| 0.01 | 1 | 10 | 7 | 29.537042 | 19.201282 | 19.088965 |
| 0.01 | 1 | 20 | 12 | 59.074085 | 29.210340 | 29.209528 |
| 0.01 | 0.1 | 5 | 4 | 1.480166 | 1.479388 | 1.475656 |

I also checked 1,512 exact rational three-outcome chains. They covered \(1\leq n\leq7\), every breakpoint, \(A\in\{2,3,5\}\), two values of \(\gamma\), and \(\eta\in\{1,2,3\}\).

Every adjacent pair satisfied both DP inequalities. Every tested middle probability gave a strict lower bound. The ratios increased toward the claimed limit.

The independent discrete Laplace atom tests also passed.

### 2.8 Prior art

The upper bound follows easily from two published theorems.

1. Apply [Dong et al., Theorem 2.14](https://arxiv.org/html/1905.02383v3) to obtain \(1-g^{\circ n}\).
2. Substitute this trade-off function into [Xiang et al., Theorem 3](https://arxiv.org/html/2402.13087v2).
3. Set the target delta to zero. The converted base parameter is \(n\varepsilon_0\), since the right derivative of \(g^{\circ n}\) at zero is \(A^n\).
4. Substitute the generating-function derivative and maximize the affine quotients.

The recent [Che et al. paper](https://arxiv.org/html/2608.27782), dated 27 August 2026, makes the prior-art connection closer. Its Appendix B.5 explicitly analyzes the two branches, the orbit, and the slopes \(A^{2j-n}\).

The geometric count mechanism in that paper also supplies the raw material for the sharpness example.

[Papernot and Steinke, Appendix D.3](https://arxiv.org/html/2110.03620v2) already isolate a small middle outcome in a three-output construction.

I found no source giving the exact patient-level tuning formula, the simultaneous chain construction for the selected middle outcome, or the attainment distinction above.

The utility of H1 comes from the exact scalar result and its realizability. The upper-bound technique has close published precedents.

## 3. H2. Exact approximate DP profile

### 3.1 Complete statement

Let

\[
\varepsilon>0,\quad 0\leq\delta<1,\quad
\varepsilon'\geq0.
\]

Use the same truncated negative binomial law.

Define

\[
A=e^\varepsilon,\qquad
p=\frac{A}{1+A},\qquad
q=\frac1{1+A},\qquad
c=e^{\varepsilon'}.
\]

Put

\[
G=\gamma+h\delta,\qquad L=h(1-\delta),
\]

\[
u_Z=G+Lq,\qquad v_Z=G+Lp,\qquad
\rho=\frac{v_Z}{u_Z}.
\]

Define

\[
r=c^{1/(d+1)},\qquad
s=(c/A)^{1/d}.
\]

For \(\gamma\leq x\leq y\leq1\), write

\[
W(x,y)=\frac{\kappa}{h}
\int_x^y t^{-d}\,dt.
\]

In elementary form,

\[
W(x,y)=
\begin{cases}
\displaystyle
\frac{\kappa}{h\eta}
(x^{-\eta}-y^{-\eta}),&\eta\ne0,\\[5pt]
\displaystyle
\frac{\kappa}{h}\log(y/x),&\eta=0.
\end{cases}
\]

Let

\[
D=W(\gamma,G)=1-\phi(1-\delta).
\]

Define

\[
a_1=
\begin{cases}
1,&s\leq1,\\[3pt]
\displaystyle
\min\left\{1,\frac{v_Z-su_Z}{L(sp-q)}\right\},&s>1.
\end{cases}
\]

For \(a\in[0,1]\), let \(R(a)=0\) when \(a_1\leq a\). Otherwise let

\[
\begin{aligned}
R(a)={}&W(u_Z+Lpa,u_Z+Lpa_1)\\
&-cW(v_Z+Lqa,v_Z+Lqa_1).
\end{aligned}
\]

The exact worst-case profile is as follows.

**Flat regime.** If \(s\geq\rho\),

\[
\boxed{\delta^*(\varepsilon')=D.}
\]

**Block regime.** If \(r\geq\rho\) and \(s<\rho\),

\[
\boxed{\delta^*(\varepsilon')=D+R(0).}
\]

**Ray regime.** If \(r<\rho\), put

\[
b_0=\frac{G(r-1)}{L(p-rq)},
\qquad
k=\frac{rp-q}{p-rq},
\]

\[
a_0=\frac{1-b_0}{k},
\qquad
u_0=G+Lqb_0,
\]

\[
u_1=u_0+L(pa_0+q(1-b_0)).
\]

Then

\[
\boxed{
\begin{aligned}
\delta^*(\varepsilon')={}&D+R(a_0)\\
&+\kappa(1-\delta)(p-rq)
\frac{a_0}{u_1-u_0}
\int_{u_0}^{u_1}t^{-d}\,dt.
\end{aligned}
}
\tag{10}
\]

These are the formulas in the research note.

At \(\varepsilon=0\), the answer is \(D\) for every \(\varepsilon'\geq0\).

At \(\delta=1\), the answer is one.

### 3.2 The leaky randomized response reduction

Consider the following pair of laws.

| Symbol | \(P\) | \(Q\) |
|---|---:|---:|
| \(L_P\) | \(\delta\) | \(0\) |
| \(M\) | \((1-\delta)p\) | \((1-\delta)q\) |
| \(Z\) | \((1-\delta)q\) | \((1-\delta)p\) |
| \(L_Q\) | \(0\) | \(\delta\) |

I checked this exact experiment in [Kairouz, Oh and Viswanath, Section 6.1](https://arxiv.org/html/1311.0776). Their Theorem 2.5 gives the converse data-processing result used in the reduction.

[Murtagh and Vadhan, Definition 3.1 and Lemma 3.2](https://arxiv.org/html/1507.03113) state the exact simulation claim for every ordered neighboring pair.

Here is a direct proof suitable for formalization.

Let \(P,Q\) now denote arbitrary \((\varepsilon,\delta)\)-DP laws. Use densities with respect to \(P+Q\).

Define subprobability measures

\[
U=\min(P,AQ),\qquad V=\min(Q,AP),
\]

where the minima are pointwise density minima.

The two hockey-stick inequalities give

\[
U(\Omega)\geq1-\delta,\qquad V(\Omega)\geq1-\delta.
\]

Pointwise inspection gives

\[
U/A\leq V\leq AU.
\]

Suppose \(U(\Omega)\geq V(\Omega)\).

Replace \(U\) by a convex combination of \(U\) and \(V/A\) whose total mass equals \(V(\Omega)\).

Such a combination exists because

\[
V(\Omega)/A\leq V(\Omega)\leq U(\Omega).
\]

It preserves both likelihood-ratio inequalities and remains bounded above by the original \(U\).

The other ordering of the masses is symmetric.

Scale both measures by the same factor until they have total mass \(1-\delta\).

Call the resulting measures \(U_0,V_0\). They satisfy

\[
U_0\leq P,\quad V_0\leq Q,\quad
U_0/A\leq V_0\leq AU_0.
\]

For \(A>1\), define

\[
\mu_M=\frac{pU_0-qV_0}{(1-\delta)(p^2-q^2)},
\qquad
\mu_Z=\frac{pV_0-qU_0}{(1-\delta)(p^2-q^2)}.
\]

Both are nonnegative probability measures.

The identities

\[
U_0=(1-\delta)(p\mu_M+q\mu_Z),
\]

\[
V_0=(1-\delta)(q\mu_M+p\mu_Z)
\]

follow by substitution.

For positive \(\delta\), use the residual probability measures

\[
\mu_{L_P}=(P-U_0)/\delta,\qquad
\mu_{L_Q}=(Q-V_0)/\delta.
\]

Zero-probability symbols may have any fixed conditional law.

This is a common stochastic post-processing of the four-symbol experiment.

For \(A=1\), use the common mass \(\min(P,Q)\), reduced to mass \(1-\delta\).

Perform the simulation independently on each run.

Attach the original symbol to the simulated output. Select using the original score. Forgetting the symbol recovers the original selected law.

Data processing bounds the original divergence by the augmented divergence.

This establishes the reduction, including arbitrary random scoring that can be generated from the run's output.

### 3.3 Moving the leak symbols to the top

Let \(B\) be the indicator that at least one run is a leak symbol.

Its probability is

\[
\Pr(B=1)=D
\]

on both datasets.

On \(B=1\), the divergence contribution is at most \(D\).

On \(B=0\), the conditional experiment is unchanged if the leak symbols are moved above all other symbols.

Putting both leak symbols first realizes the full contribution \(D\). The event accepts \(L_P\) and rejects \(L_Q\).

The order of the two leak symbols among themselves is immaterial.

This proves the rearrangement step without any local swap argument.

There is an additional useful identity.

Conditional on \(B=0\), the generating function of \(K\) is

\[
\frac{\phi((1-\delta)x)}{\phi(1-\delta)}.
\]

Substitution into the generating function shows that this is the truncated negative binomial law with shape \(\eta\) and parameter \(G\).

The remaining base experiment is ordinary pure randomized response.

Consequently,

\[
\boxed{
\delta^*_{\eta,\gamma;\varepsilon,\delta}(\varepsilon')
=
D+(1-D)
\delta^*_{\eta,G;\varepsilon,0}(\varepsilon').
}
\tag{11}
\]

This identity is exact. It also yields a short proof of H4.

### 3.4 The missing term in the path argument

The path argument in the note needs one additional term.

Let \(a\) denote the share of \(M\) consumed in descending score order. Let \(b\) denote the share of \(Z\).

Put

\[
U=G+L(pa+qb),\qquad
V=G+L(qa+pb).
\]

Define the signed cumulative selected mass

\[
F(a,b)=W(G,U)-cW(G,V).
\]

Then

\[
F_a=\kappa(1-\delta)
\left(pU^{-d}-cqV^{-d}\right),
\tag{12}
\]

\[
F_b=\kappa(1-\delta)
\left(qU^{-d}-cpV^{-d}\right).
\tag{13}
\]

Both derivatives can contribute positive mass to the hockey-stick objective.

For example, take geometric \(K\), \(\gamma=1/100\), \(A=3\), \(c=1\), and

\[
P=(1/8,1/8,3/4),\qquad Q=(3/8,3/8,1/4).
\]

Use the displayed descending order.

The first two outcomes favor \(Q\) before selection. The second outcome contributes the following positive amount after selection.

\[
S_P(2)-S_Q(2)
=\frac{4699360}{202356581}>0.
\]

I verified this with exact rational arithmetic.

Thus the objective for an arbitrary refined score order is

\[
D+\int_{\mathcal P}(F_a)_+\,da+(F_b)_+\,db.
\tag{14}
\]

Here \(\mathcal P\) is a nondecreasing path from \((0,0)\) to \((1,1)\).

The next argument bounds the full expression.

### 3.5 Complete proof of the optimal path

For finite score groups, refine each group by an independent uniform variable. Within a group, \(a\) and \(b\) vary linearly.

For general conditional score laws, use the descending uniform rank under the equally weighted mixture of the two conditional laws. This makes \(a\) and \(b\) nondecreasing Lipschitz functions of rank. Their derivatives exist almost everywhere.

The same calculation applies to both settings.

Write

\[
w(a,b)=V/U.
\]

The function \(w\) is strictly increasing in \(b\) and strictly decreasing in \(a\). Its maximum on the square is \(\rho\).

The signs of the two derivatives are characterized by

\[
F_a>0\iff w>s,
\]

\[
F_b>0\iff w>t,
\qquad
t=(cA)^{1/d}.
\]

The mixed derivative is

\[
F_{ab}
=
d\kappa(1-\delta)Lpq
\left(cV^{-d-1}-U^{-d-1}\right).
\]

Consequently,

\[
F_{ab}\geq0\iff w\leq r.
\tag{15}
\]

We have \(t>r\).

For each fixed \(a\), define

\[
M(a)=\max_{0\leq b\leq1}(F_a(a,b))_+.
\]

The main inequality is

\[
\int_{\mathcal P}(F_a)_+\,da+(F_b)_+\,db
\leq\int_0^1M(a)\,da.
\tag{16}
\]

#### A potential for the positive \(Z\) contributions

For each \(a\), let \(B(a)\) be the first \(b\in[0,1]\) such that \(w(a,b)=t\). Set \(B(a)=1\) when the level is never reached.

Since \(w(a,0)\leq1<t\), the positive part of \(F_b\) occurs exactly above this boundary.

Define

\[
J(a,b)=\int_0^b(F_b(a,y))_+\,dy.
\]

Equivalently,

\[
J(a,b)=
\begin{cases}
0,&b\leq B(a),\\
F(a,b)-F(a,B(a)),&b>B(a).
\end{cases}
\]

Thus \(J_b=(F_b)_+\).

Where \(b>B(a)\), differentiation gives

\[
J_a=F_a(a,b)-F_a(a,B(a)),
\]

because \(F_b(a,B(a))=0\).

At the boundary the two formulas have matching first derivatives. The same formulas apply almost everywhere at clipped endpoints.

When \(b>B(a)\), we have \(w>t>s\). In particular \(F_a>0\).

It follows that

\[
(F_a)_+-J_a=F_a(a,B(a))\leq M(a).
\]

When \(b\leq B(a)\), we have \(J_a=0\), and the inequality follows from the definition of \(M\).

Therefore along every admissible path,

\[
(F_a)_+\,da+(F_b)_+\,db
\leq M(a)\,da+dJ.
\]

The potential vanishes at both endpoints.

At \((0,0)\) this is immediate. For \(a=1\), every \(b\leq1\) has \(w(1,b)\leq1<t\).

Integrating proves equation (16).

This closes the gap in Step 3 of the note.

#### Maximizing the remaining derivative

By equation (15), \(F_a(a,b)\) increases with \(b\) until \(w=r\), then decreases.

If \(r\geq\rho\), a maximum is attained at \(b=1\) for every \(a\).

If \(r<\rho\), solving \(V=rU\) gives

\[
b=b_0+ka,
\]

with the \(b_0,k\) in Section 3.1.

In this case \(r<\rho<A\). Therefore \(p-rq>0\), \(k>0\), and \(0\leq b_0<1\).

The maximizing path is

\[
b^*(a)=\min\{1,b_0+ka\}.
\tag{17}
\]

It is nondecreasing. It reaches one at \(a_0\).

On the initial vertical segment, \(w\leq r<t\).

On the sloped segment, \(w=r<t\).

On the final horizontal segment, \(w\) decreases.

Thus \(F_b\leq0\) along the maximizing path. Every horizontal contribution is exactly \(M(a)\).

The inequality in equation (16) is attained.

### 3.6 Evaluating the three regimes

If \(s\geq\rho\), neither derivative can be positive. Only the leak contribution remains.

This gives the flat regime. Its starting point is exactly

\[
\boxed{
\varepsilon_{\mathrm{flat}}
=
\varepsilon+(1+\eta)\log\rho.
}
\tag{18}
\]

If \(r\geq\rho\) and \(s<\rho\), consume all \(Z\) first. The remaining path has \(b=1\).

There,

\[
U=u_Z+Lpa,\qquad V=v_Z+Lqa.
\]

The ratio \(V/U\) decreases from \(\rho\) to one.

Solving \(V=sU\) gives \(a_1\). Integrating equation (12) from zero to \(a_1\) gives \(R(0)\).

If \(r<\rho\), the initial vertical segment contributes zero.

On the sloped segment,

\[
V=rU,\qquad c=r^{d+1}.
\]

Hence

\[
F_a=\kappa(1-\delta)(p-rq)U^{-d}.
\]

Also,

\[
U=u_0+\frac{u_1-u_0}{a_0}a.
\]

Integration gives the last term of equation (10).

The final horizontal segment contributes \(R(a_0)\).

The formulas agree at the regime boundaries.

For \(\varepsilon=0\), the two common components are identical. Conditional on no leak, every selected law agrees on both datasets. Equation (11) yields \(D\).

### 3.7 Attainment and the actual worst score order

For each fixed \(\varepsilon'\), the maximum is attained under the score and tie conventions of the note.

The ray-regime construction has the following descending score groups.

| Group | Share of \(M\) | Share of \(Z\) |
|---|---:|---:|
| Leak symbols | 0 | 0 |
| Initial \(Z\) | 0 | \(b_0\) |
| Mixed group | \(a_0\) | \(1-b_0\) |
| Remaining accepted \(M\) | \(a_1-a_0\) | 0 |
| Remaining rejected \(M\) | \(1-a_1\) | 0 |

The two kinds of output in the mixed group receive the same score. Break ties independently and uniformly. The released output retains its symbol.

The accepting event contains \(L_P\), the \(M\) part of the mixed group and the accepted final \(M\) group.

Within the mixed group, the two cumulative shares advance in the constant proportion \(k\). This implements equation (17) exactly.

A finite alphabet with random tie-breaking suffices.

A continuous implementation splits both types into uniform score distributions on the same intermediate interval. The winning execution retains the type. That implementation has zero probability of a score tie.

For a finite alphabet with distinct deterministic scores, the nondegenerate ray optimum is a least upper bound. Finer finite interleavings converge to it.

To see strictness, refine every common output into its \(M\) and \(Z\) origins. A strictly ordered finite alphabet can be further ordered within each original output block without changing the projected winner.

This gives a path with finitely many horizontal and vertical segments.

On the interior of the ray, \(F_a\) has a unique maximizing \(b=b_0+ka\). A nontrivial horizontal segment cannot coincide with this sloped line on a set of positive length.

Equation (16) is then strict. For paths entering the region \(F_b>0\), the potential argument bounds their effective horizontal value by the value at \(w=t>r\), which is also strictly below the ray maximum.

Finite staircase approximations converge by continuity of the two positive-part derivatives.

The block and flat regimes admit finite distinct-score constructions.

The optimizing order generally depends on \(\varepsilon'\), \(\eta\) and \(\gamma\). The result identifies the envelope of the privacy curves. It does not require a single mechanism to attain every point of the envelope simultaneously.

### 3.8 The three-block comparison

For

\[
\eta=1,\quad\gamma=0.01,\quad
\varepsilon=1,\quad\delta=0,\quad\varepsilon'=2,
\]

I obtained

\[
\boxed{\delta^*(2)=0.04048262243344546\ldots}.
\]

The zero in `curve.py` applies to its particular family of orders.

That family places a fraction of \(Z\) first, all \(M\) second, and the rest of \(Z\) last.

In that family, the ratio for the whole \(M\) block is

\[
A
\frac{\gamma+hpb}{\gamma+hqb}
\frac{\gamma+h(q+pb)}{\gamma+h(p+qb)}.
\]

The first fraction is at most \(A\). The second is at most one. Hence the ratio is at most \(A^2=c\).

Neither \(Z\) block can give a positive contribution at this \(c\).

The conclusion does not extend to every three-outcome mechanism.

Put all \(Z\) first, half of \(M\) second, and half of \(M\) last. The accepting event is the middle outcome. Its divergence contribution is

\[
\phi(p)-\phi(p/2)
-A^2\bigl(\phi(q)-\phi(q/2)\bigr)
=0.00511412145857\ldots>0.
\]

For an elementary sign check, the middle ratio exceeds \(A^2\) precisely when

\[
(A+\gamma)(A+(1+\gamma)/2)
>
A(1+\gamma A)(1+(1+\gamma)A/2).
\]

Substitution of \(\gamma=1/100\) and \(2.7<A<2.8\) verifies the strict inequality.

The interleaved order still gives a substantially larger value.

### 3.9 Comparison with Theorem 3 of arXiv 2402.13087

I checked Theorem 3, Algorithm 3, Algorithm 4 and Appendix B-C of [Xiang et al. v3](https://arxiv.org/html/2402.13087v3).

For an \((\varepsilon,\delta)\)-DP base law, their trade-off function gives

\[
y(x)=\min\{Ax+\delta,\ 1-A^{-1}(1-\delta-x),\ 1\}.
\]

The additional multiplicative factor before raising it to \(d\) is

\[
B=
\max\left\{
\frac{G}{\gamma},
\frac{G+Lp}{\gamma+Lq},
\frac1{\gamma+L}
\right\}.
\tag{19}
\]

These are the values at the three relevant breakpoints.

The theorem requires the base parameter converted at

\[
z=\delta'/m.
\]

If \(z<\delta\), that conversion fails for the unrestricted class.

For \(z\geq\delta\), Algorithm 3 gives the base multiplier

\[
A_z=\max\left\{1,\,
A-\frac{z-\delta}{(1-\delta)q}
\right\}.
\]

This follows by maximizing the slope from the intercept \(z\) to the piecewise affine upper envelope \(y(x)\).

The resulting bound is

\[
\boxed{
\varepsilon'_{\mathrm{Th3}}=\log A_z+d\log B.
}
\tag{20}
\]

The scout's `compare.py` uses \(A\) directly and estimates \(B\) on a grid.

I used equation (20), including the conversion required by Algorithm 3.

#### Independent numerical comparison

Here \(\gamma=0.01\) and the base \(\delta=10^{-7}\).

| \(\eta\) | Base \(\varepsilon\) | Target \(\delta'\) | Theorem 3 | Exact | Reduction |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.5 | \(10^{-4}\) | 1.479387 | 1.406257 | 4.9433% |
| 1 | 1 | \(10^{-5}\) | 2.953704 | 2.953607 | 0.0033% |
| 1 | 1 | \(10^{-4}\) | 2.953703 | 2.868247 | 2.8932% |
| 1 | 4 | \(10^{-4}\) | 11.129048 | 11.097319 | 0.2851% |
| 1 | 8 | \(10^{-4}\) | 17.144354 | 17.125054 | 0.1126% |
| 0 | 1 | \(10^{-4}\) | 1.976846 | 1.948886 | 1.4144% |
| 1 | 0.1 | \(10^{-4}\) | 0.296032 | 0.263732 | **10.9111%** |

The first six rows reproduce the note's comparison to its stated precision.

The last row uses its same geometric repetition law, base delta, and target delta.

#### Exact counterexample to a universal five percent limit

Take geometric \(K\) with \(\gamma=1/100\). Let

\[
A=\frac{10001}{10000},\qquad
\delta=0,\qquad
\delta'=\frac1{10000}.
\]

At \(\varepsilon'=0\), equation (10) gives

\[
\delta^*(0)=p-q=\frac1{20001}
<\frac1{10000}.
\]

Thus the exact required epsilon is zero.

In equation (19),

\[
B=\frac{A+\gamma}{1+\gamma A}>1.
\]

Theorem 3 has a strictly positive epsilon bound.

The relative reduction is 100 percent.

The five percent observation is valid for the displayed examples only.

#### The flat threshold

For \(\delta>0\), the exact threshold uses

\[
\rho=\frac{G+Lp}{G+Lq}.
\]

The second candidate in equation (19) has denominator \(\gamma+Lq\).

Since \(G>\gamma\), these expressions differ strictly.

Also, the exact limiting delta is

\[
D=1-\phi(1-\delta),
\]

whereas the conversion used by Theorem 3 charges \(m\delta\).

The numerical proximity at the scout's very small base delta has a simple explanation. Both differences are small in that parameter range.

### 3.10 Independent exact and numerical tests

I used an exact rational dynamic program over four independent counters.

The state records how many \(M\) blocks, \(Z\) blocks and leak symbols have already occurred.

Every transition computes the exact difference of the two selected prefix probabilities. It includes the positive contribution of either common symbol.

The two leak symbols may occur anywhere.

For

\[
A=8,\quad\gamma=1/8,\quad\delta=1/7,\quad\eta=1,
\]

I obtained the following results.

| \(c\) | Exact optimum | Best grid with 5 blocks per type | 10 blocks | 40 blocks |
|---:|---:|---:|---:|---:|
| 1 | \(19/21\) | 0.899977 | 0.903495 | 0.904681 |
| 8 | \(260/343\) | 0.756334 | 0.757636 | 0.757992 |
| 32 | \(326/539\) | 0.604824 | 0.604824 | 0.604824 |
| \(121/2\) | \(4/7\) | 0.571429 | 0.571429 | 0.571429 |
| 72 | \(4/7\) | 0.571429 | 0.571429 | 0.571429 |

The exact optimum column was independently evaluated using the winning probabilities of finite mixed score groups.

I also tested 50 numerical cases using a dynamic program that includes both common-symbol contributions.

The base parameters were \(\varepsilon=1\), \(\delta=0.013\). The score grid had 400 intervals per common symbol.

| Repetition distribution | Largest absolute difference from the proposed optimum |
|---|---:|
| TNB, \(\eta=-1/2\) | \(9.49\times10^{-7}\) |
| TNB, \(\eta=0\) | \(3.63\times10^{-6}\) |
| TNB, \(\eta=1\) | \(1.75\times10^{-5}\) |
| TNB, \(\eta=3\) | \(7.30\times10^{-5}\) |
| Poisson, mean 5 | \(2.15\times10^{-6}\) |

Every numerical grid result was below the corresponding closed form, allowing floating-point rounding.

### 3.11 Poisson extension

The Poisson remark in the note is also correct.

Let \(K\sim\operatorname{Poisson}(m)\), \(m>0\). Use a common failure output at \(K=0\).

Then

\[
\omega(1-z)=me^{-mz}.
\]

Put

\[
\tau=(1-\delta)(p-q).
\]

The same path calculation gives

\[
F_a=m(1-\delta)
\left(pe^{-mz}-cq e^{-mz'}\right),
\]

where

\[
z=\delta+(1-\delta)(pa+qb),
\]

\[
z'=\delta+(1-\delta)(qa+pb).
\]

Here \(z'-z=\tau(b-a)\).

The mixed derivative changes sign at

\[
b-a=\frac{\varepsilon'}{m\tau}.
\]

The favorable contribution is positive when

\[
b-a>\frac{\varepsilon'-\varepsilon}{m\tau}.
\]

The unfavorable contribution is positive when

\[
b-a>\frac{\varepsilon'+\varepsilon}{m\tau}.
\]

The potential proof of Section 3.5 applies with these three levels.

The flat and block boundaries are respectively

\[
\varepsilon'=\varepsilon+m\tau,
\qquad
\varepsilon'=m\tau.
\]

In the ray regime, put

\[
b_0=\frac{\varepsilon'}{m\tau},
\qquad a_0=1-b_0,
\]

\[
z_0=\delta+(1-\delta)qb_0,
\qquad z_1=z_0+(1-\delta)a_0.
\]

On the ray,

\[
ce^{-mz'}=e^{-mz}.
\]

The ray contribution is therefore

\[
(p-q)(e^{-mz_0}-e^{-mz_1}).
\]

For the final horizontal segment, set

\[
a_1=\min\left\{1,1-\frac{\varepsilon'-\varepsilon}{m\tau}\right\}.
\]

Integrate \(F_a\) from the beginning of the final segment to \(a_1\), using zero when the interval is empty.

The leak contribution is \(1-e^{-m\delta}\).

These are the expressions implemented in `poi_closed`.

### 3.12 Prior art

The closest sources establish the following components.

| Component | Source |
|---|---|
| Four-symbol extremal experiment | [Kairouz et al., Section 6.1](https://arxiv.org/html/1311.0776), 2015 |
| Common simulator for any neighboring pair | [Murtagh and Vadhan, Lemma 3.2](https://arxiv.org/html/1507.03113), 2016 |
| Three-outcome middle-event construction | [Papernot and Steinke, Appendix D.3](https://arxiv.org/html/2110.03620v2), 2022 |
| General selection divergence inequality | [Koskela et al., Theorem 4.1](https://arxiv.org/html/2402.06701v1), 2024 |
| Selection accountant from a trade-off function | [Xiang et al., Theorem 3](https://arxiv.org/html/2402.13087v2), June 2024 |
| Questions about the worst score function and dependence on the repetition law | [Xiang et al., Section VI-C](https://arxiv.org/html/2402.13087v3), August 2025 |

Theorem 2 of Xiang et al. concerns Rényi divergence. H2 optimizes the hockey-stick divergence. The mixed score construction should be interpreted with this distinction in mind.

[Cohen et al., Theorem 1](https://arxiv.org/html/2211.12063v2), February 2023, gives a related approximate DP guarantee for a private selection procedure with a shared random pass probability. Algorithm 1 produces beta-binomial repetition counts in its single-mechanism specialization.

I found no exact three-regime formula in these sources.

I found no published derivation of the potential in Section 3.5 or of the constant-ratio optimizing line.

The Gaussian base-law problem remains separate. The four-symbol reduction optimizes over the class specified by one approximate DP guarantee. A fixed Gaussian experiment has additional constraints.

## 4. H3. Releasing the number of runs

### 4.1 Complete pure DP statement

Let every run be pure \(\varepsilon\)-DP, with \(\varepsilon>0\).

Let \(K\) have any data-independent probability law on the nonnegative integers.

Release the pair consisting of \(K\) and the best of the \(K\) independent runs. Use a common failure output for \(K=0\).

Define

\[
k_{\max}=\sup\{k:\Pr(K=k)>0\}.
\]

The exact universal pure DP parameter is

\[
\boxed{k_{\max}\varepsilon.}
\]

An unbounded support gives infinite pure DP cost.

This holds even when the expected number of runs is finite.

### 4.2 Complete proof

Conditional on \(K=k\), ordinary composition gives \(k\varepsilon\)-DP.

For every joint event \(E\), let \(E_k\) be its section at count \(k\).

When \(k_{\max}<\infty\),

\[
\begin{aligned}
P(E)
&=\sum_k\Pr(K=k)P_k(E_k)\\
&\leq\sum_k\Pr(K=k)e^{k\varepsilon}Q_k(E_k)\\
&\leq e^{k_{\max}\varepsilon}Q(E).
\end{aligned}
\]

For sharpness, use binary randomized response.

Let the inferior outcome have probabilities

\[
p=\frac{e^\varepsilon}{1+e^\varepsilon},
\qquad q=\frac1{1+e^\varepsilon}
\]

on the two datasets.

The superior outcome has the complementary probabilities.

The inferior outcome wins exactly when every run returns it.

For the joint event consisting of count \(k\) and the inferior winner, the ratio is

\[
\frac{\Pr(K=k)p^k}{\Pr(K=k)q^k}
=e^{k\varepsilon}.
\]

This proves equality when the support is bounded.

For unbounded support, each proposed finite parameter fails at a sufficiently large count of positive probability.

The same binary mechanism works for every \(k\).

For \(\varepsilon=0\), the joint release has parameter zero.

### 4.3 Exact approximate DP calculation for the binary example

For this binary experiment,

\[
\boxed{
\Delta_{\mathrm{RR}}(\varepsilon')
=
\sum_{k\geq1}\Pr(K=k)
(p^k-e^{\varepsilon'}q^k)_+.
}
\tag{21}
\]

This is the exact symmetric privacy profile of this particular public-count mechanism.

For a fixed \(k\), the forward hockey-stick divergence is the displayed positive part.

In the reverse direction, the only potentially positive contribution is

\[
(1-q^k)-c(1-p^k).
\]

Its difference from the untruncated forward contribution satisfies

\[
p^k-cq^k-\bigl[(1-q^k)-c(1-p^k)\bigr]
=(c-1)(1-p^k-q^k)\geq0.
\]

Taking positive parts preserves the comparison.

The count slices are disjoint. Their optimal events can therefore be combined into one event. This proves equation (21).

For geometric \(K\), put

\[
\ell=\left\lfloor\frac{\varepsilon'}{\varepsilon}\right\rfloor+1.
\]

Only \(k\geq\ell\) contribute.

Summing the geometric series gives

\[
\boxed{
\Delta_{\mathrm{RR}}(\varepsilon')
=
\gamma h^{\ell-1}
\left(
\frac{p^\ell}{1-hp}
-e^{\varepsilon'}\frac{q^\ell}{1-hq}
\right).
}
\tag{22}
\]

No truncation of the infinite sum is needed.

### 4.4 Numerical reproduction

| \(\gamma\) | Base \(\varepsilon\) | Exact binary-example delta at \(3\varepsilon\) | Required epsilon at \(10^{-5}\) |
|---:|---:|---:|---:|
| 0.01 | 0.5 | 0.0023848309 | 7.21014460 |
| 0.01 | 1 | 0.0086429468 | **23.95247813** |
| 0.1 | 1 | 0.0507700859 | 23.55555154 |

At \(\varepsilon'=23.9\), for the middle row,

\[
\Delta_{\mathrm{RR}}(23.9)
=0.0000102863578221\ldots.
\]

The exact threshold is greater than 23.9.

The hidden-count pure DP upper bound from Corollary 3 is \(3\). H1 gives the sharper hidden-count pure parameter

\[
1+2\log\frac{e+0.01}{1+0.01e}
=2.953704\ldots.
\]

### 4.5 An elementary rational certificate for 23.9

This proof avoids numerical root finding and high-precision exponential evaluations.

Take \(\varepsilon=1\), \(\gamma=1/100\), and \(h=99/100\).

Use the joint event

\[
E=\{K\geq24,\ \text{inferior outcome wins}\}.
\]

Equation (22) gives

\[
P(E)-e^{23.9}Q(E)
=
\frac{h^{23}p^{24}}{100}
\left(
\frac1{1-hp}
-\frac{e^{-1/10}}{1-hq}
\right).
\tag{23}
\]

The exponential series gives

\[
e>\sum_{i=0}^{6}\frac1{i!}
=\frac{1957}{720}
>\frac{731}{269}.
\]

Hence

\[
p>\frac{731}{1000},
\qquad
q<\frac{269}{1000}.
\]

Also,

\[
e^{1/10}>1+\frac1{10}=\frac{11}{10},
\]

so

\[
e^{-1/10}<\frac{10}{11}.
\]

The right-hand side of equation (23) is strictly greater than

\[
\begin{aligned}
&\frac1{100}
\left(\frac{99}{100}\right)^{23}
\left(\frac{731}{1000}\right)^{24}\\
&\quad\cdot
\left[
\frac1{1-\frac{99}{100}\frac{731}{1000}}
-
\frac{10/11}{1-\frac{99}{100}\frac{269}{1000}}
\right].
\end{aligned}
\]

This rational number is greater than \(1/100000\).

My exact arithmetic test gives approximately

\[
0.000010237969219190527.
\]

All remaining inequalities are rational. They can be discharged by `norm_num`.

Thus the joint mechanism violates

\[
(239/10,1/100000)\text{-DP}.
\]

### 4.6 Scope of the numerical claim

The \(23.9\) claim uses the geometric law.

The mean alone does not imply this lower bound.

For example, let \(K=1\) with probability \(1-10^{-6}\). With the remaining probability, use

\[
K=98999999+J,
\qquad J\sim\operatorname{Geom}(1/2).
\]

Then

\[
\mathbb E[K]
=(1-10^{-6})+10^{-6}(98999999+2)=100.
\]

The support is unbounded.

For a pure \(1\)-DP base mechanism, the public-count release is nevertheless \((1,10^{-6})\)-DP. The entire rare branch can be charged to delta.

The general pure DP result still applies.

The binary randomized response example establishes a lower bound for the class of base mechanisms. I have not established that it maximizes the approximate DP profile of public-count selection.

The calculation also gives no lower bound of 23.9 for a specified Gaussian training algorithm.

### 4.7 Prior art

The fixed-count statement and its binary construction are explicit in [Papernot and Steinke, Proposition 17](https://arxiv.org/html/2110.03620v2).

The public-count theorem follows by intersecting the fixed-count witness with \(\{K=k\}\). The probability of that count cancels from the likelihood ratio.

The qualitative warning is already published.

I checked [DP-Hype v1](https://arxiv.org/html/2510.04902v1), [v2](https://arxiv.org/html/2510.04902v2), and [v3](https://arxiv.org/html/2510.04902v3).

Versions 1 and 2 discuss the restriction to observing the final result. Version 3, dated 15 June 2026, explicitly discusses the adversary learning when selection stopped. Section II-A identifies this as an obstacle to applying the random-stopping approaches of Liu and Talwar and Papernot and Steinke in a federated setting.

I found no statement of the exact numerical example in that source.

For private training across institutions, this distinction is operationally important. A server or participating hospital can observe the number of training rounds even when the final released artifact contains only the selected model.

## 5. H4. Corollary 5.4 of arXiv 2402.06701

### 5.1 Exact source comparison

I checked [Privacy Profiles for Private Selection v1](https://arxiv.org/html/2402.06701v1), dated 9 February 2024.

Section 2 allows addition, removal or replacement of one data element.

Section 4 defines the selected output. It includes the selected candidate identifier and the corresponding base output.

Theorem 5.2 gives the bound

\[
H_{e^E}(S_P,S_Q)
\leq m\delta(\widehat\varepsilon),
\]

where

\[
\widehat\varepsilon
=
E-d\log\left(
e^{\varepsilon_1}
+\frac{1-\gamma}{\gamma}\delta(\varepsilon_1)
\right).
\tag{24}
\]

Corollary 5.4 states the guarantee

\[
\left(
(\eta+2)\varepsilon+\frac{\delta}{\gamma},
m\delta
\right).
\tag{25}
\]

Appendix C.2 restates the result as Corollary C.3.

### 5.2 A step of the printed proof

The displayed inequalities give

\[
\widehat\varepsilon
\geq
E-d\left(\varepsilon_1+\frac{\delta}{\gamma}\right).
\]

Substitute the value

\[
E=(d+1)\varepsilon_1+\frac{\delta}{\gamma}.
\]

The resulting lower bound is

\[
\widehat\varepsilon
\geq
\varepsilon_1-(d-1)\frac{\delta}{\gamma}
=
\varepsilon_1-\eta\frac{\delta}{\gamma}.
\]

For \(\eta>0\), this lower bound can be smaller than \(\varepsilon_1\).

The factor \(1+\eta\) on the delta term is needed for this particular deduction.

There are also parameters for which the exact expression in Theorem 5.2 has \(\widehat\varepsilon<\varepsilon_1\) under the proposed substitution.

Take

\[
\eta=1,\quad
\gamma=\frac14,\quad
\delta=\frac1{100},\quad
e^{\varepsilon_1}=\frac65.
\]

Then

\[
\widehat\varepsilon-\varepsilon_1
=\frac1{25}-2\log\frac{41}{40}.
\]

Using \(e^x<1/(1-x)\) for \(0<x<1\),

\[
e^{1/25}<\frac{25}{24}
<
\left(\frac{41}{40}\right)^2.
\]

Hence

\[
\widehat\varepsilon<\varepsilon_1.
\]

I checked the rational inequality exactly.

This identifies a step of the printed proof. The statement of Corollary 5.4 is valid. The argument above concerns the deduction from Theorem 5.2.

### 5.3 Complete independent proof of the stronger statement

**Theorem.** Let \(\varepsilon\geq0\), \(0\leq\delta\leq1\), \(\eta>-1\), and \(0<\gamma<1\).

Suppose the complete base output satisfies \((\varepsilon,\delta)\)-DP.

Under the independent hidden-count selection rule, the selected output satisfies

\[
\boxed{
\left(
(\eta+2)\varepsilon,\,
1-\phi(1-\delta)
\right)\text{-DP}.
}
\tag{26}
\]

In particular, it satisfies

\[
\boxed{
((\eta+2)\varepsilon,m\delta)\text{-DP}.
}
\tag{27}
\]

**Proof.**

Fix an ordered neighboring pair.

Use the decomposition from Section 3.2. Each run has a leak flag of probability \(\delta\), and a conditional pure \(\varepsilon\)-DP experiment on the other branch.

The probability of at least one leak is

\[
D=1-\phi(1-\delta).
\]

Conditional on no leak, the repetition distribution is TNB with shape \(\eta\) and parameter

\[
G=\gamma+(1-\gamma)\delta.
\]

The conditional base mechanism is pure \(\varepsilon\)-DP.

Apply [Papernot and Steinke, Corollary 3](https://arxiv.org/html/2110.03620v2) to this conditional experiment.

Its selected laws \(S_0,T_0\) satisfy

\[
S_0(E)\leq e^{(\eta+2)\varepsilon}T_0(E).
\]

Consequently,

\[
\begin{aligned}
S_P(E)
&\leq D+(1-D)S_0(E)\\
&\leq D+(1-D)e^{(\eta+2)\varepsilon}T_0(E)\\
&\leq D+e^{(\eta+2)\varepsilon}S_Q(E).
\end{aligned}
\]

The reverse direction is symmetric.

Finally, for every positive integer \(k\),

\[
1-(1-\delta)^k\leq k\delta.
\]

Taking expectations gives \(D\leq m\delta\).

This proves both statements. The case \(\delta=1\) is immediate. \(\square\)

### 5.4 Sharpness

The \(D\) in equation (26) is attained.

Use the four-symbol randomized response experiment. Rank both leak symbols above the common symbols.

The event that the winner is \(L_P\) has probability \(D\) on the first dataset and zero on the other.

The exact smallest epsilon that attains this limiting delta is

\[
\varepsilon+d\log\frac{G+Lp}{G+Lq},
\]

by H2.

For \(\varepsilon>0\), this is strictly smaller than \((\eta+2)\varepsilon\).

For \(\delta>0\) and the repetition laws considered here,

\[
D<m\delta.
\]

The strictness follows from positive probability of \(K\geq2\).

### 5.5 Prior art

The strengthened statement follows easily from the leaky randomized response reduction, conditioning, and Corollary 3 of Papernot and Steinke.

The conditioning calculation is essential. It accounts for the change in the distribution of \(K\).

A direct application of Theorem 3 of Xiang et al. to the original approximate DP trade-off function gives equation (20). Equation (19) can be larger than \(A\). That direct substitution alone does not establish equation (27) for all parameters.

The conditional application does establish it.

I found no previously published discussion of the specific step in Appendix C.2.

## 6. Ranking for Lean formalization

| Rank | Target | Importance for private training | Collision risk | Estimated Lean proof length |
|---:|---|---|---|---:|
| 1 | H2. Exact geometric profile with optimal mixed score order | High | Medium | 700 to 1,300 lines for a concrete exact case |
| 2 | H1. Exact group parameter, geometric count, sharpness | High for pure DP record guarantees | Medium | 350 to 650 lines |
| 3 | H3. Public count and the certified 23.9 example | High for observable training rounds | High | 120 to 250 lines |
| 4 | H4. Stronger approximate DP theorem | Medium | High | 150 to 350 lines after the common decomposition |

These are estimates from the mathematical dependencies and the existing local definitions. I did not compile Lean.

H2 has the strongest distinct mathematical content. It applies whenever an accountant supplies one approximate DP guarantee at the protected unit of interest.

H1 has the cleanest general statement. It also has a direct connection with the existing group and extraction machinery.

H3 applies to a visible part of a distributed training transcript. Its proof has close prior art.

H4 is a useful corollary of the H2 infrastructure.

### 6.1 Rank 1. A short exact H2 theorem with rational parameters

The following theorem isolates the interleaving result with elementary constants.

**Statement.**

Let the base output space be finite. Let \(P,Q\) be probability mass functions satisfying

\[
P(E)\leq8Q(E)+1/7,\qquad
Q(E)\leq8P(E)+1/7
\]

for every event \(E\).

Draw \(K\) independently with

\[
\Pr(K=k)=\frac18\left(\frac78\right)^{k-1},
\qquad k\geq1.
\]

Select the maximum of \(K\) independent executions. Scores may tie. Break ties uniformly among winning executions.

Let \(S_P,S_Q\) be the winning-output laws.

Then for every event \(E\),

\[
\boxed{
S_P(E)-8S_Q(E)\leq\frac{260}{343}.
}
\tag{28}
\]

The constant is a maximum over finite base mechanisms, score functions and events.

An attaining mechanism has two leak symbols and four common output symbols.

#### Complete proof

Apply the finite version of the decomposition in Section 3.2.

The no-leak probability is

\[
\phi(6/7)
=\frac{(1/8)(6/7)}{1-(7/8)(6/7)}
=\frac37.
\]

The leak contribution is at most \(4/7\).

Conditional on no leak, the count is geometric with parameter \(1/4\).

The remaining pure randomized response has

\[
p=8/9,\qquad q=1/9.
\]

It suffices to prove the pure conditional bound \(64/147\).

For the cumulative shares \(a,b\) of the two ordinary symbols, write

\[
U=3+8a+b,\qquad V=3+a+8b.
\]

The signed cumulative probability has derivatives

\[
F_a=32(U^{-2}-V^{-2}),
\]

\[
F_b=4(U^{-2}-64V^{-2}).
\]

These follow by differentiating the geometric selection formula.

On the full square,

\[
V\leq8U.
\]

Therefore \(F_b\leq0\).

The common symbol favoring the second dataset makes no positive contribution in this concrete example.

For a fixed \(a\), differentiation gives

\[
\partial_b F_a
=64(8V^{-3}-U^{-3}).
\]

This is nonnegative precisely when \(V\leq2U\).

Solving \(V=2U\) gives

\[
b=\frac{1+5a}{2}.
\]

The maximizing value is therefore

\[
b^*(a)=
\begin{cases}
(1+5a)/2,&0\leq a\leq1/5,\\
1,&1/5\leq a\leq1.
\end{cases}
\]

The maximum is nonnegative throughout.

On the first interval,

\[
F_a(a,b^*(a))
=\frac{96}{49(1+3a)^2}.
\]

On the second interval,

\[
F_a(a,b^*(a))
=
\frac{32}{(4+8a)^2}
-\frac{32}{(11+a)^2}.
\]

Every finite score order, after uniform refinement of its score groups, has a nondecreasing piecewise linear path.

Its event divergence is bounded above by the integral of the pointwise maximum.

The two integrals are

\[
\int_0^{1/5}\frac{96}{49(1+3a)^2}\,da
=\frac{12}{49},
\]

and

\[
\int_{1/5}^1
\left(
\frac{32}{(4+8a)^2}
-\frac{32}{(11+a)^2}
\right)da
=\frac4{21}.
\]

Their sum is \(64/147\).

It follows that

\[
S_P(E)-8S_Q(E)
\leq
\frac47+\frac37\frac{64}{147}
=\frac{260}{343}.
\]

#### Explicit finite equality witness

Use the following probability table. Larger scores win.

| Output | \(P\) | \(Q\) | Score | Accepted |
|---|---:|---:|---:|---|
| \(L_P\) | \(1/7\) | 0 | 4 | Yes |
| \(L_Q\) | 0 | \(1/7\) | 4 | No |
| \(Z_1\) | \(1/21\) | \(8/21\) | 3 | No |
| \(M_1\) | \(16/105\) | \(2/105\) | 2 | Yes |
| \(Z_2\) | \(1/21\) | \(8/21\) | 2 | No |
| \(M_2\) | \(64/105\) | \(8/105\) | 1 | Yes |

Each column sums to one.

The two leak symbols have mass \(1/7\). Every common-symbol likelihood ratio is either \(8\) or \(1/8\). The two approximate DP inequalities follow by summation.

Conditional on no leak, the score-three outcome consumes half of \(Z\).

The tied score-two group consumes one fifth of \(M\) and the remaining half of \(Z\).

Uniform tie-breaking implements the line

\[
b=\frac12+\frac52a
\]

from \(a=0\) to \(a=1/5\).

The final group consumes the remaining four fifths of \(M\).

The accepting event includes every positive \(M\) contribution on this path. The \(Z\) contributions are nonpositive.

Both scalar integrals attain equality. The leak contribution also attains equality.

This proves equation (28) with `IsGreatest`.

The proof requires no fractional powers, logarithmic integration, or optimization over real repetition parameters.

### 6.2 Rank 2. A finite H1 theorem with an exact rational witness

**Statement.**

Let \(P_0,P_1,P_2\) be probability mass functions on a common finite linearly ordered alphabet.

Suppose

\[
P_i(x)\leq2P_{i+1}(x),
\qquad
P_{i+1}(x)\leq2P_i(x)
\]

for every \(x\) and \(i=0,1\).

Use geometric \(K\) with parameter \(1/4\), independent of the executions.

Then the selected laws satisfy

\[
\boxed{S_0(E)\leq16S_2(E)}
\tag{29}
\]

for every event \(E\), and similarly in the reverse direction.

The constant 16 is the least upper bound over finite alphabets. Every fixed positive-probability event has a strictly smaller ratio.

Tuning first and applying group privacy gives multiplier \(81/4\). Applying ordinary group privacy first gives \(289/16\).

#### Complete proof

For a common event with consecutive probabilities \(x,y\), the assumptions give

\[
y\leq2x,\qquad y\leq(1+x)/2.
\]

Let \(z\) be its final probability.

Using the second inequality in the final step and the first inequality in the initial step gives

\[
z\leq\frac{1+2x}{2}.
\]

Using the first inequality twice gives \(z\leq4x\).

Consequently,

\[
z\leq
\begin{cases}
4x,&x\leq1/6,\\
1/2+x,&x\geq1/6.
\end{cases}
\]

For \(x\leq1/6\),

\[
1+3z\leq1+12x\leq2+6x.
\]

For \(x\geq1/6\),

\[
1+3z\leq5/2+3x\leq2+6x.
\]

Thus

\[
\frac{1+3z}{1+3x}\leq2,
\tag{30}
\]

with equality possible only at \(x=1/6\), \(z=2/3\).

Fix a singleton output. Apply equation (30) to the events strictly above it and weakly above it.

The singleton mass ratio is at most four.

Equation (2) now bounds the selected ratio by

\[
4\cdot2\cdot2=16.
\]

If the singleton has positive mass, the strictly-above and weakly-above probabilities under \(P_0\) differ. They cannot both equal \(1/6\).

At least one of the two factors is strictly less than two. Hence the selected singleton ratio is strictly below 16.

Summing proves the event statement and its strict form.

For sharpness, take three outputs in descending order and any \(0<b\leq1/3\).

\[
\begin{aligned}
P_0&=(1/6,\ b,\ 5/6-b),\\
P_1&=(1/3,\ b/2,\ 2/3-b/2),\\
P_2&=(2/3,\ b/4,\ 1/3-b/4).
\end{aligned}
\]

The two adjacent pairs satisfy the factor-two inequalities coordinatewise.

For the middle output, equation (2) gives

\[
\frac{S_0(M)}{S_2(M)}
=
16\frac{1+b/4}{1+2b}.
\]

The ratio tends to 16 as \(b\downarrow0\).

This proves the least-upper-bound statement.

For a single-step multiplier \(B\), the one-step geometric formula is

\[
B\left(\frac{B+1/4}{1+B/4}\right)^2.
\]

At \(B=2\), it equals \(9/2\). Squaring gives \(81/4\).

At \(B=4\), it equals \(289/16\).

Thus both ordinary calculations are strictly larger than 16.

The general geometric H1 theorem follows by replacing equation (30) with the breakpoint argument of Section 2.2. The singleton proof uses the same two prefix events.

### 6.3 Rank 3. Public-count randomized response

**Statement.**

Let \(K\) be a positive integer-valued random variable with probability mass function \(\pi\).

Let \(A>1\), and put

\[
p=\frac A{1+A},\qquad q=\frac1{1+A}.
\]

On neighboring inputs, draw independent bits whose inferior-outcome probabilities are \(p\) and \(q\), respectively.

Release \(K\) and the best bit.

For every \(k\) with \(\pi_k>0\), the joint event that the count is \(k\) and the inferior outcome wins has likelihood ratio \(A^k\).

Consequently, an unbounded support gives no finite pure DP parameter.

For

\[
A=e,\qquad \pi_k=\frac1{100}\left(\frac{99}{100}\right)^{k-1},
\]

the event with \(K\geq24\) and the inferior winner violates

\[
(239/10,1/100000)\text{-DP}.
\]

**Proof.**

The two joint singleton probabilities are \(\pi_kp^k\) and \(\pi_kq^k\).

Their quotient is \(A^k\).

For the infinite-support assertion, choose \(k\) in the support such that \(k\log A\) exceeds the proposed epsilon.

For the numerical assertion, sum the two geometric tails. The difference is equation (23).

The inequalities

\[
e>1957/720>731/269,
\qquad e^{-1/10}<10/11
\]

reduce it to the exact rational comparison in Section 4.5.

This completes both proofs.

The existing `rr`, `rr_singleton`, `rr_indist` and `rrVec_tight` results in `DPLean/Core/Discrete.lean` cover closely related base facts.

### 6.4 Rank 4. Geometric H4 with an elementary bound

**Statement.**

Let \(A\geq1\), \(0\leq\delta\leq1\), and \(0<\gamma<1\).

Let \(P,Q\) be finite probability laws satisfying

\[
P(E)\leq AQ(E)+\delta,
\qquad
Q(E)\leq AP(E)+\delta
\]

for every event.

For hidden geometric \(K\) with parameter \(\gamma\),

\[
\boxed{
S_P(E)
\leq
A^3S_Q(E)
+
\frac{\delta}{\gamma+(1-\gamma)\delta}.
}
\tag{31}
\]

The delta term is attained. The reverse direction holds as well.

**Proof.**

Use the finite common-component decomposition of Section 3.2.

Put \(G=\gamma+(1-\gamma)\delta\).

The probability of no leak is

\[
\sum_{k\geq1}\gamma(1-\gamma)^{k-1}(1-\delta)^k
=
\frac{\gamma(1-\delta)}G.
\]

The probability of a leak is therefore \(\delta/G\).

Conditional on no leak, summing or normalizing the geometric probabilities gives a geometric count with parameter \(G\).

The conditional base laws satisfy pure DP with multiplier \(A\).

For any singleton output, its base mass ratio is at most \(A\). The two prefix probabilities each satisfy the factor-\(A\) inequalities.

For every pair \(x,y\) with \(y\leq Ax\),

\[
G+(1-G)y
\leq A\bigl(G+(1-G)x\bigr).
\]

Apply this to both prefix factors in equation (2). The conditional selected ratio is at most \(A^3\).

The unconditional event inequality follows by charging the leak probability in full.

For sharpness of the delta term, use the four-symbol experiment with both leaks ranked first. Accept \(L_P\).

The two event probabilities are \(\delta/G\) and zero.

This proves equation (31).

The H2 decomposition and this theorem share all the probability arguments.

## 7. Reading and verification record

### 7.1 Local material read

I read the complete research note `scan9_hyperparameter_selection.md`.

I read all nine supplied scripts.

* `closed.py`
* `compare.py`
* `curve.py`
* `formula_check.py`
* `patient.py`
* `practical.py`
* `prior.py`
* `prior2.py`
* `verify.py`

I read README Sections 3.1 through 3.10. I checked the earlier tuning entry in Section 6 of `docs/离散高斯、解码、抽样率与审计.md`.

I read the requested verdict-table sections of the two Scan 8 reports. I also checked the relevant N2 proof and prior-art passages of `reviews/codex_scan4_new_check.md`.

I inspected the relevant local module introductions, definitions and theorem declarations in the following files.

* `DPLean/Core/Curve.lean`
* `DPLean/Core/Indist.lean`
* `DPLean/Core/Grouping.lean`
* `DPLean/Core/Discrete.lean`
* `DPLean/Extraction/Basic.lean`
* `DPLean/Extraction/Attain.lean`
* `DPLean/Lattice/Criterion.lean`
* `DPLean/Selection/MinPProfile.lean`
* `DPLean/Selection/TopKProfile.lean`
* `DPLean/Selection/FindBestK.lean`
* `DPLean/Auditing/OneRun.lean`

I searched the library for related group privacy, randomized response, tuning and best-of-\(K\) declarations.

The particularly relevant existing definitions are `Extraction.approxCurve`, `Extraction.CurveClose`, and `Extraction.curveClose_approxCurve_iff`.

The existing `FindBestK` module concerns the private choice of a keyword count.

I did not read every implementation proof in these modules or every module in the library.

### 7.2 Primary paper passages read

All theorem comparisons used HTML.

| Source | Material checked |
|---|---|
| [1811.07971v1](https://arxiv.org/html/1811.07971v1), 19 November 2018 | Algorithm 2, Theorem 3.2 and its geometric probability calculation, Theorem 3.4 and the beginning of its proof, Appendix B.1 |
| [2110.03620v2](https://arxiv.org/html/2110.03620v2), 14 March 2022 | Problem formulation, fixed-count discussion, Definition 1, Theorem 2, Corollary 3, Lemma 7, generating-function calculation, Proposition 17 and its binary construction, Appendix D.3 |
| [2402.06701v1](https://arxiv.org/html/2402.06701v1), 9 February 2024 | Neighboring-dataset convention, selection output, Theorem 4.1, Theorem 5.2, Corollaries 5.3 and 5.4, the relevant inequalities in Appendix C.1, Appendix C.2 including Corollary C.3 |
| [2402.13087v2](https://arxiv.org/html/2402.13087v2), 4 June 2024 | Theorem 3, its formula, and the score-order questions |
| [2402.13087v3](https://arxiv.org/html/2402.13087v3), 25 August 2025 | Algorithm 2, Example 1, Claim 1, Proposition 1, Algorithms 3 and 4, Theorems 2 and 3, Sections V-C and VI-C, approximate DP tightness example, Appendix B-C |
| [2211.12063v2](https://arxiv.org/html/2211.12063v2), 10 February 2023 | Selection statement of Theorem 1, Algorithm 1, the discussion of repetition laws and previous work |
| [1905.02383v3](https://arxiv.org/html/1905.02383v3), 30 May 2019 | Section 2.5, Theorem 2.14, relevant Appendix A group-operation definitions, Lemma A.5 and the proof of the group theorem |
| [1311.0776v4](https://arxiv.org/html/1311.0776v4), 6 December 2015 | Converse data processing in Theorem 2.5, four-outcome experiment in Section 6.1, simulation argument in Section 6.2 |
| [1507.03113v2](https://arxiv.org/html/1507.03113v2), 31 May 2016 | Definition 3.1, Lemma 3.2 and the organization of its constructive simulation proof |
| [2608.27782](https://arxiv.org/html/2608.27782), 27 August 2026 | Corollary 4.3, Lemma 4.4, Appendix B.5 including the orbit, slopes and noisy-count construction |
| [2510.04902v3](https://arxiv.org/html/2510.04902v3), 15 June 2026 | Section II-A, Section VI and the references identifying the two random-stopping approaches. I compared the corresponding warning passages in v1 and v2. |

### 7.3 Additional prior-art search

I searched for private selection, private repetition, metaselection, hyperparameter tuning, randomized stopping, observable counts, group privacy and exact trade-off functions.

The search included 2026 records.

I read selected relevant passages or abstracts from the following HTML sources.

* [Private repetition and metaselection, FORC 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol329-forc2025/html/LIPIcs.FORC.2025.1/LIPIcs.FORC.2025.1.html). Introduction, informal lower-bound statement and conclusions.
* [2508.15183](https://arxiv.org/html/2508.15183). Abstract and ex-post Theorems 11 and 13.
* [2306.05734](https://arxiv.org/html/2306.05734). Abstract and the passages concerning adaptive tuning and repetition laws.
* [2301.11989v3](https://arxiv.org/html/2301.11989v3). Randomized tuning setup and the discussion of subsampling and candidate mechanisms.
* [2501.05309](https://arxiv.org/html/2501.05309). Abstract and random-stopping discussion.
* [2211.01852](https://arxiv.org/html/2211.01852). Abstract and comparison of tuning methods.
* [2206.04572](https://arxiv.org/html/2206.04572). Group privacy discussion and Example A.6.
* [2308.08343](https://arxiv.org/html/2308.08343). Group privacy discussion and discrete Laplace example.
* [2608.26324](https://arxiv.org/html/2608.26324). Abstract and private best-of-\(N\) setup.
* [2610.42139](https://arxiv.org/html/2610.42139). Abstract and observable batch-count setup.
* [2611.14317](https://arxiv.org/html/2611.14317). Abstract and passages concerning timing and early stopping.
* [2612.17559](https://arxiv.org/html/2612.17559). Abstract and selected passages concerning hidden branch indicators and counts.

I read the [NDSS 2026 publisher abstract](https://www.ndss-symposium.org/ndss-paper/revisiting-differentially-private-hyper-parameter-tuning/).

I read the arXiv abstracts of [2612.11466](https://arxiv.org/abs/2612.11466) and [2605.21601](https://arxiv.org/abs/2605.21601). Their full HTML pages were unavailable through the search service.

### 7.4 Sources not read

* **eprint.iacr.org**. Not read.
* **OpenReview**. Not read.
* **Project Euclid**. Not read.
* **PDF-only sources**. Not read.
* **STOC publisher full text of 1811.07971**. Not read.
* **ICLR proceedings version of 2110.03620**. Not read.
* **ICML proceedings full text of 2402.06701**. Not read. The proof comparison concerns arXiv v1.
* **NDSS proceedings full text of 2402.13087**. Not read.
* **ITCS proceedings full text of 2211.12063**. Not read.
* **Full texts of 2612.11466 and 2605.21601**. Not read.
* The remaining sections of the papers listed in Sections 7.2 and 7.3 were not independently checked in full.
* I did not independently reproduce the scout's complete Semantic Scholar, GitHub or Zenodo inventories.

The prior-art verdict **NOT FOUND** refers to the searches and paper passages identified here. It establishes no priority claim.

### 7.5 Independent scripts and workspace

I wrote and executed three independent scripts under the authorized scratch directory.

| Script | Verification |
|---|---|
| `exact.py` | 1,512 rational group chains, discrete Laplace witnesses, exact four-symbol score-order optimization, public-count geometric sums, 9,408 rational approximate DP comparisons, and the elementary H3 certificate |
| `evaluate.py` | Independent 52-digit decimal evaluation of the H1 table, H2 profile inversion, Theorem 3 conversion, three-outcome examples and H3 thresholds |
| `paths.py` | 50 numerical path optimizations with contributions from both common symbols, including negative and zero TNB shape parameters and Poisson repetitions |

All three completed successfully.

I used no supplied script as an imported implementation. The independent numerical calculations used Python's standard `Fraction`, `Decimal` and mathematical functions.

I changed no project file outside `scratch/night9/codex_s9_tuning/`. I did not run `lake build`. I saved no downloaded paper or PDF. I did not use any process-termination command.

The correctness verdicts are mathematical referee verdicts. The proposed Lean statements have complete paper proofs here. Their Lean implementations remain unverified.