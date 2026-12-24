# codex review (decoding and post-training check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan5_*.md`, `scan4_*.md`), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan5.md`; its claim names differ from the theorem names of the final document `docs/离散高斯、解码、抽样率与审计.md`. Claims that are not in the final documents were not used.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| 1. Optimal release of all pair labels | **FULLY PROVED.** The tournament argument works. The asymptotic constants also hold. | **PARTLY KNOWN.** The general optimization principle is known. I did not find the tournament result or the complete ranking theorem. | [Ravi, Lemmas 4 and 14](https://arxiv.org/html/2612.28090v1), 17 Dec 2026. [Nam, Park and Lee, Corollary 12](https://arxiv.org/pdf/2605.02319), 4 May 2026 | Medium |
| 2. Exact softmax privacy on vote histograms | **FULLY PROVED.** The formula holds for real and integer counts. The draft needs a clarification concerning the order of the maximizations. | **NOT FOUND** for the exact simplex formula. | [Weggenmann and Kerschbaum, Theorem 3.4](https://arxiv.org/pdf/1805.00904), 2 May 2018 | Medium to low |
| 3. Optimal sharding by largest share | **FULLY PROVED** for positive privacy budgets and the stated unanimous-vote objective. | **PARTLY KNOWN.** The sensitivity principle and user partitioning are known. The exact comparison follows easily from Claim 2. | [Individualized PATE, Proposition 2](https://petsymposium.org/popets/2023/popets-2023-0010.pdf), 2023. [SubMix](https://arxiv.org/pdf/2201.00971), 4 Jan 2022 | Medium |
| 4. Exact RAEM rank-level privacy | **FULLY PROVED** for v3, including independent releases for multiple prompts. | **FOLLOWS EASILY FROM A NAMED SOURCE.** The paper already proves invariance of the normalizer. | [Chen et al., Theorem B.2 and Appendix A](https://arxiv.org/pdf/2610.37682), v3, 18 Dec 2026 | High |
| 5. Exact permute-and-flip privacy on vote histograms | **FULLY PROVED.** I obtained the missing upper bound and an extension to \(2m>n\). | **NOT FOUND** for the exact simplex formula or the extremal pair. | [Ding et al., Theorem 5](https://arxiv.org/pdf/2105.07260), 15 May 2021. [McKenna and Sheldon](https://arxiv.org/pdf/2010.12603), 23 Oct 2020 | Low to medium |
| 6. Failure of DP-ICL Theorem 3 at large \(\varepsilon\) | **FULLY PROVED.** The printed unrestricted theorem is false. | **FOLLOWS EASILY FROM A NAMED SOURCE.** The calibration issue is known. I did not find the specific DP-ICL counterexample. | [Balle and Wang, Theorems 4 and 8](https://arxiv.org/pdf/1805.06530), 16 May 2018. [Wu et al.](https://arxiv.org/pdf/2305.01639), 2 May 2023 | High |

## 1. Optimal release of an annotator's rankings

### 1.1 Model and scope

Let

\[
\mathcal X=\prod_{i=1}^{N}S_{K_i},\qquad
J=\sum_{i=1}^{N}\binom{K_i}{2},\qquad
\mathcal Y=\{0,1\}^{J}.
\]

The prompts, candidate responses, and their identifiers are public and fixed. The private input is the entire ranking profile of one annotator.

Every pair of elements of \(\mathcal X\) is adjacent. The output is the entire vector of pair labels. Its coordinates may be dependent. The loss is the unweighted Hamming distance from the true pair labels.

This model is coherent. It permits arbitrary inconsistent outputs. It also permits an annotator to randomize the whole profile jointly.

The uniform average in the theorem means uniformity on the whole product \(\mathcal X\). In particular, the reference distribution used in the proof has independent uniform rankings.

There is one important qualification about the motivation. [InstructGPT, Section 3.2](https://arxiv.org/pdf/2203.02155) explicitly uses rankings of four to nine responses and their induced comparisons. The use of every induced comparison is a particular training design. It is not a universal property of RLHF or DPO.

### 1.2 Exact LP and the column lower bound

Write \(E=e^\varepsilon\). The full linear program is

\[
\begin{aligned}
\min_Q\quad&
\frac1{|\mathcal X|}\sum_{x,y}d(x,y)Q_{xy}\\
\text{subject to}\quad&
Q_{xy}\geq0,\qquad \sum_yQ_{xy}=1,\\
&Q_{xy}\leq E Q_{x'y}
\quad\text{for every }x,x',y.
\end{aligned}
\]

For each column \(y\), let \(q_y=\min_xQ_{xy}\). If \(q_y=0\), every entry in that column vanishes. Otherwise \(Q_{xy}/q_y\in[1,E]\).

For a uniform \(X\), put \(F_y=d(X,y)\). Define

\[
H_y(v)=v-\mathbb E F_y+(E-1)\mathbb E(v-F_y)_+.
\]

This function is continuous and strictly increasing. Its unique zero is the minimum weighted mean of \(F_y\) with weights between \(1\) and \(E\).

Indeed, for any such weight function \(w\),

\[
\mathbb E[w(F_y-v)]
\geq \mathbb E(F_y-v)-(E-1)\mathbb E(v-F_y)_+
=-H_y(v).
\]

Equality holds by using weight \(E\) below \(v\) and weight \(1\) above \(v\). Either choice works at equality.

Let the zero be \(v_y\). Then

\[
\sum_xd(x,y)Q_{xy}\geq v_y\sum_xQ_{xy}.
\]

Summing proves the claimed lower bound \(\min_yv_y\).

This is also an exact LP certificate. It handles every inconsistent output column.

### 1.3 The tournament lemma

**The lemma is correct.**

For any tournament \(T\) on \(K\) labeled vertices, let \(F_T\) count its backward edges under a uniformly random ordering. Let \(I_K\) be the inversion count of a uniform permutation.

Then

\[
F_T\leq_{\rm cx}I_K.
\]

Here convex order means that the expectation of every convex function is smaller or equal.

Condition on the last vertex \(v\). In one consistent orientation convention,

\[
F_T=d^+_T(v)+F_{T-v}.
\]

The conditional ordering of the remaining vertices is uniform.

The induction hypothesis gives

\[
\mathbb E\varphi(F_T)
\leq \frac1K\sum_v
\mathbb E\varphi(d^+_T(v)+I_{K-1}).
\]

The copy of \(I_{K-1}\) on the right can be chosen independently of \(v\). This is the step that avoids an unjustified independence assumption about the original tournament.

For any \(s\) vertices, their total outdegree is at most

\[
\binom{s}{2}+s(K-s)
=\sum_{j=K-s}^{K-1}j.
\]

The full degree sum is \(\binom K2\). Thus the degree vector is majorized by \((0,1,\ldots,K-1)\).

Apply majorization to the convex function

\[
h(z)=\mathbb E\varphi(z+I_{K-1}).
\]

It follows that

\[
\mathbb E\varphi(F_T)
\leq\frac1K\sum_{j=0}^{K-1}
\mathbb E\varphi(j+I_{K-1})
=\mathbb E\varphi(I_K).
\]

The last equality is the usual independent insertion representation of inversion counts.

The base case \(K=1\) is immediate.

The degree majorization is classical. [Aldous and Kolesnik, Theorem 2](https://www.stat.berkeley.edu/users/aldous/Papers/me154.pdf) states the corresponding tournament score result through convex order. The step from degrees to the distribution of all backward edges is the additional argument here.

### 1.4 Strictness for inconsistent outputs

The draft proves that ranking outputs attain the optimum. A stronger statement holds.

For \(\varepsilon>0\), every output containing a directed cycle has strictly worse column value than a ranking output.

To see this, consider the hinge difference

\[
D_T(v)=\mathbb E(v-I_K)_+-\mathbb E(v-F_T)_+.
\]

For a nontransitive tournament, \(D_T(v)>0\) throughout

\[
0<v<\binom K2.
\]

One proof uses the same induction.

* If every degree is positive, the degree hinge inequality is strict at every argument in \((0,1]\). The inversion count \(I_{K-1}\) gives positive mass to every integer in its support. This establishes strictness up to the midpoint of the full distance range.
* If a vertex has degree zero, removing it leaves a nontransitive tournament. The corresponding conditional induction inequality is strict up to the midpoint for \(K\geq4\).
* Reversing a random ordering changes the distance from \(j\) to \(\binom K2-j\). This symmetry proves strictness on the other half.
* The three-cycle is the base case. Its backward-edge count is uniform on \(\{1,2\}\), while the inversion distribution has counts \((1,2,2,1)\).

For several prompts, apply convex order to all components except one nontransitive component. Adding independent inversion counts preserves the strict hinge inequality in the interior of the combined support.

Consequently, at positive finite \(\varepsilon\), any optimal kernel gives zero probability to inconsistent outputs.

At \(\varepsilon=0\), all input-independent kernels have average loss \(J/2\). A strict superiority claim at zero privacy budget would be false.

### 1.5 Attainment and several prompts

The inversion enumerator is

\[
P(q)=\prod_{i=1}^{N}\prod_{k=1}^{K_i}
(1+q+\cdots+q^{k-1}).
\]

Write \(A_j=[q^j]P(q)\). For every fixed ranking profile, there are exactly \(A_j\) ranking profiles at total Kendall distance \(j\).

All candidate output vectors have mean distance \(J/2\) under uniform input. The tournament lemma gives the largest hinge expectation to transitive profiles. Their column roots are therefore minimal.

The optimal value is

\[
\boxed{
L(\varepsilon)=
\min_{0\leq r\leq J}
\frac{\sum_{j=0}^{J}jA_j[1+(E-1)\mathbf1_{j\leq r}]}
{\sum_{j=0}^{J}A_j[1+(E-1)\mathbf1_{j\leq r}]}
}.
\]

The mechanism assigns these weights to ranking profiles.

The normalizer is independent of the input. Every column has likelihood ratios at most \(E\). The expected loss is constant across inputs.

The average lower bound therefore equals the minimax value. The convolution claimed in the note is exact.

### 1.6 Independent exact LP solutions

I used integer arithmetic and rational certificates for the unrestricted LP. I enumerated every input and every possible output. I verified the column hinge inequalities at every integer breakpoint. Between consecutive breakpoints, the inequalities are affine.

I also verified that the proposed channel has equal row sums. These checks certify the optimum for every real \(E\geq1\). The following are exact evaluations at three rational likelihood ratios.

The entries are expected numbers of wrong labels.

| Prompt sizes | Inputs | Outputs | \(E=2\) | \(E=10\) | \(E=55\) |
|---|---:|---:|---:|---:|---:|
| \(3\) | 6 | 8 | \(11/9\) | \(3/5\) | \(3/20\) |
| \(4\) | 24 | 64 | \(85/33\) | \(33/20\) | \(12/13\) |
| \(5\) | 120 | 1,024 | \(747/169\) | \(401/127\) | \(149/73\) |
| \(3,2\) | 12 | 16 | \(27/16\) | \(17/16\) | \(4/11\) |
| \(2,2,2\) | 8 | 8 | \(5/4\) | \(12/17\) | \(6/31\) |
| \(3,3\) | 36 | 64 | \(128/49\) | \(16/9\) | \(18/17\) |
| \(4,3\) | 144 | 512 | \(217/54\) | \(103/35\) | \(51/26\) |
| \(4,4\) | 576 | 4,096 | \(4390/811\) | \(838/203\) | \(162/55\) |
| \(3,3,3\) | 216 | 512 | \(437/108\) | \(85/28\) | \(60/29\) |

For \(K=3\), the entire solution simplifies to

\[
L_3=
\begin{cases}
(7+2E)/(3+3E),&1\leq E\leq4,\\
9/(E+5),&E\geq4.
\end{cases}
\]

For \(K=4\),

\[
L_4=
\begin{cases}
(59+13E)/(15+9E),&1\leq E\leq29/5,\\
(69+3E)/(20+4E),&29/5\leq E\leq49,\\
72/(E+23),&E\geq49.
\end{cases}
\]

The corresponding optimal radii are \(2,1,0\).

### 1.7 Numerical results

| \(K\) | \(\varepsilon\) | Pairwise RR | Mallows | Unrestricted binary input | Optimal ranking release |
|---|---:|---:|---:|---:|---:|
| 4 | 2 | 0.417430 | 0.382524 | 0.343834 | 0.306612 |
| 4 | 4 | 0.339244 | 0.280217 | 0.194901 | 0.154643 |
| 4 | 8 | 0.208609 | 0.141523 | 0.010513 | 0.003995 |
| 7 | 4 | 0.452524 | 0.401535 | 0.336846 | 0.263394 |
| 9 | 8 | 0.444672 | 0.364064 | 0.276846 | 0.160696 |

At \(K=4,\varepsilon=4\), the exact optimal fraction is

\[
\frac{12}{e^4+23}=0.1546428619.
\]

Pairwise randomized response gives

\[
\frac1{1+e^{4/6}}=0.3392436312.
\]

The advertised 15.5% and 33.9% are correct.

An important detail is that the optimal radius here is zero. The mechanism is ordinary randomized response on the 24 possible rankings.

For \(N=10,K=2,\varepsilon=8\), I obtain \(0.10330155\) against \(0.31002552\).

For \(N=10,K=4,\varepsilon=8\), I obtain \(0.29045234\) against \(0.46671596\). The former rounds to **0.290** at three decimal places.

The statement about rank-gap-dependent error needs a qualification. At radius zero, every pair has the same error probability. The \(K=4,\varepsilon=4\) example itself has this property.

The exact privacy costs of independent pairwise RR and Mallows are correct. Reversing a ranking simultaneously reverses every comparison. Mallows has the same normalizer for every input ranking. Conditioning pairwise RR on transitivity produces exactly the Mallows law with the corresponding parameter.

### 1.8 Large-\(K\) corollary

The three asymptotic constants are correct.

For a uniform permutation,

\[
\mu_K=\frac{K(K-1)}4,\qquad
\sigma_K^2=\frac{K(K-1)(2K+5)}{72}.
\]

Write \(Z_K=(I_K-\mu_K)/\sigma_K\). The independent insertion representation gives the central limit theorem. The largest summand is \(O(K)\), while \(\sigma_K\) is of order \(K^{3/2}\).

Also \(\mathbb EZ_K^2=1\). Hence the standardized variables are uniformly integrable.

For a standardized threshold \(t\), the improvement over the unweighted mean, measured in standard deviations, is

\[
\frac{(E-1)\mathbb E[-Z_K\mathbf1_{Z_K\leq t}]}
{1+(E-1)\Pr(Z_K\leq t)}.
\]

The distribution functions converge uniformly to \(\Phi\). Uniform integrability gives uniform convergence of the truncated first moments. The limiting maximum is therefore

\[
g(\varepsilon)=
\max_t\frac{(E-1)\phi(t)}
{1+(E-1)\Phi(t)}.
\]

Since \(\sigma_K/\binom K2\sim1/(3\sqrt K)\), the ranking result follows.

For unrestricted binary inputs, the reference law is \(\mathrm{Binomial}(J,1/2)\). Its normalized standard deviation is \(1/(2\sqrt J)\sim1/(\sqrt2 K)\).

Finally,

\[
\frac1{1+e^{\varepsilon/J}}
=\frac12-\frac{\varepsilon}{4J}+O(J^{-3}),
\]

which gives the third constant.

The draft's asymptotic proof gap is closed.

### 1.9 Prior art

The most consequential source is [Ravi, 17 December 2026](https://arxiv.org/html/2612.28090v1).

Its Lemma 4 gives the optimal-column ratio bound. Its Lemma 14 proves attainability under a transitive symmetry group. Its Theorem 3 gives the decision-theoretic LP for arbitrary finite actions and losses.

The deduction is direct.

1. Give each ranking profile its own point-mass hypothesis.
2. Use the uniform prior.
3. Take pair-label vectors as actions.
4. Use the reduction in expected Hamming loss as the column utility.
5. Act by independent relabelings of the candidates at each prompt.

Ravi's symmetry condition holds. The optimal value reduces to a maximization over high sets. For a fixed action and fixed high-set cardinality, the best high set contains the lowest-loss inputs.

This already establishes the threshold mechanism for ranking-valued actions, the Hamming-ball case, and the analogous optimization for fixed-size RAEM outputs.

A second independent source is [Nam, Park and Lee, Corollary 12](https://arxiv.org/pdf/2605.02319). Its first version appeared on 4 May 2026. Its transitive-group result reduces optimal channel selection to a finite collection of staircase-channel orbits.

The following distinctions matter for priority.

| Component | Prior-art verdict |
|---|---|
| Two-level optimal columns | KNOWN |
| Symmetry gives attainability through an orbit | KNOWN |
| Threshold by distance for a fixed action | FOLLOWS EASILY FROM Ravi |
| Optimal Hamming-ball channel for binary profiles | FOLLOWS EASILY FROM Ravi and Nam et al. |
| Ranking-valued output optimum | FOLLOWS EASILY FROM the same sources |
| Tournament backward-edge convex order | NOT FOUND |
| Strict exclusion of inconsistent outputs at positive \(\varepsilon\) | NOT FOUND |
| Combined annotator-level ranking theorem | PARTLY KNOWN |

[Bhowmick et al., Algorithm 2](https://arxiv.org/pdf/1812.00984), published on arXiv in December 2018, already use two uniform distributions on complementary regions of the binary hypercube. The regions are determined by an inner-product threshold. This is closely related to a Hamming-ball channel. Their objective is unbiased vector estimation.

[Kairouz, Oh and Viswanath](https://arxiv.org/pdf/1407.1338) establish staircase optimality and the LP reduction. [Holohan et al.](https://arxiv.org/pdf/1605.05510) study extreme points of the local privacy polytope. [Geng and Viswanath](https://arxiv.org/pdf/1212.1186) and [Melbourne, Diaz and Asoodeh](https://arxiv.org/pdf/2601.14597) study optimal additive noise under different input geometries.

[Ghazi et al.](https://arxiv.org/pdf/2102.06062) optimize correct classification under label privacy. Their loss treats an incorrect complete label as a single error. The distance-sensitive action problem here contains more information.

For tournament combinatorics, [Celano, Sieger and Spiro](https://arxiv.org/pdf/2309.07240), September 2023, study the same backward-edge generating polynomial under the terminology of digraph descents. Their Proposition 2.1 includes symmetry and decomposition identities. I did not locate the convex-order extremum in that paper.

For private ranking, I checked [Shang et al.](https://arxiv.org/pdf/1409.6831), [Hay, Elagina and Miklau](https://people.cs.umass.edu/~miklau/assets/pubs/dp/hay17differentially.pdf), [Yan, Li and Liu](https://arxiv.org/pdf/1908.04486), [Alabi et al.](https://arxiv.org/pdf/2112.14652), [Xu, Sun and Cheng](https://arxiv.org/pdf/2301.00841), [private pairwise ranking](https://arxiv.org/pdf/2402.16792), [optimal ranking from pairwise comparisons](https://arxiv.org/pdf/2507.09388), and [improved private rank aggregation](https://arxiv.org/pdf/2511.11319).

These cover aggregation, estimation, or a single-item relocation privacy relation. I found no full-profile Hamming-loss optimum allowing every tournament as output.

The abstract of [Ranking Aggregation with Alternative Scoring under Local Differential Privacy](https://doi.org/10.1145/3813822.3813914) describes LDP-MarkSort and mean estimation for aggregating ratings. I could not read its full text.

The four preference papers in the note use the following privacy units.

| Source | What I verified |
|---|---|
| [RAEM](https://arxiv.org/pdf/2610.37682) | Single-item relocation in the main analysis. Arbitrary rank and profile replacement in Appendix A. |
| [AUP-RLHF](https://arxiv.org/pdf/2502.17515) | User-level preference privacy. Explicit analysis of RR with budget \(\varepsilon/m\). |
| [PROPS](https://arxiv.org/pdf/2508.06783) | Preference-level privacy extended to labelers through composition. |
| [Survey-derived alignment](https://arxiv.org/html/2610.16458v1) | A respondent-level composition statement. An exponential mechanism on empirical response frequencies. |

None of the sections I examined states the tournament extremum.

## 2. Exact pure privacy of softmax voting

### 2.1 Verdict and domain

The formula is correct for every finite \(V\geq2\), \(\tau>0\), and \(0\leq m\leq n\).

The adjacency relation must be precisely the fixed-total simplex relation in the note.

Scale counts by \(\tau\). Write the old and new vectors as \(p,q\). Both have total \(a\). Their total positive change equals their total negative change and is at most \(b\).

The exact answer is

\[
\boxed{
\varepsilon_{\rm vote}=
b+\log\frac{e^a+V-1}
{e^{a-b}+e^b+V-2}
}.
\]

### 2.2 Audit of the draft proof

| Step | Finding |
|---|---|
| Restrict attention to a gaining token | Valid. A justification is needed. |
| Bound the loss of the other exponential scores by a single concentrated loss | Valid. A finite-sum product inequality suffices. |
| Bound the denominator using the largest reduced count | Valid when the numerator increment is nonnegative. The other sign gives the separate \(e^s\) bound. |
| Monotonicity in \(t,D,s\) | Valid with the other variables fixed. |
| Substitute \(D=m\) and \(t=n-u-m\) | The written justification is incomplete. Increasing \(D\) changes the feasible upper bound on \(t\). |
| Last cross multiplication | Both coefficients in the note are correct. |
| Real and integer counts | Same maximum when \(n,m\) are integers. |
| Comparison with H1 | Correct, including strictness for \(V\geq3\) and \(m>0\). |

The following proof resolves the dependency between \(t\) and \(D\).

### 2.3 A finite-sum proof suitable for formalization

**Step 1. Reduce the output and the direction.**

For each output \(i\),

\[
R_i=\frac{\Pr_q(i)}{\Pr_p(i)}
=e^{q_i-p_i}\frac{\sum_j e^{p_j}}{\sum_j e^{q_j}}.
\]

The second factor is independent of \(i\). Choose \(y\) maximizing \(q_i-p_i\).

The sum of all changes is zero. Hence \(s=q_y-p_y\geq0\).

Put \(u=p_y\). Let

\[
D=\sum_{j\ne y}(p_j-q_j)_+.
\]

Then \(0\leq s\leq D\leq b\).

Define

\[
S'=\sum_{j\ne y}e^{p_j},\qquad
S=\sum_{j\ne y}e^{q_j}.
\]

The required ratio is

\[
R_y=e^s\frac{e^u+S'}{e^{u+s}+S}.
\]

**Step 2. Concentrate the losses.**

If \(D=0\), both vectors coincide.

Otherwise, let \(L=\{j\ne y:p_j>q_j\}\), and choose

\[
t=\max_{j\in L}q_j.
\]

For \(j\in L\), put \(d_j=p_j-q_j\).

For nonnegative \(z_1,\ldots,z_k\),

\[
\sum_{\ell=1}^k(e^{z_\ell}-1)
\leq e^{\sum_\ell z_\ell}-1.
\]

Induction uses

\[
e^{x+y}-1-(e^x-1)-(e^y-1)
=(e^x-1)(e^y-1)\geq0.
\]

Consequently,

\[
S'-S
\leq \sum_{j\in L}e^{q_j}(e^{d_j}-1)
\leq e^t(e^D-1).
\]

Write \(W=V-2\). The maximizing reduced token contributes \(e^t\). Every remaining token contributes at least \(1\). Thus

\[
S\geq e^t+W.
\]

The old counts on the losing tokens have sum at least \(t+D\). Therefore

\[
t+D\leq a-u.
\]

Every step uses finite sums and elementary exponential identities.

**Step 3. Handle the denominator carefully.**

Set \(X=e^u\), \(T=e^t\), \(C=e^D\), \(Z=e^s\).

Then

\[
R_y\leq Z\frac{X+S+T(C-1)}{XZ+S}.
\]

If \(T(C-1)\leq X(Z-1)\), this is at most \(Z\leq e^b\).

Otherwise, the fraction decreases in \(S\). Substitute \(S=T+W\). This gives

\[
R_y\leq F(t,D,s)
=e^s\frac{e^{t+D}+W+X}{e^t+W+Xe^s}.
\]

**Step 4. Maximize in the correct order.**

For fixed \(t,D\), the expression is increasing in \(s\). This follows by cross multiplication from monotonicity of \(Z/(c+XZ)\) for \(c>0\).

For fixed \(D,s\), it is increasing in \(t\). The relevant cross-product coefficient is

\[
e^D(W+Xe^s)-(W+X)
=W(e^D-1)+X(e^{D+s}-1)\geq0.
\]

Set \(s=D\). Then set \(t=a-u-D\). This yields

\[
R_y\leq
\frac{e^D(e^{a-u}+W+X)}
{e^{a-u-D}+W+Xe^D}.
\]

Divide the denominator and numerator by \(e^D\):

\[
R_y\leq
\frac{e^{a-u}+W+X}
{e^{a-u-2D}+We^{-D}+X}.
\]

The denominator decreases in \(D\). We may now replace \(D\) by \(b\).

This is the missing constrained monotonicity argument. It remains valid algebraically even when \(a-u-b<0\).

**Step 5. Maximize over the initial count of the selected token.**

Let \(A=e^a\) and \(B=e^b\). The remaining inequality is

\[
B\frac{A/X+W+X}{A/(BX)+W+BX}
\leq B\frac{A+W+1}{A/B+W+B}.
\]

All denominators are positive.

After cross multiplication and cancellation, the coefficient of \(W\) in the difference is

\[
A(1-1/X)(1-1/B)+(X-1)(B-1).
\]

The constant term is

\[
A(X-1/X)(B-1/B).
\]

Both are nonnegative because \(X,B\geq1\). The quadratic terms cancel.

The separate bound \(e^b\) is also sufficient because

\[
A+1-A/B-B=(B-1)(A/B-1)\geq0.
\]

This completes the upper bound.

**Step 6. Attainment.**

Choose distinct tokens \(h,y\). Use

\[
p=(a,0,0,\ldots,0),\qquad
q=(a-b,b,0,\ldots,0).
\]

The likelihood ratio for \(y\) is exactly

\[
e^b\frac{e^a+V-1}{e^{a-b}+e^b+V-2}.
\]

These vectors are valid for all real \(a,b\) in the stated domain.

In the original units, the counts are \(n\), \(n-m\), and \(m\). They are integers whenever \(n,m\) are integers. The integer and real maxima therefore coincide.

The same witness is attainable by one-hot probability vectors in the soft-vote model.

### 2.4 Boundaries and comparison with the Lean theorem

* \(m=0\) gives identical input histograms and exact privacy cost zero.
* \(n=0\) forces \(m=0\).
* \(m=n\) gives exactly \(b=a\) for every vocabulary size.
* \(b>a\) is excluded by \(m\leq n\).
* For \(V=2\), direct algebra gives H1 exactly.

For the strict upper bound, put \(A=e^a\) and \(B=e^b\). Then

\[
B(A/B+B+V-2)-(A+V-1)
=(B-1)(B+V-1)>0
\]

for \(b>0\). Hence \(\varepsilon_{\rm vote}<2b\).

The supplied Lean file defines

\[
\varepsilon_{\rm box}
=\log\frac{1+(V-1)e^a}
{1+(V-1)e^{a-2b}}.
\]

At the simplex witness, the old odds against the selected token are \(e^a+V-2\). The H1 proof bounds those odds by \((V-1)e^a\).

Their difference is

\[
(V-2)(e^a-1).
\]

The odds comparison used in `softmax_le_of_boxAdj` is strictly increasing in the old odds whenever \(b>0\). Thus H1 is strictly larger for \(V\geq3\).

This argument also identifies why the fixed-total condition matters.

### 2.5 Numerical maximization

I enumerated 827,460 ordered pairs of integer histograms before applying the temperature choices.

The grid covered:

* \(V=2,\ldots,7\).
* \(n=1,\ldots,8\) for \(V\leq5\).
* \(n=1,\ldots,5\) for the larger vocabularies.
* Every integer \(m\) from \(0\) through \(n\).
* \(1/\tau\in\{0.01,0.1,0.5,1,2,6\}\).

There were 1,296 parameter settings. The largest absolute discrepancy was \(7.11\times10^{-15}\).

For real counts, I used the parametrization

\[
p=(a-b)z+bu,\qquad q=(a-b)z+bv,
\]

with three independently variable probability vectors.

This parametrizes every feasible pair. Their componentwise minimum has mass at least \(a-b\), so an appropriate common part always exists.

I ran six continuous constrained optimizations per setting, over 240 settings. The largest positive excess was \(2.78\times10^{-15}\). The optimizer reached the formula within \(10^{-8}\) in 238 settings. Its largest shortfall was \(9.65\times10^{-7}\).

The exact attainment proof covers the two remaining numerical shortfalls.

| \(V\) | \(a\) | \(b\) | Exact privacy cost |
|---:|---:|---:|---:|
| 1,000 | 10 | 0.5 | 0.972197735 |
| 1,000 | 10 | 5 | 7.878224243 |
| 50,000 | 10 | 1 | 1.214788644 |
| 50,000 | 10 | 0.5 | 0.628196856 |
| 50,000 | 10 | 2 | 2.306985471 |

All five displayed values in the draft are correct.

### 2.6 Prior art

[Dwork and Roth, Theorem 3.10](https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf) gives the classical exponential-mechanism guarantee.

[Durfee and Rogers](https://arxiv.org/pdf/1905.04273), May 2019, explicitly connect Gumbel perturbations with exponential selection. [Dong, Durfee and Rogers](https://arxiv.org/pdf/1909.13830), September 2019, develop bounded-range privacy and composition.

These results control the possible variation of the privacy loss. They do not identify the normalizing-constant extremum over the fixed-total simplex.

[Weggenmann and Kerschbaum](https://arxiv.org/pdf/1805.00904), Section 3.4, give a finite-output improvement using the score range. Theorem 3.4 is the closest direct predecessor of the project's H1 result.

The fixed-total constraint prevents simultaneous maximization of every competing score. The concentrated-loss inequality in Section 2.3 uses precisely this restriction.

I also checked [Zhu and Wang, 2022](https://proceedings.mlr.press/v151/zhu22e/zhu22e.pdf), [Tight End-to-End Accounting for Differentially Private Synthetic Data](https://arxiv.org/html/2610.17249v1), and [Privacy Without Regret](https://arxiv.org/html/2608.26324v1).

The first uses Gumbel selection on histogram gaps. The second develops bounded-range composition through privacy loss distributions and Gaussian DP. The third studies selection from reward-model scores with bounded sensitivity.

I found no occurrence of the stated fixed-total formula.

## 3. Sharding when users have several records

### 3.1 Mathematical statement

Fix \(V\), let \(n>0\), and suppose each person owns at least one record.

For the worst-case histogram model,

\[
f(a,\rho)=\rho a+
\log\frac{e^a+V-1}
{e^{(1-\rho)a}+e^{\rho a}+V-2},
\qquad \rho=m/n.
\]

Thus the parameter depends on the sharding through \(a\) and \(\rho\).

The statement that only \(\rho\) matters requires either fixed normalized temperature \(a\), or calibration to a common exact privacy budget.

At a fixed unnormalized temperature \(\tau\), different values of \(n\) can give different privacy costs even when \(\rho\) agrees.

### 3.2 Monotonicity

Set

\[
A=e^{(1-\rho)a},\qquad
B=e^{\rho a},\qquad
D=A+B+V-2.
\]

The derivative in \(\rho\) simplifies to

\[
\partial_\rho f
=a\frac{2A+V-2}{D}>0
\]

for \(a>0\).

The other derivative is

\[
\partial_a f
=\rho(1-B/D)
+\frac{e^a}{e^a+V-1}
-(1-\rho)A/D.
\]

Since \(e^a\geq A\) and \(B+V-2\geq V-1\),

\[
\frac{e^a}{e^a+V-1}\geq A/D.
\]

Therefore

\[
\partial_a f
\geq \rho(1-B/D)+\rho A/D>0
\]

for \(\rho>0\).

This verifies the draft's derivative calculations.

For every \(\rho>0\),

\[
f(0,\rho)=0,\qquad f(a,\rho)\geq\rho a.
\]

Continuity and strict monotonicity give a unique calibrated \(a\) for every positive target \(\varepsilon\).

The unanimous winning probability is strictly increasing in \(a\). The comparison in the note follows in both directions.

At \(\varepsilon=0\), all designs have the uniform distribution in the infinite-temperature limit. Strict comparison requires \(\varepsilon>0\).

### 3.3 Incidence counting

Let \(d_i\) be the number of shards containing records of person \(i\). Let \(s_j\) be the number of persons represented in shard \(j\).

Then

\[
n\leq\sum_{j=1}^n s_j
=\sum_{i=1}^P d_i
\leq Pm.
\]

Hence

\[
\boxed{\rho\geq1/P}.
\]

Equality requires \(s_j=1\) for every shard and \(d_i=m\) for every person. Those conditions are also sufficient.

For record counts \(k_1,\ldots,k_P\),

\[
\rho_{\rm record}=\frac{\max_i k_i}{\sum_i k_i},
\qquad
\rho_{\rm person}=\frac1P.
\]

The values agree exactly when all \(k_i\) agree.

A split into \(P\) shards that separates one person across multiple shards has \(m\geq2\). It has strictly worse calibrated unanimous utility.

### 3.4 Interpretation limits

The word optimal refers to the stated channel and reference utility.

It does not establish an optimum for teacher accuracy, nonunanimous histograms generated by different teacher populations, training loss, or downstream policy quality.

One can strengthen the utility statement slightly. If two designs produce the same normalized histogram \(c/n\), the smaller-share design uses the larger calibrated \(a\). It consequently assigns more total probability to every strict upper level set of that common histogram.

The exact privacy parameter also presumes the worst-case vote changes are attainable. For fixed trained teachers, the true set of reachable histograms can be smaller.

### 3.5 Prior art and privacy units

| Source | Verified assumption or conclusion |
|---|---|
| [Papernot et al., 2016](https://arxiv.org/pdf/1610.05755) | Disjoint teacher training sets. An individual training example affects one teacher. |
| [Papernot et al., 2018](https://arxiv.org/pdf/1802.08908) | Disjoint sensitive data and Gaussian noisy voting. Different users' data are mentioned as a possible partition. |
| [Private-kNN, 2020](https://openaccess.thecvf.com/content_CVPR_2020/papers/Zhu_Private-kNN_Practical_Differential_Privacy_for_Computer_Vision_CVPR_2020_paper.pdf) | Neighbor votes from private examples. I read indexed passages and the analysis in [Auditing Private Prediction](https://arxiv.org/pdf/2402.09403). |
| [Zhu et al., 2020, Theorem 5](https://arxiv.org/pdf/2010.04851) | Separate agent-level and instance-level guarantees for federated aggregation. |
| [Individualized PATE, 2023](https://petsymposium.org/popets/2023/popets-2023-0010.pdf) | Proposition 2 analyzes the effect of placing copies of a record in several teachers. |
| [SubMix, 2022](https://arxiv.org/pdf/2201.00971) | The partition contains each person's entire corpus within one part. A part may contain multiple users. |
| [Wu et al., 2023](https://arxiv.org/pdf/2305.01639) | Disjoint exemplar subsets and a one-example adjacency relation. |
| [Duan et al., 2023](https://arxiv.org/pdf/2305.15594) | Disjoint prompts ensure that one private example affects one teacher. |
| [Tang et al., 2023](https://arxiv.org/pdf/2309.11765) | Aggregation of private prediction vectors. The exponential-noise branch rescales each vector by its maximum. |
| [Amin et al., 2024](https://arxiv.org/pdf/2407.12108) | Add/remove adjacency for an example or prompt. Clipped logit aggregation. |
| [PMixED, 2024](https://arxiv.org/pdf/2403.15638) | Explicit discussion of group privacy and virtual clients. Each user's data can be confined to one subset. |
| [InvisibleInk, 2025](https://arxiv.org/pdf/2507.02974) | Replace-by-null adjacency. User-level DP is identified as a further direction. |
| [Private PoEtry, 2026](https://arxiv.org/pdf/2602.05012) | A changed in-context example and clipped log-probability aggregation. |

The statement that each shard contains exactly one person is stronger than the usual disjoint-user requirement.

The survey-alignment paper [2610.16458](https://arxiv.org/html/2610.16458v1) is a particularly direct application of Claim 2. Section 4.1 uses empirical frequency as utility and \(1/n_i\) as sensitivity. Its exponential mechanism reduces to sampling with weights \(e^{\varepsilon c_k/2}\).

I read the project's C1 and C2 statements as well. They already supply the touched-shard sensitivity principle and the benefit of keeping groups together.

The incidence argument is elementary. The exact threshold at matched privacy budgets is a direct consequence of the new histogram formula. I found no independent source stating that threshold together with the complete equality characterization.

## 4. Exact RAEM privacy

### 4.1 Verification against the paper

I checked the actual release definition in Section 4 of [Chen et al., v3](https://arxiv.org/html/2610.37682v3), the adjacency definitions in Appendix A, and Theorem B.2.

The mechanism releases a fixed-size binary vector. Exactly \(B\) entries are one. The server receives the public prompt, candidate responses, and that vector.

The utility is

\[
U(\phi,z)=
\sum_i z_i\left(B+\frac12-r_i(\phi)\right).
\]

The actual v3 mechanism uses

\[
Q(z\mid\phi)=\frac{e^{\eta U(\phi,z)}}{Z_\phi},
\qquad
\eta=\frac{\varepsilon}{\max(B,m-B)}.
\]

The parameter domain in Theorem B.2 is \(m\geq2\), \(1\leq B\leq m-1\), and \(\eta\geq0\).

The v3 proof explicitly establishes that the normalizer is invariant under ranking permutations.

I separately examined the mechanism equations in [v1](https://arxiv.org/html/2610.37682v1). Its release equation uses \(\varepsilon/(2\Delta)\). The version distinction is real.

### 4.2 Exact privacy proof

For fixed \(z\), the selected ranks constitute a \(B\)-element subset of \(\{1,\ldots,m\}\).

The greatest utility is

\[
U_{\max}
=B(B+1/2)-\frac{B(B+1)}2
=\frac{B^2}{2}.
\]

The smallest is

\[
U_{\min}
=\frac{B^2}{2}-B(m-B).
\]

The utility range is exactly \(B(m-B)\).

Since the normalizer is constant,

\[
\log\frac{Q(z\mid\phi)}{Q(z\mid\phi')}
=\eta[U(\phi,z)-U(\phi',z)].
\]

Both extrema occur for the same output \(z\). Place its selected items first in one ranking and last in the other.

Thus

\[
\boxed{
\varepsilon_{\rm rank}
=\eta B(m-B)
=\min(B,m-B)\varepsilon.
}
\]

For \(N\) independent releases of equal shape,

\[
\boxed{
\varepsilon_{\rm user}
=N\min(B,m-B)\varepsilon.
}
\]

The more general formula is the sum of the individual exact costs. Simultaneous attainment follows from unrestricted profile replacement.

For \(m=8,B=4\), the exact cost is \(4\varepsilon\). Appendix A.3 gives the general composition bound \(7N\varepsilon\) for \(N\) such lists.

### 4.3 Optimal utility at rank-level privacy

The draft's additional utility calculation is correct.

For fixed rank-level budget \(4\), I enumerated all 70 subsets of size four from eight candidates.

| Mechanism | Expected utility divided by maximum utility |
|---|---:|
| Best two-level utility threshold | 0.636070546 |
| RAEM calibrated to exact rank-level privacy | 0.354747974 |

I also checked the utility ranges for \((4,2),(5,2),(8,2),(7,6)\).

The optimality proof follows directly from the column argument in Claim 1. The ranking group acts transitively on the output subsets. A fixed output sees the same distribution of utility over uniformly random rankings as every other output.

This is another application of Ravi's Lemma 14.

### 4.4 Prior art and citations

The paper's Theorem B.2 already gives the difficult structural identity needed for the exact calculation. Taking the unrestricted range of a linear rank sum completes the deduction.

I therefore classify the result as **FOLLOWS EASILY FROM A NAMED SOURCE**.

OpenAlex returned one citing work for the RAEM record during my search. It was [Privacy Protection in Self-Evolving Personal Agents](https://arxiv.org/html/2611.26983v1), 20 November 2026.

I checked its discussion, bibliography, and evidence table concerning RAEM. It explicitly recognizes the limitation of single-item relocation privacy. I found no exact rank-level calculation there.

Semantic Scholar returned a rate-limit error. The citation search is incomplete.

The RAEM authors revised their paper six days before this review. They explicitly identify tight user-level analysis as future work. The probability of independent rediscovery is high.

## 5. Exact permute-and-flip privacy on the simplex

### 5.1 The missing upper bound

**The conjecture is correct.** The same extremal pair works throughout \(0\leq b\leq a\).

Define

\[
J_V(t,h)=\int_0^h(1-v)(1-ve^{-t})^{V-2}\,dv.
\]

Then the exact answer is

\[
\boxed{
\varepsilon_{\rm PF,vote}
=2b+\log
\frac{J_V(a-b,\min(1,e^{a-2b}))}
{J_V(a,1)}
}.
\]

For \(2b\leq a\), this is the formula in the note.

For \(2b>a\), the shorter upper integration limit accounts for the selected token becoming the leader.

### 5.2 Integral representation

Use scaled counts. Let the selected token have score \(u\), and let its competitors have scores \(z_1,\ldots,z_{V-1}\).

[Ding et al., Theorem 5](https://arxiv.org/pdf/2105.07260) identifies permute-and-flip with selection after adding independent exponential noise.

Conditioning on the selected token's noise gives

\[
P(u,z)=e^u\int_0^{e^{-u}}
\prod_j(1-ve^{z_j})_+\,dv.
\]

This is also the integral representation underlying H2 in the supplied background.

The probability increases with the selected token's score and decreases with every competing score.

### 5.3 Reduce to transfers entirely into the selected token

Fix the selected token \(y\).

Let its old score be \(u\). For every competitor write its old score as \(z_j+d_j\), where \(z_j\) is the componentwise minimum of its old and new scores.

Then \(d_j\geq0\). Let \(D=\sum_jd_j\leq b\).

The new selected score is at most \(u+D\). The new competitor scores are at least \(z_j\).

By monotonicity,

\[
\frac{P_{\rm new}(y)}{P_{\rm old}(y)}
\leq
\frac{P(u+D,z)}{P(u,z+d)}.
\]

The pair on the right is feasible. Its total score is \(a\).

This reduction handles a decreasing selected token as well.

### 5.4 Concentrate the transfer on one competitor

Choose \(t=\max_jz_j\).

For two competitors with base scores \(t\geq z\), suppose their extra old scores are \(p,q\geq0\).

Pointwise in \(v\),

\[
\begin{aligned}
&(1-ve^{t+p})_+(1-ve^{z+q})_+\\
&\quad\geq
(1-ve^{t+p+q})_+(1-ve^z)_+.
\end{aligned}
\]

If the right side vanishes, this is immediate. Otherwise all factors are positive. Expansion gives the difference

\[
v(e^q-1)(e^{t+p}-e^z)\geq0.
\]

Repeated application moves every extra old score onto the largest base competitor. This can only decrease the old selection probability. The new selection probability remains unchanged.

It therefore suffices to bound

\[
e^D
\frac{\displaystyle\int_0^{e^{-(u+D)}}
(1-ve^t)_+G(v)\,dv}
{\displaystyle\int_0^{e^{-u}}
(1-ve^{t+D})_+G(v)\,dv},
\]

where

\[
G(v)=\prod_{j=1}^{V-2}(1-ve^{z_j})_+,
\qquad
t+D+u+\sum_jz_j=a.
\]

### 5.5 Monotonicity in the largest competing score

This is the main step.

Define

\[
F_c(t)=\int_0^{e^{-c}}(1-ve^t)_+G(v)\,dv.
\]

I claim that

\[
\frac{F_{u+D}(t)}{F_u(t+D)}
\]

is nondecreasing in \(t\), holding \(u,D,G\) fixed.

Substitute \(r=e^t v\). Differentiation of the original integral gives

\[
-\frac{\partial}{\partial t}\log F_c(t)
=
\mathbb E_{\nu_{c,t}}\frac{r}{1-r},
\]

where \(\nu_{c,t}\) has density proportional to

\[
(1-r)G(re^{-t})
\mathbf1_{0\leq r\leq\min(1,e^{t-c})}.
\]

The moving boundary contributes zero whenever it comes from the positive-part factor. One-sided derivatives give the same conclusion at a crossing.

Compare \(\nu_{u,t+D}\) to \(\nu_{u+D,t}\).

The first distribution has a weakly larger upper endpoint. On their common positive support, its unnormalized density ratio is

\[
\frac{G(re^{-t-D})}{G(re^{-t})}.
\]

Each factor of this ratio has the form

\[
\frac{1-\alpha r}{1-\beta r},
\qquad 0\leq\alpha\leq\beta,
\]

and is nondecreasing in \(r\).

The density ratio is therefore nondecreasing. The first distribution gives a larger expectation to every increasing function. In particular, this holds for \(r/(1-r)\).

For completeness, the expectation comparison follows by integrating the nonnegative product

\[
(h(r)-h(s))
[f_1(r)f_0(s)-f_0(r)f_1(s)]
\]

over \(r>s\), with \(h\) increasing and \(f_1/f_0\) increasing.

Consequently,

\[
\frac{\partial}{\partial t}
\log\frac{F_{u+D}(t)}{F_u(t+D)}
\geq0.
\]

This proves the claim.

Since \(t\leq a-D\), we can increase \(t\) to \(a-D\) in this upper-bound expression. The intermediate expression is an analytic bound. It need not represent another feasible histogram.

### 5.6 Remove the old selected score

After setting \(t=a-D\), the denominator contains the factor

\[
(1-ve^a)_+.
\]

Its effective upper endpoint is \(e^{-a}\). Since \(u\leq a\), the separate upper endpoint \(e^{-u}\) has no effect.

Reducing \(u\) to zero leaves the denominator unchanged and increases the numerator.

We have reached

\[
e^D
\frac{\displaystyle\int_0^{e^{-D}}
(1-ve^{a-D})_+G(v)\,dv}
{\displaystyle\int_0^1(1-ve^a)_+G(v)\,dv}.
\]

### 5.7 Remove the other competing scores

Let

\[
G_0(v)=(1-v)^{V-2}.
\]

On positive support,

\[
\frac{G_0(v)}{G(v)}
=\prod_j\frac{1-v}{1-ve^{z_j}}
\]

is nondecreasing.

The numerator kernel divided by the denominator kernel on the latter's support is

\[
\frac{1-ve^{a-D}}{1-ve^a}.
\]

This too is nondecreasing. The numerator may have additional support beyond \(e^{-a}\).

The same cross-product expectation comparison shows that replacing \(G\) by \(G_0\) increases the ratio.

The resulting expression is exactly the ratio for the pair

\[
(a,0,0,\ldots,0)
\quad\longrightarrow\quad
(a-D,D,0,\ldots,0).
\]

Increasing \(D\) increases the selected token's probability and leaves the original histogram unchanged. Thus the maximum is attained at \(D=b\).

This proves the upper bound and simultaneous attainment.

### 5.8 Evaluate the extremal pair

The old selected probability is

\[
e^{-a}J_V(a,1).
\]

The new selected probability is

\[
e^{2b-a}J_V(a-b,\min(1,e^{a-2b})).
\]

Their log ratio is the formula in Section 5.1.

For \(V\geq3\) and \(b>0\),

\[
J_V(a-b,\min(1,e^{a-2b}))
<J_V(a,1).
\]

Hence the exact privacy cost is strictly below \(2b\).

For \(V=2\) and \(2b\leq a\), it is exactly \(2b\). For \(V=2\) and \(2b>a\), the expression reduces to the binary H2 formula.

For \(b=0\), it vanishes.

At \(b=a\), the extremal pair simply exchanges the unanimous winner and the selected token.

### 5.9 Independent numerical tests

I used Gauss-Legendre quadrature of sufficient order to integrate the polynomial representation of the selection probabilities exactly in real arithmetic.

The integer enumeration covered the same 1,296 settings as Claim 2. The largest discrepancy between the global maximum and the unanimous-transfer witness was \(3.55\times10^{-15}\).

I separately tested 283,500 real-count neighbor pairs. These included both sides of \(2b=a\), vocabulary sizes up to 25, and concentrated as well as diffuse histograms.

The largest excess over the proposed expression was \(9.72\times10^{-17}\). The largest discrepancy between the integral formula and direct evaluation of the witness was \(6.67\times10^{-15}\).

For \(V=1000,n=100,m=50,\tau=10\), high-precision integration gives

\[
\varepsilon_{\rm PF,vote}
=8.64098676279088582265.
\]

The softmax value is \(7.878224242954895\).

### 5.10 Prior art

[McKenna and Sheldon](https://arxiv.org/pdf/2010.12603) give the regular-mechanism privacy inequalities and discuss tightness for sufficiently disadvantaged candidates.

[Ding et al.](https://arxiv.org/pdf/2105.07260) give the exponential-noise equivalence used above.

[Tang et al.](https://arxiv.org/pdf/2309.11765), Algorithm 1, lines 14 and 15, normalize the individual vectors by their maximum before exponential perturbation. That produces a different feasible score domain. The fixed-total constraint used in this proof does not hold there.

I searched separately for tight privacy analysis of exponential-noise selection, histogram voting, permute-and-flip, private top-\(k\), and noisy maximum selection.

I found no source proving the simplex extremal pair or the displayed integral ratio. The additional upper-limit formula for \(2b>a\) also appears absent from the sources examined.

## 6. The printed Gaussian guarantee in DP-ICL

### 6.1 The statement in the paper

I checked [Wu et al., arXiv v2, Appendix B.1](https://arxiv.org/pdf/2305.01639) and the [ICLR 2024 proceedings version](https://proceedings.iclr.cc/paper_files/paper/2024/file/572cd21bd5dea96b065476b77d21b3c6-Paper-Conference.pdf).

Theorem 3 gives

\[
\sigma=\frac{2\sqrt{\log(1.25/\delta)}}{\varepsilon}.
\]

Neither occurrence of the theorem states an upper range for \(\varepsilon\).

Section 3.1 defines independent Gaussian perturbations of each class count followed by the argmax. The proof uses replacement sensitivity \(\sqrt2\), which is correct for the histogram.

[Dwork and Roth, Theorem 3.22](https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf) requires \(0<\varepsilon<1\) for its classical calibration.

[Balle and Wang, Theorems 4 and 8](https://arxiv.org/pdf/1805.06530) establish the large-\(\varepsilon\) limitation and give exact Gaussian calibration.

### 6.2 Exact calculation for the released class

Let \(g\) be the count difference in favor of the first class. Its probability of winning is

\[
p(g)=\Phi\left(\frac{g}{\sqrt2\sigma}\right).
\]

A single vote replacement can change the gap from \(g\) to \(g-2\).

The privacy deficit for the event that the first class wins is

\[
D(g)=
\Phi\left(\frac{g}{\sqrt2\sigma}\right)
-e^\varepsilon
\Phi\left(\frac{g-2}{\sqrt2\sigma}\right).
\]

Differentiation gives the unique continuous maximizer

\[
g_*=1-\varepsilon\sigma^2.
\]

For integer gaps it suffices to check the adjacent integers, subject to the attainable gap parity for a fixed histogram size.

At \(\varepsilon=12,\delta=10^{-5}\),

\[
\sigma=0.570965775786091.
\]

Choose neighboring histograms

\[
(1,4),\qquad(0,5).
\]

Their gaps are \(-3\) and \(-5\). The winning probabilities of the first class are approximately

\[
0.000101473503385059,\qquad
2.96652229011544\times10^{-10}.
\]

Therefore

\[
\boxed{
D(-3)=5.31919317283025\times10^{-5}
>10^{-5}.
}
\]

This violates the claimed guarantee on the actual released class.

### 6.3 Recomputed values

I used 70 decimal digits of working precision.

| \(\varepsilon\) | Best integer gap | Binary released-class deficit | Full noisy-histogram deficit |
|---:|---:|---:|---:|
| 1 | \(-46\) | \(4.1119383\times10^{-8}\) | \(4.1136920\times10^{-8}\) |
| 3 | \(-15\) | \(2.8696239\times10^{-7}\) | \(3.2239292\times10^{-7}\) |
| 8 | \(-5\) | \(7.1113627\times10^{-6}\) | \(7.9705955\times10^{-6}\) |
| 10 | \(-4\) | \(1.1751836\times10^{-5}\) | \(2.2653744\times10^{-5}\) |
| 12 | \(-3\) | \(5.3191932\times10^{-5}\) | \(5.9416438\times10^{-5}\) |

The full histogram values come from the exact Gaussian formula

\[
\delta_{\rm G}
=
\Phi\left(\frac{\Delta}{2\sigma}
-\frac{\varepsilon\sigma}{\Delta}\right)
-e^\varepsilon
\Phi\left(-\frac{\Delta}{2\sigma}
-\frac{\varepsilon\sigma}{\Delta}\right),
\quad \Delta=\sqrt2.
\]

The binary deficits are exact maxima over integer gaps when the histogram size is free to vary. For more classes, these values give lower bounds through the binary instances.

At privacy budgets \(1,3,8\), the full noisy histogram passes the requested \(\delta=10^{-5}\) test. Postprocessing therefore proves the same guarantee for its argmax.

The paper reports those classification budgets and describes PRV accounting in the appendix. The counterexample concerns the unrestricted theorem. I have not audited the complete experimental accounting implementation.

### 6.4 Prior art

The mathematical source of the failure is well established by Balle and Wang.

The specific binary vote example is an elementary consequence of Gaussian differencing and thresholding. I found no earlier publication identifying these numerical violations in Wu et al.'s Theorem 3.

[Lebensold, Precup and Balle, 2024](https://arxiv.org/pdf/2402.06137) study tight privacy guarantees for Gaussian selection under bounded query answers. Their analysis is also relevant to the distinction between a released noisy vector and a selected class.

## 7. Search coverage and limitations

### Project materials

I read all sections of `research_notes/DP LLM 训练近期顶会论文调研/scan5_post_training.md`.

I read Section 3 of `docs/离散高斯、解码、抽样率与审计.md`, including the additional truncation subsection present during this review.

I read all of `DPLean/Selection/BoxSoftmax.lean`. I also checked the C1 and C2 statements in `docs/新结论.md`.

I did not use the existing referee report or the note author's numerical outputs as evidence.

The independent scripts are `scratch/night6/codex_post/rank.py` and `scratch/night6/codex_post/vote.py`. They ran with the requested scientific Python libraries in an existing uv environment.

I made no project changes outside that directory. I did not run `lake build`. I did not save downloaded papers or PDFs.

### Paper coverage

I retrieved and searched the complete 1,502-line HTML text of Ravi's [2612.28090](https://arxiv.org/html/2612.28090v1), including the appendices and bibliography. I examined the decision problem, staircase reduction, ratio bound, symmetry theorem, and their proofs in detail. I scanned the remaining results and proof sections for relevance. I did not independently verify its unrelated computational hardness proofs.

I read the RAEM v1 and v3 release equations, the v3 adjacency definitions, the item-level proof, its normalizer argument, and the rank-level and user-level discussion. I checked the official repository README and training entry point. I did not verify the internal sampling implementation.

I examined Wu et al.'s mechanism definition, Theorem 3 and proof, classification settings, and accountant discussion in the arXiv version. I checked the corresponding theorem in the conference version.

For the other directly linked papers in Sections 1 through 6, I read relevant definitions, theorem statements, mechanism descriptions, proofs, or indexed passages. I did not read every page of those papers.

Additional sources examined in the second search included [Kalantari, Sankar and Sarwate](https://arxiv.org/pdf/1601.06426), [the relationship between privacy and Hamming distortion](https://arxiv.org/pdf/1402.3757), [Hot PATE](https://arxiv.org/pdf/2312.02132), [symmetry in private estimation](https://arxiv.org/pdf/2603.27572), and [private sparse reward estimation](https://arxiv.org/pdf/2610.30099).

I examined the abstract and sensitivity discussion of [Soft Voting for Policy-Aware Private Data Synthesis](https://arxiv.org/html/2610.11285v1). Its policy-restricted substitution problem differs from the fixed-total selection problem.

### AI-assisted sources

| Source | Coverage |
|---|---|
| [Continuable Intelligence](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results) | I checked all 202 problem folder names against the current catalogue, including the 18 entries added on 23 December. I searched the catalogue descriptions for the relevant mathematical subjects. |
| [mfine15/dp-theory-verified](https://github.com/mfine15/dp-theory-verified) | I checked the repository tree and all 32 manuscript titles. I examined the abstracts and relevant text of papers 22, 28, and 31. |
| [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers) | I read the repository documentation and inspected the library structure, including the InformationTheory tree and its differential privacy entries. Full recursive enumeration was incomplete. |
| [Drew Stone research](https://drewstone.github.io/research/) | I read the research index and its listed result descriptions. |
| Zenodo | I searched records created from 24 September through 24 December 2026. I examined three targeted result sets containing 15, 41, and 42 matches before deduplication. |

The relevant Continuable Intelligence catalogue entry concerns privacy curves for subsampled Gaussian mechanisms. Its stated result concerns the ordering and crossing of privacy curves.

The mfine15 preference manuscript studies sampling privacy after Gaussian-noise training. Its abstract and softmax passages do not state the annotator ranking theorem or the fixed-total vote formula.

The nearest Zenodo record was [The cost of adaptive choice in bounded-range differential privacy](https://zenodo.org/records/25136479), dated 12 December 2026. I read its API metadata and abstract. It concerns adaptive composition.

I also inspected the abstracts of [Optimal Categorical Channels and Critical Minimax Risk](https://zenodo.org/records/24484163), [The Critical Rényi Order for Sharp Minimax Channel Design](https://zenodo.org/records/24063702), and [Sharp hypercontractivity for channels with bounded likelihood ratio](https://zenodo.org/records/25556509). Their objectives concern information measures or channel inequalities.

I found no exact collision in the inspected AI-assisted materials.

### Not read

* **eprint.iacr.org: not read.**
* **OpenReview: not read.**
* **Project Euclid: not read.**
* Google Scholar citation pages: not read.
* The full text of *Ranking Aggregation with Alternative Scoring under Local Differential Privacy*: not read. I obtained its abstract through OpenAlex.
* The complete original Private-kNN paper: not read. I obtained indexed passages and secondary technical analysis.
* The complete code implementing RAEM sampling: not read.
* Every individual Lean declaration and research note inside the 202 Continuable Intelligence problem folders: not read.
* The separate annual Google DeepMind formal-paper repositories: not comprehensively read.
* Zenodo attachments: not read.
* A complete forward-citation graph for the surveyed papers: not obtained.

The GitHub API returned access errors during some recursive directory requests. Semantic Scholar rate-limited the RAEM citation query. These limitations affect the confidence of the prior-art verdicts. They do not affect the mathematical certificates.

## 8. Value for private language-model training and publication risk

The ranking theorem gives an exact annotator-level benchmark for collecting preference data under pure differential privacy.  
Its strongest potentially original contribution is the tournament convex-order argument that excludes inconsistent labels.  
The two vote-selection formulas give exact per-token calibration for private teacher ensembles, although large privacy gains can coincide with weak consensus utility.  
The sharding comparison and RAEM calculation have immediate practical interpretations, but both are easy to rediscover and the RAEM result has a high collision risk within weeks.  
The complete permute-and-flip extremum has the lowest apparent near-term collision risk among the mathematically distinct results, while downstream improvements in trained language models remain unproved.