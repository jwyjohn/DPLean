> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Claim | True? | New? | Fair? | Level |
| :--- | :--- | :--- | :--- | :--- |
| S-A | Yes, arbitrary independent shift | General statement appears new, close to a published online proof technique | Yes, directed divergence | Solid lemma |
| S-B | Yes, on the positive set | Strict generalization appears new. Weak monotonicity is in the project | Yes for exact profiles | Solid lemma |
| S-C | Yes, upper comparison can be strict | Finite case close to known results. General support theorem below appears new | Yes on the real line | Short note as drafted, workshop main theorem with the generalization |
| S-D | Yes | **No. Public proof and Lean statements dated 5 December 2026** | Yes after the two-direction argument | Remark as a new contribution |
| M-0 | Yes | No | Yes | Remark |
| M-1 | Exclude the empty pattern. Then yes | No exact general statement located. Close cyclic conjecture in 2306.08153 | Yes, with dimension stated | Solid lemma, workshop main theorem with the sharp classification |
| M-2 | Both examples correct | Feasible counterexample appears new | (a) decisive, (b) feasibility only | Short note, workshop main theorem with the schema criterion |
| M-3 | Yes, squared loss as defined | Finite separation appears new. Part of the asymptotics is known | Yes for exact optimization. Fixed-cap divergence concerns a broader regime | Main theorem of a workshop paper with certificates and rates |

## Findings by severity

### 1. Critical for priority. S-D has already been proved in public

The SOTA Project's [research note and Lean project](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/99d5fe0f8f9ecbcbea3342c853abe22b1d46f9ee/problems/subsampled-gaussian-privacy) have [commit date 5 December 2026 UTC](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/99d5fe0f8f9ecbcbea3342c853abe22b1d46f9ee). I checked the history for this path, the note, README and [Lean theorem declarations](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/99d5fe0f8f9ecbcbea3342c853abe22b1d46f9ee/problems/subsampled-gaussian-privacy/lean/SubsampledGaussian/Main.lean). Theorem 1 and main_crossing cover the same parameters. existsUnique_crossing states uniqueness on the nonnegative half-line. Theorem 2 handles the direction of the composed subsampled Gaussian comparison.

The overlap extends to the proof. Lemmas 9 through 13 use expected excess, Ehrhard concavity, an interval of strict tail signs, implied volatility, strict TV at zero and the far tail. Lemma 11(a) already implies weak monotonicity for their products by choosing a matching lognormal. Their source of strictness uses a positive likelihood-ratio floor and a far-tail comparison. The note does not state the arbitrary-shift classification below. The draft's extension to smaller rates follows with very little change from their Lemma 13. An independent Lean proof of S-D has no first-proof claim on this evidence. I did not rebuild their code.

### 2. Major for scope. What the authors actually asked

* **Chua et al.** [ICML 2024, §§2–4, Theorem 4.2 and Conjecture 4.3, pp. 5–7](https://arxiv.org/pdf/2403.17673#page=5) ask whether one nonnegative threshold works for every fixed positive noise scale and integer T greater than one, with the deterministic profile strictly higher below the threshold and strictly lower above it. The later [journal treatment, Conjecture 3.3](https://storage.googleapis.com/lacuna-pdfs-lunar-airport-385023/pdfs/49/40/49400e340c2f682dd01db70314ee087e3231f3ceedc6c9fa78e16b07c7beae3f.pdf#page=12) repeats this. These are tight **ABLQ** profiles under zero-out adjacency, taking a maximum over both orders. For a directed profile h, the reverse at ε is \(1-e^\varepsilon+e^\varepsilon h(-\varepsilon)\). The GDP identity and monotonicity give reverse implied parameter \(\mu(-\varepsilon)\le\mu(\varepsilon)\) for ε nonnegative. Thus the displayed directed formulas in S-D do give the authors' profiles there. Deterministic batching has equal directions. This closes the source-level implication. The crossing says nothing automatically about equality of the privacy guarantees of post-processed trained models. Matching two loose upper bounds also gives no crossing theorem.
* **Pillutla et al.** [Definitions 3.12–3.14, Problem 4.6, Conjecture 4.7, pp. 156–157, and Question 5.6, pp. 189–190](https://arxiv.org/pdf/2506.08201) keep the within-pattern off-diagonal zeros throughout. They ask whether relaxing each diagonal sum from equality to an upper bound preserves the equality solution for every schema and workload, then ask for conditions on both. A question has no truth value. M-2(a) disproves the conjecture and answers the universal part of the question negatively. Definition 3.12 permits the six pairs as the schema itself. They cover the indices, have common size, and admit a strictly positive definite equality solution. By allowing zero contributions they induce exactly the stated at-most-two adjacency. This is a genuine prefix-sum counterexample even under a feasibility presupposition. Definition 3.14 literally includes smaller sets. Passing to inclusion-maximal patterns preserves adjacency, sensitivity, zeros and inequalities, but changes the equalities. The authors distinguish equal-cardinality schemas from general Min-Sep on p. 159 and use a separate column-normalization heuristic in Problem 4.8. Neither the singleton objection nor (b) alone disproves a conditional optimality claim.
* **Kalinin et al.** [ICLR 2026, §§2–4, especially p. 7](https://arxiv.org/pdf/2505.12128#page=7) conjecture, immediately after discussing larger BandMF widths, that bandwidth b in a lower triangular matrix always suffices for optimal multi-epoch participation. The wording is informal. Their definition of optimal factorization on p. 5 and their BandMF comparison make exact minimum expected error with strategy C the natural reading. Equation (5) allows at most k indices separated by at least b. Bandwidth counts the main diagonal. This concerns C itself, separately from the inverse used by BISR. The first and third counterexamples even satisfy \(n=bk\), use their own \((\alpha,\beta)=(1,0)\) workload, and work in every positive model dimension and for the absolute-value bound in (5). This is a real disproof of exact attainment. Their Theorem 3 specializes to \(k=\lceil n/b\rceil\). The divergence for fixed b and k does not apply along that sequence. Their rate result survives. The gain at (4,2,2) is only about 0.00162% in RMSE, compatible with their empirical observation.

### 3. Major for proof completeness. Exact finite witnesses

All objectives below are unnormalized **squared** loss. Up to common noise and dimension factors, the paper's RMSE is the square root after division by n. The phrase “exact SDP” describes a formulation. Floating point outputs alone prove no strict separation. M-0 needs a uniform upper bound on its second trace for the whole restricted feasible set. A rational Gram matrix suffices for a primal witness. Its reverse Cholesky factor can have irrational entries.

With \(k=2\), the exact squared sensitivity for a pair is \(G_{ii}+G_{jj}+2|G_{ij}|\), by aligning or opposing two unit vectors. All indices in these examples belong to a pair. For any lower triangular C with b bands, \(G=C^\top C\) vanishes at distances at least b. Conversely eliminate the last index of such a positive definite G by subtracting the outer product of the last row of C, obtained by dividing the last row of G by \(\sqrt{G_{nn}}\). The Schur complement stays positive definite, and fill is confined to the last \(b-1\) remaining indices. Induction gives precisely the required factorization. Ordinary lower Cholesky in the order \(G=LL^\top\) alone would give the wrong orientation.

The following intervals are rounded **outward**, with exact rational comparisons in certify.py on certificates.json.

| \((n,b,k)\) | All strategies | b bands, diagonal inequalities | b bands, all maximal diagonal equalities |
| :--- | :--- | :--- | :--- |
| (4,2,2) | [14.629883546, 14.629883547] | [14.630358405, 14.630358406] | |
| (5,2,2) | [21.283653959, 21.283653960] | [21.543336336, 21.543336337] | [21.672810387, 21.672810388] |
| (6,3,2) | [25.201243398, 25.201243399] | [25.205535677, 25.205535678] | |
| (10,2,2) | [63.089152801, 63.089152802] | [70.672441832, 70.672441833] | |

The first unrestricted value rounds to 14.629884 at six decimals. For each record the verifier proves positivity by leading minors, feasibility by pair checks, and computes the primal trace exactly. For the lower bound write the linear constraints as \(\langle H_j,M\rangle\le1\) or equalities. For pairs use both signs of \((e_i\pm e_j)(e_i\pm e_j)^\top\), or just the two diagonal units in the banded problem. Given rational R and weights y, nonnegative on inequalities, erase forced-zero positions of \(R^\top R-\sum y_j H_j\) to obtain E. Every feasible M has \(|M_{ij}|\le1\) by coverage and positivity. Therefore
\[
 f(M)\ \ge\ {\langle A,R\rangle_F^2\over \sum_j y_j+\sum_{ij}|E_{ij}|}.
\]
optimize.py uses an SDP, Newton refinement and linear programming to find the data. The verifier is independent of the numerical solver.

**Small exact proof of M-3.** For \(n=4,b=k=2\), take
\[
 G={1\over1000}\begin{pmatrix}585&271&0&3\\271&591&164&0\\0&164&415&147\\3&0&147&409\end{pmatrix},
\quad R=\begin{pmatrix}
2262240&-1200668&543764&-194705\\
1061573&1388077&-628638&225096\\
1605336&215675&2675598&-958050\\
1410631&635477&1492451&1883300
\end{pmatrix}.
\]
All pair budgets are one and G is entrywise nonnegative. Its leading minors are \(117/200,136147/500000,1945357/20000000,1354295387/40000000000\). Write \(W=R^\top R,\ d_i=W_{ii}\), indexed from zero. For any normalized banded competitor M, \(M_{22}\le1-M_{00}\), \(M_{11}\le1-M_{33}\), and \(M_{00}+M_{33}\le1\). Since \(d_0\ge d_2,d_3\ge d_1\), the diagonal contribution is at most \(\max(d_0+d_1,d_2+d_3)\). Add \(2\sum_i|W_{i,i+1}|\) for the off-diagonals. M-0 now gives
\[
 f(G)={19813241800\over1354295387}
 <{214047375208164\over14630361773807}\le f(M).
\]
There is no dependence on a relaxation gap. The certificate also works for the nonnegative-Gram interpretation. By continuity the strict inequality persists for sufficiently small positive momentum, using the same G, R and denominator.

**Small exact proof of M-2(a).** The triangle on 0,2,4 forces each weight to \(1/2\), and the other two follow from the remaining edges. The banded competing G has diagonal \((54,54,46,46,46)/100\) and first off-diagonal \((27,17,19,15)/100\). Its pair sums are at most one. Take
\[
R=\begin{pmatrix}
2859&-1695&715&-325&106\\1164&1650&-696&316&-103\\
1879&238&2352&-1068&347\\1554&879&968&1797&-584\\1660&671&1418&865&1719
\end{pmatrix}.
\]
Now the trace cap is \(\operatorname{tr}(W)/2+2\sum_i |W_{i,i+1}|\). The exact comparison is
\[
 f(G)={1340153750\over62205057}
 <{469718929\over21681744}\le f(M_{\rm equal}).
\]
small.py checks both small proofs. For (b) the complete solution for the four maximal sums is \((1-t,1-t,0,t,t)\). The zero diagonal contradicts positive definiteness. For literal at-most-k families an empty set already forces \(0=1\), and singletons plus any pair also contradict equality. For a still smaller feasible example take every two-subset of three, \(A=\operatorname{diag}(2,1,1)\). The zeros force a diagonal matrix. Equality costs 12, and \(\operatorname{diag}(3,2,2)/5\) costs \(35/3\).

### 4. Hypotheses and remaining proof checks

**M-0 and M-1.** Assume \(n\ge1\), nonempty patterns forming a partition, and positive model dimension. Disjointness and coverage alone allow adjoining the empty pattern, which destroys feasibility. Dimension zero makes sensitivity zero. For M-0, A and R may be rectangular of the same shape with n columns. The Frobenius product of \(AC^{-1}\) and \(RC^\top\) is exactly \(\operatorname{tr}(AR^\top)\), and cyclicity gives the second squared norm. Equality means linear dependence, including a zero factor. For nonzero A this is \(R=tA(C^\top C)^{-1}\).

Put \(W=A^\top A\). For full column rank A, \(f(M)=\operatorname{tr}(WM^{-1})\) is strictly convex. Its first derivative in direction H is \(-\langle M^{-1}WM^{-1},H\rangle\), its second derivative is \(2\|AM^{-1}HM^{-1/2}\|_F^2\). The **closed** positive semidefinite feasible set is compact by coverage and \(|M_{ij}|^2\le M_{ii}M_{jj}\le1\). Each partition block of size m can start with diagonal \(1/m\). The lower bound \(f(M)\ge\lambda_{\min}(W)/\lambda_{\min}(M)\) keeps a minimizing sequence away from singularity. These arguments give existence and uniqueness.

At \(M_*\), every stated perturbation is feasible for sufficiently small steps of both signs. The off-diagonal derivative carries a harmless factor two. Thus \(N=M_*^{-1}WM_*^{-1}\succ0\) is block diagonal with constant positive diagonal \(\lambda_\pi\) on each block. The normalized blocks are correlation matrices. Their Gram representations fit the stated dimension, and vectors may be chosen separately for each pattern. Multiplying the sensitivity bound by the block weights and summing works because \(\sum_\pi\lambda_\pi=\langle N,M_*\rangle=f(M_*)=\langle A,AM_*^{-1}\rangle>0\). M-0 permits division by that value. Also \(s(M_*)=1\), where \(s(G)\) denotes squared sensitivity. All optimal strategies have \(C^\top C=t M_*,\ t>0\), by M-0 equality and full rank. The normalized optimum is unique. No other minimizers are hidden by the choice of square root.

With incomplete coverage and full rank, adding any positive multiple of an uncovered diagonal unit strictly reduces f while preserving every constraint. No minimizer exists. With at least one covered index, the infimum is the covered problem applied to the covered columns of A. Indeed, writing \(A=BC\), restriction to those columns bounds \(\|B\|_F\) below by the minimum norm decoder for them. A block diagonal strategy with the uncovered block scaled to infinity attains the limit. With no participations privacy cost is zero under the zero-sensitivity convention. A maximum over an empty family needs a convention.

For rank-deficient A the equality of partition **infima** survives in the dimension range below, by replacing W with \(W+\eta I\) and taking \(\eta\downarrow0\). For either feasible set, testing on any fixed feasible matrix proves convergence to the unregularized infimum. Attainment and uniqueness need separate hypotheses. A single block of size two with \(A=\operatorname{diag}(1,0)\) has restricted infimum 1 as \(M_{11}\uparrow1\) in one-based indexing, never attained. For \(A=0\) every feasible matrix minimizes. For general nonzero A at an attained restricted optimum, the same certificate works with semidefinite N, dropping blocks of zero weight. M-0 alone requires no rank hypothesis on A.

**S-A through S-D.** Whiten the coordinates and write \(U=V/s\), \(Z\sim N(0,I)\), \(X(x)=\mathbb E_U\exp(\langle U,x\rangle-\|U\|^2/2)\). Completing the square gives \(0<X(x)\le e^{\|x\|^2/2}\) pointwise. Tonelli gives \(\mathbb E X(Z)=1\). Hölder gives convexity of \(\psi=\log X\) for arbitrary U. For nonzero shift with positive probability, choose a coordinate with a nonzero component with positive probability. Along any line in that coordinate X is strictly convex, so each level has at most two points on the line. Fubini gives atomlessness. A nonconstant finite convex function on the whole space is unbounded above, so \(F(k)=\Pr(\psi(Z)\le k)<1\) for every finite k. On the region \(F=0\) the desired upper comparison for F is automatic. The case \(V=0\) almost surely, including dimension zero, gives \(D(\varepsilon;0)=(1-e^\varepsilon)_+\), strictly below every positive GDP curve at every finite ε.

The two weak implications in the draft force equality on the closed interval. The right derivative of \(\mathbb E(X-c)_+\) is \(-\Pr(X>c)\) by bounded difference quotients, even at atoms. The left derivative uses \(\ge\). For \(Y_\mu=e^{\mu Z_1-\mu^2/2}\), the corresponding call at \(c=e^\varepsilon\) is D. Differentiating in c gives equality of the CDFs on the open interval. The concave probit there agrees with \(k/\mu+\mu/2\). Extending a secant through two interior points gives the claimed upper bound outside the interval, including the zero-CDF region as above. Thus X stochastically dominates \(Y_\mu\). Equality of means gives equality in law by integrating the nonnegative tail difference and using right continuity. The draft's alternative with the increasing minimum is valid too. This proves S-A without boundedness. The local theorem monotone_impliedGDP in DPLean/OneDirection/ImpliedParameter.lean already quantifies over arbitrary probability laws of shifts.

S-B follows by ruling out a second equality on either side. The implied parameter uses the continuous extension at zero. For \(\mu>0\), \(\partial_\mu D=\phi(-\varepsilon/\mu+\mu/2)>0\), and D tends to one at infinity. The directed divergence is strictly below one. Thus it has a unique finite implied parameter, continuous in ε by monotonic inversion. For nonconstant X its zero set is precisely \(e^\varepsilon\le\operatorname{ess\,inf}X(Z)\), possibly empty. Calling it strictly increasing on all of the real line would be wrong in the presence of a positive floor.

In S-C the left endpoint computation includes equality at \(c=p_0\) and strict comparison with D because a positive lognormal puts mass below every positive c. The half-space has null probability \(\Phi(-z)\) and shifted probability \(\Phi(a-z)\). Its likelihood ratio is at least \(e^{az-a^2/2}\) under that shift relative to the null. Hence the tail inequality has the stated direction. Inserting \(z=(\varepsilon+a^2/2+\log(2/p))/a\) gives exactly the draft's factor and logarithm. For the tail comparison use \(x=\varepsilon/a-a/2+\log(2/p)/a\) and \(d=\varepsilon/\mu-\mu/2-x\). Both eventually become positive and d diverges, so \(e^{-d^2/2}<p/2\) eventually. The call is 1-Lipschitz in c. Convexity in the first distribution gives the upper bound. The zero atom makes it strict for \(\mu\ge a>0\).

In S-D, \(a=\sqrt T/\sigma\) and the floor is \((1-q)^T\). At zero the one-step TV is \(qt\), \(t=2\Phi(1/(2\sigma))-1\in(0,1)\). The overlap integral for products is at least the product of overlap integrals, by the pointwise inequality for the minimum. Consequently TV is at most \(1-(1-qt)^T<Tqt\le t\) for \(T\ge2,\ 0<q\le1/T\), including both boundary cases in the question. At \(q=0\) there is no crossing. At \(q=1\) the product is a pure GDP curve of parameter \(\sqrt T/\sigma\). For \(T=1,q=1\) the curves coincide. For \(T=1,0\le q<1\) the directed profile is strictly below the comparator.

## Improvements with proofs

### S. Exact crossing interval, equality cases and rate threshold

Let \(K=\operatorname{supp}U\), \(r=\operatorname{dist}(0,\overline{\operatorname{conv}}K)\), and \(a=\sup_{u\in K}\|u\|\), allowing infinity. For every non-point-mass shift the set of **positive** GDP curves crossed on the full real line is exactly
\[
                         r<\mu<a .
\]
Each crossing is transverse. The directed profile strictly exceeds every positive curve with \(\mu\le r\) and lies strictly below each finite curve with \(\mu\ge a\). The implied parameter has limits r and a at the two infinities. At a point mass u it is identically \(\|u\|\). In particular equality at two points with positive μ is equivalent to a deterministic shift of that whitened length. For finite support, \(r^2=\min_{p\in\Delta}\|\sum p_i u_i\|^2\). The origin need not be a value. Two opposite shifts have \(r=0\), while the shifts 1 and 2 in one dimension have \(r=1\).

**Proof.** A nearest point w of the closed convex hull satisfies \(\langle u,w\rangle\ge r^2\) for every support point. For \(r>0\), the optimal half-space for the shift w therefore has at least as much probability under M as under that shift. Hence \(\delta_M\ge D_r\). At \(r=0\) use the intrinsic lower bound. For finite a the mixture upper bound gives \(\delta_M\le D_a\). Two distinct support points imply \(r<a\) by strict convexity of the Euclidean ball when a is finite.

For the opposite endpoint bounds, global ordering of calls for nonnegative variables with equal means orders all convex moments used here. Indeed, puts differ from calls by \(c-1\), and integrating calls against \(p(p-1)c^{p-2}\) gives the p-th moment for \(p>1\). Integrating puts against \(t(t+1)c^{-t-2}\) gives the negative t-th moment for \(t>0\), by Tonelli.

For any bounded probability law ν with bounded density relative to the shift law and mean m, Jensen gives \(X(x)\ge h\exp(\langle m,x\rangle)\) for some \(h>0\). One may take \(h=\exp(-\mathbb E_\nu\|U\|^2/2)/\|d\nu/dP_U\|_\infty\). Conditional laws on small balls about support points and their finite mixtures approximate every convex combination in mean.

* If \(\mu<a\), choose such a mean with \(\|m\|>\mu\). A global upper bound by \(D_\mu\) would give \(h^p e^{p^2\|m\|^2/2}\le\mathbb EX^p\le e^{(p^2-p)\mu^2/2}\), impossible for large p.
* If \(\mu>r\), choose \(\|m\|<\mu\). A global lower bound by \(D_\mu\) would give \(e^{(t^2+t)\mu^2/2}\le\mathbb EX^{-t}\le h^{-t} e^{t^2\|m\|^2/2}\), impossible for large t.

Thus both strict signs occur for every interior μ. S-A and S-B force one crossing. Interior crossings also exclude global identity with an endpoint, so S-B makes the positive endpoint comparisons strict. For transversality let g be the difference of calls in c. On each side of an isolated zero there must be a point with \(g'>0\), by the mean value theorem and the strict signs. The set \(g'>0\) is the strict superlevel set of the concave probit minus the affine comparator in log strike. It contains the zero between those points. Thus \(g'>0\) there and the implied parameter has strictly positive derivative wherever positive for a non-point-mass shift.

**Exact sign of the Poisson threshold.** For fixed \(T\ge2,\sigma>0\), a unique \(q_c\in(1/T,1)\) satisfies \(\mathrm{TV}(P_{q_c}^T,Q^T)=t\). For \(0<q<1\) the crossing is positive, zero or negative according as \(q<q_c,\ q=q_c,\ q>q_c\). In fact it decreases strictly with q. Given \(0<q_1<q_2\), independently retain each observation with probability \(q_1/q_2\) and redraw the others from Q. This sends the larger-rate experiment to the smaller and preserves the null. With probability \((1-q_1/q_2)^T>0\) it erases every observation. Convexity and data processing then strictly contract every divergence above the intrinsic floor. At zero this gives strict TV monotonicity, and at a crossing it gives strict movement of the root. Continuity follows from the finite mixture weights. At rate one TV exceeds t. On the source domain \(\varepsilon\ge0\), the sign distinction matters.

### M-1. Exact dimension threshold and the scalar case

For a partition with largest block size m, let \(d=\dim E\ge1\). The exact condition for M-1 to hold for **all** full-rank workloads is
\[
 d\ \ge\ \max\{r:r(r+1)/2\le m\}.
\]
In particular scalars suffice universally through block size two. For an individual workload define \(\mathcal K_{m,d}\) as the convex hull of real correlation matrices of size m and rank at most d. The restricted optimizer is globally optimal exactly when \(N_{\pi\pi}/\lambda_\pi\in\mathcal K_{|\pi|,d}\) in every block. For scalars this is membership in the convex hull of \(ss^\top,\ s\in\{-1,1\}^{|\pi|}\).

**Proof.** For fixed G positive definite the sensitivity maximum can use unit vectors. Holding the other vectors fixed gives a strictly convex quadratic in the remaining vector, maximized on the sphere. For infinite-dimensional E finite Gram matrices suffice. Thus normalized feasibility is the family \(\langle H,G\rangle\le1\) for all embedded pattern correlation matrices of rank at most d. Rank-constrained sets here are compact. At a restricted equality solution every such functional is active. First-order optimality holds precisely when N belongs to their conic hull. Sufficiency follows by the gradient inequality. For necessity, that cone is closed since the generators are compact with trace at least one. Separation otherwise gives a direction D with \(\langle N,D\rangle>0\) and \(\langle H,D\rangle\le0\) for every generator. A small positive step stays feasible and strictly improves f. On a partition, restriction to each block gives exactly the membership test stated above.

A rank-r correlation matrix with spanning unit Gram vectors \(u_i\) is extreme exactly when \(u_i u_i^\top\) span the symmetric r-by-r matrices. A missing direction S gives distinct perturbations with forms \(I\pm tS\) preserving every diagonal. Conversely a midpoint decomposition into positive semidefinite matrices must preserve the kernel, so it induces such perturbations on the range. Spanning forces them to vanish. Hence \(r(r+1)/2\le m\). Every permitted rank is realized using the coordinate vectors and \((e_i+e_j)/\sqrt2\), repeating vectors if needed. This is the classical [extreme correlation matrix result of Li and Tam, also in Laurent and Poljak, §3](https://pure.uvt.nl/ws/portalfiles/portal/1217065/FACIAL1_.PDF#page=7).

If d is smaller, a higher-rank extreme point lies outside the compact convex hull of allowed matrices. Mixing it slightly with I gives a positive definite correlation matrix still outside. Put that matrix in one block of N and use identities elsewhere. Take \(M_*\) diagonal with entries reciprocal to block sizes and realize \(A^\top A=M_*NM_*\) by reverse Cholesky. Stationarity proves restricted optimality. The cone test proves a strict unrestricted improvement. This also identifies exactly when the draft's dimension-free SDP \(G_{\pi\pi}\preceq\operatorname{Diag}(z),\ \sum z\le1\) is universally exact for one block. Its dual is optimization over the full correlation set, by strict feasibility. M-3 only needs pairs.

**Explicit scalar failure.** With one triple let \(J=\mathbf1\mathbf1^\top,\ A=I-J/4\). All columns have squared norm \(11/16\), so the restricted minimum is \(99/16\) at \(I/3\). For \(G=(7I-J)/20\), a sign vector costs \((21-(\sum s_i)^2)/20\le1\), attaining one. The eigenvalues on the constant line and its orthogonal complement give \(f(G)=675/112<99/16\). This exhibits a gap in the optimized loss. A lower triangular workload with the same Gram matrix gives identical values.

**Positive scalar prefix case.** For the single full block and prefix sums the diagonal optimum has weights proportional to \(\sqrt{\ell_i}\), where \(\ell_i=n-i\) with zero-based i. The normalized N has entries \(\sqrt{\ell_j/\ell_i}\) for \(i<j\). Start with a fair sign and multiply at each step by an independent sign of mean \(\sqrt{\ell_{i+1}/\ell_i}\). The products telescope to exactly these correlations. The scalar certificate therefore works for this workload at every n. This argument alone does not settle arbitrary cyclic prefix instances in dimension one.

### M-2. Which constraints are harmless for every workload?

Let B be the pattern-by-index incidence matrix of a covering family of nonempty sets. Keep the within-pattern zeros fixed. The following conditions are equivalent.

1. For every full-column-rank workload the equality solution exists and minimizes the inequality problem.
2. Every positive \(x\) with \(Bx\le\mathbf1\) whose tight rows cover all indices has \(Bx=\mathbf1\).
3. There is \(x_0>0\) with \(Bx_0=\mathbf1\), and
\[
       B^\top\mathbb R_+^{|\Pi|}
       =\operatorname{range}(B^\top)\cap\mathbb R_+^n .
\]

**Proof.** At an inequality optimum the tight rows cover all coordinates. Otherwise adding a small amount to an uncovered diagonal strictly decreases f. Conversely take any x as in condition 2 and let w be the sum of the tight incidence rows. Then \(w>0\). For diagonal A with entries \(x_i\sqrt{w_i}\), the gradient at \(\operatorname{diag}(x)\) is \(-\operatorname{diag}(w)\). Tightness gives optimality and strict convexity gives uniqueness. A slack row disproves universal exactness. This proves the first equivalence.

For a fixed workload with feasible equalities let N be the same gradient matrix as before, evaluated at the equality solution. Free off-diagonal entries of N vanish and its diagonal g belongs to the row span of B. Its **exact workload test** is \(g=B^\top y\) for some \(y\ge0\). This follows by the gradient inequality, or by separating g from the row cone and taking a diagonal descent direction. Necessity needs only small steps since \(M_*\succ0\). This proves sufficiency of condition 3. For necessity let \(g>0\) be any vector in the row span. Choose \(A=\operatorname{diag}(x_{0,i}\sqrt{g_i})\). The diagonal \(M_*=\operatorname{diag}(x_0)\) is the equality optimizer by stationarity. Hence universal exactness forces g into the row cone. Every nonnegative row-span vector is a limit of strictly positive ones by adding a small multiple of \(B^\top\mathbf1\). The finitely generated cone is closed. This proves the claim. Overlap alone does not force a loss for sums. For instance a private index in every pattern makes condition 2 immediate.

**Both simplifications together.** For all full-rank workloads the exact criterion for the zero constraints and equalities jointly is a partition satisfying the dimension threshold above. In fact after deleting nonmaximal patterns, even the zeros alone require disjointness for universal validity. Here is the argument for overlap.

For simultaneous equality and zeros assume feasibility and take \(x_0\) as above. Choose a common index i of two distinct sets and an index j in one but not the other. There is no proper containment under positive equality feasibility. For \(g=B^\top\mathbf1\) the two coordinates may tie, so choose strictly positive row weights y with \(g=B^\top y\) and \(g_i\ne g_j\). Form N with diagonal g and one symmetric off-diagonal pair satisfying
\[
        \min(g_i,g_j)<N_{ij}<\sqrt{g_i g_j}.
\]
Then N is positive definite. With \(M_*=\operatorname{diag}(x_0)\) and \(A^\top A=M_*NM_*\), the equality solution also minimizes the problem with zeros and inequalities. Yet every conic combination H of embedded unit Gram matrices satisfies \(|H_{ij}|\le\min(H_{ii},H_{jj})\). The preceding separation proof gives a strict unrestricted improvement in every positive dimension.

For zeros alone, retain only inclusion-maximal patterns. Pick a maximal pattern P meeting a different maximal pattern, with i shared and \(j\in P\) outside the other. Give P positive coordinates summing to one and give all outside coordinates sufficiently small positive mass so every other pattern is slack. Increase individual coordinates with no tight covering row until tight rows cover the ground set. In this construction a second tight pattern must meet P to use the same argument. To ensure this, choose an outside index h from the other pattern and increase **its** coordinate first. A row containing h and a point of P becomes tight before any row containing h disjoint from P, since the initial outside mass is arbitrarily small. Use the resulting intersecting tight rows, relabel i and j, and put positive dual weights on all tight rows only. Their union covers every index. The same N construction gives a restricted minimizer. An unrestricted normal must be generated by the tight patterns. Indeed a separating direction can be used for a small step since the finitely many slack patterns have a uniform positive margin and bounded generators. This proves necessity. Disjoint maximal patterns have the partition proof, and for too small d the preceding rank example applies.

### M-3. Exact leading constants at fixed b,k and uniform rates

Let \(F_b,F_{\rm all}\) be the two minima of squared loss for prefix sums and at-most-k Min-Sep. For fixed integers \(b,k\ge1\), as n goes to infinity,
\[
 F_b\sim {k n^2\over2b},\qquad
 F_{\rm all}\sim {k^2 n\log^2 n\over\pi^2},\qquad
 {F_b\over F_{\rm all}}\sim {\pi^2 n\over 2bk\log^2 n}.
\]
The additive squared gap is asymptotic to \(kn^2/(2b)\). The loss or RMSE ratio is the square root of the displayed ratio.

**Banded lower bound.** Normalize sensitivity to one. The column norms need only be at most one. For the indicator \(p_i\) of the first i indices, the draft's count gives \(p_i^\top Gp_i\le i(2b-1)\) and Cauchy gives \(p_i^\top G^{-1}p_i\ge i/(2b-1)\). The vector here is padded by zeros. More sharply, split the prefix by residues modulo b and then into groups of at most k. Random signs show that each group's diagonal sum is at most one, giving \(\sum_{j\le i}G_{jj}\le i/k+b\) in one-based indexing. Each row of the b-banded C uses at most b columns. Thus
\[
 \|Cp_i\|^2\le b(i/k+b),\qquad
 F_b\ge\sum_{i=1}^n{i^2\over b(i/k+b)} .
\]
This has the stated leading constant.

**Banded upper bound.** Partition the stream into consecutive blocks of length b, truncating the last. Measure each block sum with coefficient \(\sqrt{1-\eta}\) and each singleton with coefficient \(\sqrt{\eta}\). Every allowed pattern hits each block at most once. Thus squared sensitivity is at most k. Decode complete preceding blocks by their totals and the current prefix within its block by singletons. Squared decoder norm is at most \(n(n-1)/(2b(1-\eta))+nb/\eta\). Take \(\eta=n^{-1/2}\) for fixed b. A rectangular strategy S here or below is legitimate because \(S^\top S\succ0\) has the required support. Its square reverse Cholesky factor preserves sensitivity and the least-norm decoder costs \(f(S^\top S)\), no more than the displayed decoder. This proves the leading term inside the original square class.

**Unrestricted case.** The lower bound already follows from [Andersson et al., Proposition 40 and Corollary 41, pp. 44–45, submitted 15 December 2026](https://arxiv.org/pdf/2612.25604#page=44). Their block argument uses admissible aligned contributions, so it applies also to vector sensitivity. For each offset modulo bk, sample output rows at ends of full bk-blocks and sum k equally spaced strategy columns inside each block. These columns have norm at most one. The compressed workload is k times the prefix matrix. At size m its nuclear norm is \(k(m\log m/\pi+O(m))\), by summing \(k/[2\sin((2j-1)\pi/(4m+2))]\) for \(1\le j\le m\). The singular values follow by diagonalizing the first-difference Gram matrix with a free endpoint. Since the nuclear norm of a product is bounded by the product of Frobenius norms, the selected decoder rows cost at least \(k^2 m(\log m/\pi+O(1))^2\) asymptotically. Varying the offset counts each row from bk through n exactly once. For the upper bound the lower triangular Toeplitz square root of prefix sums has coefficients \(c_j=\binom{2j}{j}/4^j\) by the generating function \((1-z)^{-1/2}\). Stirling gives \(\sum_{j<n}c_j^2=(\log n)/\pi+O(1)\). Use the same matrix for strategy and decoder. The triangle inequality costs at most k times the largest column norm in sensitivity. This matches the lower bound.

**Varying parameters.** More generally for \(1\le b\le n,\ 1\le k\le\lceil n/b\rceil\), write \(L(x)=1+\max(0,\log x)\). Up to absolute factors the uniform squared costs are
\[
 F_b\asymp n\{k L(n)^2+kn/b\},\qquad
 F_{\rm all}\asymp n\{k L(n)^2+k^2 L(n/(bk))^2\}.
\]
In the regime \(k=\lceil n/b\rceil\) the ratio is bounded. These estimates also cover the transition between that regime and the fixed-cap result.

For both lower bounds, \(\operatorname{tr}G\le n/k+b\le3n/k\) by the same residue grouping, even for unrestricted C. The nuclear norm bound gives \(nkL(n)^2\) up to constants. For bands, the previous padded-prefix estimate on \(i\ge n/2\) supplies \(kn^2/b\). For unrestricted strategies the block argument gives the second term when \(n\ge4bk\). For shorter horizons use one allowed indicator v with ones starting at index zero every b steps up to k contributions. At least a constant fraction of the n prefixes include at least a constant fraction of those contributions. Hence \(\|Av\|^2\gtrsim nk^2\), and \(\|Cv\|\le1\).

For the banded upper bound replace the singleton part of the block construction by the square root within each b-block scaled to unit maximum column norm, taking equal squared weights on that part and on the block total. Each row costs \(O(n/b+L(b)^2)\) to decode. For the unrestricted upper bound use dyadic intervals at lengths \(\ell=1,2,4,\ldots\) through the next power of two, with zero padding. For coefficient one at a level the squared sensitivity is at most
\[
              h_\ell=k\min(k,\lceil\ell/b\rceil)
\]
because the sum of squared occupancies is bounded by maximum occupancy times total occupancy. Each prefix uses at most one interval per level. Give each level coefficient \(h_\ell^{-1/4}\) and use reciprocal coefficients to decode. The squared loss is at most \(n(\sum_\ell\sqrt{h_\ell})^2\). Lengths through b contribute \(O(\sqrt k L(b))\), lengths between b and bk give a geometric sum \(O(k)\), and larger lengths contribute \(O(kL(n/(bk)))\). This completes both bounds.

## Prior art, searches and limits of the review

**Gaussian profiles.** I searched the conjecture numbers in combination with the authors, ABLQ, Poisson, deterministic, one crossing, subsampled Gaussian, remove versus add, Ehrhard, implied GDP parameter, GDP transformation, monotone privacy profile, option skew, convex transform order and basket implied volatility. I used general web search, arXiv full-text search, GitHub path history and the formalization index. The SOTA Project hit above settles priority for S-D. [Lebeda et al., Conjecture 12](https://arxiv.org/pdf/2405.20769#page=9) concerns the two directions under composition. Its resolution follows from the same geometry in the public note.

[Liu et al., Definition 4.1 and Theorem 4.1](https://arxiv.org/pdf/2210.09269#page=6) already define the pointwise inversion for privacy profiles on the nonnegative half-line. Their order preservation compares profiles at a fixed ε. I found no statement there of monotonicity in ε for all Gaussian random shifts. [Fernández-Unzueta, Melbourne and Palafox-Castillo, Lemma 3.1 and Theorem 3.4](https://arxiv.org/pdf/2510.06676#page=4) provide the probit concavity and Gaussian rigidity underlying S-A. The latter yields another equality proof since a convex Gaussian-valued log likelihood must be affine, and then the shift is deterministic by Gaussian deconvolution.

For a finite law, X is a basket of correlated lognormals and the implied GDP parameter equals Black-Scholes implied volatility at maturity one and strike \(e^\varepsilon\). [Gulisashvili and Tankov, Eq. (9), Theorem 2 and Remark 2](https://arxiv.org/pdf/1406.0394#page=5) give the endpoint constants under their covariance assumptions. The minimum variance over the simplex is \(r^2\) for the Gram covariance, and the maximum marginal variance is \(a^2\). The draft's zero atom makes that covariance singular. Their asymptotic statements by themselves do not give global monotonicity. [Fukasawa, Maeda and Ogiwara](https://arxiv.org/pdf/2609.38230) study short-maturity local skew. I located no general strict monotonicity or entire crossing-interval statement for arbitrary shift laws. This is a qualified novelty finding, especially given the short extension from the public sign argument.

**Matrix optimization.** Searches combined Pillutla, Kalinin, Choquette-Choo, conjecture and question numbers, participation schema, cyclic, multi-epoch, minimum separation, BandMF, bandwidth, optimality, counterexample, partition, elliptope, Gram, A-optimal design, trace inverse, equivalence theorem and ellipsoid duality. I also searched GitHub, OpenReview and Zenodo via indexed web results, plus recent arXiv literature on user-level continual counting and correlated noise. I located no prior feasible refutation of 4.7, exact counterexample to the §4 bandwidth sentence, or theorem giving M-1 for arbitrary workload and disjoint blocks.

* [2211.06530v2, §3, Fig. 2, Appendices H.2 and I.3](https://arxiv.org/pdf/2211.06530) contains the scalar sign optimization, duality, empirical orthogonality, and a fixed-strategy scalar/vector separation. Its prefix conjecture concerns entrywise nonnegativity. M-1 imposes no sign condition on cross-block entries. The scalar optimized counterexample above is a different assertion from their fixed-strategy observation.
* [2306.08153v2, Appendices B and C, especially footnote 8](https://arxiv.org/pdf/2306.08153#page=16) is close prior art. It optimizes cyclic diagonal budgets for banded strategies, observes numerical gains from dropping equal column norms, and conjectures optimality for prefix sums under additional nonnegativity or orthogonality conditions. The orthogonality part for cyclic patterns in sufficient model dimension follows from M-1. The text also mentions k bands. The paper distinguishes fixed cyclic participation from general Min-Sep. Uniform column norms and equal sums across patterns are different constraints.
* [2405.15913v4, §§2–3](https://arxiv.org/pdf/2405.15913) treats efficient column-normalized banded optimization. [2603.19465v2, Theorem 1](https://arxiv.org/pdf/2603.19465) proves convergence for a diagonal dual iteration. Neither states the disjoint-block theorem. In the monograph, [Proposition 3.11 and Proposition 4.9](https://arxiv.org/pdf/2506.08201#page=116) cover full-batch maximum row loss and the structurally restricted full-batch problem respectively.
* The method of proof belongs to established first-order and ellipsoid duality. See the [general equivalence theorem, Eq. (2.6) with k equal to one](https://link.springer.com/article/10.1007/s00362-020-01158-4), and [general Gaussian mechanisms, Theorem 26 and Lemma 67](https://arxiv.org/pdf/2301.13850#page=46). The block conclusion is short once the active Gram matrices are recognized. In fact for a partition in sufficient dimension, the sensitivity SDP gives a diagonal majorant of each on-block Gram matrix with trace at most one. Pad to trace one and replace the blocks. This adds a block diagonal positive semidefinite matrix, preserving feasibility of the new orthogonal strategy and decreasing f strictly if anything changed. This is a second proof of M-1.
* [Beyond Square Roots](https://arxiv.org/pdf/2605.18379) studies inverse-banded constructions. The [December 2026 counting paper](https://arxiv.org/pdf/2612.25604#page=44) gives the unrestricted long-horizon lower bound used above. The exact finite comparison and the leading constant for the b-banded restriction are the distinct points of M-3.

**Access limits.** I read the relevant passages in direct PDFs of all seven requested papers, including the 212-page monograph. The web viewer could not serve that PDF, but direct retrieval and text extraction worked. I used the arXiv conference version of Kalinin et al. and checked the §4 wording against the indexed [ICLR copy](https://openreview.net/pdf?id=EEr6cADbZx). Direct OpenReview PDF download returned 403. I used the GitHub API and raw files for the public proof when the web viewer failed on its directory. The Li and Tam PDF did not yield searchable text in the viewer. I checked the result through Laurent and Poljak and gave the argument above. I used public originals in place of the machine's temporary-directory corpus under the workspace access instruction. I did not audit every file in the public Lean development, every citing article, private correspondence, nonindexed repositories or unpublished submissions. Searches support the qualified judgments in the table and cannot establish priority by absence.

## Independent checks

* curves.py uses 50 decimal digits for directed one-dimensional inversions and 34 for conditional quadrature at \(T=2\). The shift tests include zero, deterministic, a zero atom, uniformly chosen 1 or 2, uniformly chosen opposite signs, and an independent standard normal shift. At ε equal to \(-8,0,8\) the inferred parameters for shifts 1 and 2 were 1.086842, 1.413412, 1.815944. The symmetric case was zero through \(-1/2\). For the unbounded shift the floor ends at \(-\log(2)/2\), and the inferred parameter at 8 was 1.718584. At each computed Poisson root I checked both signs at distance \(10^{-8}\). These are numerical checks, with no interval claim for the quadrature.
* partitions.py compares independently constrained semidefinite programs on 36 prefix and seeded random instances through n equal to eight. Maximum relative objective difference was \(7.09\cdot10^{-9}\) or less. It checks scalar optima through block size two and the stationarity equations after Newton refinement. On all 126 covering antichains for \(1\le n\le4\), two tests based on tight covers and supporting faces agreed. Exactly 63 permit a loss from equalities. small.py checks M-0 equality and strict inequality over exact rationals, the three-coordinate scalar gap, both five-index incidence systems and the two short witnesses. rates.py checks prefix spectra, square-root convolution and the block construction for all admissible parameters through n equal to 12, plus finite analytic bounds through one million for \(b=k=2\).
* Reproduction from this directory uses Python 3.11, NumPy 2.4.6, SciPy 1.17.1, CVXPY 1.10.0, Clarabel, SymPy 1.14.0 and mpmath 1.3.0. Running python -B certify.py needs only SymPy and the supplied JSON. The other scripts run individually. The review made no project source changes and ran no Lean build.

| T | σ | q | \(\delta_P(0)-\delta_D(0)\) | Directed crossing ε |
| :--- | :--- | :--- | :--- | :--- |
| 2 | 1 | 0.4 | −0.16129554 | 4.49507046965 |
| 2 | 1 | 0.5 | −0.11029464 | 3.07364426135 |
| 2 | 1 | 0.723605760982 | approximately 0 | approximately 0 |
| 2 | 1 | 0.8 | 0.03728287 | −1.21516193653 |
| 2 | 0.5 | 0.5 | −0.18730666 | 4.26300304891 |




