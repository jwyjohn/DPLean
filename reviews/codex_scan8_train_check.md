# codex review (user-level training and integer noise check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan8_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan8.md`; its claim names differ from the theorem names of the final document `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| U1. ULDP-NAIVE sensitivity and the printed guarantee | FULLY PROVED | PARTLY KNOWN | [2303.00654](https://arxiv.org/pdf/2303.00654), March 2023. [2308.12210v3](https://arxiv.org/pdf/2308.12210), June 2024 | Low for the specific counterexample. High for the sensitivity observation |
| U2. Fixed-budget Poisson limit and divergent Rényi accounting | FULLY PROVED | FOLLOWS EASILY | [2401.10294](https://arxiv.org/pdf/2401.10294), January 2024. [2407.07737](https://arxiv.org/pdf/2407.07737), July 2024. Le Cam, 1960 | Medium |
| U3. Strict TV decrease and exactly one crossing for consecutive record counts | FULLY PROVED | NOT FOUND | [2407.07737](https://arxiv.org/pdf/2407.07737), July 2024 | Low |
| U4. Strict TV decrease under arbitrary pairwise rate equalization | PROVED UP TO A NAMED GAP | NOT FOUND | [2601.04079](https://arxiv.org/pdf/2601.04079), January 2026. [2408.06477](https://arxiv.org/pdf/2408.06477), August 2024 | Low |
| U5. Exact one-record pair inside user-level sampling | FULLY PROVED | FOLLOWS EASILY | [2403.04867, Theorem 3.8](https://arxiv.org/pdf/2403.04867), March 2024 | High |
| I1. cpSGD Theorem 1 without an epsilon restriction | FULLY PROVED | PARTLY KNOWN | [1805.10559](https://arxiv.org/pdf/1805.10559), May 2018. [1805.06530](https://arxiv.org/pdf/1805.06530), May 2018. [2302.09624](https://arxiv.org/pdf/2302.09624), February 2023 | Medium |
| I2. Wrapped discrete Gaussian TV | FULLY PROVED | FOLLOWS EASILY | [Jacobi product, DLMF 20.5.3](https://dlmf.nist.gov/20.5), classical | Medium |
| I2. Proposed exact wrapped GDP parameter | PROVED UP TO A NAMED GAP | NOT FOUND | [2102.06387](https://arxiv.org/pdf/2102.06387), February 2021 | Low |
| I3. Axis optimality for sensitivity two in dimensions two and three | FULLY PROVED | NOT FOUND | [2004.00010](https://arxiv.org/pdf/2004.00010), April 2020. [2611.01218](https://arxiv.org/pdf/2611.01218), October 2026 | Low |
| I3. Two remaining candidate directions in higher dimensions | FULLY PROVED | FOLLOWS EASILY | Gaussian likelihood-ratio testing and projection | Low |
| I3. Uniqueness of the transition in dimensions at least four | ONLY NUMERIC | NOT FOUND | The earlier local lattice review, December 2026 | Low |
| I4. Strict GDP separation for sums of discrete Gaussians | FULLY PROVED | PARTLY KNOWN | [2102.06387, Theorem 11 and Corollary 12](https://arxiv.org/pdf/2102.06387), February 2021 | Medium |
| I5. Central cell exact for \(\sigma\ge\sqrt{1+\log n}\) | FULLY PROVED | NOT FOUND | [2102.06387](https://arxiv.org/pdf/2102.06387), February 2021. The earlier local lattice review | Low |
| I6. Distributed discrete Gaussian Theorem 1 with unrestricted noise scale | FULLY PROVED | NOT FOUND | [2102.06387v4](https://arxiv.org/pdf/2102.06387), September 2022. [ICML publication](https://proceedings.mlr.press/v139/kairouz21a.html), July 2021 | Low |

The correctness verdicts for U1, I1 and I6 concern the counterexamples. The corresponding unrestricted printed inequalities are false.

## 1. Notation and conventions

Write \(\Phi\) and \(\phi\) for the standard normal distribution function and density. Write \(\overline\Phi=1-\Phi\).

For probability measures \(P,Q\), put

\[
H_t(P,Q)=\sup_A\{P(A)-tQ(A)\}.
\]

The remove-direction privacy profile is \(H_{e^\varepsilon}(P,Q)\), with \(P\) the distribution containing the protected contribution.

The two-direction profile is the maximum of the two directed profiles.

For Gaussian shifts with standardized separation \(\mu\), the exact profile is

\[
G_\mu(\varepsilon)=
\Phi\left(\frac\mu2-\frac{\varepsilon}{\mu}\right)
-e^\varepsilon
\Phi\left(-\frac\mu2-\frac{\varepsilon}{\mu}\right).
\]

Throughout the report, GDP means Gaussian differential privacy. The ULDP-FL paper also uses GDP as an abbreviation for group differential privacy. Its group-privacy statements are identified explicitly below.

All logarithms are natural.

## 2. U1. ULDP-NAIVE

### 2.1. Version-specific verdicts

The numbering differs between the arXiv HTML rendering and the typeset papers.

| Version and example | Verdict | Basis |
|---|---|---|
| [arXiv v1](https://arxiv.org/pdf/2308.12210v1), Theorem 1, Algorithm 3, replacement | CONFIRMED AS PRINTED FAILS | Same clipping operation and noise variance |
| v1, zero-out through zero-valued records | CONFIRMED AS PRINTED FAILS | User identities and record counts can remain fixed |
| v1, removal with a changing public user count | DEPENDS ON A READING | The public user count is explicitly associated with users having records |
| [arXiv v2](https://arxiv.org/pdf/2308.12210v2), Theorem 1, Algorithm 1, replacement and zero-out | CONFIRMED AS PRINTED FAILS | Appendix C.1 uses the disputed sensitivity |
| v2, removal with a fixed public roster | CONFIRMED AS PRINTED FAILS | The baseline algorithm does not use the user count |
| [arXiv v3 typeset version](https://arxiv.org/pdf/2308.12210), Theorem 1, Algorithm 1, replacement and zero-out | CONFIRMED AS PRINTED FAILS | Definition 4 and Appendix D.1 |
| [arXiv v3 HTML](https://arxiv.org/html/2308.12210v3), Theorem 3, replacement and zero-out | CONFIRMED AS PRINTED FAILS | Same mathematical statement |
| v3, removal with a fixed public roster | CONFIRMED AS PRINTED FAILS | The final model gives the counterexample |
| [PVLDB 2024](https://www.vldb.org/pvldb/vol17/p2826-kato.pdf), Theorem 1, Algorithm 1, replacement and zero-out | CONFIRMED AS PRINTED FAILS | Same variance and epsilon formula |
| PVLDB 2024, removal with a fixed public roster | CONFIRMED AS PRINTED FAILS | Same mechanism |
| Any version, removal accompanied by disclosure of the changed user count | DEPENDS ON A READING | Disclosure of the count can already distinguish the inputs |
| Any version, \(T=1,\sigma=5\) | CONFIRMED AS PRINTED FAILS | Exact Gaussian profile |
| Any version, \(T=10,\sigma=5\) | CONFIRMED AS PRINTED FAILS | Exact Gaussian profile |
| Any version, \(T=100,\sigma=5\) | CONFIRMED AS PRINTED FAILS | Exact Gaussian profile |
| Any version, \(T=100,\sigma=10\) | CONFIRMED AS PRINTED FAILS | Exact Gaussian profile |

The newest arXiv version is v3, dated 16 June 2024.

The public reference should identify the algorithm and both theorem numbers when referring to the HTML and typeset versions together.

### 2.2. Statement and assumptions

The setting has at least two silos. The silos and server follow the protocol. They may inspect their permitted observations. They do not collude.

Record linkage has already taken place. The server and silos know the number of users and silos.

The neighbouring relation permits a change to the records of at most one user across the complete database.

The paper does not give a sufficiently precise distinction between replacement, deletion and zero-out in the baseline privacy theorem.

For each round, every silo starts from the current model. It performs \(Q\) local optimization steps. The stochastic gradient must have the local objective gradient as its expectation.

In the typeset Algorithm 1, the returned update before clipping is

\[
x_t-x_s.
\]

The silo clips this vector to Euclidean norm \(C\). It adds independent Gaussian noise with covariance

\[
\sigma^2 C^2 |S|I.
\]

The server obtains the aggregate through secure aggregation. It divides by \(|S|\), multiplies by the global learning rate, and updates the model.

For any \(0<\delta<1\) and \(\alpha>1\), the claimed epsilon after \(T\) rounds is

\[
E_{\rm print}=
\frac{T\alpha}{2\sigma^2}
+\log\frac{\alpha-1}{\alpha}
-\frac{\log\delta+\log\alpha}{\alpha-1}.
\]

The proof first bounds the contribution of one user to the complete clipped silo update by \(C\). It then assigns sensitivity \(|S|C\) to the sum.

This is the disputed step.

The paper does not impose a constraint on the local objective that would exclude the linear-loss example. Its local objective is an expectation over the silo's data distribution. Exact full gradients satisfy the stated unbiasedness requirement.

I checked the mechanism and proof against the [full typeset version, Sections 3.1 to 3.4 and Appendix D](https://arxiv.org/pdf/2308.12210). I checked the corresponding statement and mechanism against the [PVLDB publication](https://www.vldb.org/pvldb/vol17/p2826-kato.pdf). The latter refers readers to the full paper for omitted proofs.

### 2.3. Modelling choices

| Choice | Verdict | Reason |
|---|---|---|
| Two silos | MATCHES THE PAPER | Section 3.1 permits two or more |
| Two registered users | MATCHES THE PAPER | The roster may be public |
| Same protected user in both silos | MATCHES THE PAPER | This is the cross-silo setting |
| Another user in both silos | MATCHES THE PAPER | No exclusivity assumption |
| Dimension one | MATCHES THE PAPER | No lower dimension restriction |
| Linear per-record loss | MATCHES THE PAPER | Equation (1) permits the corresponding local objectives |
| Exact empirical mean gradient | MATCHES THE PAPER | It is unbiased |
| One local epoch | MATCHES THE PAPER | \(Q=1\) is permitted |
| Local learning rate \(2C\) | MATCHES THE PAPER | No applicable upper bound in the privacy theorem |
| Global learning rate one | MATCHES THE PAPER | Permitted public choice |
| Update \(x_t-x_s\) | MATCHES THE PAPER | Algorithm 1, line 12 |
| Whole-silo clipping | MATCHES THE PAPER | Algorithm 1, line 13 |
| Per-silo variance \(\sigma^2 C^2|S|\) | MATCHES THE PAPER | Algorithm 1, line 14 |
| Independent silo noises | MATCHES THE PAPER | This is the variance calculation in Appendix D.1 |
| Independent round noises | MATCHES THE PAPER | Used by the composition argument |
| Server sees the aggregate | MATCHES THE PAPER | Secure aggregation |
| External observer sees only the final model | MATCHES THE PAPER | Explicit final-model privacy claim |
| Replacement of one user's records | MATCHES THE PAPER | Satisfies the stated record difference |
| Zeroing the protected user's record values | MATCHES THE PAPER | The same user and record slots remain present |
| Removal with a public fixed roster | CANNOT TELL | The definition permits the data change. The treatment of absent registered users is underspecified |
| Removal with public disclosure of the changed count | CANNOT TELL | The adjacent-input public-information convention is underspecified |
| Identifying Gaussian GDP with the paper's group-privacy abbreviation | DIFFERS | They are distinct definitions |

The note's gradient signs agree with the printed baseline update convention.

### 2.4. Complete proof of the exact worst parameter

**Statement.** Let \(s\ge2\), \(T\ge1\), \(C>0\), \(\sigma>0\). Assume independent Gaussian noises. Assume the public parameters and roster are fixed across neighbouring inputs.

Consider the baseline described above. Assume that each silo can contain records of the protected user and at least one other user.

The smallest universal GDP parameter for the aggregate transcript is

\[
\boxed{\mu=\frac{2\sqrt T}{\sigma}}.
\]

The same worst value is attained by the final model with a suitable permitted choice of local objectives and learning rates.

For each \(\alpha>1\), the smallest universal RDP parameter is

\[
\boxed{\rho_\alpha=\frac{2T\alpha}{\sigma^2}}.
\]

**Proof of the upper bound.**

Fix a history of previous aggregates. Write \(u_i,u_i'\) for the two clipped updates of silo \(i\).

For every realization of the local randomness,

\[
\|u_i\|_2\le C,\qquad \|u_i'\|_2\le C.
\]

Hence

\[
\left\|\sum_{i=1}^s(u_i-u_i')\right\|_2
\le\sum_{i=1}^s\|u_i-u_i'\|_2
\le2sC.
\]

The covariance of the summed noise is

\[
s\cdot \sigma^2C^2sI=\sigma^2 C^2s^2I.
\]

The standardized shift is at most \(2/\sigma\).

For random local updates, couple their conditional randomness on the two inputs. Every conditional Gaussian pair satisfies the same bound. Integrating over this coupling preserves the privacy bound.

An explicit domination argument also proves the adaptive claim. A Gaussian pair with separation \(b\le2/\sigma\) can be generated from the scalar Gaussian pair with separation \(2/\sigma\). Multiply by \(b\sigma/2\), add independent Gaussian noise to restore unit variance, rotate, and translate. Use the conditional kernel appropriate to the realized history.

Iterate this construction for all \(T\) rounds. The full transcript is a randomized postprocessing of \(T\) independent scalar Gaussian shifts with separation \(2/\sigma\).

Their joint standardized separation is \(2\sqrt T/\sigma\).

The RDP calculation gives

\[
T\frac{\alpha}{2}\left(\frac2\sigma\right)^2
=\frac{2T\alpha}{\sigma^2}.
\]

**Proof of attainment.**

Use the loss

\[
F(x;z)=zx.
\]

In every silo, the unprotected user has one record with value \(-1\). The protected user has one record with value \(3\).

The neighbouring inputs are as follows.

| Input | Records in each silo | Mean gradient |
|---|---|---:|
| Original | \((-1,3)\) | \(1\) |
| Removal | \((-1)\) | \(-1\) |
| Replacement | \((-1,-1)\) | \(-1\) |
| Zero-valued record | \((-1,0)\) | \(-1/2\) |

Take \(Q=1\) and local learning rate \(2C\).

The raw update is \(2C\) times the mean gradient. The clipped original update is \(C\). Every neighbouring update is \(-C\).

These values are independent of the current model.

With global learning rate one and initial model zero, the final model distributions are

\[
P=N(TC,T\sigma^2C^2),
\qquad
Q=N(-TC,T\sigma^2C^2).
\]

Their standardized separation is

\[
\frac{2TC}{\sqrt T\,\sigma C}
=\frac{2\sqrt T}{\sigma}.
\]

Thus the final model attains the upper bound. The Gaussian RDP formula also attains the stated RDP upper bound. This completes the proof.

### 2.5. Independent numerical reconstruction

I used exact rational arithmetic for the gradient and clipping calculations. I checked \(Q=1\) and \(Q=3\).

I used 90-digit arithmetic for Gaussian probabilities and optimization.

For \(r=T/(2\sigma^2)\), the minimizing order solves

\[
r(\alpha-1)^2+\log(\alpha\delta)=0.
\]

The left side is strictly increasing for \(\alpha>1\). It is negative at one and tends to infinity.

All rows use \(\delta=10^{-5}\).

| \(T\) | \(\sigma\) | Minimizing \(\alpha\) | Printed epsilon | Actual delta | Corrected epsilon |
|---:|---:|---:|---:|---:|---:|
| 1 | 5 | 21.545969 | 0.7943147743 | 0.0051662557 | 1.6927337508 |
| 10 | 5 | 7.873647 | 2.8136321893 | 0.0200356498 | 6.2080536961 |
| 100 | 5 | 3.272379 | 10.7248241129 | 0.1830310924 | 25.9193516825 |
| 100 | 10 | 5.431850 | 4.7283869849 | 0.0428362271 | 10.7248241129 |

For the last row, using separation one instead gives

\[
G_1(4.7283869849)=0.0000020977419256.
\]

This isolates the sensitivity discrepancy.

### 2.6. A short concrete Lean statement

Use \(s=2\), \(T=1\), \(C=1\), \(\sigma=1/2\), \(\alpha=2\), and \(\delta=1/4\).

Use the two registered users and replacement example from Section 2.4.

The printed epsilon simplifies exactly to

\[
\frac{2}{2(1/2)^2}
+\log(1/2)-\log(1/2)=4.
\]

The two final model laws are

\[
P=N(1,1/4),\qquad Q=N(-1,1/4).
\]

Take \(A=[1,\infty)\). Then

\[
P(A)=\frac12,\qquad Q(A)=\overline\Phi(4)\le e^{-8}.
\]

Consequently,

\[
P(A)-e^4Q(A)
\ge\frac12-e^{-4}>\frac14.
\]

The final strict inequality follows from \(e^4>4\).

This proves a concrete violation with no optimization, inverse normal values, numerical quadrature or multi-round composition.

The Lean statement can quantify over the two empirical datasets, define the clipped gradient computation, identify the final Gaussian laws, and assert the failure of the printed guarantee at this event.

### 2.7. Repair

Replace the leading term by

\[
\frac{2T\alpha}{\sigma^2}.
\]

Equivalently, evaluate the printed formula with \(\sigma/2\).

For the conversion, let \(L=dP/dQ\). For \(\alpha>1\) and \(t>0\),

\[
(x-t)_+
\le
\frac{(\alpha-1)^{\alpha-1}}{\alpha^\alpha}
t^{1-\alpha}x^\alpha.
\]

This follows by maximizing \((x-t)x^{-\alpha}\) over \(x\ge t\).

Integrating and using the RDP bound gives

\[
H_{e^\varepsilon}(P,Q)
\le
\frac{(\alpha-1)^{\alpha-1}}{\alpha^\alpha}
e^{(\alpha-1)(\rho_\alpha-\varepsilon)}.
\]

Solving for epsilon gives the corrected expression. The reverse direction satisfies the same bound.

### 2.8. ULDP-AVG and the other statements

The corresponding ULDP-AVG result is Theorem 3 in the typeset v3 and PVLDB papers. It is Theorem 5 in the HTML rendering.

Suppose the following conditions hold.

* The public roster and server normalization are fixed.
* Each user's contribution is computed independently of other users' private records, conditional on the public history.
* The weights are nonnegative.
* For each registered user \(u\), \(\sum_s w_{s,u}=1\).
* Zero-out removes that user's clipped contributions.
* Other users' weights and contributions remain unchanged.

The removed contribution has norm at most

\[
\sum_s w_{s,u}C=C.
\]

The summed Gaussian covariance is \(\sigma^2C^2I\). This gives the printed RDP and approximate-DP bounds.

The same argument covers the per-user SGD variant under the corresponding conditions.

For replacement, opposite clipped updates give separation \(2C\). The printed expression then fails for suitable parameters. This conclusion depends on the neighbouring relation.

Changing the public denominator between adjacent inputs requires a separate analysis. The paper explicitly assumes knowledge of the user count.

The group-privacy baseline has a different accounting argument. The counterexample in Section 2.4 does not invalidate its group conversion. I did not independently certify every hypothesis of that baseline.

The protocol's correctness and secrecy statements concern different properties. I did not audit their cryptographic proofs.

### 2.9. Experiments and prior art

The paper reports experiments at \(\sigma=5\), \(\delta=10^{-5}\). The baseline privacy plots use the disputed accounting principle. Their privacy interpretation is affected.

The counterexample does not change the recorded accuracy measurements. It also does not establish the exact leakage of those particular trained models.

The sensitivity effect is explicitly described in [2303.00654, Section 5.6, page 52](https://arxiv.org/pdf/2303.00654). That source considers clipping an average of several examples. Its add-or-remove discussion includes the possibility of reversing the average gradient.

[2306.12608, Lemma 2](https://arxiv.org/pdf/2306.12608) also uses a bound involving \(2C\).

I found no public correction of the specific ULDP-NAIVE theorem. I checked the accessible arXiv versions, the published paper, searches for corrections and citing discussions, and the public repository landing page. The repository page displayed zero open issues. Its separate issue-list page was inaccessible.

**Public wording**

> The privacy inequality stated for ULDP-NAIVE in Algorithm 1 fails for a permitted two-silo instance. Changing one user's records can move each clipped silo update between opposite boundary points. The resulting sensitivity of the summed update is \(2|S|C\). Under the stated independent Gaussian noises, the corresponding worst-case Gaussian-DP parameter after \(T\) rounds is \(2\sqrt T/\sigma\). The per-user clipping argument for ULDP-AVG remains applicable under fixed-roster zero-out adjacency.

## 3. I1. The binomial mechanism in cpSGD

### 3.1. Version-specific verdicts

The [arXiv submission history](https://arxiv.org/abs/1805.10559) lists one version, dated 27 May 2018.

I read the [arXiv typeset paper and Appendix B](https://arxiv.org/pdf/1805.10559), the [NeurIPS main paper](https://proceedings.neurips.cc/paper/2018/file/21ce689121e39821d07d04faab328370-Paper.pdf), and the relevant proof in a [web-readable copy of the published text and appendix](https://www.academia.edu/96144399/cpSGD_Communication_efficient_and_differentially_private_distributed_SGD).

The official NeurIPS supplement is a ZIP archive. I did not download it.

| Example | arXiv v1, Theorem 1 | NeurIPS 2018, Theorem 1 |
|---|---|---|
| \(N=480,\Delta=60,\delta=0.5\) | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS |
| \(N=8000,\Delta=1000,\delta=0.1\) | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS |
| \(N=16000,\Delta=2000,\delta=10^{-6}\) | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS |
| \(N=4\cdot10^6,\Delta=3000,\delta=0.1\) | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS |
| \(N=4\cdot10^8,\Delta=25000,\delta=10^{-3}\) | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS |
| \(N=4\cdot10^8,\Delta=20000,\delta=10^{-5}\) | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS |
| The six examples with \(c_{1/2}=5/2\) | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS |
| The six examples with the defining expression for \(c_{1/2}\) | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS |
| Additional asymmetric example in Section 3.7 | CONFIRMED AS PRINTED FAILS | CONFIRMED AS PRINTED FAILS under the signed coefficient in the accessible appendix |

The last row establishes a separate problem at epsilon below one.

### 3.2. Exact statement

The theorem concerns a deterministic integer-valued query

\[
f:\mathcal D\longrightarrow\mathbb Z^d.
\]

The neighbouring relation is supplied as a set of pairs of datasets. The quantities \(\Delta_1,\Delta_2,\Delta_\infty\) bound the corresponding norms of the query difference.

The mechanism returns

\[
f(D)+s(Z-Np\mathbf 1),
\]

where the coordinates of \(Z\) are independent \(\operatorname{Bin}(N,p)\) variables.

The parameters satisfy \(N\in\mathbb N\), \(0<p<1\), and \(s=1/j\) for a positive integer \(j\).

Put

\[
V=Np(1-p),\quad
A=\log(1.25/\delta),\quad
B=\log(10/\delta),\quad
L=\log(20d/\delta).
\]

The two numerical hypotheses are

\[
V\ge23\log(10d/\delta),
\qquad
V\ge2\Delta_\infty/s.
\]

The arXiv guarantee is

\[
E_{\rm arXiv}
=
\frac{\Delta_2\sqrt{2A}}{s\sqrt V}
+
\frac{\Delta_2c_p\sqrt B+\Delta_1b_p}
{sV(1-\delta/10)}
+
\frac{\frac23\Delta_\infty A+
\Delta_\infty d_pLB}{sV}.
\]

The published version replaces the \(2/3\) multiplying \(A\) by \(d_p\). The distinction disappears at \(p=1/2\).

The appendix defines

\[
\begin{aligned}
b_p&=\frac23(p^2+(1-p)^2)+(1-2p),\\
c_p&=\sqrt2\,[3p^3+3(1-p)^3+2p^2+2(1-p)^2],\\
d_p&=\frac43(p^2+(1-p)^2).
\end{aligned}
\]

At \(p=1/2\), the defining expression gives \(c_p=7\sqrt2/4\). The theorem separately gives \(5/2\). I tested both.

The arXiv formula appears in Equation (7). The published formula appears in Equation (6).

I found no upper bound on epsilon in either Theorem 1.

The Gaussian lemma preceding the binomial analysis does have a noise condition that ensures epsilon at most one. Its hypothesis does not occur in the binomial theorem.

### 3.3. Modelling choices

| Choice | Verdict | Reason |
|---|---|---|
| Two adjacent datasets | MATCHES THE PAPER | Arbitrary specified neighbouring relation |
| Query values \(0,\Delta\) | MATCHES THE PAPER | Integer query |
| Dimension one | MATCHES THE PAPER | Permitted |
| \(p=1/2\) | MATCHES THE PAPER | Explicitly discussed |
| \(s=1\) | MATCHES THE PAPER | \(j=1\) |
| \(N\) even | MATCHES THE PAPER | Permitted |
| \(\Delta_1=\Delta_2=\Delta_\infty=\Delta\) | MATCHES THE PAPER | Exact scalar sensitivities |
| Centering by \(Np\) | MATCHES THE PAPER | Equation (6) in arXiv |
| Calculating probabilities before subtracting \(Np\) | MATCHES THE PAPER | Common translation of the output and event |
| Testing the complete output | MATCHES THE PAPER | Theorem concerns the released value |
| Testing the direction shifted against unshifted | MATCHES THE PAPER | Both orientations can be included in the neighbour relation |
| Using the full binomial support | MATCHES THE PAPER | No truncation in the mechanism |
| Using a tail event | MATCHES THE PAPER | The definition quantifies over measurable events |
| Allowing epsilon above one | MATCHES THE PAPER | Theorem 1 has no such restriction |
| Imposing an additional epsilon bound | DIFFERS | It would change the theorem's domain |
| Using \(c_p=5/2\) | MATCHES THE PAPER | Explicit value in Theorem 1 |
| Using \(c_p=7\sqrt2/4\) | MATCHES THE PAPER | Value from the appendix definition |

The six scalar examples require no interpretation of randomized sensitivity or distributed training.

### 3.4. Independent numerical reconstruction

Let

\[
b_k=2^{-N}\binom Nk,
\]

with zero mass outside \(0,\ldots,N\).

For the shifted distribution against the unshifted one,

\[
\delta_{\rm exact}(\varepsilon)
=\sum_k(b_{k-\Delta}-e^\varepsilon b_k)_+.
\]

The ratio \(b_{k-\Delta}/b_k\) is strictly increasing over the common support. This follows directly from the consecutive binomial mass ratios. The optimum event is therefore an upper tail.

I used exact integer binomial sums for \(N\le16000\). For the larger examples I used 90-digit arithmetic and a backward recurrence. I independently certified lower bounds using rational arithmetic and outward rounding.

| \(N\) | \(\Delta\) | Target delta | Epsilon from defining \(c_p\) | Actual delta | Epsilon from \(5/2\) | Actual delta with \(5/2\) |
|---:|---:|---:|---:|---:|---:|---:|
| 480 | 60 | 0.5 | 13.833681845 | 0.5221786761 | 13.856570794 | 0.5206026994 |
| 8000 | 1000 | 0.1 | 62.082425988 | \(1-2.8901\cdot10^{-17}\) | 62.109658369 | \(1-2.9200\cdot10^{-17}\) |
| 16000 | 2000 | \(10^{-6}\) | 267.698787977 | \(1-8.6064\cdot10^{-14}\) | 267.749225629 | \(1-8.7243\cdot10^{-14}\) |
| 4000000 | 3000 | 0.1 | 6.813588962 | 0.1463624944 | 6.813752357 | 0.1463504279 |
| 400000000 | 25000 | 0.001 | 9.459550980 | 0.0025569651 | 9.459570045 | 0.0025569063 |
| 400000000 | 20000 | 0.00001 | 9.719807721 | 0.0000181736130 | 9.719826399 | 0.0000181728933 |

The optimal tail starting points, in the uncentered integer coordinate, were respectively

\[
298,\ 4624,\ 9532,\ 2003772,\ 200050339,\ 200058600.
\]

The same starting points worked for both constants.

### 3.5. Rational certificates

The following lower bounds apply to both printed choices of \(c_p\).

| \(N\) | \(\Delta\) | Certified lower bound on actual delta |
|---:|---:|---:|
| 480 | 60 | 0.52011 |
| 8000 | 1000 | 0.96799 |
| 16000 | 2000 | 0.98024 |
| 4000000 | 3000 | 0.14633 |
| 400000000 | 25000 | 0.0025555 |
| 400000000 | 20000 | 0.000018166 |

For the four finite-sum certificates, I used the Wallis bounds

\[
\frac1{\sqrt{\pi(m+1/2)}}<
2^{-2m}\binom{2m}m
<
\frac1{\sqrt{\pi m}}.
\]

I bounded \(\pi\) between \(3.14159\) and \(3.14160\).

The recurrence is

\[
b_{k+1}=b_k\frac{N-k}{k+1}.
\]

I propagated lower and upper integer bounds with fixed denominator \(10^{65}\). Every multiplication and division was rounded outward.

The event used in each certificate was finite. Omitting the remaining event points requires no probability approximation.

For the exponential upper bounds I used the Taylor sum through degree 140 and a geometric bound on the remaining positive terms.

The logarithm upper bounds were checked by exponentiating rational candidates and using positive Taylor sums.

The other two certificates use the concentration proof below.

### 3.6. Short concrete Lean theorem

**Statement.** Let \(X\sim\operatorname{Bin}(8000,1/2)\). Consider the two adjacent query values \(0\) and \(1000\). Let \(s=1\), \(d=1\), \(\delta=1/10\).

Both numerical hypotheses of cpSGD Theorem 1 hold. The mechanism fails the claimed privacy guarantee for either specified value of \(c_{1/2}\).

**Proof.**

Here \(V=2000\). The sensitivity condition is equality,

\[
2\Delta_\infty=2000.
\]

Also,

\[
23\log100<23\cdot5<2000.
\]

Use the common upper bounds

\[
c_{1/2}\le5/2,\qquad
\log12.5<3,\qquad
\log100<5,\qquad
\log200<6.
\]

The three terms of the printed epsilon satisfy

\[
\begin{aligned}
\frac{1000\sqrt{2\log12.5}}{\sqrt{2000}}
&<60,\\
\frac{1000((5/2)\sqrt{\log100}+1/3)}
{2000(1-1/100)}
&<5,\\
\frac{1000(2/3)(\log12.5+\log200\log100)}
{2000}
&<12.
\end{aligned}
\]

Hence \(E_{\rm print}<77<100\).

In uncentered coordinates, take

\[
A=\{k:k\ge4750\}.
\]

Then

\[
\Pr[X+1000\in A]
=\Pr[X\ge3750]
\ge1-\frac{2000}{250^2}
=0.968
\]

by Chebyshev.

Hoeffding gives

\[
\Pr[X\in A]
\le
\exp\left(-\frac{2\cdot750^2}{8000}\right)
=e^{-140.625}.
\]

Therefore

\[
\begin{aligned}
H_{e^{E_{\rm print}}}
&\ge 0.968-e^{100-140.625}\\
&>0.967\\
&>0.1.
\end{aligned}
\]

The corresponding event for the actual centered mechanism is \([750,\infty)\).

For a direct proof of the Hoeffding step, represent \(X-4000\) as a sum of 8000 independent centered fair bits. Their exponential moments satisfy

\[
\mathbb E e^{t(B-1/2)}
=\cosh(t/2)\le e^{t^2/8}.
\]

Markov's inequality and \(t=4\cdot750/8000\) give the stated bound.

This proof has considerable numerical slack.

### 3.7. An additional counterexample below epsilon one

The note reports a search with no failure below epsilon one in the scalar symmetric setting.

The unrestricted theorem has another problem. The definition of \(b_p\) contains the signed quantity \(1-2p\).

Take

\[
\begin{gathered}
p=99/100,\quad N=100000,\quad V=990,\\
d=255^2=65025,\quad s=1,\quad\delta=1/10.
\end{gathered}
\]

Let the two query values be the zero vector and the all-ones vector.

Then

\[
\Delta_\infty=1,\qquad
\Delta_2=255,\qquad
\Delta_1=65025.
\]

The numerical hypotheses hold because

\[
23\log(100d)<361<990,\qquad 2<990.
\]

The signed coefficient is

\[
b_p=-0.326533333333\ldots.
\]

My independent evaluation gives

\[
E_{\rm arXiv}=0.4988010531087052112\ldots
\]

and

\[
E_{\rm NeurIPS}=0.5004345277147615\ldots.
\]

Both are below one.

Let \(Y\) be the sum of the coordinates of the released centered vector.

Under the two inputs its means are \(0\) and \(d\). Its variance is \(dV\) in both cases.

Take \(A=\{Y\ge d/2\}\). Chebyshev gives

\[
P(A)\ge1-\frac{4V}{d},\qquad
Q(A)\le\frac{4V}{d}.
\]

For every \(\varepsilon\le1\),

\[
H_{e^\varepsilon}(P,Q)
\ge1-(1+e)\frac{3960}{65025}
>0.75.
\]

This exceeds \(0.1\).

The result depends on the signed expression printed in arXiv Equation (17) and the corresponding published appendix Equation (16). The theorem permits \(p>1/2\).

The analytic counterexample remains valid with the published version's different coefficient on the final logarithmic term.

A restriction to \(\varepsilon\le1\) alone therefore fails as a repair of the general theorem.

I independently checked 180 scalar symmetric cases satisfying the printed variance conditions and epsilon at most one. The maximum observed ratio of actual to target delta was \(0.01360\). That finite check supplies no universal theorem for the symmetric case.

### 3.8. Location of the proof failure

The arXiv proof of Theorem 1 begins on page 21. The decisive calculation is on page 22.

Write

\[
\Delta=f(D_2)-f(D_1).
\]

The proof seeks a set \(V_0\) with high probability under \(T\), such that for \(v\in V_0\),

\[
\Pr[T=v]\le e^\varepsilon\Pr[T=v-\Delta].
\]

The calculation using Lemma 5 bounds

\[
\frac{\Pr[T=v-\Delta]}{\Pr[T=v]}.
\]

This is the reciprocal.

The high-probability set is still defined under \(T\). The argument supplies no permission to transfer that set to the shifted reference law.

The accessible published appendix has the same direction discrepancy. Its corresponding auxiliary result is Lemma 4.

There are also three secondary issues.

1. Checking a privacy inequality separately on each singleton with the same additive delta is insufficient. The subsequent common high-probability-set argument would have been sufficient with the required ratio.
2. The absolute-value event in the concentration argument requires attention to both tails. The printed allocation of failure probability does not follow immediately from an ordinary two-sided Bernstein bound.
3. Bounding a signed linear correction through \(\|\Delta\|_1\) requires a nonnegative multiplying constant. Section 3.7 demonstrates a consequence of the signed choice.

The wrong likelihood-ratio direction already explains the six symmetric counterexamples.

### 3.9. A complete repair

The following replacement retains the query, noise, adjacency, dimension and quantization assumptions. It works for every epsilon and every \(p\in(0,1)\).

It replaces the claimed analytic privacy formula with the exact finite formula.

**Statement.** Define

\[
b(k)=
\begin{cases}
\binom Nk p^k(1-p)^{N-k},&0\le k\le N,\\
0,&\text{otherwise}.
\end{cases}
\]

For \(v\in\mathbb Z^d\), put

\[
B(v)=\prod_{i=1}^d b(v_i).
\]

Define the set of possible oriented integer shifts

\[
\mathcal H=
\left\{
\frac{f(D')-f(D)}s:(D,D')\text{ adjacent}
\right\}.
\]

For sensitivity bounds alone, one can instead take all integer \(h\) satisfying the three scaled norm bounds.

Then the smallest valid delta at epsilon is

\[
\boxed{
\max_{h\in\mathcal H}
\sum_{v\in\{0,\ldots,N\}^d}
\left(B(v)-e^\varepsilon B(v-h)\right)_+.
}
\]

The sensitivity bounds give a finite set of candidate shifts.

**Proof.**

Translate the output by \(-f(D)\). Divide by \(s\). Add the common vector \(Np\mathbf1\).

These operations are invertible and preserve every privacy inequality.

The two laws now have masses \(B(v)\) and \(B(v-h)\).

For any event \(A\),

\[
\sum_{v\in A}
[B(v)-e^\varepsilon B(v-h)]
\le
\sum_v[B(v)-e^\varepsilon B(v-h)]_+.
\]

Equality is attained by the event containing exactly the positive summands.

All positive summands belong to the finite support of \(B\).

Take the maximum over oriented adjacent shifts. This proves both sufficiency and necessity.

For a specified target delta, the least valid epsilon is the infimum of the nonnegative arguments at which this finite expression is at most delta. If the overlap failure probability exceeds delta, no finite epsilon suffices.

The scalar version is closely related to [2302.09624, Theorem 1](https://arxiv.org/pdf/2302.09624). The finite privacy-loss calculation also follows from [2006.07134](https://arxiv.org/pdf/2006.07134).

A universal sufficient analytic alternative is also available.

Let

\[
a=\sqrt{\frac N2\log\frac{2d}{\delta}},
\qquad H=\Delta_\infty/s.
\]

Assume

\[
a+H<\min(Np,N(1-p)).
\]

Define

\[
L=
\max_{\substack{k\in\mathbb Z\\
|k-Np|\le a+H\\
0\le k<N}}
\left|
\log\frac{(N-k)p}{(k+1)(1-p)}
\right|.
\]

Then the mechanism satisfies

\[
\left(\frac{\Delta_1}{s}L,\delta\right)\text{-DP}.
\]

Indeed, with probability at least \(1-\delta\), every coordinate of the noise is within \(a\) of its mean. This follows from Hoeffding and a union bound. Every intermediate integer along the path from \(v_i\) to \(v_i-h_i\) lies within \(a+H\) of the mean. Consecutive log mass ratios are bounded by \(L\). Telescoping gives a total log ratio at most \(\|h\|_1L\). The exceptional set contributes at most delta.

This establishes a direct sufficient bound without relying on the disputed argument.

### 3.10. Consequences for Theorems 3 and 4

I checked the published quantization and rotation formulas. The unrestricted privacy clauses of the downstream mean-estimation theorems admit concrete failures too.

Use

\[
d=2,\quad n=2,\quad m=64000,\quad
k=15999,\quad p=1/2,\quad D=1,\quad\delta=0.1.
\]

The aggregate noise in each coordinate has \(N=128000\) and \(V=32000\).

The printed sensitivity bound is \(\Delta_\infty=k+1=16000\). The variance hypothesis is equality in that component.

Put

\[
u=\frac{2X^{\max}}{15998}.
\]

The central grid point is zero.

For Theorem 3, take \(X^{\max}=1\). The first client has either

\[
(5000u,5000u)
\quad\text{or}\quad
(-5000u,-5000u).
\]

The other client has vector zero.

Both inputs have Euclidean norm below one. All coordinates are exact quantization grid points. The stochastic quantizer is deterministic on them.

After reversing the public output scaling, the sum of the two coordinate noises has variance \(64000\). The two means differ by \(20000\).

The printed arXiv sensitivity expressions, evaluated with the larger \(c_p\), give an epsilon below \(216\). The published expression is also bounded by this value.

For Theorem 4, take

\[
X^{\max}=\sqrt{2\log80}.
\]

Use

\[
v=(1800u,1800u).
\]

The input vectors can be chosen as \(\pm(\sqrt2\,1800u,0)\). Their norms are below one.

The two-dimensional randomized Hadamard transformation sends these vectors to \(\pm v\), possibly with a common sign reversal determined by the public randomness.

Every transformed coordinate is again an exact grid point.

After applying the inverse rotation, the first output coordinate has an equivalent scalar experiment with separation \(7200\) and variance \(64000\) in integer sum units. Symmetry of the centered binomial noise removes the random sign from the distribution.

The printed epsilon is below \(81\).

In either case, write \(H\) for the separation in integer sum units. Take the event starting 1000 below the larger mean.

Chebyshev and Hoeffding give

\[
H_{e^\varepsilon}
\ge
1-\frac{64000}{1000^2}
-\exp\left(\varepsilon-\frac{(H-1000)^2}{128000}\right).
\]

For \(H=20000\) and \(\varepsilon<216\), this exceeds \(0.93\).

For \(H=7200\) and \(\varepsilon<81\), this also exceeds \(0.93\).

The claimed deltas are \(0.2\) and \(0.3\), respectively.

| Additional statement | Verdict |
|---|---|
| Theorem 3, unrotated deterministic-grid example | CONFIRMED AS PRINTED FAILS |
| Theorem 4, rotated deterministic-grid example | CONFIRMED AS PRINTED FAILS |
| Corollaries 2 and 3, restricted communication claims | NOT CONFIRMED as failures |
| Theorem 1 noise MSE identity | Valid |
| Quantizer unbiasedness on inputs within its range | Valid |
| The general privacy conversion using a genuinely valid high-probability sensitivity bound | Valid |

The two new examples concern privacy. They do not disprove the corresponding communication counts or the elementary variance calculations.

I did not complete a separate verification of every utility statement and asymptotic corollary.

### 3.11. Experiments and prior art

The cpSGD experiments include privacy labels at epsilon two and four with delta \(10^{-9}\). The arXiv paper states that training used one epoch.

Neither the six scalar examples nor my two mean-estimation examples directly reproduce those experiments. Their reported accuracy measurements remain empirical observations. The theorem alone cannot certify the experimental privacy labels.

The classical Gaussian calibration problem for large epsilon is explicitly discussed in [1805.06530, Theorem 4](https://arxiv.org/pdf/1805.06530) and [1911.12060](https://arxiv.org/pdf/1911.12060).

The binomial failure also has a short limiting explanation. Keep \(\Delta/\sqrt V=x\) fixed. Let \(V\to\infty\). The printed correction terms vanish. The printed leading expression tends to \(x\sqrt{2\log(1.25/\delta)}\). The normalized binomial pair converges to a Gaussian shift pair. Whenever the corresponding Gaussian inequality fails strictly, sufficiently large finite binomial examples exist.

The exact finite binomial privacy calculations in [2302.09624](https://arxiv.org/pdf/2302.09624) and [2006.07134](https://arxiv.org/pdf/2006.07134) are close prior art. I found no explicit report there of these failures of the cpSGD theorem.

The [expired Internet-Draft, Section 3.2](https://datatracker.ietf.org/doc/html/draft-case-ppm-binomial-dp-01) uses cpSGD's calibration and discusses epsilon values reaching ten. I did not verify the privacy of every draft example.

The accessible NeurIPS reviews did not identify the ratio reversal. I found no official cpSGD implementation issue tracker that reported it.

**Public wording**

> The inequality in Theorem 1 of cpSGD, with its stated variance and sensitivity conditions, fails for some allowed parameters. For example, a scalar sensitivity of 1000, \(N=8000\), \(p=1/2\), \(s=1\), and \(\delta=0.1\) satisfy both conditions. The stated epsilon is below 63, while a single tail event gives a privacy discrepancy exceeding 0.95. The likelihood-ratio calculation in Appendix B bounds the reciprocal of the ratio required on the specified high-probability set.

The asymmetric example deserves a separate paragraph because it concerns a different coefficient.

## 4. U2. Fixed expected record count

### 4.1. Complete statement

Fix \(m>0\), \(\sigma>0\), and a positive integer \(T\).

For integers \(K\ge m\), define

\[
J_K\sim\operatorname{Bin}(K,m/K),
\qquad J_\infty\sim\operatorname{Pois}(m).
\]

Let

\[
P_K=\mathcal L(J_K+\sigma Z),\quad
P_\infty=\mathcal L(J_\infty+\sigma Z),\quad
Q=N(0,\sigma^2),
\]

where \(Z\) is an independent standard normal.

For each finite \(\varepsilon\ge0\),

\[
\left|
H_{e^\varepsilon}(P_K^{\otimes T},Q^{\otimes T})
-H_{e^\varepsilon}(P_\infty^{\otimes T},Q^{\otimes T})
\right|
\le\frac{Tm^2}{K}.
\]

In the reverse direction, the corresponding bound is

\[
e^\varepsilon\frac{Tm^2}{K}.
\]

For every fixed \(\alpha>1\),

\[
D_\alpha(P_K\|Q)\longrightarrow\infty.
\]

Also,

\[
D_\alpha(P_\infty\|Q)=\infty,\qquad
D_{\rm KL}(P_K\|Q)\le\frac{m+m^2}{2\sigma^2}.
\]

The finite-order remove-direction Rényi divergence is strictly increasing in \(K\).

For each fixed \(0<\delta<1\), the true two-direction epsilon remains bounded. The usual optimized Rényi-to-DP bound diverges.

### 4.2. Complete proof of the distributional limit

For \(p\in[0,1]\), compare a Bernoulli variable with a Poisson variable of mean \(p\).

The Poisson probability at zero is \(e^{-p}\ge1-p\). The Bernoulli probability at one exceeds the Poisson probability there by \(p(1-e^{-p})\). All remaining positive integers have only Poisson mass.

Thus

\[
\operatorname{TV}(\operatorname{Ber}(p),\operatorname{Pois}(p))
=p(1-e^{-p})\le p^2.
\]

Couple \(K\) independent pairs using maximal couplings for each coordinate. By a union bound, the sums differ with probability at most \(Kp^2\).

The sum of the Poisson coordinates is \(\operatorname{Pois}(Kp)\).

Setting \(p=m/K\) gives

\[
\operatorname{TV}(J_K,J_\infty)\le m^2/K.
\]

Add the same independent Gaussian to both counts. The probability of disagreement cannot increase.

Couple \(T\) independent copies. Another union bound gives

\[
\operatorname{TV}(P_K^{\otimes T},P_\infty^{\otimes T})
\le Tm^2/K.
\]

For every event \(A\),

\[
P_K^{\otimes T}(A)-tQ^{\otimes T}(A)
\le
P_\infty^{\otimes T}(A)-tQ^{\otimes T}(A)+Tm^2/K.
\]

Take the supremum and interchange the two mixtures. This proves the directed bound.

Putting the changing measure in the second argument introduces the factor \(t\). This proves the reverse bound.

### 4.3. Divergence of every Rényi order

The likelihood ratio is

\[
L_K(x)=\sum_{j=0}^K
\Pr[J_K=j]\exp\left(\frac{jx}{\sigma^2}-\frac{j^2}{2\sigma^2}\right).
\]

Retain the \(j=K\) term.

\[
L_K(x)\ge
(m/K)^K
\exp\left(\frac{Kx}{\sigma^2}-\frac{K^2}{2\sigma^2}\right).
\]

Raising to \(\alpha\) and integrating against \(Q\) gives

\[
\mathbb E_Q L_K^\alpha
\ge
(m/K)^{\alpha K}
\exp\left(\frac{\alpha(\alpha-1)K^2}{2\sigma^2}\right).
\]

Hence

\[
D_\alpha(P_K\|Q)
\ge
\frac{\alpha K^2}{2\sigma^2}
-\frac{\alpha K}{\alpha-1}\log(K/m).
\]

The right side tends to infinity.

For the limiting distribution, retain an arbitrary \(j\) term with mass \(e^{-m}m^j/j!\).

Its logarithmic contribution to the moment is at least

\[
-\alpha m+\alpha j\log m-\alpha j\log j+
\frac{\alpha(\alpha-1)j^2}{2\sigma^2}.
\]

This tends to infinity as \(j\to\infty\). A finite moment cannot dominate all these lower bounds.

### 4.4. KL bound

Convexity of KL in its first argument gives

\[
D_{\rm KL}(P_K\|Q)
\le
\sum_j\Pr[J_K=j]\frac{j^2}{2\sigma^2}.
\]

Since

\[
\mathbb E J_K^2=m(1-m/K)+m^2,
\]

the claimed upper bound follows.

The limiting KL is finite by the same argument.

### 4.5. Strict monotonicity of Rényi divergence

Split the sampling probabilities into two distinguished coordinates and all remaining coordinates.

For any convex function \(f\), conditional on the remaining count \(S\),

\[
\begin{aligned}
\mathbb E f(S+B_1+B_2)
={}&f(S)+(r_1+r_2)[f(S+1)-f(S)]\\
&+r_1r_2[f(S+2)-2f(S+1)+f(S)].
\end{aligned}
\]

Equalizing the rates while keeping their sum fixed increases the product. It therefore increases the convex expectation.

Start from \(K\) rates \(m/K\) and one zero rate. Equalize to \(K+1\) rates \(m/(K+1)\). This gives the required convex order.

The Gaussian-mixture moment monotonicity result in the existing sampling development applies. A direct proof is also short.

For a count distribution \(w\), let \(L_w\) denote the Gaussian-mixture likelihood ratio in standard normal coordinates.

Interpolate the count distributions linearly. The derivative of the \(\alpha\)-moment is

\[
\alpha\sum_j(v_j-w_j)
\mathbb E[L_\theta(Z+j/\sigma)^{\alpha-1}].
\]

The likelihood ratio is a positive combination of exponential functions. It is log-convex. Raising it to a positive power preserves log-convexity.

The function of \(j\) inside the expectation is strictly convex whenever the distribution assigns positive mass to a positive shift.

The count distributions differ strictly in convex order. The derivative is positive.

This proves strict monotonicity for every real \(\alpha>1\).

### 4.6. Optimized epsilon and attainment

For the usual conversion, fix any target \(M>0\).

Choose \(\alpha_0>1\) close enough to one that

\[
\frac{\log(1/\delta)}{\alpha_0-1}>M.
\]

For \(\alpha<\alpha_0\), the conversion term exceeds \(M\).

For \(\alpha\ge\alpha_0\), monotonicity in Rényi order gives

\[
D_\alpha(P_K\|Q)\ge D_{\alpha_0}(P_K\|Q).
\]

The latter eventually exceeds \(M\).

The optimized bound therefore diverges. The same conclusion holds for the tighter conversion used in U1. Its conversion term tends to infinity at order one and has a finite lower bound away from one.

For the true profile, the limiting Gaussian mixture and \(Q\) have everywhere positive densities. The two directed profiles tend to zero as epsilon tends to infinity, by dominated convergence.

Choose a finite epsilon at which both limiting profiles are below \(\delta/2\). The convergence bounds handle all sufficiently large \(K\). The remaining finitely many \(K\) each have a finite admissible epsilon.

Finite-\(K\) worst pairs are attained by aligned unit gradients and zero contributions from other users. The limiting Poisson law is an actual probability experiment. It is a limit of the finite-record experiments.

The limiting profile is not a universal pointwise upper bound over \(K\). U3 gives strict decrease at epsilon zero.

### 4.7. Numerical checks and prior art

For \(m=0.5,\sigma=1,T=1\), my calculations gave

| \(K\) | TV | \(D_2(P_K\|Q)\) |
|---:|---:|---:|
| 5 | 0.1782789853 | 2.9020 |
| 10 | 0.1766535724 | 40.1027 |
| 20 | 0.1758492317 | 252.4448 |
| 50 | 0.1753694631 | 2039.4830 |
| 100 | 0.1752100240 | 8940.3365 |
| Poisson limit | 0.1750508297 | Infinite |

I also checked the stated one-step convergence bound for five expected counts, three noise scales and several epsilon values.

I did not reproduce the note's discretized 1000-round accountant.

The finite-count Gaussian mixture and its tightness appear in [2401.10294, Theorem 3.1 and Section 3.3](https://arxiv.org/pdf/2401.10294). The fixed-compute setting and sampling probability appear in [2407.07737, Section 3](https://arxiv.org/pdf/2407.07737).

The TV convergence follows from the Bernoulli-to-Poisson approximation and product coupling. The Rényi divergence follows from the largest-count term. I found no earlier source explicitly combining these statements into the accounting separation.

## 5. U3. Strict TV decrease and the unique crossing

This section closes the missing step for every \(K\).

### 5.1. Complete statement

Let \(K\ge1\), \(0<m<K\), and \(\sigma>0\).

Define \(P_K,P_{K+1},Q\) as in Section 4.

Then

\[
\operatorname{TV}(P_{K+1},Q)
<
\operatorname{TV}(P_K,Q).
\]

There is exactly one \(\varepsilon_*>0\) such that

\[
H_{e^{\varepsilon_*}}(P_{K+1},Q)
=
H_{e^{\varepsilon_*}}(P_K,Q).
\]

For \(0\le\varepsilon<\varepsilon_*\), the \(K+1\) profile is strictly smaller.

For \(\varepsilon>\varepsilon_*\), it is strictly larger.

These are attained values.

### 5.2. A threshold bound

Use record-count coordinates. The noise has variance \(\sigma^2\).

Let \(J\) be a nonnegative integer count with positive mean. Its Gaussian mixture has likelihood ratio

\[
L(x)=\mathbb E
\exp\left(\frac{2xJ-J^2}{2\sigma^2}\right).
\]

The function \(L\) is strictly increasing. There is a unique threshold \(a\) with \(L(a)=1\).

At this threshold, Jensen gives

\[
1\ge
\exp\left(
\frac{2a\mathbb E J-\mathbb E J^2}{2\sigma^2}
\right).
\]

Therefore

\[
\boxed{2a\le\frac{\mathbb E J^2}{\mathbb E J}.}
\]

For an independent Bernoulli sum with probabilities \(r_i\) and total mean \(m\),

\[
2a\le m+1-\frac{\sum_i r_i^2}{m}.
\]

### 5.3. A telescoping lemma

Fix \(a\in\mathbb R\), \(\sigma>0\). Define

\[
f(j)=\Phi((j-a)/\sigma),\qquad
b_j=f(j+1)-f(j).
\]

Let \(w_j\) be a finitely supported probability mass function on nonnegative integers.

Suppose there exists an integer \(L\ge0\) such that

\[
2a-2<L,
\qquad
w_0\le w_1\le\cdots\le w_L.
\]

Suppose also \(w_0>0\).

Then

\[
\boxed{\sum_j w_j[b_j-b_{j+1}]>0.}
\]

**Proof.**

The quantity \(b_j\) is the Gaussian mass of an interval of length one centered at \(j+1/2\), relative to a Gaussian centered at \(a\).

It strictly decreases with the distance \(|j+1/2-a|\).

For any \(0\le i\le L\),

\[
\sum_{j=i}^L(b_j-b_{j+1})
=b_i-b_{L+1}.
\]

The assumption \(2a-2<L\) implies

\[
a<\frac{i+L+2}{2}.
\]

The center \(i+1/2\) is therefore closer to \(a\) than \(L+3/2\).

Thus every displayed suffix sum is strictly positive.

Now write

\[
\begin{aligned}
\sum_{j=0}^Lw_j(b_j-b_{j+1})
={}&w_0(b_0-b_{L+1})\\
&+\sum_{i=1}^L(w_i-w_{i-1})(b_i-b_{L+1}).
\end{aligned}
\]

The first term is strictly positive. The other terms are nonnegative.

For \(j>L\), the assumption implies \(j+1>a\). Hence \(b_j>b_{j+1}\).

Adding the remaining terms proves the claim.

### 5.4. The interpolation that proves U3

For

\[
0\le r\le\frac{m}{K+1},
\]

put

\[
p(r)=\frac{m-r}{K}.
\]

Use \(K\) Bernoulli variables of rate \(p(r)\) and one Bernoulli variable of rate \(r\).

At the left endpoint the count is \(J_K\). At the right endpoint it is \(J_{K+1}\).

Throughout the path,

\[
0\le r\le p<1,\qquad Kp+r=m.
\]

Write \(V(r)\) for the TV distance to the noise distribution.

At a fixed threshold \(a\), the derivative of the mixture's upper-tail probability with respect to \(r\) is

\[
(p-r)\,
\mathbb E\left[
f(S+2)-2f(S+1)+f(S)
\right],
\]

where

\[
S\sim\operatorname{Bin}(K-1,p).
\]

To see the identity, increase the last rate by one unit of differential change. Decrease each of the first \(K\) rates by \(1/K\). Their derivative contributions are equal by symmetry.

Condition on the other \(K-1\) variables. The difference between the derivative with respect to the last rate and the derivative with respect to one of the first rates is exactly the displayed second difference multiplied by \(p-r\).

Now choose the optimum TV threshold \(a=a(r)\).

The threshold bound gives

\[
\begin{aligned}
2a-2
&\le Kp+r-1-\frac{Kp^2+r^2}{Kp+r}\\
&\le Kp-1,
\end{aligned}
\]

because

\[
Kp^2+r^2-r(Kp+r)=Kp(p-r)\ge0.
\]

Set

\[
L=\lfloor Kp\rfloor.
\]

Then

\[
2a-2<L.
\]

The binomial masses of \(S\) satisfy

\[
\frac{w_{j+1}}{w_j}
=
\frac{K-1-j}{j+1}\frac p{1-p}.
\]

This ratio is at least one precisely when \(j+1\le Kp\).

Hence

\[
w_0\le\cdots\le w_L.
\]

The telescoping lemma yields

\[
\mathbb E[
f(S+2)-2f(S+1)+f(S)]<0.
\]

For every interior point before the right endpoint, \(p-r>0\).

It remains to justify differentiation at the moving optimum.

The likelihood-ratio derivative with respect to the threshold is strictly positive. The threshold is therefore differentiable by implicit differentiation. The partial derivative of the TV objective with respect to its threshold vanishes at the maximizing threshold.

Consequently the derivative of \(V(r)\) equals the fixed-threshold partial derivative computed above.

Thus

\[
V'(r)<0
\quad\text{for}\quad
0<r<m/(K+1).
\]

Continuity at both endpoints gives

\[
\boxed{V(m/(K+1))<V(0).}
\]

This proves the strict TV comparison for all \(K\ge1\).

The proof also covers \(K=1\), where \(S=0\) and the telescoping interval has length one.

### 5.5. Exactly one crossing

Extend the \(K\)-record binomial law by zero at \(K+1\).

Write \(p_j\) for the \(K+1\)-record law and \(q_j\) for the \(K\)-record law.

For \(0\le j\le K\),

\[
R_j=\frac{p_j}{q_j}.
\]

Direct cancellation gives

\[
\frac{R_{j+1}}{R_j}
=
\frac{K+1-j}{K-j}
\frac{K-m}{K+1-m}.
\]

The ratio on the right is strictly increasing in \(j\).

Thus \(R_j\) first decreases and then increases, allowing equality at one adjacent pair.

At zero,

\[
p_0=(1-m/(K+1))^{K+1}
>
(1-m/K)^K=q_0.
\]

This follows by differentiating

\[
x\log(1-m/x)
\]

for \(x>m\), or by the standard monotonicity of the binomial approximation to \(e^{-m}\).

At the final support point,

\[
p_{K+1}>0=q_{K+1}.
\]

Since both distributions have mass one, there is at least one negative difference.

The coefficient differences therefore have the sign pattern

\[
+,\quad -,\quad +,
\]

with possible zeros at the boundaries.

The existing theorem `mixGauss_unique_crossing` in `TwoLevelHospital.lean` applies with locations \(j/\sigma\). Its hypotheses allow zero weights and the required two sign boundaries.

It yields exactly one crossing above \(q_0\) in the likelihood threshold coordinate.

Section 5.4 proves strict negativity of the profile difference at \(t=1\). The unique crossing therefore has \(t_*>1\).

Taking logarithms gives the desired \(\varepsilon_*>0\).

For completeness, the crossing argument can also be derived directly. The difference of the two likelihood ratios, multiplied by the common positive Gaussian density factor, is an exponential polynomial with two sign changes. It has at most two real zeros by the variation-diminishing property of the exponential kernel. Both tails are positive and the total integral of the density difference is zero. The likelihood-ratio functions therefore cross twice. Differentiating the two call functions with respect to \(t\) compares their threshold probabilities. The derivative difference has the corresponding two sign changes. The equal means of the likelihood ratios and vanishing call functions at infinity give one interior crossing. The existing Lean theorem supplies this last argument directly.

### 5.6. Numerical checks

My independent calculations gave

| \(m\) | \(K\) | TV at \(K\) | TV at \(K+1\) | Crossing epsilon |
|---:|---:|---:|---:|---:|
| 0.1 | 1 | 0.0382924923 | 0.0379440082 | 0.0613280733 |
| 0.1 | 4 | 0.0377703302 | 0.0377356591 | 0.0654655103 |
| 0.5 | 1 | 0.1914624613 | 0.1832591074 | 0.2495869773 |
| 0.5 | 4 | 0.1790993902 | 0.1782789853 | 0.3556770665 |

Here \(\sigma=1\).

I also checked record counts through 12, including \(m=0.91K\), at two additional noise scales.

I found no prior paper stating this consecutive-count crossing result. The proof uses the existing local Gaussian-mixture crossing theorem. The additional result is the location of that crossing above epsilon zero.

## 6. U4. Unequal sampling probabilities

### 6.1. Exact reduction

Let the two rates be \(p,q\). Let \(S\) contain all other Bernoulli variables. Let

\[
J=S+B_p+B_q.
\]

At a fixed threshold \(a\),

\[
\begin{aligned}
\mathbb E f(J)
={}&\mathbb E f(S)
+(p+q)\mathbb E[f(S+1)-f(S)]\\
&+pq\mathbb E[f(S+2)-2f(S+1)+f(S)].
\end{aligned}
\]

A strict equalization at fixed sum increases \(pq\).

Let \(a\) be the optimizing TV threshold along the equalization path.

The needed inequality is

\[
\mathbb E[f(S+2)-2f(S+1)+f(S)]<0.
\]

The same implicit differentiation argument as in U3 applies.

### 6.2. A proved sufficient condition

Let \(w_j=\Pr[S=j]\). Suppose there is an integer \(L\) with

\[
w_0\le\cdots\le w_L,\qquad
2a-2<L.
\]

Then the conclusion follows from Section 5.3.

An explicit sufficient condition is

\[
m-1-\frac{\sum_i r_i^2}{m}<L,
\]

where \(m=\sum_i r_i\), provided the probabilities of \(S\) increase through \(L\).

A particularly simple case is \(m\le1\). The Jensen bound gives \(2a-2<0\). Take \(L=0\). This proves strict equalization for every such rate vector with positive remaining zero-count probability.

More generally, the Poisson-binomial mode theorem gives an increasing prefix ending at least at \(\lfloor\mathbb ES\rfloor\). See the discussion of the classical rule in [2408.06477, Section 5](https://arxiv.org/pdf/2408.06477).

### 6.3. Named gap

**The missing inequality is the threshold comparison for the remaining Poisson-binomial distribution when the distinguished rates are large.**

The Jensen bound need not put \(2a-2\) below \(\lfloor\mathbb ES\rfloor\).

For example, if \(p\) and \(q\) are close to one and the remaining count has a small nonintegral mean, the sufficient condition can fail.

That failure of the sufficient condition says nothing about the truth of the original conjecture.

The special interpolation in U3 satisfies the required comparison because its remaining \(K-1\) rates are equal and the distinguished smaller rate is bounded by their common rate.

I independently checked 729 additional equalizations with four remaining rates. They included boundary rates zero and one. All decreased TV strictly.

The closest external source I found was [2601.04079](https://arxiv.org/pdf/2601.04079). Its homogenization results concern Bernoulli product distributions and related comparisons. They do not establish the required signed Gaussian second difference.

**Attainment.** Each finite configuration has an attained TV testing threshold. The unresolved issue concerns the ordering of these attained values.

## 7. U5. One record inside a user-level run

### 7.1. Complete statement

Fix \(0<q\le1\), \(C>0\), \(\sigma>0\).

Sample each user independently with probability \(q\). If selected, compute that user's average gradient, clip the average to norm \(C\), and contribute it to the sum.

Add independent Gaussian noise with covariance \(\sigma^2C^2I\).

The user under consideration retains at least one other record after the protected record is removed.

Assume the sampled user's complete average is used. More generally, allow inner sampling procedures that can realize the same clipped averages.

The exact worst one-record pair, in units of \(C\), is

\[
P_+=(1-q)N(0,\sigma^2)+qN(1,\sigma^2),
\]

\[
P_-=(1-q)N(0,\sigma^2)+qN(-1,\sigma^2).
\]

The corresponding whole-user pair is \(P_+\) against \(Q=N(0,\sigma^2)\).

For every finite \(\varepsilon\ge0\),

\[
H_{e^\varepsilon}(P_+,P_-)
>
H_{e^\varepsilon}(P_+,Q).
\]

The record pair also strictly exceeds the two-direction whole-user profile.

### 7.2. Proof

Condition on the contributions of other users. Translate away their common contribution.

Let \(A\) be a measurable event with centered Gaussian probability \(a\).

The Gaussian shift testing inequality gives, for any vector of norm at most one,

\[
\Phi(\Phi^{-1}(a)-1/\sigma)
\le
\Pr[Z_\sigma+v\in A]
\le
\Phi(\Phi^{-1}(a)+1/\sigma).
\]

The upper endpoint is attained by a half-space and a unit vector pointing into it. The lower endpoint is attained by the opposite vector.

Consequently the two record-adjacent laws satisfy

\[
P(A)\le(1-q)a+q\Phi(\Phi^{-1}(a)+1/\sigma),
\]

\[
P'(A)\ge(1-q)a+q\Phi(\Phi^{-1}(a)-1/\sigma).
\]

The two endpoints are simultaneously attained by the scalar pair \(P_+,P_-\).

Taking the supremum proves domination in either direction.

For attainment, use the two gradients

\[
3Cv,\quad -Cv,
\]

with \(v\) a unit vector.

Their average is \(Cv\). Removing the first leaves \(-Cv\). Clipping preserves both values.

The whole-user pair is attained by a user contributing \(Cv\) when present.

For strictness, let \(A\) be the optimal upper half-line for \(P_+\) against \(Q\). It is nontrivial at every finite epsilon, because the likelihood ratio is unbounded above.

Then

\[
P_-(A)<Q(A).
\]

It follows that

\[
P_+(A)-e^\varepsilon P_-(A)
>
P_+(A)-e^\varepsilon Q(A).
\]

This proves strictness in the remove direction.

For the reverse whole-user direction, its optimal nontrivial event is a lower half-line. On that event \(P_-\) has strictly greater probability than \(Q\). Apply the same reasoning to \(P_-\) against \(P_+\).

If the reverse whole-user discrepancy vanishes, strictness follows from positivity of the record pair's discrepancy.

Finally, reflection interchanges \(P_+\) and \(P_-\). Their two directed profiles are equal.

### 7.3. Two qualifications to the note

The proposed attainment example with gradients \(+2v,-v\) has average \(v/2\). With clipping radius one it does not attain the stated endpoint. The gradients \(+3v,-v\) do.

The paper [2406.14322, Algorithm 2](https://arxiv.org/pdf/2406.14322) describes drawing a cohort of \(n\) users and sampling records within each user. The independent Poisson user sampler is explicitly present in [2407.07737, Algorithm 2](https://arxiv.org/pdf/2407.07737).

The exact pair proved here requires the specified sampling and observation model. A fixed inner subsample that can omit the protected record requires separate attainment analysis.

If every individual gradient is clipped to \(C\) before taking the average, then for \(n\ge2\),

\[
\left\|\frac{g_1+\cdots+g_n}{n}
-\frac{g_2+\cdots+g_n}{n-1}\right\|
\le\frac{2C}{n}.
\]

This follows by writing the difference as \(1/n\) times the difference between \(g_1\) and the average of the other gradients.

### 7.4. Numerical results and prior art

| \(q\) | \(\sigma\) | Epsilon | Whole-user delta | Record delta |
|---:|---:|---:|---:|---:|
| 1 | 5 | 0.5 | 0.0005125361 | 0.0256298020 |
| 0.01 | 1 | 0.5 | \(2.2145190\cdot10^{-7}\) | \(2.4556481\cdot10^{-7}\) |
| 0.5 | 2 | 0.5 | 0.0073944507 | 0.0480274509 |

The two opposite mixture components follow immediately from [2403.04867, Theorem 3.8](https://arxiv.org/pdf/2403.04867) with one deletion and one insertion at the user-sampling level.

The short additional steps are the realization through record removal, and the strict Gaussian half-space comparison.

## 8. I6. Distributed discrete Gaussian

### 8.1. Version-specific verdicts

The newest arXiv version is v4, dated 8 September 2022.

The theorem is numbered 1 in the full paper and 5 in the [ICML main paper](https://proceedings.mlr.press/v139/kairouz21a/kairouz21a.pdf).

The first branch of its formula changed between the original publication and arXiv v4.

| Version and example | Verdict | Reason |
|---|---|---|
| [arXiv v1](https://arxiv.org/pdf/2102.06387v1), \(n=10,\sigma=0.04\), fixed roster, modulus two | CONFIRMED AS PRINTED FAILS | Its first branch gives the smaller privacy parameter |
| arXiv v2 | NOT CONFIRMED | Version-specific text inaccessible |
| arXiv v3 | NOT CONFIRMED | Version-specific text inaccessible |
| [arXiv v4](https://arxiv.org/pdf/2102.06387), Theorem 1, fixed roster, modulus two | CONFIRMED AS PRINTED FAILS | Footnote 3 permits zero-out |
| arXiv v4, modulus four | CONFIRMED AS PRINTED FAILS | Reproduces the reported KL to the displayed precision |
| arXiv v4, literal deletion of one noise-contributing client | CONFIRMED AS PRINTED FAILS | Direct parity calculation with ten and nine noises |
| [ICML main paper](https://proceedings.mlr.press/v139/kairouz21a/kairouz21a.pdf), Theorem 5, modulus two | CONFIRMED AS PRINTED FAILS | The older first branch is smaller |
| [ICML supplement](https://proceedings.mlr.press/v139/kairouz21a/kairouz21a-supp.pdf), Theorem 1 | CONFIRMED AS PRINTED FAILS | Same small-scale issue |
| The original note's unwrapped KL taken alone as a proof about the modular release | NOT CONFIRMED | The modular output must be checked directly |
| Propositions 13 and 14 at the example's scale | NOT CONFIRMED as failures | Their explicit scale hypothesis excludes it |
| Proposition 26 and Theorem 36, using the note's unscaled parameters | NOT CONFIRMED as failures | Their displayed parameter condition excludes those parameters |
| Proposition 26 and Theorem 36, scaled example in Section 8.6 | CONFIRMED AS PRINTED FAILS under their displayed scale condition | The scaling leaves the normalized mechanism unchanged |

### 8.2. Exact mechanism and theorem

The input dimension is a power of two. The parameters include \(c>0\), \(\gamma>0\), \(m\in\mathbb N\), \(\sigma>0\), and \(\beta\in[0,1)\).

The algorithm clips each input to norm \(c\) and divides by \(\gamma\).

It applies a publicly randomized orthogonal Hadamard transformation.

It uses randomized rounding to the integer lattice. It repeats until the prescribed norm bound is satisfied.

Each trustworthy client independently adds coordinatewise discrete Gaussian noise with scale

\[
s=\sigma/\gamma.
\]

The server's privacy observation is the coordinatewise sum modulo \(m\). The theorem assumes secure aggregation reveals only this sum.

The paper uses user addition or removal. Its footnote explicitly permits zero-out to keep the number of clients fixed. Replacement is treated separately.

The v4 theorem defines

\[
D^2=\min\left\{
c^2+\frac{\gamma^2d}{4}
+\gamma\sqrt{2\log(1/\beta)}
\left(c+\frac{\gamma\sqrt d}{2}\right),
(c+\gamma\sqrt d)^2
\right\}
\]

and

\[
\tau=10\sum_{j=1}^{n-1}
\exp\left(-2\pi^2\frac{\sigma^2}{\gamma^2}
\frac{j}{j+1}\right).
\]

Its privacy claim is \(\rho\)-zCDP with

\[
\boxed{
\rho=
\frac12\min\left\{
\frac{D^2}{n\sigma^2}+2\tau d,
\left(\frac D{\sqrt n\,\sigma}+\tau\sqrt d\right)^2
\right\}.
}
\]

The older ICML supplement and arXiv v1 use \(\tau d/2\) under the first square root. Their first branch for \(\rho\) is therefore

\[
\frac{D^2}{2n\sigma^2}+\frac{\tau d}{4}.
\]

I found no lower limit on \(\sigma/\gamma\) in Algorithm 1 or the introductory Theorem 1.

The paper's later Propositions 13 and 14 explicitly assume normalized discrete Gaussian scale at least \(1/2\).

### 8.3. Modelling choices

| Choice | Verdict | Reason |
|---|---|---|
| \(d=1\) | MATCHES THE PAPER | One is a power of two |
| Ten trustworthy clients | MATCHES THE PAPER | The privacy theorem permits this |
| \(c=\gamma=1\) | MATCHES THE PAPER | Both are positive |
| \(\sigma=0.04\) | MATCHES THE PAPER | The introductory theorem requires a positive scale |
| \(\beta=0\) | MATCHES THE PAPER | Explicitly permitted, interpreted through the unconditional rounding limit |
| Positive \(\beta=0.01\) | MATCHES THE PAPER | Gives the same norm bound in the example |
| One client input equal to one | MATCHES THE PAPER | Exactly at the clipping radius |
| All other inputs zero | MATCHES THE PAPER | Permitted |
| Zeroing the protected input | MATCHES THE PAPER | Footnote 3 |
| Removing the client and its noise | MATCHES THE PAPER under literal deletion | Definition 5 discusses variable-size inputs |
| Replacement by the opposite input | DIFFERS | Excluded from this guarantee |
| Public sign transformation | MATCHES THE PAPER | In dimension one it is a random sign |
| Exact rounding of integers | MATCHES THE PAPER | Forced by the stated unbiased rounding rule |
| Independent discrete Gaussian noises | MATCHES THE PAPER | Algorithm 1 |
| Unwrapped sum as the adversary's observation | DIFFERS | The theorem specifies a modular sum |
| Modulus two or four | MATCHES THE PAPER | The privacy theorem gives no lower bound excluding either |
| Testing parity | MATCHES THE PAPER | It is an event of the modular output |
| KL as a necessary zCDP condition | MATCHES THE PAPER | Follows by taking Rényi order down to one |

The positive-\(\beta\) version avoids any convention about \(\log(1/0)\).

### 8.4. Independent reconstruction

Use

\[
d=c=\gamma=1,\quad n=10,\quad
\sigma=1/25,\quad \beta=0.01.
\]

Then \(D^2=4\). The first candidate in the minimum exceeds four.

The normalized discrete Gaussian mass at \(k\) is proportional to

\[
e^{-312.5k^2}.
\]

The rotation preserves zero and sends the protected value to \(+1\) or \(-1\). Both have odd parity.

I obtained

\[
\tau=87.79491864583903316\ldots
\]

and

\[
\rho_{\rm v4}
=212.7949186458390332\ldots.
\]

For the older first branch,

\[
\rho_{\rm ICML}
=146.9487296614597583\ldots.
\]

Let \(p\) be the probability that one noise variable is odd. The probability that a sum of \(n\) independent such noises is odd is

\[
p_n=\frac{1-(1-2p)^n}{2}.
\]

For \(n=10\),

\[
p_{10}=3.837111337869570134\cdot10^{-135}.
\]

The fixed-roster parity laws are Bernoulli variables with probabilities \(1-p_{10}\) and \(p_{10}\).

Their KL divergence is

\[
(1-2p_{10})\log\frac{1-p_{10}}{p_{10}}
=309.5042677264460090\ldots.
\]

At Rényi order \(1.01\),

\[
\frac{D_{1.01}}{1.01}
=306.4398690360851574\ldots.
\]

Both contradict the v4 and ICML bounds.

The direct four-residue convolution gives the following results.

| Protected-side noise count | Other-side noise count | Observation | KL |
|---:|---:|---|---:|
| 10 | 10 | Parity | 309.5042677264 |
| 10 | 9 | Parity | 309.6096282421 |
| 10 | 10 | Modulo four, conditional on public sign | 310.1974149070 |
| 10 | 9 | Modulo four, conditional on public sign | 310.3027754227 |
| 11 | 10 | Modulo four, conditional on public sign | 310.1974149070 |

The direct unwrapped central-term calculation reproduces \(310.1974149070\).

The parity experiment supplies the simplest complete counterexample. It does not depend on revealing the random sign.

### 8.5. Elementary proof of failure

Let

\[
r=e^{-312.5}.
\]

For one noise variable \(X\),

\[
\Pr[X\ne0]
\le2\sum_{j\ge1}r^j
=\frac{2r}{1-r}<3r.
\]

For ten clients,

\[
\Pr[\exists i:X_i\ne0]<30r<e^{-308}.
\]

Let \(A\) be the odd residue modulo two.

Then

\[
P(A)>1-e^{-308},\qquad Q(A)<e^{-308}.
\]

The same bound works when the second dataset has nine noise contributors.

By data processing, the KL divergence of the released output is at least the binary KL divergence of this event.

For probabilities \(u=P(A)\) and \(v=Q(A)\),

\[
D_{\rm KL}(\operatorname{Ber}(u)\|
\operatorname{Ber}(v))
\ge u\log(1/v)-\log2.
\]

Thus the KL exceeds \(306\).

Meanwhile,

\[
\tau<90,\qquad
\rho_{\rm v4}
\le\frac{4}{2\cdot10\cdot(1/25)^2}+90=215.
\]

Therefore the claimed zCDP inequality fails.

With nine as the noise-count parameter on the smaller side, the corresponding upper bound is below \(220\), so this reading fails as well.

### 8.6. The later scale condition

The v4 text of Proposition 26 and Theorem 36 displays

\[
\sigma^2\ge\gamma/2>0.
\]

The condition needed to invoke Proposition 14 after normalization is

\[
\sigma/\gamma\ge1/2.
\]

These expressions are different.

Scale all inputs, \(c,\gamma,\sigma\) in the preceding example by 400.

Then

\[
c=\gamma=400,\qquad \sigma=16.
\]

The displayed later condition holds,

\[
16^2=256\ge200.
\]

The normalized input remains one. The normalized noise scale remains \(0.04\).

The value of \(D^2/\sigma^2\) remains unchanged. The modulation term \(\tau\) also remains unchanged.

The parity discrepancy therefore persists.

For Proposition 26, parity of the rounded sum divided by \(\gamma\) is a measurable test.

For Theorem 36, take the one-dimensional sign transformation and choose the modular interval with period \(4\gamma\). Reduction modulo \(4\gamma\) and the final sign multiplication both preserve parity in lattice units. The sign transformation satisfies the stated sub-Gaussian flattening condition with parameter one.

This supplies a separate scaled counterexample under the later displayed assumption.

### 8.7. Location of the proof problem

The privacy part of Theorem 36 refers to Proposition 26 and then Proposition 14. The introductory Theorem 1 summarizes this analysis.

The argument applies a discrete Gaussian convolution estimate after dividing by \(\gamma\). The required lower bound belongs to the resulting normalized scale.

There is an additional issue in the cited Rényi triangle calculation.

Lemma 4 includes a bound of the form

\[
D_\alpha(P\|R)
\le D_\infty(P\|Q)+D_\alpha(Q\|R).
\]

This is false in general.

For example, take

\[
P=(1,0),\quad Q=(1/2,1/2),\quad R=(1/4,3/4).
\]

At order one,

\[
D_1(P\|R)=\log4,
\]

whereas

\[
D_\infty(P\|Q)+D_1(Q\|R)
=\log2+\tfrac12\log(4/3)<\log4.
\]

The first branch of Proposition 13 invokes such a comparison.

The special discrete Gaussian structure permits a direct proof of the needed v4 estimate. I give it next. The scale counterexample does not refute Propositions 13 and 14 on their own stated domains.

### 8.8. Complete repair of the v4 privacy statement

Use a fixed number \(n\) of noise contributors on adjacent inputs. Interpret removal as zeroing the protected contribution. Require

\[
\boxed{\sigma/\gamma\ge1/2.}
\]

Use the v4 formula for both branches.

The equivalent dimensional scale condition is \(\sigma^2\ge\gamma^2/4\).

For the old ICML formula, the following proof establishes the v4 coefficient \(2\tau d\) in the first branch. I did not establish the smaller older coefficient for all scales above \(1/2\).

**Step 1. A convolution comparison.**

Write \(D_s\) for a centered discrete Gaussian with scale \(s\ge1/2\).

Completing the square in the convolution of \(D_{\sqrt j s}\) and \(D_s\) gives a Gaussian envelope of scale \(\sqrt{j+1}s\) multiplied by a translated theta sum.

The Fourier series of the translated theta sum, divided by its continuous normalizer, is

\[
1+2\sum_{\ell\ge1}u_j^{\ell^2}
\cos(2\pi\ell x),
\qquad
u_j=e^{-2\pi^2s^2j/(j+1)}.
\]

Since \(\ell^2\ge1+3(\ell-1)\),

\[
\sum_{\ell\ge1}u_j^{\ell^2}
\le\frac{u_j}{1-u_j^3}.
\]

Put \(b_j=2u_j/(1-u_j^3)\).

The translated factor has maximum-to-minimum ratio at most

\[
\frac{1+b_j}{1-b_j}.
\]

Here \(u_j\le e^{-\pi^2/4}<0.085\). On this interval,

\[
\log\frac{1+b_j}{1-b_j}<5u_j.
\]

For example, use

\[
\log\frac{1+b}{1-b}
=2\sum_{r\ge0}\frac{b^{2r+1}}{2r+1}
\le\frac{2b}{1-b^2}.
\]

The resulting normalized convolution law has log density ratio relative to the envelope bounded in absolute value by \(5u_j\). Normalization places one between the smallest and largest density ratios.

Convolution preserves pointwise multiplicative bounds. Induction gives, for \(P_n=D_s^{*n}\) and \(W=D_{\sqrt n s}\),

\[
e^{-R}W(k)\le P_n(k)\le e^R W(k),
\qquad
R=5\sum_{j=1}^{n-1}u_j=\tau/2.
\]

The oscillation of \(\log(P_n/W)\) is also at most \(R\). To see this stronger fact, carry the minimum and maximum ratio separately through each convolution. Their quotient increases by at most the maximum-to-minimum ratio just proved.

**Step 2. The first branch.**

For integer shift \(a\),

\[
\log\frac{P_n(k)}{P_n(k-a)}
\le
\frac{a^2-2ak}{2ns^2}+R.
\]

The discrete Gaussian moment generating function satisfies

\[
\mathbb E_{X\sim D_s}e^{tX}
\le e^{s^2t^2/2}.
\]

Complete the square. The remaining translated theta sum is at most the centered theta sum, by its positive Fourier coefficients.

Independence gives the corresponding bound for \(P_n\), with variance proxy \(ns^2\).

For \(\alpha>1\),

\[
\begin{aligned}
D_\alpha(P_n\|P_n+a)
&=\frac1{\alpha-1}
\log\mathbb E_{P_n}
\exp\left((\alpha-1)\log\frac{P_n(X)}{P_n(X-a)}\right)\\
&\le\frac{\alpha a^2}{2ns^2}+R\\
&\le\frac{\alpha a^2}{2ns^2}+\tau.
\end{aligned}
\]

Sum over coordinates. Divide by \(\alpha\). This proves the v4 first branch.

**Step 3. The second branch.**

Define

\[
D_*(P\|Q)=\sup_{\alpha>1}D_\alpha(P\|Q)/\alpha.
\]

The valid triangle inequality for its square root is

\[
\sqrt{D_*(P\|R)}
\le
\sqrt{D_*(P\|Q)}
+\sqrt{D_*(Q\|R)}.
\]

It follows from Hölder's inequality. For conjugate \(p,q>1\), apply Hölder under \(Q\) to

\[
(P/Q)^\alpha(Q/R)^{\alpha-1}.
\]

If the two intermediate \(D_*\) bounds are \(a,b\), the resulting upper bound after division by \(\alpha\) is

\[
a(1+x)+b(1+1/x),
\qquad
x=\frac{\alpha(p-1)}{\alpha-1}.
\]

Minimizing over \(x>0\) gives \((\sqrt a+\sqrt b)^2\).

A two-sided log-ratio bound \(R\) implies \(D_*\le R^2/2\). This follows from the bounded privacy-loss moment estimate. In detail, the privacy loss lies in an interval of length \(2R\). Its mean is at most \(R\tanh(R/2)\le R^2/2\), by the extremal two-point likelihood-ratio distribution. Hoeffding's exponential-moment inequality then gives \(D_\alpha\le\alpha R^2/2\).

The centered discrete Gaussian and its integer shift satisfy

\[
D_*(W\|W+a)\le\frac{a^2}{2ns^2},
\]

by the same moment calculation as in Step 2.

Using the triangle inequality through \(W\) and \(W+a\),

\[
D_*(P_n\|P_n+a)
\le
\frac12
\left(\frac{|a|}{\sqrt n s}+2R\right)^2.
\]

For vector shifts, sum the coordinate bounds and use

\[
\|a\|_1\le\sqrt d\,\|a\|_2.
\]

This gives

\[
D_*\le
\frac12
\left(\frac{\|a\|_2}{\sqrt n s}+\tau\sqrt d\right)^2.
\]

**Step 4. Rounding and modular release.**

Condition on the public transformation and other users' rounded values.

The protected user's rounded contribution has norm at most \(D/\gamma\). Its zero-out counterpart is zero.

Apply Steps 2 and 3 with \(s=\sigma/\gamma\).

Mixing over the common conditioning randomness and the protected rounding preserves each Rényi bound. This follows from joint convexity of the exponentiated Rényi moment.

Modular reduction and server decoding are postprocessing.

The minimum of the two resulting bounds is precisely the corrected v4 privacy parameter.

This completes the repaired fixed-count theorem.

### 8.9. Literal client deletion

There is an independent reason to specify the noise contributors.

Removing a client and its noise can change the variance of the released sum.

Even with \(\sigma/\gamma\ge1/2\), an unrestricted modulus-independent zCDP bound requires additional assumptions for this interpretation.

For an unwrapped sum of \(n\) noises against \(n-1\) noises, the respective mass envelopes decay as

\[
e^{-k^2/(2ns^2)}
\quad\text{and}\quad
e^{-k^2/(2(n-1)s^2)}.
\]

Their positive periodic multipliers are bounded above and below.

The order-\(\alpha\) moment has terms proportional to

\[
\exp\left(
\frac{k^2}{2s^2}
\left[\frac{\alpha-1}{n-1}-\frac{\alpha}{n}\right]
\right).
\]

For \(\alpha>n\), the coefficient is positive. The moment is infinite.

As the modulus tends to infinity through nested multiples, the modular observations recover arbitrarily many fixed integer events. Their Rényi divergences cannot remain bounded by a common finite constant.

The fixed-count zero-out condition in Section 8.8 therefore has mathematical significance.

### 8.10. Experiments and prior art

The paper explicitly reports rounding the implemented normalized noise scale upward to an integer. This appears in footnote 13 of the latest full version and in the ICML experimental discussion.

Those implementations avoid the small positive normalized scales used in the counterexample.

The numerical failure does not establish a privacy violation in the reported experiments. The accounting formula and the distinction between fixed and changing noise counts remain relevant.

The accessible versions show a change in the coefficient of the first privacy branch. I found no explicit discussion identifying the small-noise counterexample.

I checked the public distributed-DP repository documentation and the accessible issue-list entries of `google-research/federated`. The visible issues concerned implementation and dependency problems. I found no report of this theorem failure.

**Public wording**

> The privacy inequality in Theorem 1 of arXiv 2102.06387v4 fails for some positive normalized noise scales permitted by the introductory statement. With ten noise contributors, \(c=\gamma=1\), \(\sigma=0.04\), and a unit input against zero, the parity of the modular aggregate has KL divergence above 309. The stated zCDP parameter is below 213. The convolution estimates used later in the paper require a lower bound on the normalized scale. The experimental implementation rounds that scale upward.

## 9. I2. Wrapped discrete Gaussian

### 9.1. Exact TV and the GDP lower bounds

Let \(X\sim D_\sigma\), \(\sigma>0\), and \(M\ge2\).

Write

\[
p_j=\Pr[X\bmod M=j],\qquad h=\lfloor M/2\rfloor.
\]

Then

\[
\boxed{\operatorname{TV}(X\bmod M,(X+1)\bmod M)=p_0-p_h.}
\]

**Proof.**

Poisson summation expresses the wrapped mass, up to a constant independent of \(j\), as

\[
\theta_3(\pi j/M,q),
\qquad
q=e^{-2\pi^2\sigma^2/M^2}.
\]

The [Jacobi product, Equation 20.5.3](https://dlmf.nist.gov/20.5) gives

\[
\theta_3(z,q)
=
\prod_{n\ge1}(1-q^{2n})
(1+2q^{2n-1}\cos(2z)+q^{4n-2}).
\]

Each factor depending on \(z\) is positive and strictly decreases for \(0\le z\le\pi/2\).

The product is positive. Consequently

\[
p_0>p_1>\cdots>p_h
\]

and symmetry gives \(p_j=p_{M-j}\).

The set of strictly positive mass differences \(p_{j-1}-p_j\) is \(\{1,\ldots,h\}\).

Summation telescopes to \(p_0-p_h\).

For even modulus \(M=2h\), the probabilities of this event under the original and shifted laws are

\[
\frac{1-p_0+p_h}{2},
\qquad
\frac{1+p_0-p_h}{2}.
\]

Therefore every valid GDP parameter satisfies

\[
\boxed{
\mu_M\ge
2\Phi^{-1}\left(\frac{1+p_0-p_h}{2}\right).
}
\]

For odd modulus \(M=2h+1\), the same probabilities are

\[
\frac{1-p_0}{2},
\qquad
\frac{1+p_0}{2}-p_h.
\]

Thus

\[
\boxed{
\mu_M\ge
\Phi^{-1}\left(\frac{1+p_0}{2}\right)
+
\Phi^{-1}\left(\frac{1+p_0}{2}-p_h\right).
}
\]

Both lower bounds come from explicit attained events.

### 9.2. What remains unproved

For two strictly positive finite distributions, the exact GDP parameter is

\[
\mu_*=
\max_{\varnothing\ne A\subsetneq\mathbb Z_M}
\left[
\Phi^{-1}(P_1(A))-\Phi^{-1}(P_0(A))
\right].
\]

The reverse direction has the same maximum by reflection.

Likelihood-ratio sorting reduces this to finitely many prefix sets. The ROC segments between adjacent vertices do not require additional checks because the Gaussian ROC upper boundary is concave.

The missing inequality is

\[
\Phi^{-1}(P_1(A))-\Phi^{-1}(P_0(A))
\le
\Phi^{-1}(P_1(A_0))-\Phi^{-1}(P_0(A_0)),
\]

where \(A_0=\{1,\ldots,h\}\), for every likelihood-ratio prefix \(A\).

Monotonicity of the wrapped masses does not prove this inequality. The TV-maximizing test alone does not identify the GDP-maximizing test.

For \(M=2\) and \(M=3\), direct enumeration proves the formulas. The generic upper bound for \(M\ge4\) remains open in my review.

I independently enumerated every nonempty proper subset for moduli 2 through 10 at scales \(0.35,0.7,1.5,3\). I used 90-digit arithmetic. The proposed formulas agreed in all 36 configurations.

### 9.3. Other statements

The pure-DP inequality mentioned in the note has a short proof.

Let

\[
w(x)=\sum_{\ell\in\mathbb Z}
e^{-(x+\ell M)^2/(2\sigma^2)}.
\]

For \(x\ge0\),

\[
w(x)
=e^{-x^2/(2\sigma^2)}
\left[
1+2\sum_{\ell\ge1}
e^{-\ell^2M^2/(2\sigma^2)}
\cosh(\ell Mx/\sigma^2)
\right].
\]

The bracket is increasing in \(x\).

Hence for \(0\le j<h\),

\[
\frac{p_j}{p_{j+1}}
\le e^{(2j+1)/(2\sigma^2)}.
\]

Reflection handles all adjacent residues. Therefore

\[
\varepsilon_{\rm pure}\le\frac{M-1}{2\sigma^2}.
\]

The exact pure-DP parameter is the maximum adjacent log mass ratio. It is attained.

If \(M\mid M'\), reduction from \(M'\) to \(M\) proves the weak GDP ordering.

For unrestricted consecutive moduli, I have only numerical evidence.

The convergence of the exact wrapped GDP parameter to the unwrapped parameter follows even without the conjectured equality. Postprocessing supplies the unwrapped upper bound. The proved central lower bounds converge to that same value.

## 10. I3. Integer sensitivity two

### 10.1. Complete statement

Let \(a=1/\sigma>0\). Let \(X_1,\ldots,X_d\) be independent integer discrete Gaussians of mass proportional to \(e^{-a^2k^2/2}\).

Consider integer shifts \(v\) with \(\|v\|_2\le2\).

In dimensions two and three, the largest GDP parameter is attained exactly by the signed coordinate shifts \(2e_i\).

In dimensions at least four, only the signed coordinate shifts of length two and the vectors with four coordinates of magnitude one can maximize the parameter.

The comparison between the two remaining types can change with the scale.

### 10.2. Reduction and scalar facts

Write

\[
Z=\sum_{j\in\mathbb Z}e^{-a^2j^2/2},
\qquad
g_j=\Phi^{-1}(\Pr[X_1\le j]).
\]

The scalar results already established in the local development give

\[
\mu(1)=2g_0,\qquad
\mu(2)=g_0+g_1,\qquad
g_1-g_0>a.
\]

The vector product bound for three unit shifts is

\[
\mu(1,1,1)\le2\sqrt3\,g_0.
\]

It suffices to prove

\[
\mu(1,1,1)<g_0+g_1.
\]

Projection will then handle vectors with one or two unit coordinates.

### 10.3. Large and intermediate noise, \(0<a\le2.3\)

I first prove

\[
g_0<0.68a.
\]

For \(0<a\le2\), Poisson summation gives

\[
Z\ge\sqrt{2\pi}/a.
\]

Thus

\[
\Pr[X_1\le0]-1/2\le a/(2\sqrt{2\pi}).
\]

The function

\[
x\longmapsto\frac{\Phi(0.68x)-1/2}{x}
\]

is decreasing, since \(\phi\) decreases on the positive half-line.

At \(x=2\),

\[
\Phi(1.36)-1/2>0.41>
1/\sqrt{2\pi}.
\]

The first inequality follows by integrating the alternating Taylor lower polynomial for \(e^{-t^2/2}\) through degree ten. This proves the estimate up to two.

For \(2\le a\le2.3\), put \(q=e^{-a^2/2}\). Then

\[
\Pr[X_1\ge1]\ge\frac q{1+2q}.
\]

Indeed \(Z\ge1+2q\) and the tail equals \((1-1/Z)/2\).

Let \(H(x)=\phi(x)/\overline\Phi(x)\). The normal tail inequality gives \(H(x)<x+1/x\).

Hence

\[
\frac{d}{da}\log
\frac{q}{(1+2q)\overline\Phi(0.68a)}
<
-\frac a{1+2q}+0.68^2a+\frac1a<0.
\]

For the last sign, use \(q\le e^{-2}\) and \(a\ge2\).

At \(a=2.3\),

\[
\overline\Phi(1.564)<0.060,\qquad
\frac{e^{-2.645}}{1+2e^{-2.645}}>0.062.
\]

The first bound follows from the integrated alternating exponential series. The second follows from the positive exponential series with a remainder bound.

Consequently \(g_0<0.68a\) throughout the range.

Now

\[
(2\sqrt3-2)g_0
<
(2\sqrt3-2)\,0.68a<a.
\]

Therefore

\[
2\sqrt3g_0<2g_0+a<g_0+g_1.
\]

This proves the required strict comparison for \(a\le2.3\).

### 10.4. Small noise, \(a\ge2.3\)

Let

\[
S=X_1+X_2+X_3,\qquad
G_j=\Phi^{-1}(\Pr[S\le j]).
\]

The likelihood ratio under shift \((1,1,1)\) depends only on \(S\). It is monotone in \(S\).

The two distributions of this sufficient statistic are \(S\) and \(S+3\). The exact GDP parameter is therefore

\[
\sup_{j\in\mathbb Z}(G_j-G_{j-3}).
\]

This reduction follows from Gaussian ROC concavity between adjacent lattice tests.

By symmetry it suffices to consider \(j\ge1\).

The cases \(j=1\) and \(j=2\) give

\[
2G_1,\qquad G_2+G_0.
\]

All other cases have \(j\ge3\).

Put \(q=e^{-a^2/2}\). Then

\[
1+2q\le Z\le1+\frac{2q}{1-q^3}.
\]

Throughout this range \(Z<1.143\).

#### Bounds for the axis

For \(j=1,2\),

\[
\Pr[X_1\ge j]
\le
\frac{q^{j^2}}{(1+2q)(1-q^{2j+1})}.
\]

Use the lower Mills inequality

\[
\overline\Phi(x)\ge
\frac{x}{1+x^2}\phi(x).
\]

The following bounds result.

| Range of \(a\) | \(g_0/a\) lower bound | \(g_1/a\) lower bound | Half their sum |
|---|---:|---:|---:|
| \([2.3,3.2]\) | 0.64 | 1.76 | 1.20 |
| \([3.2,4.8]\) | 0.77 | 1.85 | 1.31 |
| \([4.8,6]\) | 0.87 | 1.92 | 1.395 |
| \([6,\infty)\) | 0.90 | 1.94 | 1.42 |

Here is a reproducible endpoint certificate for the table.

For interval lower endpoint \(l\), row coefficient \(b\), and \(j=1,2\), evaluate

\[
F_{j,b}(l)=
\frac{bl}{\sqrt{2\pi}(1+b^2l^2)}
e^{(j^2-b^2)l^2/2}
(1+2e^{-l^2/2})(1-e^{-(2j+1)l^2/2}).
\]

The eight lower bounds I obtain, in row order, are

\[
1.009,\ 1.154,\ 1.130,\ 1.275,\
1.486,\ 1.585,\ 2.183,\ 2.397.
\]

Each exceeds one. These bounds can be checked using rational Taylor bounds for the exponential.

The logarithmic derivative divided by \(a\) is bounded below by

\[
j^2-b^2-\frac1{a^2}
-\frac{2e^{-a^2/2}}{1+2e^{-a^2/2}}.
\]

This is positive at every corresponding lower endpoint and increases thereafter.

The lower bounds therefore hold throughout their stated ranges.

In particular,

\[
g_0+g_1>2.4a
\]

for every \(a\ge2.3\).

#### The central three-coordinate test

The event \(S\ge2\) includes the three permutations of \((1,1,0)\). Hence

\[
\Pr[S\ge2]\ge3q^2/Z^3.
\]

Use the upper Mills inequality

\[
\overline\Phi(x)\le\phi(x)/x.
\]

For a row with endpoints \(l,u\) and half-sum coefficient \(b\), it suffices to verify

\[
\frac{e^{(1-b^2/2)a^2}}{3ba\sqrt{2\pi}}
\left(1+\frac{2e^{-l^2/2}}{1-e^{-3l^2/2}}\right)^3<1.
\]

The factor \(e^{ca^2}/a\) has no interior maximum on a compact positive interval. Check both endpoints.

For the first three rows, the respective endpoint upper bounds are below \(0.91,0.58,0.05\). For the last row \(b=1.42>\sqrt2\), so the expression decreases and is below one at six.

Thus

\[
2G_1<g_0+g_1.
\]

#### The next test

Convolving a strictly unimodal nonconstant probability law with a nondegenerate independent law strictly reduces its maximum atom.

Therefore

\[
\Pr[S=0]<\Pr[X_1=0],\qquad G_0<g_0.
\]

Also,

\[
\Pr[S\ge3]\ge q^3/Z^3.
\]

On the other hand,

\[
\Pr[X_1\ge2]\le q^4/[Z(1-q^5)].
\]

The first lower bound exceeds the second upper bound, since

\[
q Z^2<1-q^5
\]

for \(a\ge2.3\).

Hence \(G_2<g_1\), proving

\[
G_2+G_0<g_1+g_0.
\]

#### All remaining tests

For an integer \(k\ge1\), distribute \(k\) as evenly as possible among three integers. The squared norm of that vector is at most \((k^2+2)/3\).

Its probability yields

\[
\Pr[S\ge k]\ge
Z^{-3}\exp\left(-\frac{a^2(k^2+2)}6\right).
\]

Since \(Z^3<2\) and \(\overline\Phi(x)\le e^{-x^2/2}/2\),

\[
G_j<
\frac a{\sqrt3}\sqrt{(j+1)^2+2}.
\]

For the lower bound, the sub-Gaussian moment estimate gives

\[
\Pr[S\ge k+1]\le
\exp\left(-\frac{a^2(k+1)^2}{6}\right).
\]

I claim

\[
G_k\ge\frac{a(k+0.1)}{\sqrt3}
\quad(k\ge0).
\]

For \(k=0\), compare the normal tail at \(0.1a/\sqrt3\) with \(e^{-a^2/6}\). The comparison holds at \(a=2.3\), where the former exceeds \(0.446\) and the latter is below \(0.415\). The log ratio is increasing by the upper hazard bound used above.

For \(k\ge1\), put \(x=a(k+0.1)/\sqrt3\). The lower Mills inequality reduces the comparison to

\[
\frac{x}{\sqrt{2\pi}(1+x^2)}
\exp\left(
\frac{a^2((k+1)^2-(k+0.1)^2)}6
\right)\ge1.
\]

The expression exceeds two at \(a=2.3,k=1\). Its logarithmic derivatives with respect to \(a\) and continuous \(k\ge1\) are positive. The exponential derivative dominates the derivative of the rational prefactor, whose magnitude is at most \(1/a\) or \(1/(k+0.1)\), respectively.

Thus for \(j\ge3\),

\[
G_j-G_{j-3}
<
\frac a{\sqrt3}
\left[\sqrt{(j+1)^2+2}-(j-2.9)\right].
\]

The bracket decreases with \(j\). At \(j=3\), the coefficient is

\[
\frac{\sqrt{18}-0.1}{\sqrt3}<2.4.
\]

Every remaining test is therefore strictly below \(2.4a\).

Together with the two central cases, this proves

\[
\boxed{\mu(1,1,1)<\mu(2)}
\]

for all positive noise scales.

### 10.5. Higher dimensions

Up to permutation and sign, every nonzero integer vector of norm at most two is one of

\[
(1),\quad(1,1),\quad(1,1,1),\quad
(1,1,1,1),\quad(2).
\]

Section 10.4 excludes the first three types from maximizing in every dimension where the axis exists.

The remaining candidates in dimensions at least four are exactly

\[
(2),\qquad(1,1,1,1).
\]

This is an attained finite maximum.

For the one-coordinate axis, the scalar central-window theorem gives the maximizing test.

For the four-coordinate vector, the sufficient statistic is the sum of four independent discrete Gaussians. Its quantile-window lengths tend to \(2a\) in the tails. The strict lower bound from the local vector results is greater than \(2a\). Hence its maximum is also attained at a finite integer threshold.

### 10.6. Numerical checks

My independent convolution and threshold calculations gave

| \(\sigma\) | Four-coordinate parameter | Axis parameter |
|---:|---:|---:|
| 0.25 | 11.13082127 | 11.02279070 |
| 0.265 | 10.34638818 | 10.30531945 |
| 0.28 | 9.63987376 | 9.66324145 |
| 0.3 | 8.80060382 | 8.90411655 |
| 0.5 | 4.30977540 | 4.71045021 |
| 1 | 2.02124781 | 2.08987328 |
| 2 | 1.00261811 | 1.01064175 |

These computations support a transition between \(0.265\) and \(0.28\). The earlier local review gives a narrower numerical bracket.

I did not prove uniqueness of this transition.

## 11. I4. Strict separation for sums of discrete Gaussians

### 11.1. Complete statement

Let \(n\ge2\), \(\sigma>0\), and let \(X_i\) be independent centered integer discrete Gaussians of scale \(\sigma\).

Write

\[
S_n=\sum_{i=1}^n X_i,\qquad
Y\sim D_{\sqrt n\sigma}.
\]

Let \(\mu_n\) and \(\mu_Y\) be the exact unit-shift GDP parameters of \(S_n\) and \(Y\).

Then

\[
\boxed{
\mu_n\ge
2\Phi^{-1}\left(\frac{1+\Pr[S_n=0]}2\right)
>
\mu_Y.
}
\]

### 11.2. Complete proof of the strict central mass inequality

Define the unnormalized convolution

\[
A_n(k)=
\sum_{\substack{x\in\mathbb Z^n\\\sum_i x_i=k}}
e^{-\|x\|^2/(2\sigma^2)}.
\]

Let

\[
H=\{x\in\mathbb R^n:\sum_i x_i=0\},
\qquad
\Lambda=H\cap\mathbb Z^n.
\]

Choose \(v_k\in\mathbb Z^n\) with coordinate sum \(k\). Put

\[
u_k=v_k-\frac kn\mathbf1\in H.
\]

Every integer vector of coordinate sum \(k\) has the unique form

\[
\frac kn\mathbf1+u_k+\ell,\qquad \ell\in\Lambda.
\]

Orthogonality gives

\[
A_n(k)=e^{-k^2/(2n\sigma^2)}
\sum_{\ell\in\Lambda}
e^{-\|\ell+u_k\|^2/(2\sigma^2)}.
\]

Write the last sum as \(r(k)\).

Poisson summation on \(\Lambda\) gives

\[
r(k)=C
\sum_{y\in\Lambda^*}
e^{-2\pi^2\sigma^2\|y\|^2}
\cos(2\pi\langle y,u_k\rangle),
\]

with \(C>0\).

Every Fourier coefficient is positive. Thus

\[
r(k)\le r(0).
\]

Equality requires

\[
\langle y,u_k\rangle\in\mathbb Z
\quad\text{for every }y\in\Lambda^*.
\]

By lattice biduality this means \(u_k\in\Lambda\).

Since \(v_k\) has integer coordinates, this holds exactly when \(n\mid k\).

In particular,

\[
r(1)<r(0).
\]

Normalize the distribution:

\[
\Pr[S_n=0]
=
\frac{r(0)}
{\sum_k r(k)e^{-k^2/(2n\sigma^2)}}.
\]

The denominator is strictly smaller than

\[
r(0)\sum_k e^{-k^2/(2n\sigma^2)}.
\]

Therefore

\[
\Pr[S_n=0]>\Pr[Y=0].
\]

This proves the strict concentration inequality.

### 11.3. GDP conclusion and attainment

Both distributions are symmetric.

For any symmetric integer law \(W\), the event \(\{k\le0\}\) has probabilities

\[
\frac{1+\Pr[W=0]}2,\qquad
\frac{1-\Pr[W=0]}2
\]

under \(W\) and \(W+1\).

Its GDP lower bound is

\[
2\Phi^{-1}\left(\frac{1+\Pr[W=0]}2\right).
\]

For \(Y\), the existing scalar discrete Gaussian theorem proves this value is exact.

Apply the strict mass comparison and strict monotonicity of \(\Phi^{-1}\).

For \(S_n\), log-concavity is preserved under convolution. Consequently the likelihood-ratio tests reduce to integer thresholds.

The multiplier \(r(k)\) is positive and periodic modulo \(n\). It has finite positive maximum and minimum.

The tail quantiles therefore satisfy

\[
\Phi^{-1}(\Pr[S_n\le j])
=
\frac{j+1}{\sqrt n\sigma}
+O\left(\frac{\log j}{j}\right)
\]

as \(j\to\infty\).

The consecutive quantile gaps tend to \(1/(\sqrt n\sigma)\).

The central lower bound exceeds this limit by the scalar discrete Gaussian strict inequality.

Hence the exact parameter of the sum is attained by some finite threshold.

### 11.4. Prior art

[2102.06387, Theorem 11 and Corollary 12](https://arxiv.org/pdf/2102.06387) give the convolution comparison and uniform control of its modulation.

[2004.00010](https://arxiv.org/pdf/2004.00010) supplies closely related translated theta estimates for a single discrete Gaussian.

The strict central atom comparison follows from classical lattice theta identities. The strict GDP conclusion additionally uses exact scalar GDP.

I found no earlier public statement of the complete strict GDP comparison.

## 12. I5. Exact central cell for sufficiently large noise

### 12.1. Complete statement

Let \(n\ge2\) and

\[
\boxed{\sigma\ge\sqrt{1+\log n}.}
\]

Let \(S_n\) be the sum of \(n\) independent integer discrete Gaussians of scale \(\sigma\).

The exact GDP parameter for a unit shift is

\[
\boxed{
\mu_n=
2\Phi^{-1}\left(\frac{1+\Pr[S_n=0]}2\right).
}
\]

The central integer threshold attains it. Every noncentral quantile gap is strictly smaller.

This proves the proposed form with \(c=1\).

### 12.2. Reference distribution

Put

\[
h=\frac1{\sqrt n\sigma}.
\]

Let \(q\) be the discrete Gaussian mass function at scale \(1/h\). Let \(p\) be the mass function of \(S_n\).

Write

\[
g_j^q=\Phi^{-1}\left(\sum_{i\le j}q_i\right),
\qquad
d_j^q=g_j^q-g_{j-1}^q,
\]

and analogously for \(p\).

The existing local scalar theorem gives

\[
d_0^q>d_1^q>d_2^q>\cdots.
\]

I4 gives

\[
d_0^p>d_0^q.
\]

It is sufficient to bound every other \(d_j^p\) by \(d_0^q\).

### 12.3. Uniform modulation bound

The proof in Section 8.8 gives

\[
\left|\log\frac{p_k}{q_k}\right|
\le R,\qquad
R=5\sum_{j=1}^{n-1}
e^{-2\pi^2\sigma^2j/(j+1)}.
\]

In particular,

\[
R\le5n e^{-\pi^2\sigma^2}.
\]

The same inequality holds for each tail-probability ratio, because the pointwise bounds can be summed.

For \(j\ge0\), the normal quantiles of the corresponding upper tails are nonnegative.

Let

\[
H(x)=\phi(x)/\overline\Phi(x).
\]

The hazard function increases on \([0,\infty)\), and \(H(0)=\sqrt{2/\pi}\).

The derivative of the inverse normal upper-tail quantile with respect to the logarithm of the tail probability has absolute value \(1/H(x)\).

Consequently,

\[
|g_j^p-g_j^q|
\le\sqrt{\pi/2}\,R.
\]

For every \(j\ge1\),

\[
d_j^p
\le d_j^q+\sqrt{2\pi}R
\le d_1^q+13n e^{-\pi^2\sigma^2}.
\]

### 12.4. A certified scalar gap

I use the scalar gap proof from the earlier lattice review, with its range extended to \(h^2\le0.30\).

Define

\[
J(x)=\int_0^x e^{-t^2/8}\,dt.
\]

The centered discrete Gaussian normalizer satisfies

\[
q_0=\frac h{\sqrt{2\pi}\,\theta},
\qquad
\theta=1+2\sum_{j\ge1}e^{-2\pi^2j^2/h^2}.
\]

Put \(x=h/\theta\).

From the definitions,

\[
2g_0^q=J^{-1}(x),
\]

\[
2g_1^q=J^{-1}\left(x(1+2e^{-h^2/2})\right).
\]

It follows that

\[
d_0^q-d_1^q
=
\frac{3J^{-1}(x)
-J^{-1}(x(1+2e^{-h^2/2}))}{2}.
\]

Since \(x\le h\),

\[
e^{-h^2/2}\le e^{-x^2/2}.
\]

Define

\[
P(x)=x+\frac{x^3}{24}
+\frac{7x^5}{1920}
+\frac{127x^7}{322560}.
\]

The inverse \(y=J^{-1}(x)\) solves

\[
y'=e^{y^2/8},\qquad y(0)=0.
\]

Its power-series coefficients are nonnegative. Successive substitution in this differential equation gives the displayed coefficients of \(P\). Thus \(J^{-1}(x)\ge P(x)\) on the required interval.

Let \(z=x^2\), and put

\[
u=3\left(1+\frac z{24}
+\frac{7z^2}{1920}
+\frac{127z^3}{322560}\right).
\]

The alternating Taylor bound for the exponential gives

\[
J(3P(x))
\ge x\sum_{k=0}^5
\frac{(-z)^ku^{2k+1}}{8^kk!(2k+1)}.
\]

Also,

\[
1+2e^{-z/2}
\le1+2\sum_{k=0}^4\frac{(-z/2)^k}{k!}.
\]

Define the rational polynomial

\[
R_0(z)=
\sum_{k=0}^5
\frac{(-z)^ku^{2k+1}}{8^kk!(2k+1)}
-1-2\sum_{k=0}^4\frac{(-z/2)^k}{k!}.
\]

The coefficients of degrees zero, one and two vanish. The degree-three coefficient is \(1/480\).

Writing \(c_i=[z^i]R_0\), I checked by exact symbolic arithmetic that

\[
\frac1{480}+
\sum_{i=4}^{\deg R_0}\min(c_i,0)(3/10)^{i-3}
>0.00159298.
\]

Thus for \(0\le z\le0.30\),

\[
R_0(z)>0.00159z^3
\]

when \(z>0\).

Consequently,

\[
J(3P(x))
-x(1+2e^{-x^2/2})
>0.00159x^7.
\]

The derivative of \(J^{-1}\) is at least one. Therefore

\[
3J^{-1}(x)
-J^{-1}(x(1+2e^{-h^2/2}))
>0.00159x^7.
\]

For \(h^2\le0.30\), the theta correction gives \(\theta<1.01\).

Hence

\[
\boxed{d_0^q-d_1^q>h^7/2000.}
\]

The certificate uses a finite rational polynomial. No numerical assumption about the asymptotic series is needed.

### 12.5. Comparison with the modulation

Under the stated hypothesis,

\[
h^2\le\frac1{2(1+\log2)}<0.30.
\]

The previous scalar estimate applies.

It remains to prove

\[
13n e^{-\pi^2\sigma^2}
<
\frac1{2000n^{7/2}\sigma^7}.
\]

Equivalently,

\[
26000n^{9/2}\sigma^7e^{-\pi^2\sigma^2}<1.
\]

For fixed \(n\), the left side decreases in \(\sigma\) throughout the required range. Differentiate its logarithm,

\[
7/\sigma-2\pi^2\sigma<0.
\]

At \(\sigma=\sqrt{1+\log n}\), its logarithmic derivative with respect to \(\log n\) is

\[
\frac92-\pi^2+\frac{7}{2(1+\log n)}<0.
\]

Its maximum therefore occurs at \(n=2\) and \(\sigma=\sqrt{1+\log2}\).

The value there is below \(0.206\).

An elementary certificate also follows from

\[
\pi^2>9.8,\quad
0.69<\log2<0.70,\quad
2^{9/2}<23,\quad 1.7^{7/2}<7.
\]

These give an upper bound below one.

Therefore

\[
d_j^p
<
d_1^q+\frac{h^7}{2000}
<
d_0^q
<
d_0^p
\]

for all \(j\ge1\).

Symmetry covers the remaining cells.

The sum distribution is log-concave. Its unit-shift GDP tests reduce to consecutive quantile cells. Thus the exact parameter is \(d_0^p\). This completes the proof.

### 12.6. Independent checks

I checked the rational polynomial coefficient calculation through exact SymPy arithmetic.

At the boundary \(\sigma=\sqrt{1+\log n}\), my independent high-precision convolution gave the following differences between the central cell and the largest of the next fifteen cells.

| \(n\) | Numerical gap |
|---:|---:|
| 2 | \(1.680288928\cdot10^{-5}\) |
| 3 | \(1.787840033\cdot10^{-6}\) |
| 4 | \(4.065124403\cdot10^{-7}\) |
| 8 | \(1.429607190\cdot10^{-8}\) |

I also tested \(n=2,\ldots,8\) at scales from \(0.3\) through \(3\).

The theorem above is uniform in all remaining cells and all \(n\ge2\).

## 13. Ranking for Lean formalization

The ranking considers relevance to private training, overlap with existing results, external collision risk, and likely proof length.

| Rank | Result | Training relevance | Collision risk | Estimated additional Lean lines | Main proof dependency |
|---:|---|---|---|---:|---|
| 1 | U1. Concrete ULDP-NAIVE failure | High | Low | 150 to 300 | Gaussian tail and explicit clipping |
| 2 | I1. Scalar cpSGD failure | High | Medium | 180 to 350 | Binomial concentration |
| 3 | U3. Consecutive-record crossing | High | Low | 350 to 650 | Threshold differentiation and `mixGauss_unique_crossing` |
| 4 | U2. Poisson limit and divergent RDP | High | Medium | 450 to 850 | Coupling, products, Gaussian moments |
| 5 | I6. Modular parity counterexample | Medium to high | Low | 200 to 400 | Discrete Gaussian tails and binary KL |
| 6 | I4. Strict separation for sums | Medium to high | Medium | 350 to 750 | Theta sums and central atom |
| 7 | I5. Central cell at large noise | Medium to high | Low | 700 to 1400 | Uniform modulation and scalar polynomial certificate |
| 8 | U5. Exact record pair | High | High | 150 to 350 | Gaussian half-space testing |
| 9 | I3. Axis optimality through dimension three | Medium | Low | 700 to 1400 | Mills inequalities and finite scalar bounds |
| 10 | I2. TV and central GDP lower bounds | Medium | Medium | 200 to 450 | Wrapped theta monotonicity |
| 11 | U4. General unequal-rate conjecture | Medium | Low | Undetermined | Missing threshold comparison |
| 12 | I2. Full wrapped GDP formula | Medium | Low | Undetermined | Missing prefix-test inequality |

These are estimates. I did not run a Lean build or elaborate new Lean code.

### 13.1. Existing reusable results

For U1, the existing clipping sensitivity and explicit attainment results in the privacy-unit development are close to the necessary mechanism calculation. The Gaussian event estimates in `ClientSampleBound.lean` provide another relevant pattern.

For I1, the short proof in Section 3.6 needs the distribution and concentration of a finite sum of centered fair bits. It does not need the full binomial likelihood-ratio accountant.

For U3, the existing `mixGauss_unique_crossing` already has the required sign-based abstraction. The new mathematical component is the fixed-budget TV comparison in Sections 5.2 to 5.4.

For U2, `dominates_groupStep_remove`, `dominates_groupStep_add`, and `groupStep_reaches` provide the existing finite experiment. The Gaussian-mixture convex-order results cover the monotonicity component.

For I6, a binary output space suffices. The modular operation can be represented by parity. The event proof in Section 8.5 avoids general convolution approximation theorems.

For I4, the central testing argument is already represented in the lattice development. The new part is strict central concentration of the convolution.

For I5, `dgStep_succ_lt`, `dgStep_le_dgMuStar`, and the existing lattice likelihood-ratio reduction supply the scalar comparison and the final reduction to cells.

For I3, the existing `dgMuShift_even`, `dgMuShift_strictMono`, `symIndist_gdp_dgVecShift`, and `dgWorst_isLeast_two` supply much of the general framework. The new proof extends the sensitivity-two result below the existing large-noise range for dimensions two and three.

## 14. Reading and verification record

### 14.1. Local material read

I read both research notes in full.

* `scan8_user_level_training.md`
* `scan8_integer_sums.md`

I read the relevant parts of the following earlier reports.

* `codex_scan6_sampling_check.md`, especially the hospital dominating pair and TV comparison.
* `codex_scan5_lattice_check.md`, especially Sections 3.1, 3.3 and 6.4.
* `codex_scan7_lean_audit_b4.md`, especially Sections 2.1 and 2.3.

I inspected Sections 4 and 5 of the specified Chinese background document, focusing on the hospital crossing theorem, patient-level experiment, vector GDP bounds and worst-direction theorem.

I inspected the relevant definitions, theorem declarations and selected proof passages in the following Lean files.

* `UserSamplingAllRates.lean`
* `TwoLevelHospital.lean`
* `TwoLevelPatient.lean`
* `ClientFirstBound.lean`
* `ClientSampleBound.lean`
* `GroupStep.lean`
* `Shift.lean`
* `Centre.lean`
* `Cell.lean`
* `Vector.lean`
* `VectorStrict.lean`
* `WorstDirection.lean`
* `Criterion.lean`

I did not read every line of these Lean files. I did not independently verify their compiled status.

I inspected the existing scripts `schur.py`, `b_cpsgd.py`, `h_check.py`, `ddg_thm1.py`, and `d_wrap.py`. I did not run the research notes' existing scripts as my independent checks.

### 14.2. External papers read in the relevant sections

| Source | Material examined |
|---|---|
| [2308.12210v1](https://arxiv.org/pdf/2308.12210v1) | Trust model, Definition 3, baseline description, Theorem 1, Algorithm 3 and its proof |
| [2308.12210v2](https://arxiv.org/pdf/2308.12210v2) | Definition 4, Algorithm 1, Theorem 1, Appendix C.1 |
| [2308.12210v3](https://arxiv.org/pdf/2308.12210) | Objective, trust model, adjacency, Algorithms 1 and 3, privacy statements, Appendix D.1 to D.3, experimental discussion |
| [2308.12210v3 HTML](https://arxiv.org/html/2308.12210v3) | Corresponding statements, algorithm details and appendix proofs |
| [PVLDB 2024](https://www.vldb.org/pvldb/vol17/p2826-kato.pdf) | Relevant definitions, baseline and proposed mechanisms, privacy statements and experimental discussion |
| [1805.10559](https://arxiv.org/pdf/1805.10559) | Sections 2 and 3, binomial theorem, Appendix B proof and auxiliary statements, mean-estimation and rotation formulas, experimental text |
| [NeurIPS 2018 main paper](https://proceedings.neurips.cc/paper/2018/file/21ce689121e39821d07d04faab328370-Paper.pdf) | DP definition, binomial mechanism and theorem, quantization, rotation, downstream statements and experiments |
| [Published-text mirror](https://www.academia.edu/96144399/cpSGD_Communication_efficient_and_differentially_private_distributed_SGD) | Published appendix's proof of Theorem 1 and coefficient calculations |
| [2102.06387v1](https://arxiv.org/pdf/2102.06387v1) | Introductory privacy statement, algorithm and coefficient |
| [2102.06387v4](https://arxiv.org/pdf/2102.06387) | Algorithms 1 and 2, Theorem 1, Definition 5, Lemma 4, convolution analysis, Propositions 13, 14 and 26, Definition 33, Theorem 36 and its privacy argument, experimental scale convention |
| [ICML main paper](https://proceedings.mlr.press/v139/kairouz21a/kairouz21a.pdf) | Adjacency, mechanism, Theorem 5, trust and observation assumptions, experimental discussion |
| [ICML supplement](https://proceedings.mlr.press/v139/kairouz21a/kairouz21a-supp.pdf) | Algorithms, Theorem 1, convolution and Rényi estimates, later privacy statements, experimental discussion |
| [2303.00654](https://arxiv.org/pdf/2303.00654) | Microbatch clipping sensitivity argument |
| [2306.12608](https://arxiv.org/pdf/2306.12608) | Lemma 2 and its \(2C\) bound |
| [2401.10294](https://arxiv.org/pdf/2401.10294) | Theorem 3.1 and tightness discussion |
| [2407.07737](https://arxiv.org/pdf/2407.07737) | Algorithms 1 and 2, finite Gaussian mixture and fixed-compute comparisons |
| [2406.14322](https://arxiv.org/pdf/2406.14322) | Algorithm 2 and user averaging |
| [2403.04867](https://arxiv.org/pdf/2403.04867) | Theorems 3.7 and 3.8 and tightness discussion |
| [2601.04079](https://arxiv.org/pdf/2601.04079) | Introductory homogenization results and theorem statements |
| [2408.06477](https://arxiv.org/pdf/2408.06477) | Discussion of the Bernoulli-sum mean-mode rule |
| [1805.06530](https://arxiv.org/pdf/1805.06530) | Classical calibration and large-epsilon discussion, Theorem 4 |
| [1911.12060](https://arxiv.org/pdf/1911.12060) | Classical Gaussian calibration discussion |
| [2302.09624](https://arxiv.org/pdf/2302.09624) | Binomial theorem, associated proof passages and comparison with cpSGD |
| [2006.07134](https://arxiv.org/pdf/2006.07134) | Binomial privacy-loss calculation and comparison |
| [2004.00010](https://arxiv.org/pdf/2004.00010) | Discrete Gaussian Rényi and translated-theta argument |
| [2110.04995](https://arxiv.org/pdf/2110.04995) | Related discussion of distributed discrete Gaussian and binomial noise |
| [2410.09296](https://arxiv.org/pdf/2410.09296) | Relevant discrete Gaussian discussion |
| [2611.01218](https://arxiv.org/pdf/2611.01218) | Section 4 discussion of direct discrete Gaussian GDP analysis |
| [DLMF 20.5](https://dlmf.nist.gov/20.5) | Jacobi product for \(\theta_3\) |
| [Binomial Internet-Draft](https://datatracker.ietf.org/doc/html/draft-case-ppm-binomial-dp-01) | Calibration and typical privacy parameter discussion |

I read these through web-accessible text. I did not save downloaded papers.

### 14.3. Other search coverage

I searched for the following subjects.

* ULDP-NAIVE sensitivity, corrections, errata, baseline comparisons and repository issues.
* cpSGD binomial proof errors, likelihood-ratio direction, large-epsilon calibration, signed coefficients, subsequent exact accountants and public implementations.
* Distributed discrete Gaussian theorem corrections, small noise, Rényi triangle inequalities, subsequent privacy accounting and repository issues.
* Gaussian mixtures under fixed-compute user sampling, Poisson limits and divergent Rényi accounting.
* Poisson-binomial equalization, TV homogenization and single-crossing results.
* Wrapped discrete Gaussian privacy, cyclic shifts, exact GDP, discrete Gaussian convolution and worst lattice direction.

I used ordinary web search and full-text literature search. I included accessible 2026 arXiv material.

I inspected the [NeurIPS reviewer page](https://proceedings.neurips.cc/paper/2018/file/21ce689121e39821d07d04faab328370-Reviews.html), the ULDP-FL repository landing page, the [distributed-DP repository documentation](https://github.com/google-research/federated/blob/master/distributed_dp/README.md), and accessible entries on its [issue-list page](https://github.com/google-research/federated/issues).

The prior-art verdicts reflect these searches. They do not certify priority over every unpublished manuscript or unindexed correction.

### 14.4. Not read

* eprint.iacr.org: not read.
* OpenReview: not read.
* Project Euclid: not read.
* The official NeurIPS supplemental ZIP: not read.
* arXiv 2102.06387v2 and v3: not read. The version-specific pages were inaccessible.
* arXiv 2610.02414: not read. The requested pages were inaccessible.
* The complete ULDP-FL issue history: not read. The repository landing page was accessible.
* A complete official cpSGD implementation issue history: not read. I did not identify an accessible official issue tracker.
* The complete closed-issue history of the distributed-DP implementation: not read.
* Every paper citing any of the three target papers: not read.
* The full text of every search result: not read.
* The complete proofs of the unrelated cryptographic protocol claims: not read.
* The original training datasets and training runs: not read or reproduced.

### 14.5. Independent scripts and workspace restrictions

I created and ran five scripts within `scratch/night8/codex_s8_train/`.

| Script | Independent checks |
|---|---|
| `printed.py` | U1 clipping and Gaussian profiles, I1 six examples, I6 parity |
| `certify.py` | Rational certificates for all six scalar cpSGD examples |
| `checks.py` | U2 through U5, wrapped subset enumeration, discrete convolution, direction comparisons, exact polynomial coefficients |
| `bounds.py` | I3 endpoint inequalities, I6 modulo-four laws, asymmetric cpSGD example, downstream mean-estimation examples |
| `extra.py` | Unwrapped KL central terms, symmetric small-epsilon checks, additional consecutive-count checks, large-noise central-cell gaps |

The requested `uv run` invocation encountered a sandbox restriction on its shared cache. The approval request failed. I used an existing local Python environment containing the requested numerical packages, with bytecode writing disabled.

No project files outside the permitted scratch directory were changed. I did not run `lake build`. I did not use process-wide termination commands. I did not save PDFs or other downloaded papers to disk.