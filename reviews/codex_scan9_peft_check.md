# codex review (check of claims: federated and low-rank training), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan9.md`; its claim names differ from the theorem names of the final document `docs/归属上限与调参、合成文本、联邦训练与文本私有化.md`. Claims that are not in the final document were not used. Where a later audit report `reviews/codex_scan10_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| P1. Fed-SGM Theorem 4.1, including a secret sketch matrix and final GD model | **FULLY PROVED**. The printed guarantee fails for every choice of positive absolute constants. | PARTLY KNOWN | [Pith review, 4 August 2026](https://pith.science/paper/2509.08195) | Medium |
| P1. BERT parameters, all desketched updates visible | **FULLY PROVED**. \(\delta(1.44)>0.5951\) and \(\epsilon(10^{-5})>25\). | NOT FOUND | [Fed-SGM v1, 9 September 2025](https://arxiv.org/html/2509.08195v1), Section 5 | Low to medium |
| P1. BERT parameters, final GD model alone | **FULLY PROVED** for \(\delta(1.44)>0.00294\) and \(\epsilon(10^{-5})>3.37\). The estimate \(3.38208\) is ONLY NUMERIC for the simplified scalar model. | NOT FOUND | [Fed-SGM v1, 9 September 2025](https://arxiv.org/html/2509.08195v1) | Low to medium |
| P1. Theorem 3.2 fails only when the optimizer desketches | **FALSE**. There is also a hidden-sketch counterexample with growing \(T,\epsilon\). | NOT FOUND | [Fed-SGM v1, 9 September 2025](https://arxiv.org/html/2509.08195v1), Appendix B.2 | Low |
| P1. Lemmas 3.2 and 3.4 for the hidden sketch | **FALSE** as unrestricted statements. I give finite-order and infinite-divergence examples. | FOLLOWS EASILY | [Gaussian Mixing Mechanism v2, 4 June 2025](https://arxiv.org/html/2505.24603v2), Lemma 2 | Medium to high |
| P2. PowerDP Theorem 5.2, the specified rank-one pair after normalization | **FULLY PROVED** at \(\epsilon_0=3,6,9\). The pair passes throughout \(0<\epsilon_0\le2\). | PARTLY KNOWN | [Pith review, 12 May 2026](https://pith.science/paper/2605.08443) | Low to medium |
| P2. FedPower Theorem 5.3, transcript of all global factors | **FULLY PROVED** for an observer of that transcript. This differs from the stated primary threat model. | NOT FOUND | [FedPower v1, 8 May 2026](https://arxiv.org/html/2605.08443v1), Section 5.3 | Low |
| P2. Theorem 5.3, final privatized model, fixed \(\delta=10^{-5}\), failure for every constant | **FALSE** under the symmetric Gram-Schmidt implementation. A universal constant suffices. | NOT FOUND | [FedPower v1, 8 May 2026](https://arxiv.org/html/2605.08443v1), Section 3.2 | Low |
| P2. Theorem 5.3, literal unrestricted \(\delta>0\) | **FULLY PROVED** that the unrestricted statement fails. The example uses \(\delta\) very close to one. | FOLLOWS EASILY | [Analytical Gaussian calibration, 16 May 2018](https://arxiv.org/abs/1805.06530) | Medium |
| P3. Exact public Gaussian sketch Rényi divergence | **FULLY PROVED**, with strict comparison for \(\mu>0\). | KNOWN in the earlier project review. FOLLOWS EASILY from external literature. | `reviews/codex_scan4_optim_check.md`, Section 13, and [Gaussian Mixing Mechanism, 2025](https://arxiv.org/html/2505.24603v2) | High |
| P4. Joint Gaussian-DP parameter for two independently perturbed factors | **FULLY PROVED** as a sharp sensitivity bound under the stated attainability conditions. | KNOWN | [Gaussian Differential Privacy, 7 May 2019](https://arxiv.org/abs/1905.02383) | High |
| P5. FedASK Theorem 1, final factors alone | **FULLY PROVED** that the claimed uniform noise scaling fails. A counterexample also satisfies the cited high-privacy regime. | PARTLY KNOWN | [Pith review, 6 August 2026](https://pith.science/paper/2507.09990), and [multiple local steps, 24 March 2025](https://arxiv.org/html/2407.19286v2) | Medium |

## 1. Scope and conventions

I use the directional privacy deficit

\[
D_\epsilon(P,Q)=\sup_E\{P(E)-e^\epsilon Q(E)\}.
\]

The required \(\delta\) is the larger of the two directional deficits.

An explicit measurable event gives a lower bound. A positive lower bound exceeding the proposed \(\delta\) refutes the proposed guarantee. It need not identify the worst event.

Write \(\Phi\) for the standard Gaussian CDF, \(Q(x)=1-\Phi(x)\), and \(\phi\) for its density.

For a Gaussian shift with Mahalanobis distance \(\mu>0\), write

\[
G_\epsilon(\mu)
 =
 Q\left(\frac{\epsilon}{\mu}-\frac{\mu}{2}\right)
 -
 e^\epsilon Q\left(\frac{\epsilon}{\mu}+\frac{\mu}{2}\right).
\]

This is its exact privacy profile in both directions. Set \(G_\epsilon(0)=0\).

All numerical counterexamples use independent Gaussian draws unless stated otherwise. The checks used 62 or 65 decimal digits for numerical integration and 105 decimal digits for interval calculations.

The version findings below are dated 24 December 2026.

## 2. P1. Sketched Gaussian Mechanism for Private Federated Learning

### 2.1. Version-specific verdicts

I checked the [arXiv history](https://arxiv.org/abs/2509.08195). It lists one version, submitted 9 September 2025.

I read the relevant parts of [arXiv v1](https://arxiv.org/html/2509.08195v1). I also read the [NeurIPS 2025 proceedings abstract](https://papers.neurips.cc/paper_files/paper/2025/hash/bef4c645dd0754c36c55b75af8c57216-Abstract-Conference.html). The latter identifies DOI `10.52202/085713-4394`.

The proceedings page provides a PDF link. I did not read the camera-ready full text.

| Version and example | Verdict | Basis |
|---|---|---|
| v1, privacy Theorem 4.1, final GD model, arbitrary positive constants | **CONFIRMED AS PRINTED FAILS** | Algorithm 2 expressly uses \(R_t^\top\) and releases the final model. |
| v1, Theorem 4.1, an observer who also knows \(R_t\) | **CONFIRMED AS PRINTED FAILS** | The same final-model event applies. |
| v1, BERT, sequence of desketched updates | **DEPENDS ON A READING** | The event is valid. The paper identifies the final model as output. Clients can compute the desketched updates. |
| v1, BERT, final GD model | **CONFIRMED AS PRINTED FAILS** | The worst-case training example violates the experimental privacy pair. |
| v1, BERT, final AMSGrad model | **NOT CONFIRMED** | The GD statistic does not directly recover the AMSGrad trajectory. |
| v1, Theorem 3.2, optimizer reuses \(R_t\) | **DEPENDS ON A READING** | Algorithm 1 leaves `OPT` unspecified. |
| v1, Theorem 3.2, hidden sketch, unrestricted optimizer and printed budget range | **CONFIRMED AS PRINTED FAILS** | A variance test with a growing number of steps suffices. |
| v1, Theorem 3.1, unrestricted optimizer and printed budget range | **CONFIRMED AS PRINTED FAILS** | The growing-budget construction also applies to its displayed calibration. |
| v1, Lemmas 3.2 and 3.4, unrestricted Rényi orders | **CONFIRMED AS PRINTED FAILS** | Their finite upper bound can hold at neither all finite admissible orders nor all orders above one. |
| NeurIPS 2025, corresponding theorem statements | **NOT CONFIRMED** | Proceedings abstract read. Full published theorem text not read. |

There are two theorem headings numbered 4.1 in the arXiv HTML. The finding concerns the privacy theorem in Section 4.1 and Equation (5). The optimization theorem in Section 4.2 is a different statement.

### 2.2. What the paper actually specifies

Definition 3.1 gives

\[
\operatorname{SG}(g;R,\xi)=Rg+\xi,
\qquad
\xi\sim N(0,\sigma_g^2 I_b).
\]

The \(b\times d\) matrix has independent Gaussian entries. The displayed entry law has second argument \(1/\sqrt b\). The subsequent covariance computations require entry variance \(1/b\).

Algorithm 2 samples \(N\) clients uniformly without replacement from \(C\) clients during each round. A client performs \(K\) local gradient steps. It clips the local parameter displacement divided by the local learning rate to radius \(\tau\).

The selected clients use the same \(R_t\). Client \(c\) transmits

\[
\eta_{\rm local}(R_tg_{c,t}+z_{c,t}).
\]

The server averages the sketches and broadcasts the average. Each client applies \(R_t^\top\) to that average. The global optimizer updates the model. The specified output is \(\theta_T\).

The privacy theorem asserts the existence of absolute constants \(c_3,c_4\) such that for \(q=N/C\),

\[
0<\epsilon\le c_3q\sqrt T,\qquad \delta>0,
\]

the following condition suffices for client-level privacy.

\[
\sigma_g^2\ge
\frac{c_4q\tau^2\sqrt T\log(2qT/\delta)}
{\sqrt b\,\epsilon}.
\tag{1}
\]

The introductory discussion describes changing an entire client's dataset. Definition 3.2 describes a difference of one data point. Neither gives a formal client-roster convention for removal.

The privacy theorem does not impose the loss-Hessian assumptions from Section 4.2.1. Those are introduced for the convergence analysis. They do not exclude a linear-loss example.

The proof of Theorem 4.1 consists of an invocation of Theorem 3.2. Appendix B.2 proves the latter using the distribution of the sketch after integrating out \(R_t\).

### 2.3. Threat model and modelling choices

**The matrix is available to the clients.** Selected clients use it to sketch. The clients receiving the aggregate use its transpose. The algorithm does not specify the seed-distribution protocol.

The server receives individual sketches. The displayed server operations require averaging and broadcasting. Those operations do not require knowing \(R_t\).

I found no statement establishing that \(R_t\) is public to outside observers. I found no statement guaranteeing its secrecy from the server.

The explicit output convention supports a final-model observer. This is enough for the GD counterexample.

| Modelling choice | Verdict | Reason |
|---|---|---|
| Changing all examples of one named client | MATCHES THE PAPER | The introductory definition of client-level protection permits it. |
| Same client roster on both inputs | MATCHES THE PAPER | Algorithm 2 takes a fixed collection of \(C\) client datasets. |
| Replacing the changed client's update by zero | MATCHES THE PAPER | A constant loss realizes zero gradient. |
| Removing a client and resampling from \(C-1\) clients | CANNOT TELL | The removal convention is unspecified. |
| Other clients have zero updates | MATCHES THE PAPER | No positive lower bound is imposed on their updates. |
| All selected clients contribute independent Gaussian noise | MATCHES THE PAPER | This is the covariance used in the analysis. |
| Fresh independent sketches each round | MATCHES THE PAPER | This is the per-round sketching interpretation used in the analysis. |
| Matrix entry variance \(1/b\) | MATCHES THE PAPER | The displayed covariance and isometry computations use it. |
| Matrix entry variance \(1/\sqrt b\) | MATCHES THE PAPER | This is the literal variance interpretation of Definition 3.1. |
| Every client can compute the desketched aggregate | MATCHES THE PAPER | Algorithm 2 gives precisely this update operation. |
| Server knows \(R_t\) | CANNOT TELL | No explicit distribution convention. |
| An external observer receives every desketched update | DIFFERS | The stated external output is the final model. |
| An external observer receives only \(\theta_T\) | MATCHES THE PAPER | Explicit algorithm output. |
| Observer receives only the aggregated sketch and never sees its reconstruction | DIFFERS | This changes the observable output of Algorithm 2. |
| Constant positive learning rates | MATCHES THE PAPER | Allowed by the displayed algorithm. |
| Known initialization along the tested coordinate | MATCHES THE PAPER | One can initialize that coordinate deterministically and randomize other coordinates. No initialization law is prescribed. |
| The exact experimental pretrained initialization | CANNOT TELL | I did not inspect the implementation or checkpoints. |
| Linear loss | MATCHES THE PAPER | The privacy statement imposes no objective-class restriction. |
| A trained BERT model realizes the constructed gradients | CANNOT TELL | The counterexample uses the experimental parameters and an admissible worst-case loss. |
| Algorithm 1 has access to \(R_t^\top\) inside `OPT` | CANNOT TELL | Its update arguments do not explicitly include the matrix. |

An additional point concerns the server. If it sees a client's identity and its individual message, the sampling probability and aggregate noise require separate treatment. The all-round aggregate calculations below do not quantify that stronger observation.

### 2.4. Exact one-round counterexample

**Statement.** Let \(b,d\ge1\), let \(u\in\mathbb R^d\) satisfy \(\|u\|=1\), and let \(\tau>0\). Let \(R\) have independent \(N(0,1/b)\) entries. Let \(\xi\sim N(0,\sigma^2I_b)\) be independent of \(R\).

Consider the pair

\[
Y_1=R^\top(R\tau u+\xi),\qquad Y_0=R^\top\xi.
\]

Only \(Y_i\) is observed. Then, for every \(\epsilon\ge0\),

\[
D_\epsilon(\mathcal L(Y_1),\mathcal L(Y_0))
\ge
1-\frac8b-4(1+e^\epsilon)\frac{\sigma^2}{\tau^2}.
\tag{2}
\]

**Proof.** Put \(X=Ru\) and \(S=\|X\|^2\). The coordinates of \(X\) are independent \(N(0,1/b)\). Consequently,

\[
ES=1,\qquad \operatorname{Var}(S)=2/b.
\]

Conditionally on \(X\), the variable \(X^\top\xi\) is Gaussian with mean zero and variance \(\sigma^2S\).

The observable scalar \(Z_i=\langle u,Y_i\rangle\) therefore has moments

\[
EZ_1=\tau,\quad
\operatorname{Var}(Z_1)=2\tau^2/b+\sigma^2,
\]

\[
EZ_0=0,\quad
\operatorname{Var}(Z_0)=\sigma^2.
\]

For \(E=\{Z>\tau/2\}\), Chebyshev gives

\[
P_1(E)\ge1-\frac8b-\frac{4\sigma^2}{\tau^2},
\qquad
P_0(E)\le\frac{4\sigma^2}{\tau^2}.
\]

Substitution proves (2). ∎

This proof uses no knowledge of the realized matrix.

There is also a direct distributional obstruction to the proposed post-processing step. For \(g=\tau u\) and \(g=-\tau u\), the hidden noisy sketches have identical laws. The desketched outputs have opposite nonzero means along \(u\). A common data-independent randomized mapping of two identical distributions must give identical distributions.

This excludes even a randomized reconstruction kernel that receives only the marginal noisy sketch.

### 2.5. No absolute constants suffice

**Statement.** Fix \(c_3,c_4>0\), positive integers \(C,N,T,K\) with \(N\le C\), \(q=N/C\), \(\tau>0\), and

\[
0<\epsilon\le c_3q\sqrt T,\qquad
0<\delta<1-(1-q)^T.
\]

Choose the noise variance equal to the right-hand side of (1). There are adjacent client datasets and permitted local losses for which the final GD model violates \((\epsilon,\delta)\)-DP for every sufficiently large \(b\).

The dimension may increase with \(b\), including \(d\ge b\).

**Proof.** Pick one coordinate \(u\). Give every ordinary client a constant loss. Give the changed client the loss

\[
\ell_1(\theta)=\frac{\tau}{K}\langle u,\theta\rangle
\]

on one input and the constant loss on the other. Identical examples realize the same deterministic gradient in every minibatch.

The \(K\) local steps give normalized displacement \(\tau u\) or zero. Clipping preserves both.

Let \(I_t\) indicate selection of the changed client. Let \(S_t=\|R_tu\|^2\). The rescaled coordinate of the final GD displacement is

\[
X_1=
\tau\sum_{t=1}^T I_tS_t+
\sum_{t=1}^T \langle R_tu,\xi_t\rangle,
\]

where \(\xi_t\sim N(0,N\sigma_g^2I_b)\). The neighboring scalar \(X_0\) contains only the second sum. The rescaling divides out the known learning rates and the averaging factor.

Write \(J=\sum_t I_t\). Conditional centering and independence give

\[
E(X_1-\tau J)^2
=\frac{2Tq\tau^2}{b}+TN\sigma_g^2,
\qquad
EX_0^2=TN\sigma_g^2.
\]

The event \(E=\{X>\tau/2\}\) satisfies

\[
\begin{aligned}
P_1(E)&\ge
\Pr(J\ge1)-\frac{8Tq}{b}
-\frac{4TN\sigma_g^2}{\tau^2},\\
P_0(E)&\le\frac{4TN\sigma_g^2}{\tau^2}.
\end{aligned}
\]

Thus

\[
D_\epsilon(P_1,P_0)
\ge
1-(1-q)^T-\frac{8Tq}{b}
-\frac{4TN(1+e^\epsilon)\sigma_g^2}{\tau^2}.
\tag{3}
\]

The variance in (1) tends to zero. The right-hand side of (3) tends to \(1-(1-q)^T>\delta\). ∎

The limiting lower bound is sharp for this pair. Couple the runs using the same sampling schedule, sketches and noise. On the event \(J=0\) the two outputs agree. Their total variation distance is at most \(1-(1-q)^T\). The privacy deficit is bounded by total variation.

For positive finite noise, the exhibited limit is generally a supremum along this family.

**The other entry law.** Set \(R=b^{1/4}R_0\), where \(R_0\) has entries of variance \(1/b\). Dividing the observed reconstruction by \(\sqrt b\) gives

\[
R_0^\top(R_0g+b^{-1/4}\xi).
\]

The effective noise variance is \(\sigma^2/\sqrt b\). Both counterexamples continue to hold.

**Actual client removal.** With \(N<C\), compare the original population with the changed client removed. The remaining clients send zero updates. Sampling \(N\) clients from that population produces exactly the same null signal and aggregate noise law used above. The computation applies whenever the sampling/noise parameters are fixed across the two populations.

### 2.6. Independent numerical reconstruction

The paper prints the following shared settings.

\[
C=625,\quad N=4,\quad K=18,\quad \tau=1,\quad
\delta=10^{-5}.
\]

It uses \(b=200000,T=200\) for BERT and \(b=400000,T=500\) for ResNet101. The local minibatch size is 64.

I independently integrated the Gaussian scale mixture using generalized Gauss-Laguerre quadrature. The following table gives event lower bounds. Values taken from quadrature are numerical.

| Task | \(\sigma_g\) | Printed \(\epsilon\) | Largest deficit on the note's first threshold grid | Lower bound on \(\epsilon(10^{-5})\) on its second grid |
|---|---:|---:|---:|---:|
| BERT | 0.0948 | 2.45 | 0.638386101 | 30.87131 |
| BERT | 0.1071 | 1.44 | 0.594216070 | 25.28249 |
| BERT | 0.1664 | 0.35 | 0.313828576 | 8.68343 |
| BERT | 0.2580 | 0.12 | No positive bound on that grid | 1.27679 |
| ResNet101 | 0.0883 | 2.75 | 0.917947061 | 35.49439 |
| ResNet101 | 0.1013 | 1.60 | 0.882505564 | 28.56170 |
| ResNet101 | 0.1588 | 0.42 | 0.557032091 | 9.97220 |
| ResNet101 | 0.2265 | 0.18 | No positive bound on that grid | 2.66323 |

These reproduce the note.

The second grid stops at 1.95. Several maxima occur at this endpoint. No optimization over all measurable events was performed.

### 2.7. A certified BERT transcript violation

Here \(a=\sqrt N\sigma_g=0.2142\).

For one round and threshold \(h\), define

\[
f_j(s)=Q\left(\frac{h-js}{a\sqrt s}\right),
\qquad j=0,1.
\]

Set \(p_j=Ef_j(S)\), where \(S\sim\chi_b^2/b\).

The event that some observed coordinate exceeds \(h\) has probabilities

\[
P=1-\left(1-(1-q)p_0-qp_1\right)^T,
\qquad
P'=1-(1-p_0)^T.
\tag{4}
\]

I used a second-order Taylor enclosure, with no quadrature in the certificate.

Let \(l=0.96\), \(r=1.04\), and

\[
z(s)=\frac{h-js}{a\sqrt s}.
\]

One has

\[
z'(s)=-\frac{h+js}{2as^{3/2}},\qquad
z''(s)=\frac{3h+js}{4as^{5/2}}.
\]

On \([l,r]\), an upper bound on \(|f_j''|\) is

\[
M=\sup_{l\le s\le r}
\phi(z(s))\left(|z(s)|z'(s)^2+|z''(s)|\right).
\]

An interval evaluation of this expression suffices.

The chi-square Chernoff inequality gives

\[
p_{\rm bad}=\Pr(S\notin[l,r])
\le
2\exp\left(-\frac b2(r-1-\log r)\right).
\]

Taylor's theorem on the good interval, \(E(S-1)=0\), and Cauchy-Schwarz on its complement give

\[
|Ef_j(S)-f_j(1)|
\le
\frac Mb+p_{\rm bad}
+|f'_j(1)|\sqrt{\frac{2p_{\rm bad}}b}.
\tag{5}
\]

I evaluated (4) and (5) with interval arithmetic.

| Threshold | Tested \(\epsilon\) | Certified lower bound on \(P-e^\epsilon P'\) |
|---:|---:|---:|
| 0.84 | 1.44 | 0.59510134 |
| 1.88 | 25 | \(1.25481\times10^{-5}\) |

The first exceeds 0.59. The second exceeds \(10^{-5}\).

Hence

\[
\boxed{\delta(1.44)>0.5951,\qquad
\epsilon(10^{-5})>25.}
\]

These are certified event bounds for the desketched transcript. The observer does not need the matrices.

### 2.8. A certified violation for the final GD model

This is the central practical finding. It avoids the ambiguity about observing all rounds.

The scalar observable is the sum of the normalized desketched coordinates. Let \(J\sim\operatorname{Bin}(T,q)\), independently of the sketches. Conditional on \(J=k\), put

\[
V=\frac1T\sum_{t=1}^{T}S_t,\qquad
M=\sum_{t:I_t=1} S_t,\qquad
v=a\sqrt T.
\]

The conditional Gaussian representation is

\[
X_1=M+v\sqrt V Z,\qquad X_0=v\sqrt V Z,
\]

with a standard Gaussian \(Z\) independent of the sketch statistics.

Exchangeability gives

\[
E[M\mid V,J=k]=kV.
\tag{6}
\]

Also \(V\sim\chi^2_{Tb}/(Tb)\), and \(bM\sim\chi^2_{kb}\) conditional on \(J=k>0\).

For threshold \(t\), define

\[
F_V(x)=Q\left(\frac{t-x}{v\sqrt V}\right).
\]

It is convex on \(x\le t\). Its derivative is bounded by \(1/(v\sqrt V)\).

For \(kV\le t\), the tangent at \(kV\) gives

\[
F_V(M)\ge F_V(kV)+F_V'(kV)(M-kV)
-\frac{M}{v\sqrt V}\mathbf1_{\{M>t\}}.
\tag{7}
\]

The same lower bound with the correction \(T\sqrt V/v\) is valid when \(kV>t\) by including that exceptional event separately. A convenient precise implementation restricts \(V\) to \([0.96,1.04]\). For the values of \(k\) below, \(1.04k<t\). On the complement, discard the nonnegative conditional probability.

Use \(M\le TV\), apply (6), and then apply Cauchy-Schwarz. The resulting lower bound is

\[
\begin{aligned}
E[F_V(M)\mid J=k]\ge{}&
E[F_V(kV)]\\
&-\Pr(V\notin[0.96,1.04])\\
&-\frac Tv\sqrt{\Pr(M>t\mid J=k)}.
\end{aligned}
\tag{8}
\]

For \(k>0\) and \(t>k\),

\[
\Pr(M>t\mid J=k)
\le
\exp\left[-\frac b2\left(t-k-k\log(t/k)\right)\right].
\]

For \(k=0\) this probability is zero.

The remaining expectations in (8) have precisely the form in (5), with \(b\) replaced by \(Tb\), \(j=k\), and \(a=v\). The omitted values of \(k\) contribute nonnegative probabilities on the changed input.

I used the following finite sums.

| \(t\) | \(\epsilon\) | Included \(k\) | Certified lower bound on deficit |
|---:|---:|---:|---:|
| 8.64 | 1.44 | 0 through 6 | 0.00294839 |
| 14.42 | 3.37 | 0 through 12 | \(1.03408\times10^{-5}\) |

The bad-\(V\) probability is below \(10^{-100}\). It is covered by the explicit extra error in the certificate.

Therefore the final GD model alone satisfies

\[
\boxed{\delta(1.44)>0.00294,\qquad
\epsilon(10^{-5})>3.37.}
\]

These bounds include the finite sketch variance.

For comparison, I independently computed the scalar approximation \(S_t=1\). In this model the likelihood ratio is increasing. The optimal event is an upper half-line.

| Task | \(\sigma_g\) | Approximate deficit at the printed budget | Approximate \(\epsilon(10^{-5})\) |
|---|---:|---:|---:|
| BERT | 0.1071 | 0.003056818 | 3.382080 |
| BERT | 0.0948 | 0.000629235 | 4.263893 |
| ResNet101 | 0.1013 | 0.017741403 | 4.792923 |

The approximate value \(3.4\) is accurate for that scalar approximation. I have not established an upper bound of \(3.4\) for the full finite-dimensional final model.

### 2.9. The hidden-sketch lemmas

There is a separate mathematical problem in Appendix B.2.

For two centered isotropic Gaussians with variances \(v_1,v_0>0\), define \(r=v_0/v_1\). Then

\[
D_\alpha\big(N(0,v_1I_b)\|N(0,v_0I_b)\big)
 =
 \frac b{2(\alpha-1)}
 \left(\alpha\log r-\log(1+\alpha(r-1))\right)
\tag{9}
\]

when \(1+\alpha(r-1)>0\). Otherwise the divergence is infinite.

This follows by multiplying the two Gaussian densities raised to powers \(\alpha\) and \(1-\alpha\). The resulting Gaussian integral is finite exactly when its quadratic coefficient is positive. The general covariance formula appears in [Gaussian Mixing Mechanism, Lemma 2](https://arxiv.org/html/2505.24603v2).

#### Replacement in Equation (4)

For \(m=10,\tau=1,b\sigma_g^2=100\), take nine unchanged unit vectors pointing in one direction. Replace the tenth vector \(u\) by \(-u\).

The squared ratio is

\[
\frac{100+1000}{64+1000}
=\frac{275}{266}>\frac{51}{50}.
\]

The printed bound is \(51/50\).

The step that fails is the use of

\[
\|\gamma(D)-\gamma(D')\|\le\tau.
\]

Under replacement, the valid uniform bound is \(2\tau\).

#### Lemma 3.2 fails even with a zeroed record

Take \(m=10,\tau=1,b=1,\sigma_g^2=200\).

Compare ten unit vectors in the same direction with nine such vectors and one zero vector. The changed statistic has variance 2100. Its neighbor has variance 2081. Hence

\[
r=\frac{2081}{2100}.
\]

At order \(\alpha=100\),

\[
1+100(r-1)=\frac2{21}.
\]

The inequalities

\[
\log r\ge-\frac{1-r}{r},\qquad
100\frac{1-r}{r}<1,\qquad
\log(21/2)>2
\]

give

\[
D_{100}>\frac1{198}.
\]

The printed upper bound is

\[
\frac{100^2}{99\cdot200^2}
<\frac1{198}.
\]

This is an exact finite-order counterexample. At order 120 the same pair has infinite divergence.

The proof's positive-ratio expansion uses a valid inequality for \(\log(1+x)\) with \(x\ge0\). The subsequent negative-ratio assertion lacks a corresponding valid inequality. The logarithm approaches its singularity as the allowed order increases.

#### Lemma 3.4's approximate-DP implication

Take \(m=b=\tau=\sigma_g=1\). The hidden sketch pair has laws \(N(0,2)\) and \(N(0,1)\).

Set \(\alpha=100\) and \(\delta=e^{-10000}\). The displayed guarantee gives

\[
\epsilon=\frac{20000}{99}<203.
\]

Use \(E=[40,41]\). The first law gives

\[
P(E)\ge\frac1{\sqrt{4\pi}}e^{-41^2/4}>e^{-423}.
\]

The second law gives \(Q(E)\le e^{-800}\).

Consequently,

\[
P(E)-e^\epsilon Q(E)>e^{-423}-e^{-597}>e^{-10000}.
\]

This refutes the unrestricted approximate-DP assertion.

#### What survives

The exact marginal Gaussian characterization is valid for a fixed statistic and entry variance \(1/b\).

Lemma 3.1's final formula is valid on the finite-integral domain in (9).

The monotonicity of the ratio function on its domain is valid.

The standard RDP-to-DP conversion in Lemma 3.3 is valid.

The noise calculation \(1.4010923\) in the note correctly evaluates the expression in Lemma 3.4 at its specified parameters. A valid statement about a hidden marginal sketch still requires checking the relevant order and variance ratio.

### 2.10. Theorem 3.2 without desketching

The note's restriction to desketching is too strong.

There is another counterexample. It exploits the growing budget allowed by the theorem.

**Statement.** For every \(c_3,c_4>0\), there are choices with \(q=m=n=\tau=1\), \(\delta=1/4\), independent hidden Gaussian sketches, and an optimizer using only the displayed arguments of Algorithm 1, such that the noise in Equation (2) of the paper fails.

**Proof.** Let \(b=T\) and

\[
\epsilon=\frac{c_3}{2}\sqrt T,\qquad
s^2=\sigma_g^2=
\frac{2c_4}{c_3}\frac{\log(8T)}{\sqrt b}.
\]

Use linear losses giving clipped gradients \(u\) and zero. For each step the marginal sketch is an independent centered Gaussian of variance \(s^2+1/b\) or \(s^2\).

The optimizer can store the noisy sketches in disjoint parameter blocks. Take \(d\ge bT+1\). Reserve one coordinate for the linear loss. Fill one block at each step. The learning-rate schedule can identify the step. The displayed interface places no restriction on these update maps.

Equivalently, the optimizer can accumulate their squared norms in one coordinate.

The observable energy, divided by \(s^2\), has the two laws

\[
(1+r)\chi^2_{bT},\qquad \chi^2_{bT},
\qquad
r=\frac1{bs^2}.
\]

Let \(D=bT\). Test whether the energy exceeds \(D(1+r/2)\).

For \(0<r\le1\), chi-square Chernoff bounds give

\[
P_0(E)\le e^{-Dr^2/32},\qquad
P_1(E^c)\le e^{-Dr^2/64}.
\]

For completeness, the upper tail follows from
\(x-\log(1+x)\ge x^2/4\) for \(0\le x\le1\), with \(x=r/2\). The lower tail uses
\(-x-\log(1-x)\ge x^2/2\), with \(x=r/(2+2r)\ge r/4\).

Now

\[
Dr^2=
\frac{c_3^2}{4c_4^2}\frac{T}{\log^2(8T)}.
\]

It grows faster than \(\epsilon\). Therefore

\[
P_1(E)-e^\epsilon P_0(E)\longrightarrow1.
\]

This exceeds \(1/4\) for sufficiently large \(T\). ∎

The example uses no matrix reconstruction.

The failed step is the last transition of Appendix B.2. Advanced composition includes a term proportional to \(T\epsilon_1^2\). Under the chosen calibration this term can grow faster than the budget. The condition \(\epsilon\le c_3q\sqrt T\) does not control that comparison.

**Theorem 3.1.** Its displayed condition similarly allows \(\epsilon\) proportional to \(T\) for \(q=1\). Set \(\epsilon=c_1T/2\), \(b=T\), and choose equality in its noise bound. Then

\[
s^2=
\frac{4c_2^2}{c_1^2T}
\left(1+\frac{\log^{3/2}(8T)}{\sqrt T}\right)\log8.
\]

The ratio \(r=1/(bs^2)\) approaches a positive constant. Replace \(r\) in the preceding threshold by \(\min(r,1)\). The concentration exponent is of order \(T^2\), while \(\epsilon\) is of order \(T\). The deficit again tends to one.

That argument concerns the unrestricted optimizer and budget range. I have no corresponding failure for its usual small-budget application.

These examples are far from the printed experiments. They concern the quantifiers of the general theorems.

### 2.11. Corrected guarantees and proofs

#### Repair for the final GD model and the full protocol

Keep the mechanism and account for the matrix together with the noisy sketch. A sufficient single-round RDP guarantee is

\[
D_\alpha\le
-\frac b{2(\alpha-1)}
\log\left(1-
\frac{\alpha(\alpha-1)\Delta^2}{bN\sigma_g^2}
\right)
\tag{10}
\]

for a positive logarithm argument, where \(\Delta=\tau\) for zero-out and \(2\tau\) for replacement with fixed roster.

The sampling schedule can be revealed for a conservative guarantee. Account for the worst conditional shift on every round. The proof of (10) is in Section 4 below. Adaptive RDP composition gives \(T\) times its right-hand side. For any such \(\alpha\), adding \(\log(1/\delta)/(\alpha-1)\) suffices for approximate DP. The final model and the complete sequence of desketched aggregates are post-processings of this joint transcript.

The proof covers a trusted aggregator that reveals only aggregates. It does not claim aggregate-noise protection for individual messages observed by the server.

A simple mechanism change is to clip each sketched vector to radius \(\tau\) before adding noise. Condition on the fresh public matrix and the preceding released history. The sum then has sensitivity \(\tau\) or \(2\tau\) and noise standard deviation \(\sqrt N\sigma_g\). The exact Gaussian bound per round is GDP parameter

\[
\frac{\Delta}{\sqrt N\sigma_g}.
\]

Adaptive Gaussian composition gives parameter \(\sqrt T\Delta/(\sqrt N\sigma_g)\). The proof works for every matrix law.

#### Repair for the hidden marginal sketch

Retain the optimizer restriction that it can use only the hidden-sketch release and independent state. For a fixed order \(\alpha>1\), define

\[
H_\alpha=
\sup_{D\sim D'}
\frac b{2(\alpha-1)}
\left[
\alpha\log r(D,D')
-\log(1+\alpha(r(D,D')-1))
\right],
\]

where

\[
r(D,D')=
\frac{\|\gamma(D')\|^2+mb\sigma_g^2}
{\|\gamma(D)\|^2+mb\sigma_g^2}.
\]

Assign \(+\infty\) to any pair violating the positivity condition.

Take the supremum over both directions, all permitted histories and all coupled fixed-size batches. Then a sufficient condition is

\[
TH_\alpha+\frac{\log(1/\delta)}{\alpha-1}\le\epsilon.
\]

To prove it, condition on the common data-independent batch randomness. Equation (9) bounds the conditional moment by \(e^{(\alpha-1)H_\alpha}\). Integrating over the common randomness preserves that bound for the joint release. Discarding the randomness cannot increase divergence. Iterate the conditional moment bound for \(T\) steps and apply the standard RDP conversion.

This retains the exact variance accountant and its necessary order restriction. It also handles adaptive histories. It forgoes amplification from concealing the batch.

### 2.12. Experimental relevance and prior art

The numerical BERT example uses the printed sampling rate, round count, sketch dimension, clipping threshold and noise scale. The gradient construction is worst-case.

The example directly affects interpretation of the privacy labels attached to the GD experiments. It does not establish that an adversary extracted information from the reported BERT checkpoint. The accuracy measurements themselves are not refuted.

I verified the [Pith review of 4 August 2026](https://pith.science/paper/2509.08195). It is explicitly machine-generated and unreviewed by a person. It identifies the conditional Gaussian shift seen by clients who know \(R_t\). It gives a concrete proposed one-round diagnostic with \(d=1000,b=100\). It questions the experimental accounting.

The note understates that review's mathematical content. The review already provides the conditional divergence and a suggested test. I found no evaluated experimental deficit, secret-matrix final-model counterexample, or finite-\(b\) final-model certificate there.

I also checked the following relevant literature.

* [LoRA and Privacy, 29 January 2026](https://arxiv.org/html/2601.21719v1), especially Theorem 5, conditions on a random Wishart matrix. It studies a different arrangement of projection and noise.
* [The Fast Mixing Mechanism, May 2026](https://arxiv.org/html/2605.30600v1) refers to Gaussian sketch privacy work in its related-work discussion.
* [LoRA Provides Differential Privacy by Design, v9](https://arxiv.org/html/2409.17538v9), Section 3, describes the vector sketching result.
* [The Gaussian Mixing Mechanism, June 2025](https://arxiv.org/html/2505.24603v2) contains the Gaussian covariance-divergence formula with a positivity condition.

I found no public erratum or independent report of the secret-matrix final-model example.

### 2.13. Public wording

> In arXiv:2509.08195v1, the privacy inequality in Section 4.1, Equation (5), fails for Algorithm 2 with the specified GD update, even when the observer receives only the final model and the sketch matrices remain hidden. A one-dimensional projection of the final model gives an explicit counterexample. With the BERT parameter settings in Section 5 and an admissible worst-case collection of client losses, the required delta at epsilon 1.44 exceeds 0.00294. This finding concerns the stated uniform privacy guarantee. It does not establish leakage from a particular trained checkpoint. The full NeurIPS proceedings version was not checked.

## 3. P2. FedPower and PowerDP

### 3.1. Version-specific verdicts

The [arXiv history](https://arxiv.org/abs/2605.08443) lists one version, submitted 8 May 2026. I found no separate proceedings version with identifiable theorem text.

I read [arXiv v1](https://arxiv.org/html/2605.08443v1), including the explicit threat model, Algorithms 2 and 3, Lemma 5.1, Theorems 5.2 through 5.4 and their proofs.

| Version and example | Verdict | Basis |
|---|---|---|
| v1, Theorem 5.2, rank-one orthogonal pair, before normalization | **CONFIRMED AS PRINTED FAILS** for the proof's proposed intermediate guarantee | The two signed Gaussian channels give a larger deficit than claimed at 3, 6 and 9. |
| v1, Theorem 5.2, same pair after normalization, dimension 768 | **CONFIRMED AS PRINTED FAILS** | The explicit event in Section 3.5 works at all three budgets. |
| v1, Theorem 5.2, the pair at \(\epsilon_0\le2\) | **NOT CONFIRMED** | An analytic upper bound proves that the pair passes at \(\delta_0=10^{-5}\). |
| v1, Theorem 5.3, the note's repeated transcript test | **DEPENDS ON A READING** | The note gives the observer more information than the primary threat model. |
| v1, Theorem 5.3, final privatized model, fixed small \(\delta\), no universal constant | **NOT CONFIRMED** | A universal bound is available under symmetric Gram-Schmidt. |
| v1, Theorem 5.3, final privatized model, all printed \(\delta>0\) | **CONFIRMED AS PRINTED FAILS** | A one-round counterexample works as \(\delta\) approaches one. |
| v1, Theorem 5.3, literal release of an unperturbed aggregate \(W^T\) | **DEPENDS ON A READING** | The pseudocode uses \(W^t\) inconsistently and omits a final merge assignment. |
| v1, Theorem 5.4, client-level, unrestricted \(\delta>0\) | **CONFIRMED AS PRINTED FAILS** | The same large-\(\delta\) issue applies to client addition or removal. |
| v1, experimental end-to-end budgets | **NOT CONFIRMED** | The per-round multipliers, complete local schedules and full implementation were unavailable. |

### 3.2. The exact mechanisms and hypotheses

PowerDP receives a matrix \(W\) with \(\|W\|_F\le C_W\). It starts with a Gaussian matrix \(Q\). It alternates

\[
P\leftarrow WQ^\top,\qquad
P\leftarrow\operatorname{orth}_{\rm col}(P),
\]

\[
A\leftarrow P^\top W,\qquad
Q\leftarrow\operatorname{orth}_{\rm row}(A).
\]

The last operations add independent Gaussian noise of standard deviation \(\sigma C_W\) to \(WQ^\top\) and \(A\). The noisy \(A\) is row-orthonormalized. Both factors are returned.

Theorem 5.2 claims privacy when

\[
\sigma\ge\frac{\sqrt{2\log(1.25/\delta_0)}}{\epsilon_0}.
\tag{11}
\]

There is no printed upper bound on \(\epsilon_0\) in this theorem.

FedPower performs \(L\) local stochastic gradient steps with a newly sampled batch at each step. It reconstructs and clips the complete local products \(B_iA_i\). The server averages them and applies PowerDP.

Theorem 5.3 claims an absolute constant \(c\) for

\[
\epsilon<cq_c^2q_s^2T,\qquad
\sigma\ge
c\frac{q_cq_s\sqrt{T\log(1/\delta)}}{\epsilon}.
\tag{12}
\]

The paper defines \(q_s\) as the probability of drawing a record in one local batch. The sample adjacency explicitly includes substitution, addition and removal.

Section 3.2 specifies a trusted server and secure communication channels. The primary adversary is an external user of the final fine-tuned model.

Algorithm 3 contains a notation ambiguity. Its aggregation line assigns \(\Delta W^t\) using \(W_i^t\). Its factorization line uses \(W^t\). Its output line returns \(W^T\). There is no explicit final merge operation comparable to the one in Algorithm 1 and the appendix algorithms.

The surrounding prose supports the interpretation that the final released model uses the privatized global factors. I use that interpretation for the primary verdict.

### 3.3. Modelling choices

| Choice | Verdict | Reason |
|---|---|---|
| One changed local example by substitution | MATCHES THE PAPER | Explicit adjacency. |
| All records of one additional client | MATCHES THE PAPER | Explicit client-level adjacency. |
| Single client, \(q_c=1\) | MATCHES THE PAPER | No lower bound on client count or strict upper bound on sampling probability is printed. |
| Rank one in dimension 768 | MATCHES THE PAPER | Allowed rank and dimensions. |
| One or more power iterations | MATCHES THE PAPER | The rank-one construction is exact after the first iteration. |
| Gaussian initialization with a hidden fair sign | MATCHES THE PAPER | Gaussian initialization and ordinary oriented Gram-Schmidt give this property. |
| A deterministic sign convention that canonicalizes every vector | CANNOT TELL | The orientation convention is not fully specified. |
| Independent noise in the two factors | MATCHES THE PAPER | The algorithm specifies separate Gaussian additions. |
| Observing the raw noisy \(A\) before normalization | DIFFERS | The algorithm returns normalized \(A\). |
| Observing both returned factors of PowerDP | MATCHES THE PAPER | Algorithm 2 explicitly returns both. |
| Observing the complete FedPower transcript | DIFFERS | Section 3.2 specifies the final model as the primary observation. |
| Reconstructing \(W^0+B^TA^T\) as the final model | MATCHES THE PAPER | This agrees with the intended LoRA model and surrounding algorithms. |
| Literal release of the pre-factorization aggregate | CANNOT TELL | The displayed assignments leave the final merge ambiguous. |
| Clipping only the final local product | MATCHES THE PAPER | Algorithm 3, lines 18 to 20. |
| Repeated independent uniform local batches | MATCHES THE PAPER | This is a permitted implementation of its repeated sampling instruction. |
| Equal batch rate in every local step | MATCHES THE PAPER | The theorem uses one \(q_s\). |
| Arbitrarily many local steps | MATCHES THE PAPER | No bound on \(L\) occurs in Theorem 5.3. |
| A loss directly quadratic in the two factors | MATCHES THE PAPER | The displayed local training interface takes both factors as arguments. |
| The experimental task loss realizes the exact construction | CANNOT TELL | No such experiment was performed. |
| Treating 3, 6 and 9 as per-round experimental budgets | DIFFERS | These are total training budgets in Section 6. |

### 3.4. Rank-one law and the exact raw-factor deficit

Take \(C_W=1\), rank one, and orthonormal vectors \(u_1,u_2\) and \(v_1,v_2\). Let

\[
W_1=u_1v_1^\top,\qquad W_2=u_2v_2^\top.
\]

For a Gaussian starting row \(Q\), ordinary Gram-Schmidt gives

\[
P=s u_i,\qquad A=s v_i^\top,\qquad
Q=s v_i^\top
\]

after one iteration, where \(s=\operatorname{sign}(Q_{\rm initial}v_i)\) is a fair sign.

All subsequent noiseless power iterations preserve these relations.

Put

\[
\lambda=1/\sigma,\qquad m=\sqrt2\lambda.
\]

Before the final normalization, the sufficient statistic consists of two orthogonal coordinates. In noise-standardized coordinates, its laws are

\[
P:\quad X\sim\tfrac12N(m,1)+\tfrac12N(-m,1),\quad Y\sim N(0,1),
\]

with independence, and \(Q\) exchanges \(X\) and \(Y\).

The likelihood ratio is

\[
\frac{\cosh(mX)}{\cosh(mY)}.
\]

The event maximizing the directional deficit is precisely where this ratio exceeds \(e^{\epsilon_0}\).

Writing

\[
c(y)=\frac{\operatorname{acosh}(e^{\epsilon_0}\cosh(my))}{m},
\]

the exact integral is

\[
\begin{aligned}
D_{\epsilon_0}(P,Q)=2\int_0^\infty\phi(y)
\big[&
Q(c(y)-m)+Q(c(y)+m)\\
&-2e^{\epsilon_0-m^2/2}\cosh(my)Q(c(y))
\big]\,dy.
\end{aligned}
\]

Swapping the two coordinates proves equality of the reverse deficit.

The following are my independent numerical values at \(\delta_0=10^{-5}\) and equality in (11).

| \(\epsilon_0\) | Single Gaussian with sensitivity \(C_W\) | Raw signed pair | Certified lower bound after normalization |
|---:|---:|---:|---:|
| 1 | \(4.11369\times10^{-8}\) | \(1.01326\times10^{-9}\) | No violation |
| 2 | \(1.33640\times10^{-7}\) | \(1.78056\times10^{-6}\) | No violation |
| 3 | \(3.22393\times10^{-7}\) | \(3.83061\times10^{-5}\) | \(1.19958\times10^{-5}\) |
| 6 | \(2.52708\times10^{-6}\) | 0.003458809 | 0.000657910 |
| 9 | \(1.35881\times10^{-5}\) | 0.041100974 | 0.006281435 |

The raw-factor values agree with the note. The last column is an analytic event bound with interval-certified arithmetic.

### 3.5. Complete proof after normalization, including \(\epsilon_0=3\)

This closes the main numerical gap in the note. It uses a randomized test. Randomized tests are permitted because DP is preserved under independent post-processing.

Set the \(A\)-dimension to \(n=768\). Use coordinates along \(v_1,v_2\) and \(u_1,u_2\).

In noise-standardized units, let \(B_1,B_2\) be the first two coordinates of the noisy left factor. Let \(U\) be the normalized noisy right factor.

Independently generate \(R'\sim\chi_n\). Define

\[
X=R'U_1.
\]

Take

\[
t=4.6,\qquad h=5.5,\qquad w=1.25.
\]

Use the event

\[
E=\left\{
|B_1+X|>\sqrt2\,t,\quad |B_2|\le w
\right\}.
\tag{13}
\]

#### Upper bound under \(W_2\)

Under \(W_2\), \(B_1\sim N(0,1)\). The absolute value of \(B_2\) has the law \(|N(\lambda,1)|\).

For the right factor, the signal is in coordinate 2. The squared length of the remaining \(n-1\) coordinates has a noncentral chi-square distribution with noncentrality parameter \(\lambda^2\).

That distribution stochastically dominates the corresponding central chi-square distribution. This follows by conditioning on the other \(n-2\) squared normals and using the elementary inequality

\[
\Pr(|Z+\lambda|\le x)\le\Pr(|Z|\le x)
\]

for \(x\ge0\).

It follows that \(|U_1|\) is stochastically bounded by the absolute first coordinate of a uniform unit vector. Multiplication by an independent \(\chi_n\) radius shows that \(|X|\) is stochastically bounded by \(|N(0,1)|\).

For an independent standard Gaussian \(B_1\), the probability of \(|B_1+x|>\sqrt2t\) increases with \(|x|\). Therefore

\[
P_2(E)\le
2Q(t)\left[1-Q(w-\lambda)-Q(w+\lambda)\right].
\tag{14}
\]

The shared hidden sign causes no dependence problem here. The absolute-value condition on \(B_2\) has the same probability for either sign.

#### Lower bound under \(W_1\)

By symmetry it suffices to condition on the positive sign. Now \(B_1\sim N(\lambda,1)\), \(B_2\sim N(0,1)\).

I claim that on \(0\le x\le h\), the density of \(X\) satisfies

\[
f_X(x)\ge
\phi(x-\lambda)
\exp\left(-\frac{\lambda h^3}{2(n-1)}\right).
\tag{15}
\]

To prove it, start with the central Gaussian law. Its direction and radius are independent. Translating the first coordinate by \(\lambda\) changes the directional density relative to the uniform sphere by

\[
e^{-\lambda^2/2} E_R e^{\lambda R U_1},
\]

where \(R\sim\chi_n\).

Reattaching an independent central radius and conditioning on first coordinate \(x\) gives

\[
\frac{f_X(x)}{\phi(x)}
=
e^{-\lambda^2/2}
E_{R,H}\exp\left(\frac{\lambda Rx}{\sqrt{x^2+H}}\right),
\]

with \(H\sim\chi^2_{n-1}\) independent of \(R\).

Jensen's inequality gives a lower bound with the expectation in the exponent.

The chi density gives \(ER=(n-1)E(1/R)\). By Cauchy-Schwarz,

\[
ER\ge\sqrt{n-1}.
\]

Convexity of \(y\mapsto1/\sqrt{x^2+y}\) gives

\[
E\frac1{\sqrt{x^2+H}}\ge\frac1{\sqrt{x^2+n-1}}.
\]

Consequently the exponent is at least

\[
\lambda x\frac{\sqrt{n-1}}{\sqrt{x^2+n-1}}
\ge \lambda x-\frac{\lambda x^3}{2(n-1)}.
\]

This proves (15).

Let \(X_*\sim N(\lambda,1)\) be independent of \(B_1\). Restrict to \(0\le X_*\le h\) and use (15). The exceptional event \(X_*>h\) has probability \(Q(h-\lambda)\). The event \(X_*<0,\ B_1+X_*>\sqrt2t\) implies \(B_1>\sqrt2t\).

We obtain

\[
\begin{aligned}
P_1(E)\ge{}&
(1-2Q(w))
\exp\left(-\frac{\lambda h^3}{2(n-1)}\right)\\
&\cdot\left[
Q(t-\sqrt2\lambda)
-Q(h-\lambda)
-Q(\sqrt2t-\lambda)
\right].
\end{aligned}
\tag{16}
\]

Equations (14) and (16) are explicit one-dimensional Gaussian bounds.

At \(\epsilon_0=3\), my interval evaluation gives

\[
P_1(E)>0.00007183133,
\qquad
e^3P_2(E)<0.00005983549.
\]

The difference exceeds \(0.00001199\).

The same event gives the certified bounds for 6 and 9 in Section 3.4.

This proves violations of the actual post-normalization mechanism. ∎

The test can also be applied to the merged rank-one product. Its nonzero factorization with a unit right factor is unique up to simultaneous sign. Event (13) is invariant under simultaneous sign reversal. The independently generated radius remains valid.

### 3.6. Complete proof that this pair passes for \(0<\epsilon_0\le2\)

The denominator \(\cosh(mY)\) in the likelihood ratio is at least one. Thus the raw pair's deficit is bounded above by

\[
U(e)=Q(x-m)+Q(x+m)-2e^{e-m^2/2}Q(x),
\]

where

\[
m=ae,\qquad
a=1/\sqrt{\log125000},\qquad
x=\operatorname{acosh}(e^e)/m.
\]

Here \(e\) denotes the privacy budget.

A useful integral form is

\[
U(e)=E_{Z\sim N(0,1)}
\left[
e^{-a^2e^2/2}
\big(\cosh(aeZ)-e^e\big)_+
\right].
\]

I show this upper bound is nondecreasing for \(0<e\le2\).

Fix \(z\). On the positive part write \(x_0=ae|z|\). Then \(\log\cosh x_0>e\). The inequality

\[
x_0\tanh x_0\ge\log\cosh x_0
\]

follows by differentiating their difference. Hence

\[
a|z|\tanh(ae|z|)>1.
\]

Also \(a^2e<1\) throughout the interval.

Differentiate the integrand on its positive region. The derivative is bounded below by

\[
e^{-a^2e^2/2}(1-a^2e)
\big(\cosh(aez)-e^e\big)\ge0.
\]

At a crossing of zero, continuity preserves monotonicity. Integrate over \(z\).

The certified value is

\[
U(2)<3.356\times10^{-6}<10^{-5}.
\]

The reversed pair has the same deficit by symmetry. Normalization is post-processing.

This proves the entire interval, including budgets between the point checks in the note. ∎

### 3.7. A sharper general PowerDP bound

The note gives \(2\sqrt2/\sigma\) as a sufficient GDP parameter. That bound is valid whenever the two noiseless factors have norms bounded by \(C_W\).

Ordinary sign-symmetric Gram-Schmidt permits a stronger statement.

**Statement.** Assume the power iteration is defined on the input domain, the starting Gaussian matrix is centered, and simultaneous negation of its entries negates both noiseless output factors. Assume independent isotropic Gaussian noise of standard deviation \(\sigma C_W\) in both factors.

Then the joint raw output and its normalized version are \(2/\sigma\)-GDP for arbitrary pairs of inputs of norm at most \(C_W\).

**Proof.** Flatten the two noiseless factors into one vector \(a\). Lemma 5.1 gives \(\|a\|\le\sqrt2 C_W\).

The distribution of \(a\) is symmetric. It can be generated by first sampling an unoriented representative and then applying an independent fair sign.

For representatives \(a,b\) on two inputs, choose the orientation of \(b\) giving the smaller distance. Then

\[
\min(\|a-b\|^2,\|a+b\|^2)
=\|a\|^2+\|b\|^2-2|\langle a,b\rangle|
\le4C_W^2.
\]

Apply a shared fair sign to both representatives. Each marginal has its correct law.

Conditional on the representatives and the sign, the Gaussian shifts have parameter at most \(2/\sigma\). Averaging a common GDP tradeoff bound over the coupling preserves the bound. Final normalization preserves it as well. ∎

There is a stronger profile result before normalization. For a pair of symmetric Gaussian mixtures with fixed signal lengths, the least overlap occurs for orthogonal signal axes. This follows from the nonnegative correlation of centered Gaussian slabs.

For completeness, write each density relative to a standard Gaussian as

\[
L_a(z)=e^{-\|a\|^2/2}\cosh\langle a,z\rangle.
\]

For any two such likelihoods, the overlap integral is

\[
E\min(L_a,e^\epsilon L_b)
=\int_0^\infty
\Pr(L_a>t,\ e^\epsilon L_b>t)\,dt.
\]

Each event is the complement of a centered slab. Two centered Gaussian slabs have intersection probability at least the product of their probabilities. The same inequality holds for their complements. In dimension two this follows directly by conditioning one Gaussian coordinate on the other and observing that the probability of a centered interval decreases with the absolute conditional mean.

Orthogonal axes give independence and equality. Increasing either signal length along its own orthogonal axis can only increase distinguishability, because the shorter experiment is obtained through Gaussian attenuation of that coordinate.

Thus the exact worst raw deficit in this symmetric class is attained by the orthogonal pair with both lengths \(\sqrt2/\sigma\). The rank-one construction realizes it. The bound after normalization can be strictly smaller.

In particular, the argument in Section 3.6 also certifies the general symmetric raw mechanism at \(0<\epsilon_0\le2,\delta_0=10^{-5}\).

For QR conventions or rank-deficient inputs without that sign symmetry, the unconditional \(2\sqrt2/\sigma\) bound remains available.

### 3.8. Where the printed proof of Theorem 5.2 fails

Lemma 5.1 correctly bounds the Frobenius norm of a projection of one bounded matrix.

The first sentence of the proof of Theorem 5.2 converts that individual norm bound into a sensitivity bound for the target matrices. Three separate issues arise.

1. The projection is computed from the input. Adjacent inputs can use different subspaces.
2. The distance between two individually bounded matrices can exceed the individual bound.
3. The Gaussian mechanism is applied to a joint vector containing two matrices.

The final orthonormalization is valid post-processing once a correct joint guarantee has been established.

An independent issue is the range of the classical Gaussian calibration. At \(\epsilon_0=9,\delta_0=10^{-5}\), Equation (11) even fails for a single ordinary Gaussian shift of sensitivity \(C_W\). The counterexamples at 3 and 6 isolate the additional factor-release problem.

### 3.9. Repair of Theorem 5.2

A calibration valid for every positive \(\epsilon_0\) and \(0<\delta_0<1\) is

\[
G_{\epsilon_0}(2\sqrt2/\sigma)\le\delta_0.
\tag{17}
\]

Under the explicit sign-symmetry hypotheses of Section 3.7, replace \(2\sqrt2\) by 2.

The proof of the general bound is short. For fixed auxiliary randomness, the distance between each pair of bounded factors is at most \(2C_W\). The concatenated distance is at most \(2\sqrt2 C_W\). Divide by the common noise standard deviation \(\sigma C_W\). The Gaussian profile formula, averaging over the common randomness, and post-processing prove (17).

For symmetric PowerDP, the exact raw profile integral in Section 3.4 gives a sharper sufficient calibration.

The number \(2\sqrt2 C_W\) is attained in the unrestricted class of pairs of arbitrary independently bounded vectors. I did not establish its attainability by the particular PowerDP procedure. Section 3.7 gives a smaller bound under symmetry.

### 3.10. Theorem 5.3 and local-step inclusion

The inclusion calculation in the note is correct for independent local batches.

A record selected with probability \(q_s\) in each of \(L\) independent local batches enters the local computation with probability

\[
p_L=1-(1-q_s)^L.
\tag{18}
\]

If the client is sampled independently with probability \(q_c\), the unconditional probability is \(q_cp_L\).

The proof of Theorem 5.3 uses \(q_cq_s\) as the entire-round inclusion probability immediately before Equation (26). For \(L>1\), that calculation fails for independent batches.

The same issue also arises with disjoint local batches. In that case the inclusion probability can equal \(Lq_s\) until it reaches one.

The claimed sampling probability cannot be justified solely by clipping the final product.

Replacing \(q_s\) by (18) fixes the probability identity. A complete privacy theorem also needs a valid base mechanism, a suitable sampling theorem, and a composition argument.

### 3.11. A complete transcript counterexample

The following construction closes the local-loss and orthonormalization gaps in the note.

**Statement.** If the observer receives the global factors after every round, no positive absolute constant \(c\) makes (12) valid for unrestricted \(L\). This holds with rank one and fixed \(\delta=10^{-5}\).

**Proof.** Take one client with \(n\) examples, \(q_c=1,\ q_s=1/n,\ T=n^2,\ L=n^2\). Draw one record independently at each local step. Set \(\epsilon=c/2\) and

\[
\sigma=2\sqrt{\log(10^5)}.
\]

These satisfy (12).

Let \(u_1,u_2\) and \(v_1,v_2\) be first and second coordinate vectors in their respective spaces.

Choose learning rate one. A special example of type \(i\) has factor loss

\[
\ell_i(A,B)=
\frac12\|A-v_i^\top\|_F^2+
\frac12\|B-u_i\|_F^2.
\]

One gradient step sets the factors exactly to \(v_i^\top,u_i\), regardless of their incoming values.

Each ordinary example has loss

\[
\ell_{\rm ord}(A,B)=
\frac14(B_1+B_2-1)^2.
\]

One gradient step projects \(B\) onto the affine hyperplane \(B_1+B_2=1\). It leaves \(A\) unchanged. This ordinary update fixes both target pairs. It also ensures a nonzero \(B\) after any ordinary step. The initial Gaussian \(A\) is nonzero almost surely.

The adjacent datasets contain the same \(n-1\) ordinary examples. The special example has type 1 or type 2.

If a round includes the special record at least once, its final product is exactly \(u_iv_i^\top\). This remains true for every incoming state.

The probability that at least one round misses the record is at most

\[
T(1-1/n)^L\le n^2 e^{-n}.
\tag{19}
\]

On the complementary event, every round produces the rank-one PowerDP experiment of Section 3.4. The returned \(B\) has not undergone the final row normalization.

For each round define the observable statistic

\[
H_t=B_{t,1}^2-B_{t,2}^2.
\]

Its expectations on the two inputs are \(1\) and \(-1\), respectively. Its variance on either input is

\[
V=4\sigma^4+4\sigma^2.
\]

Indeed, the variance of \((1+\sigma Z)^2\) is \(4\sigma^2+2\sigma^4\). That of \((\sigma Z')^2\) is \(2\sigma^4\). The hidden sign does not affect squares.

For independent successful rounds, Chebyshev at zero gives error at most \(V/T\) for the sign of \(\sum_t H_t\).

Using (19), the same sign test in the actual process has each error probability bounded by

\[
r_n=V/n^2+n^2e^{-n}.
\]

It follows that

\[
D_{c/2}\ge1-(1+e^{c/2})r_n\longrightarrow1.
\]

This proves the claim. ∎

This construction uses the factor-loss interface of Algorithm 3. The special loss is synthetic. A restriction requiring a fixed pretrained network with a particular task loss would require a separate realizability proof.

The local-step example is far from the experiments.

I also independently reconstructed the note's raw-factor likelihood-ratio moment computation.

| \(q_s\) | \(L\) | \(T\) | Deficit lower bound for \(c=1\) | Deficit lower bound for \(c=4\) |
|---:|---:|---:|---:|---:|
| 0.01 | 2500 | 10000 | 0.414212 | No positive bound |
| 0.003 | 8000 | 111111 | 0.947275 | 0.833018 |
| 0.001 | 30000 | 1000000 | 0.994142 | 0.981447 |

Those values concern the intermediate raw transcript. The proof above handles the normalized returned transcript.

### 3.12. The stated final-model observer changes the result

For the intended final privatized model, the earlier rounds can be integrated into the random input of the last PowerDP call.

A uniform guarantee for that last call over **all pairs of bounded inputs** survives arbitrary mixtures of those inputs.

To see this, let \(K_w\) be the final kernel. Suppose for every \(w,w'\) and every event \(E\),

\[
K_w(E)\le e^\epsilon K_{w'}(E)+\delta.
\]

Integrate over any coupling of the two preceding-state distributions. This proves the same inequality for the final output distributions, regardless of the differences between the earlier histories.

This argument applies because the final server operation takes a bounded clipped aggregate and uses fresh randomness. It requires that no additional private state is released with the final model.

There is a particularly useful consequence under symmetric Gram-Schmidt.

**Statement.** Assume the final PowerDP kernel is well-defined, sign-symmetric as in Section 3.7, and uses fresh independent Gaussian noise. Assume the final release is a data-independent function of its returned factors and the public base model. For every \(0<\delta\le1/2\), Equation (12) is sufficient with \(c=9\), regardless of the number of local steps.

**Proof.** Standardize the noise. Each symmetrized possible mean has norm at most

\[
m=\sqrt2/\sigma.
\]

For a fixed signal \(a\), \(\|a\|\le m\), the likelihood relative to a standard Gaussian is

\[
L_a(z)=e^{-\|a\|^2/2}\cosh\langle a,z\rangle.
\]

Any neighboring symmetrized mean \(b\) has \(L_b(z)\ge e^{-m^2/2}\).

Under input \(a\), write \(Z=Sa+G\) for a fair sign \(S\) and an independent standard Gaussian \(G\). Outside an event of probability \(\delta\),

\[
|\langle a,G\rangle|
\le m\sqrt{2\log(2/\delta)}.
\]

The inequalities

\[
\log\cosh(x+y)\le |x|+\log\cosh y,\qquad
\log\cosh y\le y^2/2
\]

give the privacy-loss bound

\[
\log\frac{L_a(Z)}{L_b(Z)}
\le
m^2\left(\frac32+\log(2/\delta)\right).
\tag{20}
\]

This applies in both directions. It also applies after mixing over representatives by coupling them and preserving the common bound.

Write \(u=q_cq_s\sqrt T\), \(L_0=\log(1/\delta)\). Equation (12) and its budget restriction give

\[
m^2\le
\frac{2\epsilon^2}{c^2u^2 L_0}
<
\frac{2\epsilon}{c L_0}.
\]

Consequently (20) is at most

\[
\epsilon
\frac{3+2\log(2/\delta)}{c\log(1/\delta)}.
\]

For \(\delta\le1/2\), the fraction with \(c=9\) is less than one. The uniform-kernel integration argument completes the proof. ∎

This result invalidates the note's proposed all-constants conclusion at fixed \(\delta=10^{-5}\) for the final privatized model under these assumptions.

The same sufficient condition applies with \(u=q_c\sqrt T\) to the intended final-output version of Theorem 5.4.

A rank-deficient power iteration needs a defined completion convention. The sign-symmetry hypothesis is material. The paper does not specify a complete convention for every rank-deficient input.

### 3.13. The unrestricted \(\delta\) statement

The printed Theorem 5.3 permits every positive \(\delta\). Definition 3.1 requires \(\delta<1\). Even with that upper restriction, the formula fails near one.

**Statement.** For every \(c>0\), there is a one-round example satisfying (12) that fails its DP guarantee.

**Proof.** Take \(q_c=q_s=T=L=1\), \(C=1\), rank one, and the special losses from Section 3.11. A single local step realizes the two rank-one products.

Choose

\[
\epsilon=c/2,\quad
r=\frac1{512(c+1)},\quad
\delta=e^{-r},\quad
\sigma=2\sqrt r.
\]

The conditions in (12) are satisfied exactly.

Consider the event \(|B_1|>1/2\). It is measurable from the final merged product because the right factor has unit norm. The norm of the first row of that product is \(|B_1|\).

On the first input the relevant scalar is a signed unit shift plus standard deviation \(\sigma\). On the other input it is centered Gaussian noise.

Each testing error is at most

\[
2e^{-1/(8\sigma^2)}
=2e^{-16(c+1)}.
\]

Thus the deficit is at least

\[
1-2(1+e^{c/2})e^{-16(c+1)}.
\]

For \(0<r<1\), one has \(1-e^{-r}\ge r/2\). Also

\[
2(1+e^{c/2})e^{-16(c+1)}
\le4e^{-16}e^{-15c}
<\frac1{1024(c+1)}.
\]

The last inequality follows from \(1+c\le e^c\) and \(4096<e^{16}\).

The deficit exceeds \(e^{-r}=\delta\). ∎

The construction uses \(\delta\) close to one. It has little practical privacy significance.

For client addition in Theorem 5.4, give one common client product \(u_2v^\top\). Add a client with product \(u_1v^\top\). The average becomes \((u_1+u_2)v^\top/2\). The left-factor first coordinate changes from zero to a signed \(1/2\). Use threshold \(1/4\), \(r=1/(4096(c+1))\), and otherwise the same construction. The testing error is at most \(2e^{-1/(128r)}\). The preceding argument applies.

### 3.14. The literal unperturbed-output reading

If \(W^T\) in Algorithm 3 denotes the final unperturbed aggregate, the asserted privacy guarantee fails immediately.

Take the one-round special losses. The final aggregate is deterministically \(W_1\) or \(W_2\). A singleton event has probabilities one and zero. The required \(\delta\) is one for every finite budget.

This is a notation-dependent observation. It should not be presented as the intended implementation without additional evidence.

### 3.15. Corrected guarantees

For the final privatized model, (17) suffices with the final target budget.

For the entire round transcript, a conservative correction is

\[
G_\epsilon\left(\frac{2\sqrt{2T}}{\sigma}\right)\le\delta.
\tag{21}
\]

Under sign symmetry replace \(2\sqrt{2T}\) by \(2\sqrt T\).

For each fixed history, apply the uniform PowerDP bound to the two conditional distributions of the clipped aggregate. This gives a conditional GDP bound for that round. Adaptive GDP composition adds squared parameters. The Gaussian profile formula yields (21).

This proof needs no claim about the local sampling rate.

For the original final-model scaling, Section 3.12 gives a small correction that retains its displayed dependence on \(q_c,q_s,T,\epsilon\). It restricts \(\delta\) to \((0,1/2]\), specifies the final release and requires symmetric power iteration.

### 3.16. Experiments and prior art

The paper reports six clients, client sampling rate 0.5, rank eight, minibatch size 128, \(T=200\), clipping threshold 2 and \(\delta=10^{-5}\).

Its SST-2 training-set size is 67,349. An even split gives approximately

\[
q_s=\frac{128\cdot6}{67349}=0.0114033.
\]

For five independent local steps, the inclusion probability is approximately 0.0557. For ten steps it is approximately 0.1083.

I did not find numerical values of \(L\) or the complete per-call noise multipliers in the inspected experimental descriptions. The paper uses Adam in its private experiments. The local-step examples above use the gradient procedure explicitly printed in Algorithm 3.

I found no established violation of the reported total experimental budgets.

The [Pith review of 12 May 2026](https://pith.science/paper/2605.08443) questions sensitivity through reconstruction, clipping and projection. It gives no verified rank-one example or normalized-output calculation.

The OpenAlex record returned one citing work, [FedLoVA, November 2026](https://arxiv.org/html/2611.10248v1). Its citation in Appendix A.6 concerns comparison at a fixed communication budget.

The Gaussian calibration issue at large budgets has established prior art in [Analytical Gaussian calibration, 2018](https://arxiv.org/abs/1805.06530). The exact permissible interval of the classical calibration is already developed in the project's `Noise/ClassicalGaussianRange.lean`.

The two-level sampling issue has related results in [Privacy Amplification via Random Participation in Federated Learning, 3 May 2022](https://arxiv.org/abs/2205.01556) and in the project's sampling modules.

I found no earlier public calculation establishing the stated post-normalization rank-one violations.

### 3.17. Public wording

> In arXiv:2605.08443v1, the sufficient noise multiplier in Theorem 5.2 fails for a pair of orthogonal rank-one inputs, each of Frobenius norm equal to the input bound. The violations at per-call epsilon 3, 6 and 9 and delta \(10^{-5}\) persist after the specified normalization of the right factor. The proof uses an individual projection-norm bound as a joint sensitivity bound. Theorem 5.3 also uses the inclusion probability of one local batch for an entire round containing multiple batches. The transcript counterexample concerns a stronger observer than the primary final-model adversary specified in Section 3.2. These examples do not establish violations of the paper's reported total training budgets.

## 4. P3. Exact public Gaussian sketch accounting

### 4.1. Statement and proof

Let \(b,d\ge1\), \(g,g'\in\mathbb R^d\), \(\sigma>0\), and

\[
\mu=\frac{\|g-g'\|}{\sigma}.
\]

Let \(R\) have independent \(N(0,1/b)\) entries. Let \(Z\sim N(0,I_b)\) be independent of \(R\).

Release

\[
M(g)=(R,Rg+\sigma Z).
\]

For every real \(\alpha>1\),

\[
D_\alpha(M(g)\|M(g'))=
\begin{cases}
-\dfrac b{2(\alpha-1)}
\log\left(1-\dfrac{\alpha(\alpha-1)\mu^2}{b}\right),
&\alpha(\alpha-1)\mu^2<b,\\[6pt]
+\infty,&\alpha(\alpha-1)\mu^2\ge b.
\end{cases}
\tag{22}
\]

The reverse divergence is identical.

**Proof.** The matrix has the same law under both inputs. After conditioning on it, the likelihood ratio is that of two Gaussian means with common covariance \(\sigma^2 I_b\).

Its conditional Rényi moment equals

\[
\exp\left(\frac{\alpha(\alpha-1)}{2\sigma^2}
\|R(g-g')\|^2\right).
\]

The unconditional moment is the expectation of this expression. This follows directly by integrating the joint likelihood ratio against the common matrix law.

If \(g=g'\), the result is zero. Otherwise,

\[
\frac{\|R(g-g')\|^2}{\sigma^2}
\overset{d}=\frac{\mu^2}{b}\sum_{i=1}^b Z_i^2
\]

with independent standard Gaussian \(Z_i\).

For a standard Gaussian,

\[
E e^{tZ_i^2}
=\frac1{\sqrt{2\pi}}\int_{\mathbb R}
e^{-(1-2t)x^2/2}\,dx.
\]

The value is \((1-2t)^{-1/2}\) when \(2t<1\), and infinite otherwise.

Take \(t=\alpha(\alpha-1)\mu^2/(2b)\), use independence, take logarithms and divide by \(\alpha-1\). This proves (22). ∎

### 4.2. Strict comparison and attainment

For \(0<x<1\),

\[
-\log(1-x)>x.
\]

Consequently, whenever \(\mu>0\),

\[
D_\alpha(M(g)\|M(g'))>\frac{\alpha\mu^2}{2}.
\]

The inequality also holds at the orders with infinite divergence.

At \(\mu=0\) both mechanisms have divergence zero. The note's strict statement needs this exception.

For fixed positive \(\mu\) and finite \(b\), some finite Rényi order has infinite divergence. Therefore no finite zCDP parameter exists.

The limit as \(b\to\infty\) is \(\alpha\mu^2/2\). The infimum over finite sketch sizes is unattained when \(\mu>0\).

Every finite value in (22) is an attained pairwise divergence. Every pair with the specified norm difference has that value. If the underlying query's sensitivity is only a supremum, the corresponding worst-case formula is a supremum.

### 4.3. Numerical checks

| \(b\) | \(\alpha\) | \(\mu\) | Public sketch RDP | Unsketched RDP |
|---:|---:|---:|---:|---:|
| 10 | 2 | 1 | 1.115717757 | 1 |
| 100 | 4 | 1 | 2.130556192 | 2 |
| 200000 | 8 | \(1/0.2142\) | 87.44794656 | 87.18084184 |
| 200000 | 8 | 4.67 exactly | 87.50304105 | 87.2356 |

The note's last row uses the unrounded value \(1/0.2142\).

No statement about an ordering of the entire approximate-DP curves follows from this Rényi comparison alone.

### 4.4. Prior art

The exact moment already appears in `reviews/codex_scan4_optim_check.md`, lines 1292 through 1302. The review gives both the finite formula and the infinite region.

The earlier local result covers the Gaussian sketch itself. Its discussion also includes the different Haar-projector mechanism.

Externally, [Gaussian Mixing Mechanism v2, Lemma 2](https://arxiv.org/html/2505.24603v2) gives the general Gaussian covariance formula. Applying it to the joint Gaussian formed by one sketch row and its noisy inner product also gives (22). The Schur complement produces \(1-\alpha(\alpha-1)\mu^2/b\).

[Privacy via the Johnson-Lindenstrauss Transform, April 2012](https://arxiv.org/abs/1204.2606) studies a random projection followed by Gaussian perturbation. [Differential Privacy with Random Projections and Sign Random Projections, June 2023](https://arxiv.org/abs/2306.01751) discusses projected Gaussian sensitivity and chi-square behavior.

I found no independent external source explicitly stating the identical logarithmic formula in the inspected passages. The derivation is short and the project's prior review already contains it.

## 5. P4. Joint privacy of separately clipped factors

### 5.1. Exact statement

Let \(A(D),B(D)\) be deterministic matrix-valued queries. Release

\[
\left(A(D)+\sigma_A Z_A,\quad B(D)+\sigma_B Z_B\right)
\]

with independent matrices of independent standard Gaussian entries and \(\sigma_A,\sigma_B>0\).

For an adjacent pair \(D,D'\), the exact GDP parameter is

\[
\mu(D,D')=
\sqrt{
\frac{\|A(D)-A(D')\|_F^2}{\sigma_A^2}
+
\frac{\|B(D)-B(D')\|_F^2}{\sigma_B^2}
}.
\tag{23}
\]

**Proof.** Flatten both matrices and divide each block by its own noise standard deviation. This is an invertible deterministic transformation. It produces an isotropic unit-variance Gaussian vector with mean difference of norm (23). The Gaussian shift theorem gives the exact GDP curve. ∎

For a zeroed contribution with separate clip radii \(C_A,C_B\),

\[
\mu\le\sqrt{C_A^2/\sigma_A^2+C_B^2/\sigma_B^2}.
\]

For replacement,

\[
\mu\le2\sqrt{C_A^2/\sigma_A^2+C_B^2/\sigma_B^2}.
\]

Both bounds are attained in the unrestricted clipped-vector class. Take both factors simultaneously at their radii, against zero or their antipodes.

Separate norm bounds alone do not establish simultaneous attainability by a particular training algorithm. If the two factors have a structural relation, its true joint sensitivity can be smaller.

The replacement interpretation also requires care if the released query is a client average whose divisor changes across adjacent datasets.

This result is textbook Gaussian accounting. The relevant local results already include `isoGaussian_gdp_iff`, `gaussian_mechanism_gdp_iff` and `gdp_composes`. The external source is [Gaussian Differential Privacy, 2019](https://arxiv.org/abs/1905.02383).

I checked the statement only. I did not independently audit the experimental budget interpretation of arXiv:2509.09097.

## 6. P5. FedASK

### 6.1. Versions and verdicts

The [arXiv history](https://arxiv.org/abs/2507.09990) lists v1, submitted 14 July 2025.

I read the relevant [arXiv HTML](https://arxiv.org/html/2507.09990v1), including Algorithm 1, Equation (7), Theorem 1 and Appendix A.2.

I also read the [NeurIPS 2025 proceedings abstract](https://proceedings.neurips.cc/paper_files/paper/2025/hash/a686ddca183f72ee9f3f04896eb11bcb-Abstract-Conference.html), DOI `10.52202/085713-3825`. The full published text and supplement were available through PDF links. I did not read them.

| Version and example | Verdict | Basis |
|---|---|---|
| v1, Theorem 1, unrestricted displayed scaling | **CONFIRMED AS PRINTED FAILS** | A single local step with a sufficiently small sampling rate supplies a counterexample. |
| v1, Theorem 1, multiple local steps and a final aggregate | **CONFIRMED AS PRINTED FAILS** | An explicit nonlinear local loss prevents ordinary clients' accumulated noises from supplying the asserted uniform gain. |
| v1, Theorem 1, cited small-sampling and high-privacy restrictions | **CONFIRMED AS PRINTED FAILS** | A separate parameter family obeys those asymptotic restrictions. |
| v1, individual client messages observed | **DEPENDS ON A READING** | This is a stronger observer than the final-factor observer in Theorem 1. |
| v1, one local step, all clients, ordinary full-batch independent Gaussian contributions | **NOT CONFIRMED** | A \(1/K\) variance improvement is valid in this restricted setting. |
| NeurIPS 2025, corresponding claims | **NOT CONFIRMED** | Published full text not read. |

### 6.2. Printed theorem and proof

The privacy definition uses neighboring datasets differing in one data point.

Theorem 1 concerns the final global LoRA factors. It assumes gradient sensitivity \(C=1\). For \(K\) clients, client sampling rate \(q_{\mathcal K}\), local data rate \(q_{\mathcal D}\), \(m\) local steps and \(T\) rounds, the stated variance order is

\[
\sigma^2=
O\left(
\frac{
q_{\mathcal D}^2 m q_{\mathcal K}T
\log(2/\delta)\log(2Tq_{\mathcal K}/\delta)}
{\epsilon^2K}
\right).
\tag{24}
\]

I interpret this charitably as asserting that a fixed positive universal multiple of the displayed expression suffices. The constructions below rule out every such multiple.

During a private local round, \(A\) is held fixed. Equation (7) updates \(B\) by multiplying a clipped full-matrix gradient plus Gaussian noise by \(A^\top\). The server uses two projections, a QR decomposition and an SVD.

Appendix A.2 first accounts for the locally privatized \(B_k\). Its Equation (21) then divides the local RDP expression by the number of participating clients. The proof invokes disjoint client datasets and aggregation.

The local steps are adaptive in their local states. Individual noise contributions need not survive those steps as independent Gaussian summands in the final client update.

### 6.3. Modelling choices

| Choice | Verdict | Reason |
|---|---|---|
| One record replaced in one client | MATCHES THE PAPER | Definition 1. |
| DP flag enabled | MATCHES THE PAPER | The private branch of Algorithm 1. |
| Fixed \(A\) during the local round | MATCHES THE PAPER | Explicitly required. |
| Rank one | MATCHES THE PAPER | No minimum rank is imposed. |
| \(A^0=e_1^\top,B^0=0,W_0=0\) | MATCHES THE PAPER | Algorithm 1 specifies initialization without a required probability law. |
| \(\gamma\alpha/r=1\), with \(\alpha=r=1\) | MATCHES THE PAPER | Permitted hyperparameters. |
| All clients selected, one communication round | MATCHES THE PAPER | No strict sampling restriction in Theorem 1. |
| One sampled local record at each step | MATCHES THE PAPER | A permitted minibatch and fixed-size subsampling choice. |
| Independent local sampling at different steps | MATCHES THE PAPER | Compatible with the repeated local mechanism. |
| Gradient range \([-1/2,1/2]\) | MATCHES THE PAPER | Replacement sensitivity at most one. |
| Actual gradient sensitivity equal to one on the domain | MATCHES THE PAPER | Include both extreme record types in the domain. |
| No oversketching, \(p=0\) | MATCHES THE PAPER | The privacy theorem imposes no oversketching condition. The paper uses \(p=0\) in experiments. |
| Final factors alone | MATCHES THE PAPER | Explicit output of Algorithm 1 and Theorem 1. |
| Using the sum in Algorithm 1 | MATCHES THE PAPER | Both displayed aggregations are sums. |
| Using a fixed average instead | MATCHES THE PAPER | The prose discusses averaging. A known nonzero rescaling preserves the test. |
| A complete one-dimensional model | CANNOT TELL | The general LoRA discussion describes much larger input dimensions. The construction embeds in arbitrary dimension. |
| The reported Llama training configurations | DIFFERS | The examples use different client counts, local-step counts, losses and schedules. |

### 6.4. Exact reduction of the observable output

Take any dimension \(d_l\ge2\), rank \(r=1\), \(A=e_1^\top\), and \(B^0=0\).

Write \(b_k\) for the column returned by client \(k\) and \(b=\sum_k b_k\).

With \(p=0\), the first aggregate sketch is

\[
Y=b(e_1^\top\Omega).
\]

The Gaussian scalar \(e_1^\top\Omega\) is nonzero almost surely. If \(b\ne0\), the first QR step gives an orthonormal basis \(Q\) for the span of \(b\).

The second aggregate, after transposition, is

\[
Q^\top b\,e_1^\top.
\]

Its rank is at most one. The rank-one SVD reconstruction gives

\[
B^1A^1=QQ^\top b\,e_1^\top=be_1^\top.
\]

The equality continues to hold for zero aggregate if a valid QR completion is used.

Thus the first coordinate of \(\sum_k b_k\) is observable from the final factor product. An average produces the same statistic after multiplication by the known number of clients.

This reduction removes the need to observe individual messages. It also prevents the QR and SVD operations from concealing the chosen statistic.

### 6.5. One-step counterexample to the unrestricted scaling

Take \(K=T=m=q_{\mathcal K}=1\). One client has \(n\) records. Sample one record uniformly, so \(q_{\mathcal D}=1/n\).

Let the changed record have constant gradient \(-1\) in the observed coordinate. All other gradients are zero. In the neighboring dataset the changed record also has gradient zero.

Take \(\epsilon=1,\ \delta=1/(4n)\).

For a proposed universal multiplier \(C_0>0\), Equation (24) gives

\[
\sigma^2=C_0\frac{\log^2(8n)}{n^2}.
\]

The scalar output has the laws

\[
P=(1-1/n)N(0,\sigma^2)+(1/n)N(1,\sigma^2),
\qquad
Q=N(0,\sigma^2).
\]

Use \(E=\{x>1/2\}\). Chebyshev gives

\[
P(E)\ge\frac1n(1-4\sigma^2),
\qquad Q(E)\le4\sigma^2.
\]

Therefore

\[
D_1(P,Q)\ge\frac1n-4\sigma^2(1/n+e).
\]

Since \(\log^2(8n)/n\to0\), the right-hand side eventually exceeds \(1/(4n)\) for every \(C_0\).

This example concerns the unrestricted statement. Its noise becomes very small. It does not meet the intended high-privacy approximation regime of the auxiliary sampled-Gaussian lemma.

The next example addresses that issue.

### 6.6. Multiple local steps, final factors, high-privacy regime

This is the stronger FedASK finding.

**Statement.** For every \(C_0>0\), there exist parameters satisfying the sampling and high-privacy conditions used by the cited analysis, and local losses with sensitivity at most one, such that setting the variance to \(C_0\) times the expression in (24) fails to give the claimed privacy for the final factors.

**Construction.** Let \(n\) be a positive integer tending to infinity. Choose

\[
K=n^3,\quad
q_{\mathcal K}=1,\quad
q_{\mathcal D}=n^{-3},\quad
m=n^7,\quad
T=1,\quad
\epsilon=1/2,\quad
\delta=e^{-n}.
\]

Every client holds \(n^3\) records. Draw one independently at each local step.

With these values the prescribed variance is

\[
v=\sigma^2
=4C_0\frac{(n+\log2)^2}{n^2}
\le16C_0.
\tag{25}
\]

The observed coordinate of a client follows

\[
X_{j+1}=X_j-g_j(X_j)+\xi_{j+1},
\qquad
\xi_{j+1}\sim N(0,v),
\qquad X_0=0.
\]

This is Equation (7) with the choices in Section 6.3.

**Ordinary clients.** Give every record the same differentiable loss whose derivative is

\[
g(x)=\max(-1/2,\min(x,1/2)).
\]

One explicit loss is

\[
\ell(x)=
\begin{cases}
x^2/2,&|x|\le1/2,\\
|x|/2-1/8,&|x|>1/2 .
\end{cases}
\]

It is continuously differentiable. The clipping operation does not change its derivative.

**Distinguished client.** On the first dataset one record has derivative \(-1/2\). All other records have derivative zero. On the neighboring dataset every record of this client has derivative zero.

These are linear or constant losses. The range of all record gradients lies in \([-1/2,1/2]\). The record-replacement sensitivity is at most one.

Take the input domain to include a derivative \(+1/2\) record as well. The global sensitivity bound one is then attainable.

#### Lemma. Ordinary clients have uniformly bounded first absolute moments

For every time \(j\),

\[
E|X_j|\le v+1/4.
\tag{26}
\]

**Proof.** Let

\[
F(x)=x-g(x)
=\operatorname{sign}(x)(|x|-1/2)_+.
\]

For \(a\ge0\), the distribution of \(|a+\xi|\) is stochastically increasing in \(a\). This follows by differentiating the probability of a centered interval.

The transition kernel for \(|X_j|\) is therefore stochastically monotone. Since \(|X_0|=0\), the laws of \(|X_j|\) increase in stochastic order. In particular,

\[
EX_{j+1}^2\ge EX_j^2.
\]

All these moments are finite at every finite time by the displayed recurrence.

On the other hand,

\[
F(x)^2=(|x|-1/2)_+^2
\le x^2-|x|+1/4.
\]

Conditional expectation gives

\[
EX_{j+1}^2
\le EX_j^2-E|X_j|+1/4+v.
\]

Combining the inequalities proves (26). ∎

#### Distinguished client

On the first dataset its final scalar is

\[
Y=\frac12 H+\sum_{j=1}^m\xi_j,
\qquad
H\sim\operatorname{Bin}(m,n^{-3}).
\]

Hence

\[
EY=n^4/2,\qquad
\operatorname{Var}(Y)\le n^4/4+n^7v.
\]

On the neighboring dataset,

\[
EY'=0,\qquad \operatorname{Var}(Y')=n^7v.
\]

Let \(U\) be the sum of the ordinary clients' final observed coordinates. Markov and (26) give

\[
\Pr(|U|\ge n^4/8)
\le\frac{8(v+1/4)}n.
\]

Chebyshev gives

\[
\Pr(|Y-n^4/2|\ge n^4/8)
\le\frac{64(v+1/4)}n.
\]

The same upper bound works for \(\Pr(|Y'|\ge n^4/8)\).

Consider the observable event

\[
E=\{Y+U>n^4/4\}.
\]

The probability of missing the signal and the probability of a false alarm are each at most

\[
r_n=\frac{72(v+1/4)}n.
\]

Thus

\[
D_{1/2}\ge1-(1+e^{1/2})r_n
\ge1-\frac{216(16C_0+1/4)}n.
\tag{27}
\]

This tends to one, while \(\delta=e^{-n}\) tends to zero.

For \(C_0=1,n=50000\), the exact rational lower bound from (27) is

\[
\frac{4649}{5000}=0.9298.
\]

The proof holds for every fixed positive proposed multiplier. ∎

#### The cited high-privacy assumption

I independently read Assumption 1 of [Differentially Private Federated Learning on Heterogeneous Data, arXiv v3, 5 January 2023](https://arxiv.org/html/2111.09278v3).

In that paper's notation the conditions include small local sampling probability, \(\epsilon<1\), and a noise standard deviation at least of order

\[
q_{\mathcal D}
\sqrt{\frac{m}{\log(2Tq_{\mathcal K}/\delta)}}.
\]

In the construction above,

\[
q_{\mathcal D}\sqrt{\frac{m}{\log(2/\delta)}}
=
\sqrt{\frac{n}{n+\log2}}.
\]

It tends to one. Equation (25) gives a positive constant-order noise standard deviation. The ratio of the actual standard deviation to the displayed lower-order expression stays bounded below by a positive constant.

The sample probability tends to zero and \(\epsilon=1/2\).

Thus this construction does not depend on leaving the cited high-privacy regime.

### 6.7. Why the division by the number of clients fails

The issue occurs in Appendix A.2, Step 2, Equation (21).

Disjoint datasets permit a parallel-composition bound on the joint client transcript. If one record changes, only one client's conditional channel changes.

This gives the local RDP upper bound for the joint transcript. Subsequent aggregation is post-processing. A division by the number of clients needs additional structure.

For a single independent Gaussian addition at the end of each client's computation, the aggregate of \(K_s\) clients has Gaussian variance \(K_s\sigma^2\) in each coordinate. This permits a \(1/K_s\) improvement in the Gaussian Rényi cost for a single changed client.

For adaptive local optimization, an ordinary client's later gradients can reduce the effect of its earlier noise. Equation (26) exhibits this behavior with a bounded differentiable record loss.

There are two further proof issues.

* The subsampling formula in the paper's Lemma 3 is \(\log(1+q(e^\epsilon-1))\). Step 3 replaces this by \(q\epsilon\). For \(0<q<1\) and \(\epsilon>0\), the logarithmic expression is larger.
* The advanced-composition calculation omits its positive quadratic contribution without a sufficient uniform bound on the omitted term.

Step 4 also assigns \(\delta_0,\delta_1\) in one order and later uses the opposite assignment.

The shared QR basis depends on the first sketches. The joint output of both sketches can nevertheless be treated as post-processing of the complete collection of privatized local \(B\)'s and the common public information. This part has a valid repair without charging the same local \(B\) twice.

### 6.8. A corrected sufficient theorem

Assume one record is changed in one client. At every fixed local history, the full gradient query has Euclidean sensitivity at most one. Each step adds fresh isotropic Gaussian noise of standard deviation \(\sigma\) before multiplying by the public or previously privatized \(A^\top\).

Assume all sampling choices are data-independent and the client training computation uses the private data only through these Gaussian gradient queries.

Then the full transcript and the final model are

\[
\frac{\sqrt{mT}}{\sigma}\text{-GDP}.
\tag{28}
\]

A sufficient calibration is therefore

\[
G_\epsilon(\sqrt{mT}/\sigma)\le\delta.
\]

**Proof.** Reveal the schedules. For a fixed schedule and fixed preceding history, only the affected client's local gradient queries can differ. Each such query is \(1/\sigma\)-GDP.

Within a round there are at most \(m\) affected steps. Over \(T\) rounds there are at most \(mT\). Adaptive GDP composition gives (28).

All local updates, both sketches, QR, SVD, aggregation and the final model are functions of the privatized query outputs and public randomness. Post-processing preserves the bound. Discarding the revealed schedules also preserves it. ∎

This correction is conservative. A valid sampled-Gaussian accountant can replace the full-participation bound when its sampling assumptions hold.

The \(1/K_s\) improvement becomes justifiable under a different explicit assumption. Suppose each client adds fresh independent \(N(0,\sigma^2I)\) noise to its final bounded query, and the observer receives only the sum. Conditional on the common preceding history, the aggregate is a Gaussian with covariance \(K_s\sigma^2I\). Its parameter is \(\Delta/(\sqrt{K_s}\sigma)\). That proof establishes exactly the desired aggregation factor for this restricted mechanism.

### 6.9. Experimental relevance

FedASK reports rank 64, batch size eight, ten local updates and 4000 communication rounds for the 7B setting. The 13B setting uses rank 128, batch size six and 8000 rounds. It reports privacy budgets 1, 3 and 6.

The parameter family in Section 6.6 is far from these experiments. It proves a failure of the general uniform scaling.

I have not established that the actual multipliers used for the reported checkpoints violate their advertised budgets.

The rank-one reduction in Section 6.4 also shows why the nonlinear server computation alone does not settle the privacy question. In the fixed-\(A\), rank-one case it recovers the entire relevant aggregate. The source of the counterexample is the private local state evolution.

### 6.10. Prior art

The [Pith review of 6 August 2026](https://pith.science/paper/2507.09990) expressly questions Equation (21) and division of the RDP bound by the number of clients. It also discusses the difference between individual-message observation and aggregate-only observation.

Some passages in that machine review claim that client RDP costs must be added across all clients. Under disjoint record-level adjacency, the standard parallel bound is the maximum local cost. The review is useful prior evidence of the objection. It supplies no final-output lower-bound construction matching Section 6.6.

Two earlier papers are particularly close.

* [Differentially Private Federated Learning on Heterogeneous Data, 2022, arXiv v3 dated 5 January 2023](https://arxiv.org/html/2111.09278v3). Its Theorem 4.1 and proof use closely related joint-noise scaling.
* [On Using Secure Aggregation in Differentially Private Federated Learning with Multiple Local Steps, 24 March 2025](https://arxiv.org/html/2407.19286v2). Its Theorems 4.6 and 4.7 address privacy accounting with multiple private local steps and aggregate release. The proof explicitly discusses auxiliary local states.

The second paper has a [Zenodo record created 25 November 2026](https://zenodo.org/records/23037682). Its underlying publication is from March 2025.

The relation to those papers deserves a precise qualification. The counterexample demonstrates why conditioning only on common public history is insufficient to treat each client's unreleased adaptive trajectory as fresh independent Gaussian summands. I have not audited every version and hypothesis of those earlier papers. I assign no failure verdict to their printed theorems here.

I checked relevant FedASK passages in [SeFoRA, August 2026](https://arxiv.org/html/2608.10144v1), [FedGSA, August 2026](https://arxiv.org/html/2608.03267v1), [From Bilinear to Linear, September 2026](https://arxiv.org/html/2609.26091v1), [Stable-Plastic Subspace Construction, October 2026](https://arxiv.org/html/2610.17904v1), and [On the Observability of Heterogeneous Federated LoRA, December 2026](https://arxiv.org/html/2612.17976v1).

I found no counterexample to Theorem 1 in those passages.

### 6.11. Public wording

> In arXiv:2507.09990v1, the variance scaling stated in Theorem 1 fails uniformly over the allowed local training rules. An explicit rank-one instance with bounded, differentiable local losses gives a violation observable from the final global factor product alone. The construction satisfies the small local sampling and high-privacy scaling conditions cited in the analysis. The difficulty arises in Appendix A.2, Equation (21), where the local Rényi cost is divided by the number of participating clients. The example uses asymptotic parameters far from the reported experiments. The full NeurIPS proceedings version was not checked.

## 7. Ranking for Lean formalization

| Rank | Target | Importance for private training | Collision risk | Estimated proof length | Assessment |
|---:|---|---|---|---|---|
| 1 | P1. Secret matrix, final GD model, arbitrary constants | High. Directly relevant to hospital-level and client-level training. | Medium | Short to medium | Strongest combination of relevance and proof simplicity |
| 2 | P5. Adaptive local updates invalidate uniform aggregation gain | High. Applies to record-level accounting across institutions. | Medium | Medium | Strongest structural result beyond the individual paper |
| 3 | P1. Certified final-model BERT violation | High. Concrete published experimental settings. | Low to medium | Medium to long | Strong numerical companion to rank 1 |
| 4 | P2. PowerDP normalized rank-one counterexample | Medium to high. Direct LoRA application. | Low to medium | Medium to long | Clear theorem-level counterexample |
| 5 | P1. Hidden-sketch Rényi domain and finite-order violation | Medium | Medium to high | Short | Useful supporting theorem |
| 6 | P1. Hidden-sketch growing-budget counterexample | Medium | Low | Medium | Distinct failure under broad quantifiers |
| 7 | P2. Local-step transcript counterexample | Medium | Low | Medium | Requires explicit separation from the published primary observer |
| 8 | P3. Public Gaussian sketch RDP | Medium | High | Short to medium | Existing local prior result |
| 9 | P4. Joint Gaussian factors | Medium | High | Very short | Existing Gaussian infrastructure covers the main mathematics |
| 10 | P2. Unrestricted \(\delta\) endpoint | Low | Medium | Short | Limited practical significance |

My selection for primary formalization is ranks 1, 2 and 4. Rank 3 is a valuable experimental certificate. Rank 5 fits naturally beside rank 1.

The following formulations isolate short mathematical statements with explicit hypotheses.

### 7.1. Lean target 1. A secret Gaussian sketch reconstructed with the same matrix

There is a particularly short scalar version. It avoids matrix-valued distributions and chi-square distribution functions.

**Theorem A.** Let \(b\ge1\) be an integer. Let \(X_i,Z_i\), \(1\le i\le b\), be a mutually independent family of standard real Gaussian random variables. Let \(s>0\) and put

\[
U=\frac1b\sum_{i=1}^b X_i^2,\qquad
V=\frac{s}{\sqrt b}\sum_{i=1}^b X_iZ_i.
\]

Let \(P\) be the law of \(U+V\) and \(Q\) the law of \(V\). For every \(\epsilon\ge0\),

\[
D_\epsilon(P,Q)\ge1-\frac8b-4(1+e^\epsilon)s^2.
\]

In particular, if \(b\ge100\), \(s^2\le1/100\) and \(0\le\epsilon\le1\), then

\[
D_\epsilon(P,Q)>\frac34.
\]

**Proof.** Independence and Gaussian moments give

\[
EX_i^2=1,\qquad EX_i^4=3,\qquad
E(X_iZ_i)=0,\qquad E(X_i^2Z_i^2)=1.
\]

Thus

\[
EU=1,\quad \operatorname{Var}(U)=2/b,\quad
EV=0,\quad \operatorname{Var}(V)=s^2.
\]

Every term in \(E[UV]\) vanishes after integrating the centered \(Z_i\). Therefore \(\operatorname{Cov}(U,V)=0\).

Apply Chebyshev at \(1/2\) as in Section 2.4. With the concrete restrictions and \(e<3\),

\[
1-\frac8b-4(1+e^\epsilon)s^2
>
1-\frac8{100}-\frac{16}{100}
=\frac{19}{25}>\frac34.
\]

∎

**Corollary A1.** For each \(c_3,c_4>0\), let

\[
\epsilon=\min(1,c_3/2),\qquad
\delta=1/4,\qquad
K_0=c_4\log8/\epsilon.
\]

Choose an integer

\[
b\ge\max(100,10000K_0^2)
\]

and set \(s^2=K_0/\sqrt b\).

Then the one-client, one-round GD mechanism with clip radius one and the exact specified noise satisfies the premises of Equation (5) and fails \((\epsilon,\delta)\)-DP.

**Proof.** The choice of \(b\) gives \(s^2\le1/100\). Apply Theorem A. The expression \(U+V\) is the first coordinate of the same-matrix reconstruction for \(g=e_1\), and \(V\) is the corresponding coordinate for \(g=0\). A unit linear loss and a constant loss realize the gradients. A common initialization and unit learning rates give a final-model coordinate equal to the tested scalar up to an invertible affine transformation. ∎

This is the shortest full refutation of the universal-constant claim.

### 7.2. Lean target 2. Adaptive private local training

The matrix reconstruction and the stochastic recursion can be proved separately.

**Theorem B.** Let \(v>0\). Let \(\xi_j\) be independent real \(N(0,v)\) variables. Define

\[
X_0=0,\qquad
X_{j+1}=\operatorname{sign}(X_j)(|X_j|-1/2)_++\xi_{j+1}.
\]

Then for every \(j\),

\[
E|X_j|\le v+1/4.
\]

**Proof.** For \(a,t\ge0\),

\[
\Pr(|a+\xi|\le t)
=\Phi((t-a)/\sqrt v)-\Phi((-t-a)/\sqrt v).
\]

Its derivative in \(a\) is nonpositive, using the symmetry of \(\phi\) and the inequality \(|t-a|\le t+a\).

The transition kernel of \(|X_j|\) preserves stochastic order, since \(x\mapsto(x-1/2)_+\) increases on \([0,\infty)\).

The point mass at zero is dominated by the next absolute-value law. Induction yields stochastic monotonicity in \(j\). Apply this to the increasing function \(x^2\) by truncating it and then passing to the limit.

The second-moment recurrence in Section 6.6 gives

\[
0\le EX_{j+1}^2-EX_j^2
\le -E|X_j|+1/4+v.
\]

Rearranging proves the result. ∎

**Theorem B1.** Let \(n\ge1\) be an integer. Let \(K=n^3\), \(m=n^7\), \(p=n^{-3}\). Let \(U\) be a sum of \(K-1\) random variables, each distributed as \(X_m\) in Theorem B. Let

\[
Y=\frac12\sum_{j=1}^{m}I_j+\sum_{j=1}^{m}\zeta_j,\qquad
Y'=\sum_{j=1}^{m}\zeta_j,
\]

where the \(I_j\) are independent Bernoulli variables of probability \(p\). The \(\zeta_j\) are independent \(N(0,v)\) variables, independent of the \(I_j\).

Let \(P,Q\) be the laws of \(Y+U,Y'+U\).

Then

\[
D_{1/2}(P,Q)\ge
1-\frac{216(v+1/4)}n.
\]

**Proof.** Theorem B and the triangle inequality imply

\[
E|U|\le n^3(v+1/4).
\]

Apply Markov at \(n^4/8\). Compute \(EY=n^4/2\), \(\operatorname{Var}Y\le n^7(v+1/4)\), \(EY'=0\), and \(\operatorname{Var}Y'=n^7v\).

Apply Chebyshev to both variables at distance \(n^4/8\) from their means. A union bound gives both error probabilities at most \(72(v+1/4)/n\) for the event \(x>n^4/4\).

Use \(1+e^{1/2}<3\). ∎

**Corollary B2.** Take \(C_0>0\) and choose an integer \(n\) satisfying

\[
n\ge50000\max(1,C_0).
\]

Set all the FedASK parameters from Section 6.6.

Then \(v\le16C_0\), and Theorem B1 gives

\[
D_{1/2}(P,Q)\ge
1-\frac{216(16C_0+1/4)}n>\frac9{10}>e^{-n}.
\]

The explicit scalar losses and the rank-one reconstruction in Sections 6.4 and 6.6 identify this scalar event with an event on the final factors.

All constants are rational apart from the elementary logarithm in the prescribed calibration.

### 7.3. Lean target 3. Concrete final-model BERT certificate

The most economical numerical target uses the threshold \(8.64\).

**Theorem C.** Let the following be mutually independent.

* \(I_1,\ldots,I_{200}\), Bernoulli with probability \(4/625\).
* \(S_1,\ldots,S_{200}\), each distributed as \(\chi^2_{200000}/200000\).
* A standard real Gaussian \(Z\).

Define

\[
V=\sum_{j=1}^{200}S_j,\qquad
M=\sum_{j=1}^{200}I_jS_j,
\]

\[
X=M+\frac{1071}{5000}\sqrt V Z,\qquad
X'=\frac{1071}{5000}\sqrt V Z.
\]

Then

\[
\Pr(X>216/25)
-e^{36/25}\Pr(X'>216/25)>10^{-3}.
\]

In particular the pair fails \((1.44,10^{-5})\)-DP.

**Short proof using coarse concentration.** Let

\[
J=\sum I_j,\qquad V_0=V/200,\qquad
s=\frac{1071}{5000}\sqrt{200}.
\]

For \(0\le k\le6\), conditional on \(J=k\),

\[
\Pr(M<k-0.02\sqrt k)\le e^{-20}.
\]

This is the lower chi-square Chernoff bound. For \(k=0\), the event is empty.

Also,

\[
\Pr(|V_0-1|>0.0024)
\le2\exp\left[-20000000
(0.0024-\log(1.0024))\right].
\]

Call the latter upper bound \(r\).

With \(t=8.64\), all six relevant differences \(t-k+0.02\sqrt k\) are positive. Conditioning on the good events gives

\[
\begin{aligned}
\Pr(X>t)\ge&
\sum_{k=0}^{6}
\binom{200}k
(4/625)^k(621/625)^{200-k}\\
&\quad\cdot Q\left(
\frac{t-k+0.02\sqrt k}{s\sqrt{1-0.0024}}
\right)-e^{-20}-r.
\end{aligned}
\]

The neighbor satisfies

\[
\Pr(X'>t)\le
Q\left(\frac{t}{s\sqrt{1+0.0024}}\right)+r.
\]

Evaluating these finite inequalities gives a deficit above \(0.002\). Thus the weaker target \(10^{-3}\) leaves substantial numerical margin.

Gaussian tails throughout this finite calculation can be enclosed using the alternating series described in Section 8.2.

For the stronger \(\epsilon>3.37\) corollary, the tangent estimate (8) avoids excessive loss in the tails.

### 7.4. Lean target 4. PowerDP with normalized output

The primary scalar target I select is \(\epsilon_0=6\). Its numerical margin is larger than at 3.

**Theorem D.** Let \(n=768\),

\[
\lambda=\frac6{\sqrt{2\log125000}}.
\]

Let \(S\) be a fair sign. Let \(G,H\) be independent standard Gaussian vectors of dimension \(n\), independent of \(S\).

For \(i=1,2\), define

\[
U_i=\frac{S\lambda e_i+G}{\|S\lambda e_i+G\|},
\qquad
B_i=S\lambda e_i+H.
\]

Let \(P_i\) be the joint law of \((U_i,B_i)\). Then

\[
D_6(P_1,P_2)>\frac1{2000}.
\]

**Proof.** Independently sample a radius \(R'\sim\chi_{768}\). Apply event (13) with the exact rational thresholds \(23/5,11/2,5/4\).

The density comparison (15) follows from the Gaussian radial decomposition, Jensen, \(ER\ge\sqrt{767}\), and

\[
(1+x)^{-1/2}\ge1-x/2,\quad x\ge0.
\]

The stochastic comparison under the second input follows by integrating an even decreasing Gaussian density over a translated centered interval.

Therefore (14) and (16) imply

\[
P_1(E)>0.00150,\qquad
e^6P_2(E)<0.00085.
\]

Their difference exceeds \(0.00065>1/2000\).

Independent randomized post-processing cannot increase the original privacy deficit. Therefore the same lower bound holds for the original pair. ∎

The same radial comparison supports theorem instances at 3 and 9. The 3 instance requires tighter numerical enclosures.

### 7.5. Lean target 5. A finite-order hidden-sketch counterexample

**Theorem E.** Let \(P=N(0,2100)\), \(Q=N(0,2081)\). Then

\[
D_{100}(P\|Q)>
\frac{10000}{99\cdot200^2},
\qquad
D_{120}(P\|Q)=+\infty.
\]

**Proof.** Apply the scalar unequal-variance Gaussian formula (9). All rational comparisons and logarithmic inequalities are given in Section 2.9.

For order 100, the integral coefficient is positive. Its logarithmic expression exceeds \(1/198\). For order 120, the quadratic coefficient is nonpositive. The defining integral diverges.

The two variances arise from the concrete clipped-sum example \(m=10,b=1,\tau=1,\sigma_g^2=200\). ∎

This statement is independent of the interpretation of Algorithm 1's optimizer.

## 8. Reading and verification record

### 8.1. Local material read

I read the full research note `scan9_peft_clipping.md`.

I inspected the following original scripts.

* `sgm.py`
* `sgm_final.py`
* `sgm_formula.py`
* `factors.py`
* `factors_check.py`
* `local_steps.py`
* `rd.py`
* `thm.py`

I did not use `group_clip.py` for this review. Its adaptive-bit claim was outside P1 through P5.

I read the relevant portions of README Sections 3.1 through 3.10 and the requested verdict-table sections of `codex_scan8_fresh_check.md` and `codex_scan8_infer_check.md`.

I inspected the relevant module documentation in `Core/GaussianMulti.lean`, `Core/GaussianTight.lean`, `Core/GaussianComposition.lean`, `Sampling/TwoLevelMultiStep.lean`, `Sampling/SiloUserNaive.lean` and `Noise/ClassicalGaussianRange.lean`.

I checked the earlier projection discussion in `reviews/codex_scan4_optim_check.md` and the corresponding scan 3 and scan 4 research-note passages.

I did not read every Lean proof or every module docstring in the repository. I did not run `lake build`.

### 8.2. Independent computations

I created and ran four files exclusively in `scratch/night9/codex_s9_peft/`.

| File | Work performed |
|---|---|
| `page.py` | In-memory HTML extraction using BeautifulSoup. |
| `referee.py` | Independent high-precision Gaussian, mixture, Rényi and final-model calculations. |
| `certify.py` | Interval and rational certificates for the main examples. |
| `checks.py` | Generalized Gauss-Laguerre checks, independent likelihood-ratio moments and growing-budget examples. |

The sandbox denied the initial `uv run` cache access. I used an existing cached Python environment with mpmath, NumPy and SciPy. The numerical scripts themselves need only mpmath and the Python standard library.

For the interval Gaussian evaluations, I used

\[
Q(x)=
\frac12-
\frac1{\sqrt{2\pi}}
\sum_{j=0}^\infty
\frac{(-1)^jx^{2j+1}}{2^j j!(2j+1)}.
\]

All certified arguments have absolute value below ten. I retained 320 terms. The remaining series is alternating with decreasing term magnitude, and the first omitted term is below \(10^{-100}\). The script includes an explicit interval for the truncation error.

The general quadrature and optimizer values are numerical. The interval-certified inequalities are identified separately in the report.

No model training, checkpoint extraction or empirical privacy attack was performed.

### 8.3. External material read

| Source | Portions read |
|---|---|
| [2509.08195v1](https://arxiv.org/html/2509.08195v1) | Introduction's privacy-unit description, Definition 3.1 onward, Algorithms 1 and 2, Section 4.1, convergence assumptions, Section 5 settings and privacy claims, Appendix A, Appendix B.1 and B.2, GD update in Appendix C. |
| [Fed-SGM proceedings page](https://papers.neurips.cc/paper_files/paper/2025/hash/bef4c645dd0754c36c55b75af8c57216-Abstract-Conference.html) | Abstract, venue and DOI. |
| [2605.08443v1](https://arxiv.org/html/2605.08443v1) | Local training and privacy definitions, threat model, Algorithms 1 through 3, Section 5 proofs, experimental settings and relevant appendix algorithms. |
| [2507.09990v1](https://arxiv.org/html/2507.09990v1) | Federated loss and adjacency, Algorithm 1, Equations (2), (6), (7), privacy theorem, aggregation theorem, experimental settings, Appendix A.2 proof. |
| [FedASK proceedings page](https://proceedings.neurips.cc/paper_files/paper/2025/hash/a686ddca183f72ee9f3f04896eb11bcb-Abstract-Conference.html) | Abstract, venue and DOI. |
| Three Pith reviews | Dated verdicts, relevant objections, proposed diagnostics and machine-review disclosures. |
| [2111.09278v3](https://arxiv.org/html/2111.09278v3) | Assumption 1, Theorem 4.1, its proof outline and relevant sampled-Gaussian proof passages. |
| [2407.19286v2](https://arxiv.org/html/2407.19286v2) | Definitions and discussion surrounding sum domination, Theorems 4.6 and 4.7 and their proofs. |
| [2505.24603v2](https://arxiv.org/html/2505.24603v2) | Gaussian sketch mechanism, Lemma 1 discussion and Lemma 2 covariance-divergence formula. |
| [2601.21719v1](https://arxiv.org/html/2601.21719v1) | Abstract, Theorem 5 and relevant conditional-projection discussion. |
| [2306.01751v2](https://arxiv.org/html/2306.01751v2) | Projection mechanism and relevant Gaussian sensitivity and chi-square passages. |
| Citing papers identified in Sections 2, 3 and 6 | Relevant keyword and citation-context passages. |
| [1204.2606](https://arxiv.org/abs/1204.2606), [1607.00133](https://arxiv.org/abs/1607.00133), [1702.07476](https://arxiv.org/abs/1702.07476), [1805.06530](https://arxiv.org/abs/1805.06530), [1905.02383](https://arxiv.org/abs/1905.02383), [2205.01556](https://arxiv.org/abs/2205.01556) | Abstracts and version metadata. The Gaussian and composition calculations used here were independently derived or checked against the existing local results. |

I verified the three primary arXiv submission histories both through web access and through direct in-memory HTML retrieval.

### 8.4. Searches and material not read

I searched titles, arXiv identifiers and subject-specific phrases for corrections, counterexamples, reviews, citation contexts and privacy-accounting objections.

The OpenAlex API returned three citing works for Fed-SGM, one for FedPower and twelve for FedASK. The proceedings identifiers for the two NeurIPS papers resolved to the same OpenAlex works as their corresponding arXiv identifiers.

I checked the relevant accessible arXiv citation passages. I did not read the full text of each citing work. The non-arXiv chapters, surveys and other publisher records in the citation lists received bibliographic screening only.

GitHub issue searches by exact arXiv identifier returned zero issues for 2509.08195, two for 2605.08443 and zero for 2507.09990. The two FedPower issues, both dated 3 June 2026, present extensions involving heterogeneous ranks and gauge-invariant aggregation. I read their relevant descriptions. I found no report there of the identified theorem failures.

For Zenodo, I searched the requested interval from 25 October through 24 December 2026. Exact paper-identifier and title searches yielded no direct correction. I examined the thirteen returned titles from the combined privacy and projection, sketch, LoRA or aggregation title query. I also screened a narrower federated aggregation result page. Several broader API queries returned malformed or oversized responses. I did not complete a full-text inspection of all matching records.

The related multiple-local-step record dated 25 November is discussed in Section 6.10.

Semantic Scholar returned HTTP 429 for the three direct citation requests. Those citation lists were not read.

The following sources were **not read**.

* The NeurIPS 2025 camera-ready PDFs and supplemental PDFs.
* OpenReview full texts, discussion threads and reviews.
* eprint.iacr.org.
* Project Euclid.
* Private correspondence or unpublished corrections.
* The complete implementation repositories and experimental checkpoints.
* Every publication version of the related earlier aggregation papers.

No PDF or downloaded research document was saved to disk. HTML was processed in memory. No project file outside the permitted scratch directory was changed. No Lean build was run.

The prior-art verdicts describe the accessible sources and searches above. The absence of a located counterexample does not establish priority.