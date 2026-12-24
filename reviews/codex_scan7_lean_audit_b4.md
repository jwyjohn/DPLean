# codex review (lean audit b4: two-level sampling and vector discrete Gaussian), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the document and of the Lean files at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| S1, hospital experiment | OK | The count laws, Gaussian mixtures and two divergence directions are correct. |
| S1, unique crossing | OK | Lean proves exactly one crossing on \(\varepsilon\ge0\). |
| S1, general crossing lemma | PROBLEM | The prose omits hypotheses and the restriction on the crossing level. |
| S1, TV, Rényi and KL | PROBLEM | The proofs are correct. The prose omits the direction of Rényi and KL and the positive target condition for noise calibration. |
| S1, numerical examples | OK | All four crossing values reproduce. |
| S2, upper bound and supremum | OK | The upper bound needs clipping only for the target. The supremum uses clipping for every gradient. |
| S2, strict comparison and TV | OK | The Lean statements include the necessary conditions. Some are missing from the introductory table. |
| S2, numerical examples | PROBLEM | The factors 6 and 23 are correct. The example with ten other patients gives \(0.04112\), not \(0.1446\). |
| S3, arXiv 2205.01556v1 | OK | **CONFIRMED AS PRINTED FAILS.** The Lean integral equals the printed bound at the stated parameters. |
| S3, arXiv 2205.01556v2 | OK | No v2 exists in the arXiv submission history. |
| S3, numerical certificate | OK | The printed value is \(0.000161007202\). The counterexample event gives \(0.000947924103\). |
| S3, explanatory prose | PROBLEM | The explanation of the optimal gradient magnitude is too strong. The replacement bound is \(0.00184719307\). |
| S4, arXiv 2509.25906v1 | PROBLEM | **DEPENDS ON A READING.** Example A refutes the natural participating-client aggregation reading of the printed formula. The formula has inconsistent indices. |
| S4, arXiv 2509.25906v2 | OK | **CONFIRMED AS PRINTED FAILS.** Both examples refute Theorem 2 under its stated definition of \(\delta'\). |
| S4, `csbBadCount` | PROBLEM | Lean uses \(>\). The printed theorem uses \(\ge\). Both examples give the correct probability despite this difference. |
| S4, observation model | PROBLEM | The paper gives the server additional information. The counterexamples use only the released public model. |
| S4, numerical certificates | OK | Both sets of numerical inequalities reproduce. |
| G8, four main statements | OK | The quantifiers, strict inequalities, theta sums and dimension-independent bound are correct. |
| G8, explanatory prose | PROBLEM | The scalar strict inequality has exceptions. The parity correction belongs inside the square root. |
| G9, five main statements | OK | The least parameter is taken over the correct closed integer ball in every positive dimension. |
| G9, numerical examples | OK | The percentage reductions are \(0.0787444\%\) and \(0.0073315\%\). |
| G9, explanatory prose | PROBLEM | The text overstates the exactness for individual queries and the absence of results at smaller noise levels. |
| Section 0 | PROBLEM | The five counterexample claims need separate qualifications. S4 requires a version-specific description. |
| Section 6 | PROBLEM | The novelty classifications largely agree with the reference reports. G8 needs a distinction between the weak and strict parity bounds. |
| Lean verification | OK | All six modules imported successfully. The 33 principal declarations checked use only the three standard axioms. |

## 1. S3. Theorem 4.1 of arXiv 2205.01556

**CONFIRMED AS PRINTED FAILS.**

I checked the [original paper](https://arxiv.org/pdf/2205.01556), including Definition 2.1, Sections 3, 4 and 5, Algorithm 1, Theorem 4.1, Appendix A.1 and Appendix A.3.

The [submission history](https://arxiv.org/abs/2205.01556) contains only v1, dated 3 May 2022.

### 1.1. Sampling and neighbouring datasets

File `DPLean/Sampling/ClientFirstBound.lean`, lines 8 to 23 and 73 to 85.

| Choice | Verdict | Paper |
|---|---|---|
| Add or remove one record | MATCHES THE PAPER | Definition 2.1, page 5 |
| One additional record at one client | MATCHES THE PAPER | Section 3 and Appendix A.1 |
| Independent client participation with probability \(h=p\) | MATCHES THE PAPER | Section 4.1 and Algorithm 1 |
| Independent record sampling with probability \(u=q\) | MATCHES THE PAPER | Section 4.1 and Algorithm 1 |
| Per-record Euclidean clipping | MATCHES THE PAPER | Section 4.1 |
| Sum of sampled gradients | MATCHES THE PAPER | Equation (4) |
| Central Gaussian noise with standard deviation \(\sigma\) | MATCHES THE PAPER | Equation (4) |
| Omission of deterministic normalization | MATCHES THE PAPER | Equivalent experiment under invertible scaling |
| One training iteration | MATCHES THE PAPER | Theorem 4.1 |
| Scalar linear losses | MATCHES THE PAPER | The general loss formulation in Section 3 permits them |
| All other clients contributing zero gradients | MATCHES THE PAPER | Permitted by the clipping condition |

The paper uses \(d\) for the number of records without the additional record. It permits one client to have \(d+1\) records.

The parameter correspondence is important.

\[
K=30,\qquad d=29,\qquad n_{\mathrm{Lean}}=29.
\]

Passing `30` as the first argument of `clientFirstPaperDelta` would represent 31 records including the target. The actual Lean statements correctly use `29`.

The paper divides the noisy sum by \(pN_tqd\). Choose a fixed positive available-client count \(N_t\). This divisor is identical on the two neighbouring inputs.

The normalization and a fixed nonzero learning rate preserve the distinguishing event under an invertible affine transformation.

### 1.2. The two output laws

File `ClientFirstBound.lean`, lines 77 to 85.

Write

\[
w_j=\binom{29}{j}q^j(1-q)^{29-j},
\qquad
G_m=N(m,\sigma^2).
\]

Lean defines

\[
P_c=(1-p)G_0+
p\sum_{j=0}^{29}w_j
\bigl((1-q)G_{cj}+qG_{cj+1}\bigr)
\]

and

\[
Q_c=(1-p)G_0+
p\sum_{j=0}^{29}w_jG_{cj}.
\]

These are precisely the specializations of Equations (14) and (15) in Appendix A.1.

The correspondence is

\[
\xi_0=G_0,\qquad
\xi_1=\sum_jw_jG_{cj},\qquad
\xi_2=\sum_jw_jG_{cj+1}.
\]

`clientFirstWith` is the law with the additional record. `clientFirstWithout` is the law without it.

The comparison has the correct orientation.

### 1.3. The printed right-hand side

File `ClientFirstBound.lean`, lines 177 to 187.

Let

\[
t=e^\varepsilon,\qquad
\alpha'=e^{\varepsilon'}
=1+\frac{t-1}{pq}.
\]

Equation (5) then gives exactly the requested \(\varepsilon\).

At \(p=q=0.1\) and \(\varepsilon=0.1\),

\[
\varepsilon'=2.443832176137569.
\]

The coefficients in the paper are

\[
\bar c_1=
(1-e^{\varepsilon-\varepsilon'})
\frac{1-p}{1-pq},
\]

\[
\bar c_2=
(1-e^{\varepsilon-\varepsilon'})
\frac{p(1-q)}{1-pq}
+e^{\varepsilon-\varepsilon'}.
\]

Their products satisfy

\[
pq\alpha'\bar c_1=(1-p)(t-1),
\]

\[
pq\alpha'\bar c_2=p(t-1+q).
\]

Numerically,

\[
\alpha'\bar c_1=9.465382626808294,
\qquad
\alpha'\bar c_2=2.051709180756477.
\]

Substitution into Equation (28) gives

\[
\begin{aligned}
g(x)={}&
0.01\sum_jw_j\phi(x-j-1)\\
&-0.1(t-0.9)\sum_jw_j\phi(x-j)\\
&-0.9(t-1)\phi(x).
\end{aligned}
\]

This is exactly `clientFirstGap`.

`clientFirstPaperDelta` integrates \(\max(g(x),0)\).

Equation (7) specifies the zero of the corresponding density difference. Equation (6) integrates its positive tail.

For these parameters, collecting equal Gaussian centers gives coefficients with one sign change. Dividing by the positive standard normal density gives a polynomial in \(e^x\) with one positive root. Thus the positive-part integral is exactly the expression in Equation (6).

I also checked the algebraic substitution in scratch Lean. The check covers Equation (5), both coefficient identities and the pointwise equality with Equation (28).

The project theorem `hockeyStick_clientFirst_one`, lines 242 to 244, establishes the equality with the actual aligned experiment.

### 1.4. Hypotheses

No hypothesis excludes the example.

Theorem 4.1 requires \(\varepsilon'>0\). The chosen value satisfies this condition.

There is no additional lower bound on \(\sigma\), upper bound on \(\varepsilon\), minimum dataset size, minimum participation probability or minimum number of iterations.

The paper itself uses \(C=\sigma=1\) and \(p=q=0.1\) in Section 5.2.

The gradients \(1\) and \(3/8\) satisfy the clipping condition.

### 1.5. Equation (27)

The problem occurs between Equations (23) and (27).

The proof obtains bounds on the norms of the conditional Gaussian centers. It then substitutes maximal aligned centers into both Gaussian mixtures.

Separate norm bounds do not establish that the resulting divergence dominates the original divergence. The same random subset of other records determines both centers.

The scalar choice \(c=3/8\) directly disproves the asserted upper bound. No angular construction is necessary.

Theorem 5.2 has a valid independent proof by conditioning on the participation indicator and the sampled other records. Appendix A.3 refers back to the problematic derivation. Its conclusion survives independently.

This agrees with `reviews/codex_scan6_sampling_check.md`, lines 764 to 854.

### 1.6. Numerical recomputation

Document `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`, Section 4.4, lines 539 to 551.

| Quantity | Recomputed value | Verdict |
|---|---:|---|
| Equation (7) threshold | 6.343969387332382 | OK |
| Equation (6) value | 0.000161007201739 | OK |
| Rational upper estimate | 0.000278233228010 | OK |
| Certified upper bound | 0.000279 | OK |
| Event gain with \(c=3/8\) | 0.000947924102795 | OK |
| Certified lower bound | 0.00094 | OK |
| \(h\delta_u(0.1)\) | 0.001847193068806 | PROBLEM with rounding |

I evaluated the printed CDF expression directly. I also evaluated the Gaussian mixture tail formula. Their difference was below \(10^{-15}\).

The rational upper estimate comes from the exact sum

\[
\sum_{j=0}^{30}
[0.01w_{j-1}-0.0205w_j]_+.
\]

The event gain uses the exact Gaussian tails at threshold 3.

The strict separation in lines 608 to 642 is valid.

### 1.7. Replacement sentences

**Document, line 539.**

> Appendix A.1, Equation (27), replaces the conditional Gaussian centers by aligned centers of maximal permitted magnitude. This substitution does not preserve the asserted upper bound.

**Document, lines 543 to 545.**

> The printed expression equals the removal-direction hockey-stick divergence for 29 other gradients equal to one. Choosing each of those gradients equal to \(3/8\) gives a strictly larger removal-direction divergence.

**Document, line 547.**

The theorem compares two gradient choices. It does not establish the optimal magnitude or a universal explanation involving the variance of the sum.

> In this example, reducing the common magnitude of the other gradients from one to \(3/8\) increases the distinguishing gain. The uniform upper bound from S2 is \(h\delta_u(0.1)\approx0.00184719\).

**Document, line 549, and `ClientFirstBound.lean`, lines 56 to 58.**

> Direct conditioning establishes the released-client bound of Theorem 5.2 independently of Equation (27). The present Lean file formalizes the two Gaussian mixtures and their comparison.

**Document, line 551, and `ClientFirstBound.lean`, line 39.**

`Phi_series_alternating` has the hypothesis \(x\ge0\), at lines 374 to 377.

> For \(x\ge0\), even partial sums give lower bounds for \(\Phi(x)\), and odd partial sums give upper bounds. Symmetry gives the corresponding bounds at negative arguments.

## 2. S4. Theorem 2 of arXiv 2509.25906

I checked the [v1 PDF](https://arxiv.org/pdf/2509.25906v1), dated 30 September 2025, and the [v2 PDF](https://arxiv.org/pdf/2509.25906), dated 29 May 2026.

I use the equation numbers printed in the PDFs. The arXiv HTML rendering numbers several equations differently.

### 2.1. Version-specific verdicts

| Version and example | Verdict | Basis |
|---|---|---|
| v1, A | **DEPENDS ON A READING** | The participating-client sum in Equation (13) is read with a consistent summation index. The public noise has the dimension of the public model. Under this reading the guarantee fails. |
| v1, B | **NOT CONFIRMED** | The model omits the v1 correction factor and v1 has no specified empty-round output. Its Hoeffding term at \(\beta=0.75\) is also much larger. |
| v2, A | **CONFIRMED AS PRINTED FAILS** | Equation (13) and Theorem 2 apply directly. The conclusion also fails with the Appendix A Hoeffding substitution. |
| v2, B | **CONFIRMED AS PRINTED FAILS** | Equation (16) defines the actual count probability. That probability is \(10^{-6}\). |
| v2, B with the Appendix A Hoeffding substitution | **NOT CONFIRMED** | The substituted value is approximately \(0.21079845\). The event does not contradict that bound. |

The v1 qualification concerns the printed aggregation notation. It does not concern the admissibility of \(\beta=3\).

### 2.2. The assumptions of Theorems 1 and 2

Both versions use the same effective sampling-rate formula in Equation (9).

For sampling without replacement,

\[
q_i=\frac{Qb}{|\mathcal D_i|}.
\]

For sampling with replacement,

\[
q_i=1-\left(1-\frac1{|\mathcal D_i|}\right)^{Qb}.
\]

Both give \(q_i=1/n_i\) when \(Q=b=1\).

Theorem 1 explicitly assumes \(\varepsilon_\ell\le1\). Theorem 2 assumes the local privacy guarantee and independent participation. It does not repeat the restriction on \(\varepsilon_\ell\).

The examples satisfy both formulations.

| Question | v1 | v2 |
|---|---|---|
| Is \(\beta=3\) permitted? | Yes. Theorem 2 permits every \(\beta>0\). | Yes. Equation (16) requires \(\beta>0\). Values below one are described as typical. |
| Is \(\beta=0.75\) permitted? | Yes | Yes |
| Is \(\varepsilon_\ell=0.5\) permitted? | Yes | Yes |
| Is \(\delta_\ell=10^{-6}\) permitted? | Yes | Yes |
| Is \(N=2\) permitted? | Yes | Yes |
| Is \(p_i=0.001\) permitted? | Yes | Yes |
| Is \(p_i=1\) permitted? | Yes | Yes |
| Is \(q_i=1\) permitted? | Yes | Yes |
| Is one local step permitted? | Yes | Yes |
| Is one communication round permitted? | Yes | Yes |
| Must check-in probabilities be uniform? | No | No |
| Must dataset sizes be equal? | No | No |
| Must an additional server noise be added? | No | No |
| Is the denominator fixed independently of participation? | No | No |

The discussion following Theorem 1 mentions \(q_i<0.5\) as the regime giving useful amplification. This is not a hypothesis of Theorem 2.

The expression containing \(1-q_i\) in Appendix C concerns Theorem 3. It does not impose a restriction on Theorem 2.

The multi-round assumptions of Theorems 3 and 4 also do not restrict the single-round statement.

### 2.3. Every modelling choice

File `DPLean/Sampling/ClientSampleBound.lean`, lines 14 to 111 and 119 to 210.

| Lean choice | v1 | v2 | Paper location and finding |
|---|---|---|---|
| `CsbData`, line 123 | MATCHES THE PAPER | MATCHES THE PAPER | Equation (2), Algorithm 1. One-step linear losses realize the indicated record-dependent public parameters. |
| `CsbClipped`, line 126 | MATCHES THE PAPER | MATCHES THE PAPER | Equation (11). Choose \(\mathcal C=1/2\). |
| `CsbNeighbour`, lines 130 to 131 | MATCHES THE PAPER | MATCHES THE PAPER | Definition 2. Replacement of one sample is a valid reading. V2 Definition 1 also uses neighbouring local datasets. |
| `csbSigma`, line 134 | MATCHES THE PAPER | MATCHES THE PAPER | Lemma 1, Equations (6) and (7), Appendix C, Equation (C.3). Sensitivity one is valid. |
| `csbPartWeight`, lines 137 to 138 | MATCHES THE PAPER | MATCHES THE PAPER | Section III-A, Equation (10), Theorem 2. Independent Bernoulli participation. |
| `csbAverage`, lines 142 to 144 | DIFFERS | MATCHES THE PAPER | V1 Equation (13) includes \(\nu^t\). V2 Equation (13) uses the participating-client average. |
| Empty output equal to zero | CANNOT TELL | MATCHES THE PAPER | V1 leaves the empty denominator undefined. V2 retains the preceding public model. That model can be initialized to zero. |
| `csbRoundLaw`, lines 149 to 154 | DIFFERS | MATCHES THE PAPER | V1 lacks its correction factor in the general Lean definition. For A the factor is one. V2 matches the specified one-step experiment. |
| Independent local Gaussian noises | MATCHES THE PAPER | MATCHES THE PAPER | Equation (12) and Algorithm 1 permit this implementation. V1 has a dimension inconsistency in the displayed covariance. |
| One uniform record per client | MATCHES THE PAPER | MATCHES THE PAPER | Theorem 1, Equation (9), Algorithm 1. |
| Fixed private coordinate | MATCHES THE PAPER | MATCHES THE PAPER | Section III-B permits a public/private split with unchanged private coordinates. |
| Observer sees only the public output | DIFFERS | DIFFERS | Section III-A gives the server additional information. The counterexamples use a projection of that information. |
| `csbFactor`, lines 160 to 161 | MATCHES THE PAPER | MATCHES THE PAPER | Equation (15a), after exponentiating the upper bound. |
| `csbEps`, line 164 | MATCHES THE PAPER | MATCHES THE PAPER | Equation (15a), evaluated at the stated upper endpoint. |
| `csbDelta`, lines 167 to 168 | MATCHES THE PAPER | MATCHES THE PAPER | Equation (15b). |
| `csbHoeffding`, line 171 | MATCHES THE PAPER | DIFFERS | V1 Theorem 2 defines \(\delta'\) this way. V2 Equation (16) gives this as an upper bound. V2 Appendix A.2 uses it as a definition. |
| `csbBadCount`, lines 175 to 176 | DIFFERS | DIFFERS | V1 uses the Hoeffding expression. V2 Equation (16) uses an inclusive threshold. |
| `CsbPrintedGuarantee`, lines 181 to 185 | DIFFERS | MATCHES THE PAPER | Correct specialized assertion for v2 with the appropriate \(\delta'\). For v1 it needs the aggregation qualification. |
| `csbExample`, lines 191 to 192 | MATCHES THE PAPER | MATCHES THE PAPER | A valid pair differing in one record. Theorem 2 imposes no restriction excluding these values. |
| Example A | MATCHES THE PAPER under the stated indexing reading | MATCHES THE PAPER | Equations (9) to (13) and Theorem 2. |
| Example B | DIFFERS | MATCHES THE PAPER | V1 aggregation and count treatment differ. V2 specifies both. |

### 2.4. Neighbouring relation and local privacy

V1 Definition 1 compares individual inputs \(x,x'\in\mathcal D_i\). V1 Definition 2 describes central neighbouring datasets differing in one sample.

V2 Definition 1 explicitly compares local datasets differing in one sample. Definition 2 uses the same sample-level condition centrally.

Neither version explicitly resolves every possible add/remove versus replacement convention. Fixed-size replacement is consistent with the indexed datasets, the fixed sampling rates and the wording of the definitions.

The formal counterexamples establish failure for this replacement relation. They do not establish an add/remove counterexample.

`CsbNeighbour` also allows identical datasets. This additional reflexive case has no effect on the counterexamples. The actual witnesses differ at one record.

`csb_local_dp`, lines 650 to 652, proves a Gaussian comparison for every pair of deterministic updates at distance at most one.

The examples meet this premise. The two possible changed updates are separated by exactly one.

For a randomly selected record, average the pointwise privacy inequalities over the common sampling distribution. This establishes the local guarantee for the sampled mechanism as well.

That last averaging argument is a mathematical consequence of `csb_local_dp`. Its statement in Lean concerns deterministic Gaussian centers.

### 2.5. Clipping, losses and noise

Equation (11) clips the locally updated public submodel. Equation (12) adds Gaussian noise to that clipped vector.

The Lean model is realizable by starting at zero and taking a unit learning rate. For a record with desired update \(a\), use the linear loss

\[
\ell(w,a)=-\langle w_p,a\rangle.
\]

One SGD step produces \(a\) in the public coordinates. The private coordinates remain fixed.

Every allowed update has norm at most \(1/2\). The diameter of this update domain is one.

Equation (C.3) explicitly gives the sensitivity bound \(2\mathcal C\).

The resulting Gaussian standard deviation is

\[
s=\frac{\sqrt{2\log(1.25/10^{-6})}}{0.5}
=\sqrt{8\log(1250000)}
=10.597605053700947.
\]

The calibration matches `csbSigma_eq`, line 621.

The v1 display in Equation (12) uses \(I_d\) for a public vector of dimension \(d_p\). V2 uses \(I_{d_p}\). The public-coordinate interpretation of v1 resolves this dimensional discrepancy.

Neither algorithm includes an additional server-side Gaussian perturbation. Neither prescribes division by a fixed expected number of clients.

### 2.6. Aggregation and observation

**V1.** Section III-B.3, Equation (13), gives the denominator

\[
\nu^t|\mathcal X^t|,
\qquad
\nu^t=1-\prod_i(1-p_i^t).
\]

The displayed sum uses \(k\in\mathcal X^t\), while the summand carries index \(i\). The surrounding text describes aggregating the received public submodels.

The mathematically coherent reading is

\[
\frac{1}{\nu^t|\mathcal X^t|}
\sum_{i\in\mathcal X^t}\widetilde w_{i,p}^t.
\]

For Example A, \(p_2=1\). Hence \(\nu^t=1\). The round is always nonempty. The resulting distribution agrees with `csbRoundLaw`.

This establishes the counterexample under the participating-client sum reading. The literal printed expression with an unmatched index does not define a unique function.

**V2.** Section III-B.3, Equation (13), explicitly prescribes the average over participating clients. An empty round retains the preceding public model.

The Lean definition agrees when the preceding public model is zero.

For \(k\ge1\) participating clients, the average of the independent noises has covariance

\[
\frac{s^2}{k}I.
\]

This is exactly `csb_noise_average`, lines 229 to 232.

**Observation.** V1 Section III-A gives conflicting descriptions of whether the server knows the realized participating set. V2 Section III-A explicitly gives the server both the aggregate and the message count.

Theorem 2 concerns the aggregated public model. Both counterexample events depend only on this model.

Giving an observer additional information cannot repair an existing violation on the observed model.

### 2.7. The printed privacy parameters

Both PDFs use Equation (15a) and Equation (15b).

Define

\[
M=
1+\frac{\max_i p_i(\exp(2q_i\varepsilon_\ell)-1)}
{1-\delta'}.
\]

The paper states

\[
\varepsilon_c\le\log M,
\]

and

\[
\delta_c=
\delta'+
\frac{\max_i p_iq_i\delta_\ell}{1-\delta'}.
\]

For the valid parameters, moving the maximum outside the logarithm is legitimate. The logarithm is increasing and the denominator is positive.

`csbFactor`, `csbEps` and `csbDelta` therefore have the right mathematical values.

There is a wording distinction. The paper gives an upper bound on \(\varepsilon_c\). Lean evaluates the guarantee at that upper endpoint.

Failure at the endpoint disproves the existence of any smaller admissible \(\varepsilon_c\) with the same \(\delta_c\).

### 2.8. The actual count-event discrepancy

File `ClientSampleBound.lean`, lines 88 to 91 and 173 to 176.

The [v2 Theorem 2](https://arxiv.org/pdf/2509.25906), Equation (16), defines

\[
\delta'=
\Pr\left(
\left||\mathcal X^t|-\sum_i p_i^t\right|
\ge\beta N
\right).
\]

`csbBadCount` uses

\[
\Pr\left(
\left||\mathcal X^t|-\sum_i p_i^t\right|
>\beta N
\right).
\]

These functions differ in general.

For example, take two clients, \(p_1=p_2=1/2\) and \(\beta=1/2\). The printed probability is \(1/2\). The Lean probability is zero.

I verified this distinction in scratch Lean. I also proved equality of the printed probabilities and the Lean values at both counterexample parameter sets.

For A, the mean count is \(1.001\) and the threshold is 6. The bad event is impossible.

For B, the mean count is \(0.002\) and the threshold is 1.5. Exactly two participants satisfy the bad-count condition.

Neither example has a boundary tie.

The reference to Equation (18) is incorrect in the PDF. The relevant equation is (16). Equation (18) concerns the claimed small-rate scaling.

### 2.9. The inconsistency inside v2

Theorem 2 defines \(\delta'\) as the actual probability in Equation (16). It then bounds that probability using Hoeffding's inequality.

Appendix A, Equation (A.2), assigns the same symbol to the Hoeffding upper bound.

These definitions yield different numerical guarantees.

Example A works under both definitions.

Example B at \(\beta=0.75\) refutes the actual-probability formulation in Theorem 2. Its event does not refute the Hoeffding version at that parameter.

This distinction is missing from the document and the module introduction.

### 2.10. The published proof

File `ClientSampleBound.lean`, lines 64 to 72.

The description of the main proof gap agrees with both versions.

Equation (A.1) introduces a comparison with a client absent.

Equation (B.4) applies local sample-level privacy to a comparison involving participation and absence of an entire client.

Local sample-level privacy does not imply that comparison. The aggregate denominator and the noise distribution can change.

Equation (B.2) also drops conditioning on the absence of client \(i\). The probability of a participating set generally changes under this conditioning. Conditioning on a count event can additionally create dependence.

The reference report correctly identifies these issues at `reviews/codex_scan6_sampling_check.md`, lines 1144 to 1158.

### 2.11. Numerical recomputation of Example A

File `ClientSampleBound.lean`, lines 884 to 895 and 963 to 1118.

\[
p=(0.001,1),\qquad
n=(1,1000),\qquad
q=(1,0.001).
\]

There are 1025 public coordinates.

The event requires the first coordinate to be positive and the sum of squares of the other 1024 coordinates to be below \(768s^2\).

| Quantity | Recomputed value |
|---|---:|
| V1 \(\delta'=2e^{-36}\) | \(4.63904566049\cdot10^{-16}\) |
| V2 actual \(\delta'\) | 0 |
| \(M\), both versions to displayed precision | 1.001718281828459 |
| Upper endpoint of \(\varepsilon_c\) | 0.001716807271133 |
| V1 \(\delta_c\) | \(1.00000046390\cdot10^{-9}\) |
| V2 \(\delta_c\) | \(1.00000000000\cdot10^{-9}\) |
| Energy-event probability when client 1 is absent | \(2.88236333248\cdot10^{-10}\) |
| Complement probability when client 1 participates | \(3.32357394387\cdot10^{-23}\) |
| \(P\) | 0.000513307040701 |
| \(Q\) | 0.000486693247247 |
| \(P-MQ\) | \(2.57775172905\cdot10^{-5}\) |

The two Chernoff estimates used in the proof are approximately \(4.17889\cdot10^{-9}\) and \(9.53536\cdot10^{-22}\). Both support the stated bounds.

Every numerical inequality in document line 560 is correct.

`csb_v1v2_values` at lines 1003 to 1005 assumes \(\delta'\le5\cdot10^{-16}\).

`csb_v1v2_gain` and `csb_v1v2_fails` permit the larger interval \([0,10^{-6}]\).

The two ranges serve different purposes. The stronger numerical upper bound on \(\delta_c\) does not extend to the entire larger interval.

### 2.12. Numerical recomputation of Example B

File `ClientSampleBound.lean`, lines 759 to 869.

\[
p=(0.001,0.001),\qquad
n=(4,4),\qquad
q=(0.25,0.25).
\]

| Quantity | Recomputed value |
|---|---:|
| V2 actual \(\delta'\) | \(10^{-6}\) |
| \(M\) | 1.000284025700714 |
| Upper endpoint of \(\varepsilon_c\) | 0.000283985373050 |
| \(\delta_c\) | \(1.00025000025\cdot10^{-6}\) |
| \(P\) | 0.001004202448909 |
| \(Q\) | 0.000994797551091 |
| \(P-MQ\) | \(9.12234974643\cdot10^{-6}\) |
| Hoeffding substitution for \(\delta'\) | 0.210798449123729 |
| Gain with that substitution | \(9.04688054257\cdot10^{-6}\) |

Every numerical inequality in document line 559 is correct for the printed Theorem 2 definition.

The positive-coordinate event excludes empty rounds exactly. It requires no observation of the participating set or its cardinality.

### 2.13. Replacement sentences for the Lean module

**`ClientSampleBound.lean`, lines 7 to 8 and 39 to 48.**

> Example A violates the v2 guarantee and the v1 guarantee under the participating-client sum interpretation of Equation (13). Example B violates the v2 guarantee with the actual count probability in Equation (16).

**Lines 18 to 21.**

> The examples use replacement of one record at fixed client dataset sizes. This is the sample-level interpretation of Definition 2 in both versions and Definition 1 in v2.

**Lines 23 to 28 and 158 to 166.**

> Let \(M\) denote the exponential of the upper endpoint for \(\varepsilon_c\) in Equation (15a). The examples test the guarantee at \(\varepsilon_c=\log M\) and the value of \(\delta_c\) in Equation (15b).

**Lines 36 to 37 and 105.**

> `csb_local_dp` proves the local guarantee for all pairs of deterministic updates at distance at most one. Averaging these inequalities over the common record-sampling law gives the local guarantee for the examples.

**Lines 52 to 56.**

> The participant count changes the covariance of the released average. In Example A, the noise-only coordinates allow accurate statistical inference about participation. In Example B, the positive-coordinate event excludes empty rounds.

**Lines 58 to 62.**

The absent-client term is positive. It does not cancel exactly.

> In Example A, the event has a very small probability when client 1 is absent. Its probability is therefore dominated by the contribution from rounds in which client 1 participates.

**Lines 76 to 80.**

> V2 averages the participating public submodels and retains the previous model in an empty round. V1 Equation (13) includes a factor \(1/\nu^t\) and has inconsistent summation indices. Example A uses the participating-client sum reading, has \(\nu^t=1\), and has no empty rounds.

**Lines 81 to 83.**

> Each client adds Gaussian noise to its clipped public submodel. The domain of clipped updates has diameter one. Equations (6) and (7) therefore give the noise scale used here.

**Lines 87 to 91 and 173 to 176.**

> The events use only the released public coordinates. V2 also gives the server the participant count. V2 Equation (16) defines the bad-count event using an inclusive threshold. The strict threshold implemented here gives the same probabilities for A and B.

**Lines 92 to 93.**

> The two maxima are the upper endpoint in Equation (15a) and the value in Equation (15b) of both PDFs.

**Lines 101 to 104.**

> V1 permits every positive \(\beta\). V2 also permits every positive \(\beta\) and describes values below one as typical. Example A uses \(\beta=3\). Example B uses \(\beta=0.75\) and the actual count probability from v2 Equation (16).

**Lines 1106 to 1108.**

> Example A violates the v1 bound under the participating-client aggregation reading of Equation (13), with \(\nu^t=1\).

### 2.14. Replacement sentences for Section 4.5

**Document, lines 553 to 557.**

> Theorem 2 of arXiv 2509.25906v2 gives a single-round central sample-level guarantee for the released public submodel. The examples use one local SGD step, batch size one, clipping threshold \(1/2\), and replacement of one sample.

**Lines 559 to 560.**

> Example B uses \(\beta=0.75\) and the actual count probability \(10^{-6}\). Example A uses \(\beta=3\) and has count probability zero in v2. Both examples violate the stated central guarantee.

**Line 562.**

> Averaging over the participating clients changes the noise covariance with their number. Example A exploits this covariance change. Example B exploits the unchanged model in empty rounds. Both events use only the released public model.

**Lines 566 to 568.**

> Theorem 2 in both versions permits \(\beta=3\). In v1, Example A uses the participating-client sum interpretation of Equation (13), for which the correction factor is one. In v2, Equation (16) defines \(\delta'\) as an actual probability, while Appendix A.2 uses its Hoeffding upper bound. Example A violates both formulations. Example B at \(\beta=0.75\) violates the actual-probability formulation.

**Line 570.**

> The examples satisfy the condition \(\varepsilon_\ell\le1\) in Theorem 1. Theorem 2 imposes no additional minimum client count, minimum sampling rate or minimum local-step count that excludes them.

## 3. S1. Hospital-level privacy

### 3.1. Definitions and directions

File `DPLean/Sampling/TwoLevelHospital.lean`.

| Declaration | Lines | Finding |
|---|---:|---|
| `hospitalCall` | 113 to 115 | Correct positive-part integral. |
| `hospitalWeight` | 553 to 557 | Correct zero-inflated binomial law. |
| `hospitalWeight_mean_eq` | 571 onward | Correct equality of expected counts. |
| `hospitalWeight_sign` | 688 to 691 | Correct sign pattern, allowing a zero in the middle region. |
| `hospitalOutput` | 980 to 983 | Correct Gaussian location mixture. |
| `hospitalCurve` | 1159 to 1162 | Correct maximum of the two directed divergences. |

The underlying convention is defined in `DPLean/OneDirection/RandomShift.lean`, lines 20 to 27.

\[
H_\varepsilon(P\Vert Q)
=\sup_A[P(A)-e^\varepsilon Q(A)]_+.
\]

Let \(P\) denote the output with the hospital and \(Q\) the output without it.

Removal is \(H_\varepsilon(P\Vert Q)\).

Addition is \(H_\varepsilon(Q\Vert P)\).

The names and directions in the module are correct.

The equality of the expected counts is an equality between

\[
W=BJ,\quad J\sim\operatorname{Bin}(K,u),
\qquad
F\sim\operatorname{Bin}(K,hu).
\]

The module defines their laws directly. The construction from independent sampling indicators lies outside the file.

The domination argument for arbitrary gradients is supplied by the reference report, lines 46 to 82. The module correctly acknowledges this limitation at lines 71 to 74.

### 3.2. Unique crossing

`hospital_unique_crossing`, lines 1064 to 1077, proves the following full removal-direction statement.

Let

\[
f_0=(1-hu)^K.
\]

There exists \(\varepsilon_*>0\) such that

\[
\begin{aligned}
e^\varepsilon\le f_0
&\Longrightarrow \delta_W=\delta_F,\\
f_0<e^\varepsilon,\quad\varepsilon<\varepsilon_*
&\Longrightarrow \delta_W<\delta_F,\\
\varepsilon=\varepsilon_*
&\Longrightarrow \delta_W=\delta_F,\\
\varepsilon>\varepsilon_*
&\Longrightarrow \delta_W>\delta_F.
\end{aligned}
\]

Since \(0<f_0<1\), the initial equality region is entirely at negative \(\varepsilon\).

`hospital_existsUnique_crossing`, lines 1096 to 1099, explicitly uses `∃!` over \(\varepsilon\ge0\).

`hospital_add_direction`, lines 1109 to 1116, proves that addition is strictly better for two-level sampling until

\[
e^{-\varepsilon}\le f_0.
\]

Thereafter the two addition-direction divergences agree.

`hospitalOutput_add_le_remove`, lines 1139 to 1142, proves that removal dominates addition for nonnegative \(\varepsilon\).

`hospitalCurve_unique_crossing`, lines 1166 to 1170, therefore gives the claimed unique crossing of the two-sided curves on \(\varepsilon\ge0\).

The negative-\(\varepsilon\) equality interval belongs to the removal statement. The two-sided theorem covers nonnegative \(\varepsilon\).

### 3.3. General mixture lemma

`mixGauss_unique_crossing`, lines 531 to 542.

The hypotheses include the following.

* Finite probability weights on common scalar shifts.
* One zero shift.
* Strictly positive remaining shifts.
* A unique largest shift.
* Strictly larger \(p\)-weight at zero and at the largest shift.
* Positive separating parameters \(x,y\).
* The sign condition
  \[
  (p_i-q_i)(v_i-x)(v_i-y)\ge0.
  \]

The statement gives one crossing strictly above \(q_0\) in the multiplier \(t=e^\varepsilon\).

It does not guarantee that this crossing has positive \(\varepsilon\).

For example, take

\[
v=(0,1,2),\qquad
p=(0.01,0,0.99),\qquad
q=(0,1,0).
\]

The sign condition holds. At \(\varepsilon=0\), the first mixture already has larger TV. Its unique crossing occurs at negative \(\varepsilon\).

The hospital-specific strict TV theorem supplies the additional positivity argument.

### 3.4. TV and noise calibration

`hospital_tv_lt`, lines 911 to 913, correctly proves strict TV improvement under

\[
K\ge2,\quad 0<h<1,\quad 0<u\le1,\quad \sigma>0.
\]

`hospital_tvNoise_lt_iff`, lines 921 to 924, requires \(\delta>0\).

The underlying definition in `DPLean/Sampling/UserSamplingConjecture.lean`, line 253, is

\[
\inf\{\sigma>0:\operatorname{TV}(\sigma)\le\delta\}.
\]

The exact threshold is

\[
\delta<1-(1-hu)^K.
\]

At equality and above, both infima are zero.

The wording about obtaining an exact prescribed TV can be misleading when the infimum is zero.

### 3.5. Rényi and KL

`hospital_renyi_lt`, lines 1336 to 1341, compares the shifted mixture against the noise.

It proves

\[
D_\alpha(P_F\Vert Q)<D_\alpha(P_W\Vert Q),
\qquad \alpha>1,
\]

and

\[
D_{\mathrm{KL}}(P_F\Vert Q)
<
D_{\mathrm{KL}}(P_W\Vert Q).
\]

The definitions of `mixMoment` and `mixEntropy` are in `DPLean/Sampling/ConvexOrder.lean`, lines 38 to 45.

The removal orientation is unambiguous. The theorem supplies no reversed divergence comparison.

### 3.6. Numerical recomputation

Document, Section 4.2, lines 500 to 505.

I solved the likelihood-ratio threshold equation separately for each mixture. I evaluated the resulting Gaussian tails and located the zero of their difference.

| \(K\) | \(h\) | \(u\) | \(\sigma\) | Recomputed \(\varepsilon_*\) | Printed | Verdict |
|---:|---:|---:|---:|---:|---:|---|
| 10 | 0.1 | 0.1 | 1 | 0.065548877174 | 0.066 | OK |
| 10 | 0.1 | 0.1 | 0.4 | 1.212037205307 | 1.21 | OK |
| 20 | 0.1 | 0.05 | 2 | 0.014721306844 | 0.015 | OK |
| 3 | 0.3 | 0.7 | 0.5 | 1.459954061209 | 1.46 | OK |

The corresponding crossing divergences are approximately \(0.02341627\), \(0.03487428\), \(0.01458840\) and \(0.22362872\).

### 3.7. Replacement sentences

**Document, lines 37, 496 and 510.**

> For \(K\ge2\), \(0<h<1\), \(0<u\le1\) and \(\sigma>0\), the two-sided privacy curves cross exactly once on \(\varepsilon\ge0\). Two-level sampling has strictly larger removal-direction KL divergence and Rényi divergence at every order above one.

**Document, line 485.**

> The dominating pair is attained when the \(K\) protected gradients are equal unit vectors and all other hospitals contribute zero. The domination argument for arbitrary gradients appears in the reference report.

**Document, line 494.**

> The removal curves agree whenever \(e^\varepsilon\le(1-hu)^K\). This interval lies at negative \(\varepsilon\). On \(\varepsilon\ge0\), the removal curves and the two-sided curves have the same unique positive crossing.

**Document, line 495.**

> For a target \(\delta>0\), the infimum of positive noise levels giving TV at most \(\delta\) is strictly smaller under two-level sampling exactly when \(\delta<1-(1-hu)^K\).

**Document, line 511.**

> The weight difference is positive at zero, nonpositive over an intermediate range of positive counts, and strictly positive above that range.

**Document, line 513, and `TwoLevelHospital.lean`, lines 47 to 49.**

> For finite Gaussian mixtures on common nonnegative shifts with a unique zero and a unique largest shift, strict endpoint weight excesses and the stated sign condition give exactly one removal-direction crossing above \(q_0\) in the multiplier \(e^\varepsilon\).

**`TwoLevelHospital.lean`, line 23.**

> The comparison concerns the noisy sum itself. Fixed postprocessing preserves the privacy upper bounds. Strict comparisons can disappear under postprocessing.

**Lines 59 to 63.**

> The difference of the removal curves vanishes for \(t\le f_0\). It is negative above \(f_0\) through the first common likelihood-ratio value, increases strictly between the two common values, and is positive thereafter.

**Lines 71 to 73.**

> The dominating pairs are attained by equal unit gradients for the protected hospital, with zero contributions from the remaining hospitals.

## 4. S2. Patient-level privacy

### 4.1. Definitions and quantifiers

File `DPLean/Sampling/TwoLevelPatient.lean`.

`flatPatientDelta`, lines 125 to 129, is the removal divergence of the scalar pair

\[
(1-q)N(0,\sigma^2)+qN(1,\sigma^2),
\qquad N(0,\sigma^2).
\]

This is the flat worst-case value for a unit-bounded target.

`twoLevelPatientStep`, lines 248 to 252, uses

\[
(1-h)N(0,\sigma^2I)
+h\,\operatorname{sampledStep}(u,\sigma,D,g).
\]

`sampledStep` in `DPLean/OneDirection/SampledStep.lean`, lines 22 to 26, uses an independent Bernoulli mask.

The hospital exists under both neighbouring inputs. Its participation law is unchanged.

`twoLevelPatient_remove_le` and `twoLevelPatient_add_le`, lines 256 to 271, require a norm bound only for the target gradient.

`twoLevelPatientWorst`, lines 276 to 279, takes the supremum over

* every gradient function \(g:\operatorname{Fin}K\to E\),
* a proof that every gradient has norm at most one,
* every possible target patient,
* the maximum of removal and addition.

The space \(E\) is fixed. It is a finite-dimensional real inner product space with the relevant Borel structure.

The exact supremum theorem requires `Nontrivial E`. It holds separately in every positive finite dimension.

The supremum over \(K\) includes \(K=0\). The empty target index contributes zero. This has no effect on the result.

### 4.2. Exact supremum and strict comparison

`twoLevelPatientWorst_le`, lines 282 to 286, gives the upper bound.

`tendsto_smallCoPatients`, lines 700 to 704, gives the scalar limiting construction.

`tendsto_twoLevelPatientWorst` and `iSup_twoLevelPatientWorst`, lines 723 to 743, establish

\[
\lim_{K\to\infty}\delta_{\mathrm{two}}(K)
=
\sup_K\delta_{\mathrm{two}}(K)
=
h\delta_u(\varepsilon).
\]

The result does not assert attainment at a finite \(K\).

The scalar construction uses target gradient one and \(n\) other gradients equal to \(n^{-3/4}\).

For \(u>0\), their conditional sum has mean \(un^{1/4}\) and variance \(u(1-u)n^{-1/2}\).

The proof handles \(u=0\) separately at lines 678 to 681.

`flatPatientDelta_lt_twoLevelPatientWorst`, lines 805 to 808, proves the strict fixed-size comparison for

\[
K\ge2,\quad
0<h<1,\quad
0<u\le1,\quad
\sigma>0,\quad
\varepsilon>0.
\]

`twoLevelPatientWorst_zero`, lines 424 to 427, gives equality for every \(K\ge1\) at zero privacy level.

The statements are nonvacuous and match the main mathematics of A2.

### 4.3. Factors 6 and 23

Document, line 531.

Using

\[
\delta_q(\varepsilon)
=q\left[
\Phi\left(\frac1{2\sigma}-\sigma\log a\right)
-a\Phi\left(-\frac1{2\sigma}-\sigma\log a\right)
\right],
\]

where

\[
a=1+\frac{e^\varepsilon-1}{q},
\]

I obtained the following values.

| Quantity | Recomputed value |
|---|---:|
| \(\varepsilon=\log(1.1)\) | 0.0953101798043 |
| \(\delta_{0.01}(\varepsilon)\) | 0.0000819275893862 |
| \(0.1\delta_{0.1}(\varepsilon)\) | 0.00190610115237 |
| Ratio | 23.2656809098 |

All rounded values on line 531 are correct.

`flatPatientDelta_example`, lines 935 to 937, proves

\[
\delta_{0.01}\le\frac1{4000},
\qquad
0.1\delta_{0.1}\ge\frac1{625}.
\]

These bounds imply a factor of at least \(6.4\) for the supremum.

`eventually_six_mul_flat_lt_twoLevelPatientWorst`, lines 957 to 960, proves a strict factor greater than six for every sufficiently large hospital size.

It gives no explicit threshold on \(K\).

### 4.4. The ten-patient numerical example

Document, line 535.

For \(h=u=\sigma=0.5\), \(\varepsilon=0.1\), ten other patients and identical scalar unit gradients, the two-level laws are

\[
P=\tfrac12G_0+
\tfrac12\sum_{j=0}^{11}
\Pr[\operatorname{Bin}(11,0.5)=j]G_j,
\]

\[
Q=\tfrac12G_0+
\tfrac12\sum_{j=0}^{10}
\Pr[\operatorname{Bin}(10,0.5)=j]G_j,
\]

where \(G_j=N(j,0.25)\).

I integrated both directed positive-part density differences.

| Experiment | Removal | Addition | Maximum |
|---|---:|---:|---:|
| Two-level, specified gradients | 0.04112207324 | 0.03310233090 | 0.04112207324 |
| Flat, same specified gradients | 0.03453922645 | 0.02374275877 | 0.03453922645 |
| Flat worst case | 0.15620900239 | | 0.15620900239 |

The printed \(0.1446\) does not reproduce.

The printed \(0.1562\) is the flat worst-case value. On the particular identical-gradient configuration, the flat divergence is smaller than the two-level divergence.

The distinction matters for the interpretation of the example.

### 4.5. Replacement sentences

**Document, lines 38 and 525 to 529.**

> In each positive finite dimension, the supremum over hospital sizes, targets, both directions and gradients of norm at most one equals \(h\delta_u(\varepsilon)\). The upper bound for a particular experiment needs clipping only for the target. Strict comparison with flat sampling holds for \(K\ge2\), \(0<h<1\), \(0<u\le1\) and \(\varepsilon>0\).

**Document, line 523.**

> The flat worst-case value is \(\delta_{hu}(\varepsilon)\). A fixed collection of other gradients can give a smaller divergence.

**Document, line 528.**

> Take a scalar target gradient equal to one and \(n\) other gradients equal to \(n^{-3/4}\). The removal divergence converges to \(h\delta_u(\varepsilon)\).

**Document, line 531.**

> The certified bounds imply a factor of at least \(6.4\) for the supremum. Lean also proves a factor greater than six for every sufficiently large \(K\). The numerical ratio of the supremum to the flat value is approximately \(23.27\).

**Document, line 535.**

> With \(h=u=\sigma=0.5\), \(\varepsilon=0.1\), ten other patients and all eleven scalar gradients equal to one, the two-level divergence is approximately \(0.04112\). The flat worst-case value is \(0.15621\). Flat sampling on these same gradients gives approximately \(0.03454\).

**`TwoLevelPatient.lean`, lines 23 to 36.**

> Assume \(\sigma>0\), \(\varepsilon\ge0\) and \(h,u\in[0,1]\). The exact worst-case identities hold in every positive finite dimension. The explicit formula involving division by \(q\) assumes \(q>0\). At rate zero the divergence is zero.

**Lines 43 to 46.**

> For \(u>0\), the conditional mean \(un^{1/4}\) tends to infinity and the variance tends to zero. At \(u=0\), both divergences vanish.

**Lines 54 to 55.**

> Division by a fixed positive public normalization constant preserves the divergence. Normalization by a realized or data-dependent batch size requires a separate analysis.

## 5. G8. Strict composition and the parity lower bound

### 5.1. The four statements

File `DPLean/DiscreteGaussian/VectorStrict.lean`.

| Declaration | Lines | Finding |
|---|---:|---|
| `exists_lt_dgMuVec_symIndist` | 766 to 768 | Correct strict improvement when two distinct coordinates are nonzero. |
| `exists_lt_mul_forall_symIndist` | 882 to 884 | One nonnegative parameter strictly below \(\Delta\mu_*\) covers every dimension and every admissible integer shift. |
| `lt_sq_of_indist_dgVecShift` | 1262 to 1264 | Correct strict parity lower bound for every nonzero shift. |
| `norm_mul_lt_of_indist_dgVecShift` | 1329 to 1331 | Correct strict lower bound above the continuous Gaussian value for every nonzero shift. |

The second theorem quantifies over real \(\Delta>1\). It chooses \(\mu\) before quantifying over dimension and shift.

The order of these quantifiers establishes a uniform strict improvement. It is stronger than a separate improvement for each shift.

The lower-bound theorems require only one directed `Indist` hypothesis. This is sufficient for the two-sided GDP claims in the document.

### 5.2. Theta normalization

`dgTheta`, line 525, defines

\[
\vartheta_c
=\sum_{k\in\mathbb Z}
\exp\left(-\frac{(a(k-c))^2}{2}\right).
\]

With \(a=1/\sigma\), this is exactly the expression in Section 5.2.

`dgTheta_half_lt`, line 1193, proves the strict ordering for positive \(a\).

The coefficient 8, the logarithm direction and the count of odd integer coordinates all agree.

For every nonzero \(D\), Lean proves

\[
\mu^2>
\frac{\|D\|_2^2}{\sigma^2}
+8\,\#\operatorname{odd}(D)
\log\frac{\vartheta_0}{\vartheta_{1/2}}.
\]

The strict inequality remains valid when every coordinate is even.

### 5.3. Differences from the reference report

`reviews/codex_scan6_decode_check.md`, lines 1517 to 1576, derives the weak parity lower bound from known identities.

The report separately establishes

\[
\mu(D)>\frac{\|D\|_2}{\sigma}
\]

for nonzero \(D\).

The Lean theorem gives the stronger strict parity inequality itself.

The additional argument appears in `VectorStrict.lean`, lines 1118 onward and 1262 onward. A lattice test remains constant on an interval of slopes. The corresponding Gaussian test changes across that interval. This provides strictness in the affinity comparison.

The document should distinguish these two contributions.

### 5.4. Replacement sentences

**Document, line 584.**

The strict scalar upper inequality fails at \(n=1\). Both strict inequalities fail at \(n=0\).

`DPLean/DiscreteGaussian/Shift.lean`, lines 37 to 44 and 111, supplies the relevant statements.

> Let \(n\) be the absolute integer displacement. Then \(\mu(0)=0\), \(\mu(1)=\mu_*\), and \(n/\sigma<\mu(n)<n\mu_*\) for \(n\ge2\). The lower inequality also holds for \(n=1\).

**Document, lines 41 and 592.**

> Whenever at least two coordinates change, the exact GDP parameter is strictly smaller than the composition bound.

**Document, line 599.**

> For a nonzero shift, the exact parameter exceeds the square root of the continuous squared parameter plus the parity correction. When at least two coordinates change, it is strictly below the composition bound.

**Document, lines 601 and 653, and `VectorStrict.lean`, lines 47 to 52.**

> The nonstrict parity bound follows directly from known translated-theta and affinity identities. The strict inequality for every nonzero shift uses an additional argument about an interval of constant optimal lattice tests. The reference search found no earlier statement of these strict comparisons.

**Document, line 603.**

The reference report gives an exact general supremum formula and a finite-search certificate at lines 946 to 1100.

> The file gives strict upper and lower bounds for general integer shifts. The reference report gives an exact threshold formulation and a finite-search certificate. A general closed form remains open.

**`VectorStrict.lean`, line 28.**

> For a probability law \(Q\) with measurable real log density relative to \(P\), the GDP comparison implies the affinity lower bound \(\exp(-\mu^2/8)\).

**Lines 30 to 35.**

> Reflect the selected coordinate when its shift is negative. For the original lattice pair, likelihood-ratio tests are half-spaces perpendicular to \(D\). The auxiliary Gaussian coupling increases their shifted probabilities, with strict improvement for sufficiently distant conditional thresholds.

**Lines 43 to 45.**

> This file gives bounds for an arbitrary fixed integer shift. `WorstDirection.lean` determines the maximizing directions for integer sensitivity in the stated large-noise ranges.

## 6. G9. Worst direction

### 6.1. Quantification and least parameter

File `DPLean/DiscreteGaussian/WorstDirection.lean`.

`dgWorst_symIndist`, lines 1540 to 1543, gives the upper bound for all dimensions, including dimension zero.

`dgWorst_isLeast`, lines 1547 to 1550, explicitly requires \(0<d\).

Its set is exactly

\[
\left\{
\mu\in\mathbb R:
\mu\ge0,\ 
\forall D\in\mathbb Z^d,\ 
\sum_iD_i^2\le\Delta^2
\Longrightarrow
\operatorname{SymIndist}_\mu(X,X+D)
\right\}.
\]

The comparison uses integer squares and includes every vector inside the closed ball.

The least element is `dgMuShift (1 / σ) Δ`.

The lower witness in `isLeast_of_range`, lines 1462 to 1472, is the vector with first coordinate \(\Delta\) and every other coordinate zero.

The positivity assumption on \(d\) makes this witness available.

The statement is nonvacuous. The ball contains zero and each signed axis witness.

### 6.2. Uniqueness of maximizing directions

`dgWorst_exists_lt`, lines 1553 to 1560, excludes exactly the vectors

\[
D=\pm\Delta e_i.
\]

Every remaining admissible vector has a strictly smaller nonnegative GDP parameter.

The proof handles zero, a smaller single-coordinate shift and shifts with two or more changed coordinates.

No hypothesis accidentally excludes an admissible competing direction.

### 6.3. Noise ranges

The general range is exactly

\[
\Delta\in\mathbb N,\quad
\Delta\ge1,\quad
\sigma\ge\Delta\sqrt{1+\frac{\log\Delta}{9}}.
\]

`dgWorst_isLeast_two`, lines 1575 to 1578, proves the least parameter for \(\Delta=2\) and \(\sigma\ge1\).

`dgWorst_isLeast_three`, lines 1581 to 1584, proves the least parameter for \(\Delta=3\) and \(\sigma\ge3/2\).

The specialized declarations state leastness. The common private lemma `exists_lt`, lines 1413 to 1415, together with `range_two` and `range_three`, lines 1495 to 1534, also supplies the ingredients for strictness in these ranges.

For \(\Delta=1\), every positive noise level is covered by the earlier scalar and vector results.

### 6.4. Proof description

The description of the pairwise reduction in document line 620 omits a necessary factor.

For a shift \(c(A,B)\), write \(n=A^2+B^2\).

The transformed scalar coordinate has a discrete Gaussian weight with noise parameter \(\sqrt n\,\sigma\), multiplied by a translated theta factor that depends on the coordinate.

The factor is generally nonconstant.

`dgWorst_symIndist_pair`, lines 387 to 392, contains an explicit error contribution. The measure identity at line 445 exhibits the theta factor.

`dgWorst_symIndist_pair_of_cond`, lines 1075 to 1080, gives the pairwise coefficient \(7/250=0.028\).

`symIndist_many`, lines 1308 to 1310, gives the combined parameter

\[
\|D\|_2h(1+h^2/28).
\]

The scalar lower bound in `mul_add_cube_lt_dgMuShift`, lines 906 to 907, establishes its strict separation from the axis parameter under the relevant range conditions.

The comparison with the reference report's general sufficient range is correct. The report gives \(2\Delta\sqrt{1+\log\Delta}\) at lines 1630 to 1637. The Lean range is wider.

The two special ranges were already established in the reference report at lines 1865 to 1873.

### 6.5. Percentage recomputation

I calculated the discrete Gaussian distribution directly and applied the scalar quantile formula from `DPLean/DiscreteGaussian/Shift.lean`, line 37.

The percentage uses the former bound as denominator.

\[
100\left(1-\frac{\mu(\Delta)}{\Delta\mu_*}\right).
\]

| \(\Delta\) | \(\sigma\) | \(\Delta\mu_*\) | \(\mu(\Delta)\) | Reduction |
|---:|---:|---:|---:|---:|
| 2 | 1 | 2.091520239032 | 2.089873284515 | 0.07874437386% |
| 3 | 1.5 | 2.038550387439 | 2.038400931074 | 0.00733150215% |

The rounded percentages in document line 618 and module lines 29 to 30 are correct.

### 6.6. Small-noise wording

The statement that the intermediate noise range has no conclusions is too broad.

The reference report, lines 1865 to 1879, gives additional individually certified values. It also proves the eventual small-noise maximizing direction at line 2037.

For \(\Delta=2\) and \(d\ge4\), the report certifies a change of maximizing direction between \(0.27446220\) and \(0.27446221\).

I independently recomputed the central expressions at the bracket endpoints.

| \(\sigma\) | Axis parameter | Four-unit central expression |
|---:|---:|---:|
| 0.27446220 | 9.892385264342 | 9.892385276089 |
| 0.27446221 | 9.892384842485 | 9.892384811588 |

These agree with the reference report, lines 2385 to 2406.

The reference establishes existence of a change. It explicitly leaves uniqueness open.

For noninteger sensitivity, the report also gives asymptotic restrictions on the maximizing norm and greatest common divisor at lines 1582 to 1614.

### 6.7. Replacement sentences

**Document, lines 42 and 609 to 614.**

> For integer \(\Delta\ge1\), positive dimension \(d\), and \(\sigma\ge\Delta\sqrt{1+\log(\Delta)/9}\), the least GDP parameter valid for every integer shift in the closed ball of radius \(\Delta\) is \(\mu(\Delta)\). Exactly the signed coordinate shifts of magnitude \(\Delta\) attain it.

**Document, line 616, and `WorstDirection.lean`, lines 27 to 33.**

> The scalar value \(\mu(\Delta)\) is exact for the full sensitivity ball. A particular query attains it when a signed axis shift of magnitude \(\Delta\) is reachable. The improvement over \(\Delta\mu_*\) is strict for \(\Delta\ge2\).

**Document, line 620.**

> A unimodular change of coordinates reduces each pair to a scalar discrete Gaussian weight with noise parameter \(\sqrt n\,\sigma\), multiplied by a translated theta factor. Poisson summation bounds the variation of this factor. GDP composition then combines the resulting block bounds.

**Document, line 622, and `WorstDirection.lean`, lines 49 to 53.**

> For \(\Delta=2\) and \(d\ge4\), the reference report certifies a change of maximizing direction between \(\sigma=0.27446220\) and \(0.27446221\). The four-unit direction wins at the lower endpoint. The axis wins at the upper endpoint. Uniqueness of the transition remains open.

**Document, line 628.**

> The reference report establishes the eventual small-noise maximizing direction in sufficiently large dimension and certifies several intermediate noise values. A complete classification of intermediate noise levels and a general closed form for arbitrary shifts remain open.

**`WorstDirection.lean`, lines 18 to 21.**

> In every positive dimension, the least common GDP parameter over the full integer sensitivity ball is \(\mu(\Delta)\) in the stated ranges.

**Lines 41 to 47.**

> Under the corresponding noise-range conditions, the pairwise estimate includes the theta approximation error. Composition gives the parameter \(\|D\|_2h(1+h^2/28)\) whenever at least two coordinates change. The scalar lower bound then gives strict improvement over the axis parameter.

## 7. Shared model description and Section 0

### 7.1. The four sampling results use different experiments

Document, lines 477 to 481 and 574 to 576.

The common-model paragraph incorrectly includes S4.

S1 through S3 use a centrally noised sum of sampled gradients.

S4 uses local Gaussian perturbations of clipped public submodels. It averages those noisy public submodels over participating clients. Its effective noise covariance depends on the realized count.

The neighbouring relation also changes. S1 removes a hospital. S2 and S3 remove a patient. S4 uses sample replacement.

**Replacement for lines 477 to 481.**

> S1 through S3 study one centrally noised sum with data-independent sampling rates and hidden sampling indicators. S1 protects a hospital. S2 and S3 protect an individual patient. S4 studies a separate federated protocol with locally noised public submodels, participant-dependent averaging and sample replacement.

**Replacement for lines 574 to 576.**

> S1 establishes a unique crossing for hospital privacy. S2 establishes the exact patient-level supremum. S3 refutes the printed finite-size bound of arXiv 2205.01556. S4 gives two counterexamples to the single-round guarantee in arXiv 2509.25906v2 and one to the natural aggregation reading of v1. The experiments concern one step or one communication round.

### 7.2. The five statements described as failing as printed

Document, lines 46 to 54.

The introductory paragraph treats the five results as having identical evidential status.

The S3 correspondence with the printed theorem is established directly.

S4 has a version-specific aggregation qualification and an internal discrepancy concerning \(\delta'\).

The word “published” is also stronger than the referenced evidence about the checked arXiv versions. The present audit establishes the results for those versions.

The Lean formalizations certify their mathematical definitions. Correspondence with an external paper additionally requires checking the definitions against that paper.

**Replacement for lines 46 to 50.**

> Five results give explicit mathematical counterexamples to inequalities or guarantees under the stated interpretations of their sources. Each result identifies the source version, the parameter values, the neighbouring relation and the release being tested.

**Replacement for lines 51 to 52.**

> S3 refutes Theorem 4.1 of arXiv 2205.01556v1. Its released-client bound in Theorem 5.2 remains valid by direct conditioning. S4 refutes Theorem 2 of arXiv 2509.25906v2 with the actual count probability specified in that theorem. Example A also refutes the v1 participating-client sum reading. The qualifications for L7, P1 and P2 are given in their respective sections.

**Replacement for line 53.**

> The examples are explicit mathematical witnesses to violations of the claimed guarantees. They make no empirical claim about an attack on a trained model.

A counterexample only needs to violate the claimed guarantee. Global optimality of the example is unnecessary and generally unproved.

I did not independently audit L7, P1 or P2 in this review.

## 8. Section 6 and novelty

The reference reports support the following classifications.

| Item | Reference | Finding |
|---|---|---|
| S1, exact TV comparison | Sampling report, lines 3 and 482 to 496 | Partly known. The flat dominating-pair machinery and the earlier monotonicity result are available. |
| S1, unique crossing | Sampling report, lines 4 and 494 to 496 | No matching earlier statement found. |
| S1, Rényi and KL | Sampling report, lines 5 and 405 to 463 | Short consequence of earlier convex-order results with an additional strictness argument. |
| S2, TV equality | Sampling report, lines 6 and 566 to 579 | Follows readily from known results. |
| S2, exact supremum | Sampling report, lines 7 and 748 to 762 | Partly known. The released-client upper bound and qualitative limiting behaviour were already discussed. |
| S2, strict finite-size comparison | Sampling report, lines 643 to 690 and 762 | No complete earlier proof found. |
| S2, released-indicator Rényi bound | Sampling report, lines 8 and 692 to 702 | Known. |
| S2, small-rate factor | Sampling report, lines 9 and 704 to 728 | Follows readily in the released-indicator limiting regime. |
| S3 | Sampling report, lines 10 to 11 and 959 to 963 | No earlier counterexample found. |
| S4 | Sampling report, lines 14 and 1306 to 1308 | No earlier counterexample found in that search. |
| G8, strict composition | Decode report, lines 2053 to 2151 | No matching earlier statement found. |
| G8, parity lower bound | Decode report, lines 1517 to 1576 | The nonstrict bound follows readily from established identities. |
| G9, large-noise axis theorem | Decode report, lines 1578 to 1639 | No matching earlier statement found. The Lean general sufficient range improves the report's explicit range. |

Section 6, lines 649 to 652 and 654, broadly agrees with the reports.

The central novelty qualification for S2 deserves greater prominence. [ArXiv 2205.01556, Sections 5.1 and 5.2](https://arxiv.org/pdf/2205.01556), already gives the revealed-client upper bound and discusses convergence as the local dataset grows.

The exact supremum over admissible gradients, the explicit scalar sequence and the strict finite-size result supply the additional mathematical content.

The small-rate factor \(1/\sqrt h\) concerns the released-indicator bound and the limiting worst-case experiment. A fixed finite hospital need not attain it.

**Replacement for document line 535, final novelty sentence.**

> The released-indicator Rényi bound is known. The factor \(1/\sqrt h\) follows from the small-rate Gaussian limit for the released-indicator experiment and the supremum over hospital sizes.

**Replacement for Section 6, line 650.**

> The released-client upper bound and qualitative convergence are partly known. The reference search found no complete earlier proof of the exact Gaussian supremum over hospital sizes or of the strict fixed-size comparison.

**Replacement for Section 6, line 653.**

> Known affinity and translated-theta identities yield the nonstrict parity bound by a short derivation. The reference search found no earlier statement of the strict composition comparison or the strict parity inequality for every nonzero shift.

The existing qualification at line 634 correctly limits the meaning of the literature-search verdicts. None of the six results warrants an unconditional priority claim from these reports alone.

## 9. Verification performed

I imported all six audited modules with the requested Lean options.

I checked the axiom dependencies of 33 principal declarations. Every declaration reported only `propext`, `Classical.choice` and `Quot.sound`.

I separately verified the following statements in scratch Lean.

* The S3 substitution gives the printed \(\varepsilon\).
* Both S3 mixture coefficients simplify to the implemented coefficients.
* The S3 density expression agrees pointwise with the specialization of Equation (28).
* The inclusive v2 count event gives zero for Example A.
* The inclusive v2 count event gives \(10^{-6}\) for Example B.
* The inclusive and strict count definitions differ for a separate two-client parameter choice.

I recomputed the numerical results independently using Gaussian tail evaluation, numerical root finding, adaptive integration, exact rational arithmetic, chi-square probabilities and high-precision discrete Gaussian sums.

All audit files are under `scratch/night7/codex_b4/`. I made no changes to project source files or documentation. I did not run the full build or save downloaded papers to disk.