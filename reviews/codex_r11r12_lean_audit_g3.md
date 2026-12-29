# codex review (audit of rounds 11 and 12, part g3: theorems U3, U4 of round 11 and M2 of round 12), 29 December 2026

> Note for this repository: this is the original text of the review. The reviewer's own check files (the paths that start with `work/`), the files in `scratch/` and other working files are not in this repository. After the review, an independent instance of another model (Claude Opus 5.6) checked each finding again, and the text of the Lean files and of the documents was corrected; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files and documents at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. This audit had eight parts. The sixth part (theorems I1, I2, I3 of round 12) did not finish, so it has no report.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Severity | Finding |
|---|---|---|---|
| U3. Algorithm and fixed losses | OK | minor | The recurrence, clipping, noise placement and constructed losses agree with the stated reading. |
| U3. Main counterexample | OK | minor | The lower bound \(11/100\) is genuine. The sampling and adjacency interpretation matters. |
| U3. Scope of the printed guarantee | PROBLEM | serious | Several sentences omit the interpretation. The formal loss assumptions also differ slightly from the printed assumptions. |
| U3. Guarantee without clipping | PROBLEM | serious | The document claims a guarantee that the reduction to ordinary SGD does not establish. A one-step counterexample exists. |
| U3. Diagnosis of the printed proof | PROBLEM | serious | The discussion confuses clipping with the retained residual. The claim about eventually satisfying all printed proof conditions is incorrect literally. |
| U3. Asymptotic counterexample | OK | minor | No universal replacement for 32 works under the formal interpretation. |
| U3. Numerical values for the main example | OK | minor | I reproduced the reported rounded values for the comparison mixture. |
| U3. Interpretation of those values | PROBLEM | moderate | The comparison mixture and the actual fixed-loss transcript are different laws. |
| U3. Two-sided example | PROBLEM | serious | The reported \(0.012\) uses the wrong comparison distribution for a hidden participation count. |
| U3. Other numerical variants | PROBLEM | moderate | Several require changes omitted from the description. |
| U3. Poisson sampling | PROBLEM | moderate | A numerical example is possible. The claimed gradient requirement is unsupported as a minimum. |
| U4. Energy inequality | OK | minor | The inequality and its abstract sharpness constructions are sound. |
| U4. Description of sharpness | PROBLEM | minor | Equal released projections and zero released projections are different claims. The release uses an additional observation. |
| U4. Adaptive mixture theorem | OK | minor | The two directional inequalities have the intended quantifiers. The common baseline is essential. |
| U4. Description of the mixture | PROBLEM | moderate | The prose omits nonnegative budgets and several independence and measurability requirements. |
| U4. Error feedback account | OK | minor | The budget and its two simpler forms agree with the Lean statements. |
| U4. Scope of the account | PROBLEM | moderate | Some sentences overstate necessity and the coverage of random batches. |
| U4. Prior work | PROBLEM | moderate | The main mixture inequality follows easily from earlier adaptive Gaussian DP results. |
| M2. State identity and shift bounds | OK | minor | The threshold gives the claimed state identity. The shift bounds use a common released history. |
| M2. Gaussian profile | PROBLEM | moderate | The claimed identification with `deltaGauss` fails at zero distance for negative \(\varepsilon\). |
| M2. Transfer from DP-SGD | OK | minor | The block construction proves a substantive conditional transfer theorem. |
| M2. Description of the transfer | PROBLEM | moderate | Some shorter statements omit essential requirements on the accountant. |
| M2. Storage constructions | OK | minor | Both constructions work. The fill constraints and participation constraints have different roles. |
| M2. Description of the threshold | PROBLEM | moderate | The prose suggests a universal privacy discontinuity and sometimes conflates the two constructions. |
| M2. Noise lower bounds | OK | minor | The constants, direction and parameter restrictions agree with Lean. |
| M2. Numerical comparison | PROBLEM | moderate | Most numbers reproduce. The variance constants and the DP-SGD comparison require more precise descriptions. |
| M2. Positive Poisson claim | PROBLEM | serious | The stated justification depends on an ambiguous and incorrectly transcribed auxiliary lemma. A qualified analytical result is available. |
| M2. Prior work | PROBLEM | moderate | The basic threshold recurrence follows easily from the original paper. The transfer and constructions deserve separate treatment. |
| Documents. Theorem inventories | OK | minor | All 51 listed theorem names occur in the indicated files. The file lengths agree. |
| Documents. Review and verification claims | PROBLEM | minor | The historical review claims and historical build counts cannot be independently established from this material. |

## 1. Files and conventions

I use these references throughout the report.

| Reference | File |
|---|---|
| R | `DPLean/Correlated/ErrorFeedbackRelease.lean` |
| B | `DPLean/Allocation/BudgetMixture.lean` |
| M | `DPLean/Correlated/ErrorFeedbackThreshold.lean` |
| A | `docs/数据处理、误差反馈、模型合并与推测解码.md` |
| D | `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md` |

All replacement sentences below are in English.

I used the supplied compilation and axiom-check facts. I did not run Lean. I inspected the definitions used by the three modules.

I write
\[
H_\varepsilon(P\|Q)=\sup_S\{P(S)-e^\varepsilon Q(S)\}.
\]

The order matters. `DPLean/OneDirection/RandomShift.lean` lines 21–28 defines this divergence and relates it to `Indist` with the arguments reversed. `DPLean/Core/Indist.lean` lines 106–107 and 216–218 confirm that convention.

There is no main `IsGreatest`, `IsLeast`, `IsLUB` or extremal-set `iff` theorem in these three modules. The local equivalence around R240 concerns a proof calculation. The relevant sharpness claims use explicit witnesses or equality of divergences.

## 2. U3 and the published theorem

### 2.1. Comparison with the paper

I read the HTML of [arXiv 2311.14632v2, dated 17 April 2024](https://arxiv.org/html/2311.14632v2), including the definitions, Algorithm 2, Theorems 3.6 and 3.7, the privacy proof and the experimental appendices.

| Feature | Paper | Lean |
|---|---|---|
| Objective | Equation (1), average of fixed sample losses | R301–350, R1169, fixed differentiable losses |
| Gradient clipping | Equation (2) | `DPLean/Core/Sensitivity.lean` around line 78 |
| Error feedback | Algorithm 2, steps 4–7 | R132–161 |
| Noise | Gaussian added after averaging and adding clipped error | R132–161 |
| Initial error | Zero | R132–161 |
| Batch divisor | \(B\) | \(B\) |
| Batch distribution | Random minibatch in the algorithm description. Independent inclusion in Appendix A.3.1 | Independent uniform subsets of exactly \(B\) records |
| Adjacency | Definition 2.1 says one sample differs. Appendix A.3.1 adds one sample | Equal-size replacement, R1299–1303 |
| Observer | The privacy proof considers the sequence of models | R463–487, R583–592 and R630–651 release the full model sequence |
| Loss conditions | Assumptions 3.4 and 3.5 | R1171–1184, with qualifications below |
| Noise formula | Theorem 3.7 | R1010–1025 |
| Additional restrictions | Theorem 3.7 gives no upper bound on \(\varepsilon\) and no particular step-size condition | R1310–1314 requires positive step sizes |

The printed inequality is
\[
 \sigma_1^2\ge
 \frac{32T\left(C_1^2+2\min\{C^2,G'^2\}\right)
 \log(1/\delta)}{N^2\varepsilon^2},
 \qquad G'=\max(0,G+\sigma-C_1).
\]

The paper requires \(0<C_1\le C_2\le C/B\) and \(B/N\le1/5\). It describes the thresholds as independent of \(G,\sigma\).

The reference to Theorem 3.6 for \(G'\) is defective. The definition occurs in Appendix A, including Lemma A.6. The Lean formula uses the appropriate expression.

The reading chosen by U3 is defensible. It is not uniquely determined by the paper. The algorithm description and the proof support different sampling and adjacency interpretations. Appendix A.3.1 explicitly constructs a larger data set and samples each record independently.

The privacy proof's history includes the previous models. This supports the full-transcript interpretation. The paper's theorem does not explicitly distinguish the release of the full transcript from the release of the final model.

**Replacement for R7–16, R90–92, A17, A28, A341, A392 and A441**

> We interpret Algorithm 2 as using independent uniform subsets of exactly \(B\) records, replacement of one record, and release of the complete model sequence. Appendix A.3.1 instead uses independent inclusion and addition of one record. Under our interpretation, at the stated parameters and at equality in the noise condition, the inequality as printed fails for these parameters and this reading.

**Replacement for R50, R98, R1155–1156, R1305–1309, R1320, A365 and the corresponding references in D732**

> Lean disproves `PrintedGuarantee 32`, our one-dimensional formulation of the privacy implication in Theorem 3.7 under fixed-size sampling, replacement adjacency and full-transcript release.

The distinction between the variance inequality and its privacy implication matters. The constructed variance satisfies the inequality exactly. The claimed privacy conclusion fails.

### 2.2. The loss assumptions

R1171–1184 defines `LossBounds`.

Its substantive conditions are
\[
 |\overline g(x)|\le G,\qquad
 \frac1N\sum_i|g_i(x)-\overline g(x)|^2\le\frac{\sigma^2}{N}.
\]

It also requires differentiable losses, a common Lipschitz constant for their derivatives and a common lower bound.

Assumption 3.4 in [the original paper, Section 3.2](https://arxiv.org/html/2311.14632v2#S3) includes unbiasedness. Lean obtains that property from uniform sampling and the definition of the mean. The printed variance assumption concerns a uniformly selected individual gradient. The individual deviation bound follows from the stronger variance condition.

Assumption 3.5 defines \(G\) as a positive supremum. Lean allows a common upper bound for both data sets.

For the U3 witness, the actual suprema are \(2\) and \(2+h/N\). Using the larger value gives a variance that satisfies the printed lower limit for both. The discrepancy does not invalidate the witness.

Let \(r(x)=\min(1,\max(0,x))\). The derivatives in R301–350 are
\[
 g_h(x)=(1+h)r(x+4)+r(x+1).
\]
The ordinary derivative is \(g_0\).

The special data set has individual-gradient variance
\[
 h^2r(x+4)^2\frac{N-1}{N^2}.
\]
Thus \(\sigma=h\) is sufficient. All derivatives lie between zero and \(2+h\).

The additional smoothness and lower-bound requirements are stronger than the privacy theorem requires. The paper's convergence assumptions concern the objective. The Lean structure imposes corresponding conditions on every sample loss.

**Replacement for R10–11, R48–49, R96, R1171–1173, R1242–1244, A347 and A365**

> For a uniform individual record, the gradient is unbiased and its variance is at most \(\sigma^2/N\). The respective suprema of the two mean-gradient norms are \(2\) and \(2+h/N\). We use their common upper bound \(G=2+h/N\) and \(\sigma=h\) in the noise formula. The constructed individual losses also have Lipschitz derivatives and a common lower bound.

**Replacement for R95**

> Theorem 3.7 permits arbitrarily large finite gradient and variance bounds, subject to Assumptions 3.4 and 3.5.

### 2.3. The actual counterexample

R192–288 proves the deterministic storage calculation. R374–382 transfers it to fixed losses on two good paths.

For \(T\ge3\), the first \(T-1\) noiseless update means coincide. The last means differ by
\[
 \min(kh/B,1).
\]
Here \(k\) counts participations in steps \(0,\ldots,T-2\).

The paths need not have equal Gaussian noises. Both paths must satisfy the interval conditions. The paired batches must coincide and have size \(B\).

The model starts at \(1/2\). The step size is 1 at \(T-3\) and \(1/(100T)\) elsewhere. For \(T\ge4\), R394–398 proves that absolute noises at most \(0.3\) through step \(T-2\) suffice.

On the constructed trajectory:

* The initial visible mean is 1.
* The error state then contains 1 plus the stored excess.
* During storage the visible mean is 2.
* During the penultimate step the ordinary contribution to the error state decreases by 1.
* The last visible mean reveals the clipped stored excess.

A348 omits the interval-dependent construction. A345 switches from models to noisy updates without explaining the equivalence.

**Replacement for A345–348 and A363**

> The observer receives \(x^0,\ldots,x^T\). Since the start and all positive step sizes are public, the observer can compute every noisy update as \((x^t-x^{t+1})/\eta^t\). The ordinary loss has derivative \(r(x+4)+r(x+1)\), and the special loss has derivative \((1+h)r(x+4)+r(x+1)\), where \(r(u)=\min(1,\max(0,u))\). We start at \(1/2\) and use step size 1 at \(T-3\) and \(1/(100T)\) elsewhere. On a good path the model is nonnegative through step \(T-3\) and lies in \([-3,-1]\) at the next two steps.

**Replacement for R63–70 and A359**

> During storage the ordinary contribution to the error state stays at 1. Each participation of the special record increases the excess by \(h/B\). In the comparison data set the same record has the ordinary loss.

### 2.4. The privacy event and its direction

R683–686 defines the event using a good path and a final noisy update at least \(1+a\).

R805–811 proves
\[
 H_\varepsilon(P_{\rm special}\|P_{\rm ordinary})
 \ge
 \left[
 q^{T-1}\Pr(Z+\min(Kh/B,1)\ge a)
 -e^\varepsilon\Pr(Z\ge a)
 \right]_+,
\]
where
\[
 q=\Pr(|Z|\le0.3),\quad
 Z\sim N(0,\sigma_1^2),\quad
 K\sim\operatorname{Bin}(T-1,B/N).
\]

This is a lower bound from one event.

R1124–1164 proves the comparison-mixture lower bound, the transcript lower bound and failure of the indicated directed `Indist` relation. One direction suffices to disprove symmetric differential privacy.

I found no contradiction in these hypotheses. `Adjacent` requires an actual index, so \(N=0\) cannot provide a witness. The assumptions on \(B/N\) then ensure \(B\le N\). The constructed data sets genuinely differ at their special record.

**Replacement for R43–47 and A364**

> At equality in the printed noise condition, Lean proves \(H_8(P_{\rm special}\|P_{\rm ordinary})\ge11/100\) for the complete released model sequence. This one direction excludes every differential privacy guarantee with \(\varepsilon=8\) and \(\delta<11/100\).

### 2.5. The claim about ordinary SGD is false

**A56 is a serious publication problem.**

R1537–1543 proves that the error state stays zero when all relevant raw gradients have norm at most \(C_1\).

It gives no privacy guarantee for the printed variance in that case.

There is a direct one-step counterexample to the broader sentence in A56.

Use
\[
 T=1,\ N=42000,\ B=1000,\ C_1=C_2=1,\ C=1000,
 \quad\varepsilon=8,\quad\delta=8\cdot10^{-6}.
\]

Take the common derivative
\[
 b(x)=r(x-1)/N.
\]
In one data set every record has derivative \(b(x)\). In the other, one record has derivative
\[
 b(x)+r(x+1)-r(x).
\]

These are derivatives of fixed losses with lower bounds. All derivatives have norm at most 1. The mean-gradient supremum is \(1/N\) in both data sets. Take \(\sigma=1\).

At \(x^0=0\), the ordinary update mean is zero. The special record contributes \(1/B\) when selected.

The printed standard deviation at equality is approximately
\[
 0.00005767625316.
\]

For the event that the noisy update exceeds \(0.0005\), I computed a divergence lower bound of approximately
\[
 0.02380952381.
\]

This exceeds the claimed \(\delta\). The construction uses no error accumulation.

It also illustrates why the separate parameter issue mentioned in R106–107 deserves an explicit qualification.

**Replacement for A56**

> When all raw gradients have norm at most \(C_1\), the error state remains zero and Algorithm 2 reduces to ordinary clipped SGD. Its privacy requires a valid SGD account for the specified sampling law and parameters. The convergence theorem is outside this result.

**Replacement for R106–107, A396 and A629**

> Even without error feedback, the printed variance expression requires additional justification for the sampling law and parameter range. The reduction to ordinary SGD alone gives no such guarantee.

### 2.6. The asymptotic family

R1339–1349, R1370–1376 and R1471–1485 support the claimed asymptotic result.

For each fixed \(c>0,\varepsilon>0,\delta\in(0,1)\), the family takes
\[
 B=T,\quad N=5T,\quad C_1=C_2=1,\quad C=T,\quad h=1.
\]

The variance is \(O(1/T)\). The participation fraction converges to \(1/5\). A fixed positive threshold below \(1/5\) separates the two laws with probability approaching one.

The constant 19 in R1344 follows from
\[
 1+2(2+1/(5T))^2\le19.
\]

The result concerns equality in the variance formula. The constant \(C\) varies across the family. The sampling fraction stays fixed.

There is no claim about arbitrarily larger noise, a fixed horizon, a fixed value of \(C\) across the family or the Poisson interpretation.

**Replacement for R51–53, R1471–1473, R1483–1484, A28, A366 and A441**

> For every fixed positive replacement \(c\) for 32 and every fixed \(\varepsilon>0,\delta\in(0,1)\), the family \(B=T,N=5T,C=T,C_1=C_2=h=1\), with variance equal to the proposed lower limit, has directed transcript divergence tending to 1 under the same fixed-size replacement interpretation.

### 2.7. The same-state control

R1507–1535 and R1556–1568 support the claimed bounds of \(2C_1/B\) and \(1/B\). They concern a common starting model, common error state and common batch.

An arbitrary pair of runs need not have common states.

**Replacement for R54–55 and A367**

> For the same model, error state and batch, replacing the record changes the noiseless update mean by at most \(2C_1/B\) in general and by at most \(1/B\) in this example.

**Replacement for A40 and A446**

> A small shift from a common state can coexist with a large later shift caused by accumulated residuals. Privacy accounting must cover the complete released process, including the influence of its hidden state.

## 3. U3 and the printed proof

### 3.1. The contraction argument

R73–76 and A371 identify a genuine problem, with an imprecise explanation.

The relevant place is [Appendix A.3.1, step (c) in the proof of Lemma A.6](https://arxiv.org/html/2311.14632v2#A1), leading to equations (21) and (22).

The retained part of a state is
\[
 F(e)=e-\operatorname{clip}(e,C_2).
\]

Take \(C_2=1\), \(e=2\), \(e'=3\). Then
\[
 F(2)=1,\quad F(3)=2,\quad |F(3)-F(2)|=1.
\]

The initial difference also equals 1. Using the clipping factor of the first state would give a retained difference of \(1/2\).

The two clipping factors differ. Applying a single state's clipping factor to the difference of the two states requires justification.

In this example the clipped states themselves are equal. The entire difference survives in the retained residual.

The printed proof actually attempts to sum contributions over multiple steps. Describing it as considering only one participation obscures the location of the problem.

**Replacement for R73–76 and A371**

> In Appendix A.3.1, step (c) uses a common clipping factor when comparing two different error states. The retained map \(F(e)=e-\operatorname{clip}(e,C_2)\) can preserve their entire difference. For example, \(C_2=1\), \(e=2\) and \(e'=3\) give \(|F(e')-F(e)|=1\). The resulting decay estimate in the recursion leading to equations (21) and (22) therefore needs an additional argument.

### 3.2. Lemma A.10 and its source

R78–84, A373 and A443 claim that the asymptotic example eventually satisfies all the additional conditions of the printed proof.

That claim is incorrect under a literal reading.

[Appendix A, Lemma A.10](https://arxiv.org/html/2311.14632v2#A1) prints a condition involving \(\sigma>4C\), the absolute noise symbol in its order inequalities, and
\[
 C_3=1+\frac1{p(\alpha-1)}.
\]

The second upper limit on the Rényi order is
\[
 \frac{\frac12\sigma^2C_3^2-\ln5-2\ln\sigma}
 {C_3+\ln(p\alpha)+1/(2\sigma^2)}.
\]

In the asymptotic family, the actual noise standard deviation tends to zero. At fixed \(p,\alpha>1\), this expression tends to zero.

For \(T=B=2000,N=10000,\varepsilon=2,\delta=10^{-5},h=1,\alpha=2\), I obtained

| Quantity | Value |
|---|---:|
| Printed standard deviation | 0.1287636842 |
| \(8G'/B\) | 0.0080004 |
| First literal order upper limit | 4.14929318 |
| Second literal order upper limit | 0.07912961 |

The second condition fails.

The cited source, [arXiv 1908.10530v1, Theorem 11](https://arxiv.org/html/1908.10530v1), uses the noise multiplier for unit sensitivity. It also uses
\[
 L_\alpha=\ln\left(1+\frac1{p(\alpha-1)}\right).
\]

For a sensitivity \(s\), its normalized noise is \(z=\sigma_1/s\). The required inequalities are
\[
 z\ge4,\qquad
 1<\alpha\le\tfrac12z^2L_\alpha-2\ln z,
\]
\[
 \alpha\le
 \frac{\tfrac12z^2L_\alpha^2-\ln5-2\ln z}
 {L_\alpha+\ln(p\alpha)+1/(2z^2)}.
\]

Taking the two cited sensitivities \(2C_1/B\) and \(2G'/B\) gives noise multipliers that grow like \(\sqrt T\) for the asymptotic family. For fixed \(\alpha>1\), the source's size and order restrictions eventually hold.

For the numerical example above, the smaller multiplier is \(64.37862315\). At order 2, the source's two order limits are approximately 3704.74 and 7586.88.

This calculation does not change the sampling law of the formal counterexample.

**Replacement for R78–84, A373 and A443**

> The printed proof invokes Lemma A.10. Its order conditions and noise notation differ from Theorem 11 of arXiv 1908.10530v1. Using the source theorem's sensitivity-normalized noise and logarithmic factor, the asymptotic family satisfies the numerical size and order restrictions eventually for each fixed order greater than one. This analytical calculation concerns those restrictions alone. The formal counterexample uses fixed-size sampling and replacement adjacency.

The main \(h=10\) example satisfies \(\sigma_1>8C_1/B=0.008\). It fails \(\sigma_1>8G'/B=0.08800190476\). Those two comparisons in the prose are correct.

## 4. U3 numerical audit

I independently computed the binomial probabilities, Gaussian tails, likelihood-ratio crossings and event probabilities.

I used `work/check.py`, `work/extra.py` and `work/poisson.cpp`. All numerical findings in this section are independent calculations unless explicitly identified as Lean results.

### 4.1. Main parameters

R11–16, R57–59, R69–71, R1023–1126 and A341–381.

| Quantity | Recomputed value | Status |
|---|---:|---|
| \(42000\cdot10/1000\) | 420 | Correct |
| \(1/125000\) | 0.000008 | Correct |
| \(\log(125000)\) | 11.7360690163 | Correct |
| Participation probability | \(1/42\) | Lean |
| Expected participations | 9.9761904762 | Correct |
| \(G'\), \(h=10\) | 11.0002380952 | Correct |
| Noise variance | 0.0003395223478 | Within Lean's 0.0003396 bound |
| Standard deviation | 0.0184261322 | Correct |
| Cantelli lower bound for \(K\ge8\) | 0.4763138642 | Lean's 0.476 is conservative |
| Actual \(\Pr(K\ge8)\) | 0.7808773029 | Numerical |
| Shift after ten participations | 0.1 | Correct |
| Shift in standard deviations | 5.427074924 | Correct |
| Same-state shift of 0.001 in standard deviations | 0.054270749 | Correct |
| Comparison-mixture probability at threshold 0.08 | 0.6991710584 | Correct |
| Ordinary Gaussian probability | \(7.070514169\cdot10^{-6}\) | Correct |
| Ordinary probability multiplied by \(e^8\) | 0.0210769057 | Correct |
| Lean's elementary false-alarm upper estimate | 0.1202535686 | Below 0.123 |
| Probability of a failed small-noise condition, union bound | \(5.6212\cdot10^{-57}\) | Numerical |
| \(0.99\cdot0.238-0.123\) | 0.11262 | Above 0.11 |
| Comparison with a deterministic \(0.001\) shift in every step | \(2.22574439\cdot10^{-12}\) | Correct for that comparison |

The last calculation uses a deterministic shift at every step. It is not a calculation of the actual sampled, state-free algorithm on the constructed data.

**Replacement for R58–59 and the last sentence of A369**

> As a numerical comparison, 420 independent Gaussian releases with deterministic mean differences of \(1/B\) in every step and the same noise give \(H_8\approx2.23\cdot10^{-12}\), without using sampling amplification.

### 4.2. The comparison mixture and the fixed-loss release

For the discrete comparison law
\[
 P_h=\sum_{k=0}^{419}\Pr(K=k)
 N(\min(kh/1000,1),\sigma_1^2)
\]
against \(Q=N(0,\sigma_1^2)\), I obtained the following results.

| \(h\) | Standard deviation | \(H_8(P_h\|Q)\) |
|---:|---:|---:|
| 0.25 | 0.00240068527 | \(1.70083216\cdot10^{-8}\) |
| 0.5 | 0.00277208057 | 0.00258096040 |
| 1 | 0.00354607188 | 0.10930305898 |
| 10 | 0.01842613220 | 0.68491246367 |

The rounded numbers in R20–21, R57–58, A364 and A381 agree.

The calculation is exact in its choice of comparison distributions. The evaluation of the divergence is numerical.

For the fixed-loss release the earlier Gaussian noises can move the model outside the intended intervals. The comparison law omits that possibility. At the main parameters the difference is negligible. The Lean theorem explicitly accounts for it through the good-path factor.

At \(T=B=2000\), \(N=10000\), \(\varepsilon=2\), \(\delta=10^{-5}\), \(h=1\), the comparison divergence is \(0.1607637556\).

Here the distinction matters more. The specific good-noise probability in R805–811 is approximately \(4.22\cdot10^{-18}\). That particular Lean lower bound cannot justify the quoted \(0.16\).

A sharper sufficient event uses noise at most \(0.45\) in absolute value at the large step and at most 1 at the other preceding steps. Its failure probability is below \(0.000475\). This supports the numerical approximation independently.

**Replacement for R20–21, R57–58, R83–84, A364, A369, A373, A381 and A395**

> Numerical evaluation of the ideal last-update mixture gives \(H_8\approx0.684912\) for \(h=10\), \(0.109303\) for \(h=1\), \(0.002581\) for \(h=1/2\), and \(1.70\cdot10^{-8}\) for \(h=1/4\). The fixed-loss transcript also depends on whether its earlier models remain in the prescribed intervals. Lean proves the stated lower bound using a good-path event.

For the separate \(T=2000\) example:

> With \(T=B=2000,N=10000,\varepsilon=2,\delta=10^{-5},h=1\), the comparison mixture gives \(H_2\approx0.160764\) numerically. A separate numerical estimate bounds the probability of leaving the required model intervals by \(0.000475\).

The assertion covering every \(h\le1/4\) needs either a monotonicity argument for the changing noise or an explicit qualification.

**Replacement for the general small-\(h\) sentence in R20 and A395**

> At \(h=1/4\), the numerical comparison for this one-sided construction gives a divergence below the target. This calculation supplies no general guarantee for small raw excesses.

### 4.3. The two-sided \(h=1/4\) example

**R21–23 and A382 contain a serious numerical problem.**

If the count \(K\) is hidden, a conditional difference of \(2Kh/B\) does not convert the marginal distributions into a mixture of shifts \(2Kh/B\) against a single zero-mean Gaussian.

Both distributions generally contain a random shift.

Using \(K\sim\operatorname{Bin}(419,1/42)\), I obtained

| Comparison | \(H_8\) |
|---|---:|
| Mixture of \(2Kh/B\) against zero | 0.0123819753 |
| Mixture of \(Kh/B\) against mixture of \(-Kh/B\) | 0.0005950203 |

The first calculation reproduces the published number. It uses the wrong comparison for the described hidden count.

There is an additional issue. In the lower-gradient data set the state can fall below the clipping radius. A common upward adjustment is needed to maintain the storage phase.

I checked an explicit adjusted example. Take \(h=1/4\) and \(d=h/999\). During the first 418 steps use ordinary raw gradients \(2+d\). The two versions of the special gradient are \(2-h\) and \(2+h\). Use raw gradient 1 for every record during the last two steps. These plateaus can be joined by fixed Lipschitz gradient functions.

The ordinary contribution keeps both states at or above the radius throughout storage. After removing the common deterministic part, the two last-update means are
\[
 \frac{(h-d)K}{B},\qquad
 \frac{(-h-d)K}{B},
 \quad K\sim\operatorname{Bin}(418,1/42).
\]

With the valid common bounds \(G=2+d+h/N\), \(\sigma=h+d\), the standard deviation is approximately \(0.00240141351\). The numerical divergence is approximately \(0.00056654615\).

This remains above the target. It is a distinct, fully specified numerical construction.

**Replacement for R21–23 and A382**

> In a numerical two-sided variant, take \(h=1/4\), \(d=h/999\), ordinary storage gradients \(2+d\), special storage gradients \(2-h\) and \(2+h\), and common gradients 1 in the last two steps. With \(G=2+d+h/N\) and \(\sigma=h+d\), numerical comparison of the two hidden-count Gaussian mixtures gives \(H_8\approx0.000567\). This variant is outside the Lean results.

### 4.4. Changed error radius

R93 and A383 quote \(C_2=3.01\), ordinary gradient \(4.01\), and divergence approximately \(0.54\).

The numerical comparison is reproducible. The original model path is not.

With the original jump step of 1, the noiseless model after the jump is approximately \(-3.54974\). This is outside the required plateau \([-3,-1]\).

A jump step of \(1/2\) gives \(-1.54474\). Choose initial ordinary gradient 4.01, final ordinary gradient 1, special excess 10 and \(C=3010\).

The standard deviation is \(0.02178022781\). The last-update comparison divergence is \(0.5374667285\).

The condition \(C_2\ge3C_1+\sigma/B\) holds at equality. The chosen step schedule still differs from the convergence theorem's prescription.

**Replacement for R93 and A383**

> In a numerical variant with \(C_2=3.01\), \(C=3010\), ordinary gradient plateaus 4.01 and 1, special excess 10 and jump step \(1/2\), the comparison mixture gives \(H_8\approx0.53747\). This choice meets the radius inequality in Theorem 3.6. The convergence theorem has additional conditions.

### 4.5. Unit step sizes

A377 and A384 say that every step can have size 1 while other unspecified parameters remain unchanged.

With the original \(x^0=1/2\), the initial update mean is 1. The probability that the next model remains nonnegative is about \(1.88\cdot10^{-162}\). The original good-path argument cannot support the quoted result.

I reproduced a nearby number using different fixed losses and a different starting model.

Take \(x^0=833.5\). Replace the first ramp \(r(x+4)\) by \(r(x+5)\). The lower plateau extends to \(-4\). Use unit steps throughout.

Integrating the Gaussian path conditions gives a good-path probability of about \(0.811005\). The event with last noisy update at least \(1.08\) gives a divergence lower bound of approximately \(0.549938\).

**Replacement for the unit-step part of A384**

> In a separate numerical variant with unit step sizes, starting model \(833.5\), and the lower gradient plateau extended to \([-4,-1]\), the event that the path stays on the prescribed plateaus and the last noisy update reaches 1.08 gives a divergence lower bound of approximately 0.550.

**Replacement for A377**

> The following numerical variants specify additional changes to the losses, initial model, step sizes or sampling law. Each uses the stated noise calibration and lies outside the Lean theorems.

### 4.6. Addition of one record with fixed batch size

A384 reports \(0.678\).

I reproduced \(0.6780721789\) using 42000 ordinary records against 42001 records including the special record. Each side samples exactly 1000 records uniformly. The special record's inclusion probability is \(1000/42001\). The noise is calibrated using the smaller population size and a common conservative gradient bound.

**Replacement for the addition part of A384**

> With 42000 ordinary records on one side, one additional special record on the other, independent uniform batches of 1000 on each side and the common noise calibrated at \(N=42000\), the same final-update test gives a numerical divergence lower bound of approximately 0.67807.

### 4.7. Release of the last model

R104–105 and A385 are numerically plausible.

With final step size 100 and the preceding schedule unchanged, the effective standard deviation after rescaling the final model is
\[
 \sigma_1\sqrt{1+\frac{1+418/42000^2}{10000}}.
\]

The ideal comparison divergence is \(0.6848728862\), close to \(0.6849124637\).

This uses the earlier deterministic mean schedule and controls departure from it separately.

**Replacement for R104–105 and A385**

> With the final step size changed to 100 and the earlier schedule unchanged, numerical evaluation of the ideal final-model comparison gives \(H_8\approx0.684873\). Lean contains no final-model privacy lower bound for this example.

A393 correctly leaves the result for the original step schedule open.

### 4.8. Strict Poisson sampling

R102–103, A386, A443 and A647 use wording that suggests an established requirement near \(100C_1\).

The material contains neither the construction nor a proof of necessity.

I independently found numerical examples with large raw gradients under independent inclusion and addition of one record. They are far from ordinary training parameters.

For reproducibility, I used 42000 common records, one additional record, inclusion probability \(1/42\) on both sides, divisor 1000 and \(a=1000/1005\).

On the upper plateau the common gradient is \(1+a\), and the additional gradient is \(1+ma\). On the lower plateau every gradient is \(-1-a\). Join the plateaus linearly between \(-0.05\) and 0. Use \(x^0=0.05\), step size \(10^{-7}\) except for step 417, which has size 1.

Let \(K\sim\operatorname{Bin}(42000,1/42)\). Let \(I\) be an independent Bernoulli inclusion indicator for the added record. The scaled excess during the first 418 steps follows
\[
 Y_0=0,\qquad
 Y_{t+1}=\max(0,Y_t+K_t+mI_t-1005).
\]

The drain step gives the next state \((Y-K-I)/1005\). The final mean is its clipped value minus a fresh \((K'+I')/1000\).

I evaluated the discrete recurrence with two state truncation limits, 6000 and 10000. The displayed digits agreed.

| \(m\) | Largest gradient | Standard deviation | Final threshold | Numerical event gap |
|---:|---:|---:|---:|---:|
| 90 | 90.55224 | 0.149705202 | \(-0.08\) | \(1.01496\cdot10^{-5}\) |
| 100 | 100.50249 | 0.166338133 | \(-0.20\) | \(7.31739\cdot10^{-5}\) |

For \(m=100\), the two numerical event probabilities are \(0.00017335919\) and \(3.36084\cdot10^{-8}\).

Bounds on departures from the chosen plateaus are small at these parameters. This is numerical evidence. It does not establish a general gradient cutoff or a Lean counterexample for the Poisson reading. The interpretation of unbiasedness with a common fixed inclusion probability across different population sizes also requires care.

**Replacement for R102–103, A386 and A443**

> Under independent inclusion, the random batch size changes the error state and can obscure the stored contribution. Numerical constructions with raw gradients around \(100C_1\) can produce a large final-update event gap. These are constructed examples. We have no minimum gradient requirement or Lean result for this sampling interpretation.

**Replacement for the Poisson part of A647 and D961**

> Open questions include the exact scope of the printed guarantee under independent inclusion and addition of one record, and the smallest gradient bounds permitting a fixed-loss counterexample under fully specified sampling and calibration conventions.

### 4.9. Relation to the experiments

[Appendix C.2 and Figure 4](https://arxiv.org/html/2311.14632v2#A3) give the reported population size, batch size, ten epochs, 420 steps, \(\varepsilon=8\), \(\delta=8\cdot10^{-6}\), and clipping thresholds equal to 1. They describe an AdamW variant with warm-up and linear decay.

The figure labels \(C=C_1=C_2=1\). The U3 witness uses \(C=1000\) in Theorem 3.7's condition \(C_2\le C/B\). The symbols require explanation.

Appendix C.4 gives a different automatic calibration,
\[
 \sigma_1=\frac{\sqrt{96T\log(1/\delta)}C}{N\varepsilon}.
\]
At \(C=1\) it gives approximately \(0.00204730389\).

I could not establish which precise noise value was used for the reported experiment from the HTML.

The witness uses constructed one-dimensional losses, a specialized step schedule and up to twelve times the first clipping radius. It is far from a reconstruction of the experiment. No theorem establishes that the witness is a worst case.

**Replacement for R12–16, R93, R108–110, A341, A397, A442 and D793**

> The population size, batch size, number of steps and privacy targets match Appendix C.2. Figure 4 also uses \(C_1=C_2=1\). Our witness takes \(C=1000\) in Theorem 3.7 and uses constructed one-dimensional losses and a specially chosen step schedule. The reported experiment uses an AdamW variant. Its actual noise calibration and the privacy of its trained model are outside this result.

## 5. U4

### 5.1. The energy inequality

B127–169 assumes a metric projection onto a convex set and two trajectories starting at the same point. The norm of each input difference is bounded.

The conclusion is
\[
 \sum_{t<T}\|Pe'_t-Pe_t\|^2+
 \|e'_T-e_T\|^2
 \le\left(\sum_{t<T}b_t\right)^2.
\]

The main content is firm nonexpansiveness of the projection and the common initial state.

The hypotheses are satisfiable. The projection onto a closed ball is an explicit instance.

B195–213 gives equality for every horizon using one-dimensional trajectories. The common initial state in the witness is \(C>0\). Both projections equal \(C\). The released difference vanishes.

B217–221 gives a second construction. It processes inputs indexed \(0,\ldots,T-1\) and compares the projection at index \(T\). That observation is additional to the \(T\) projections inside the energy sum.

These sharpness constructions concern arbitrary additive inputs. They do not establish optimality of `errorBudget` within the error feedback training model.

**Replacement for B39–42, B192–194, B215–216 and A418**

> For each positive radius and nonnegative sequence of input bounds, one-dimensional trajectories can attain equality in the energy inequality. A witness has equal projected outputs and keeps the entire difference in its final state. When the accumulated bound is at most the radius, another witness has equal projections at indices \(0,\ldots,T-1\) and releases the complete difference at the additional observation indexed \(T\).

**Replacement for the last sentence of A417**

> The sum of squared projection differences and the squared remaining state difference is bounded by the square of the accumulated input bounds.

### 5.2. The adaptive budget mixture

B629–638 proves both directed inequalities for every real \(\varepsilon\).

The exact assumptions include the following.

* The scenario type is finite.
* The weights \(p_j\) are fixed and nonnegative.
* The standard deviation is positive.
* All runs share a measurable baseline mean \(b_t(h)\).
* The shifts \(m_{j,t}(h)\) are measurable functions of the preceding released output history.
* Every \(R_j\) is nonnegative.
* For every scenario and every complete history \(y\),
  \[
  \sum_{t<T}\|m_{j,t}(y_{<t})\|^2\le R_j^2.
  \]

The baseline cannot depend on the hidden scenario. This condition carries much of the content.

The formal measure inequality permits unnormalized nonnegative weights. A probability mechanism requires \(\sum_jp_j=1\).

The omission of \(R_j\ge0\) is substantive. For example, take two equal-weight scenarios with actual shifts both \(+1\). Signed budgets \(+1,-1\) satisfy the displayed squared inequalities. The signed comparison mixture can be closer to the baseline than the actual shifted law.

B667–672 proves monotonicity in the nonnegative budgets. The monotonicity is weak.

B685–695 attains the bound by choosing a one-step scalar mechanism with constant shifts \(R_j\). Equality is immediate from the chosen laws. This is a legitimate sharpness statement for the unrestricted mechanism class.

**Replacement for B10–17, B46–50, B624–628, A29 and A406–413**

> Fix a finite hidden scenario law with nonnegative weights summing to one. Every scenario uses the same measurable baseline mean and fresh Gaussian noise of standard deviation \(\sigma>0\). Scenario \(j\) adds a measurable shift depending on the released history. Assume \(R_j\ge0\) and that the sum of squared shifts is at most \(R_j^2\) on every history. For either direction and every real \(\varepsilon\), the transcript divergence is bounded by the corresponding divergence between \(\sum_jp_jN(R_j,\sigma^2)\) and \(N(0,\sigma^2)\). A one-step scalar mechanism attains the bound, and increasing the budgets cannot decrease it.

For the Lean-specific paragraph:

> The measure inequalities also hold for arbitrary finite nonnegative weights. The probabilistic interpretation uses normalized weights.

### 5.3. The error feedback specialization

B720–736 defines the state, the released mean and the added contribution.

The functions `raw` and `clipped` already contain the scaled common-population sums.

`addRecord` is
\[
 a_t(h)+\mathbf1_{\{t\in S\}}g_t(h)/B.
\]

B733–734 could be read as dividing the entire argument by \(B\) again.

**Replacement for B733–734**

> The argument \(a\) is the already scaled contribution of the other records. In steps belonging to \(S\), add \(g/B\) to it.

B923–940 bounds the shift evaluated on the same output history. B979–1052 transfers that bound to transcript divergence.

With \(K=|S|\), first participation index \(J\) starting from zero, and \(S\subseteq\{0,\ldots,T-1\}\), the bound is
\[
 R=\frac{\sqrt K C_1+
 \min(KH,2C_2B\sqrt{T-1-J})}{B}.
\]

For \(S=\varnothing\), the defined `stepsAfter` is zero and the budget is zero.

The two simplified forms in B60–61 and A420 are correct.

The residual bound applies to the added record for every history. The radius-only result does not require it. The account can overcount an unreleased final residual.

The formula in B75 omits the division by \(B\) in its verbal description.

**Replacement for B55–63, B75–77 and A419–420**

> At a common released history, a participation changes the mean by the added clipped gradient divided by \(B\), together with the change in the clipped error state. For every history, the added record's raw residual has norm at most \(H\). With \(K\) participations and first zero-based participation index \(J\), a valid budget is \((\sqrt K C_1+\min(KH,2C_2B\sqrt{T-1-J}))/B\). The empty schedule has budget zero. The radius-only bound remains available without \(H\).

### 5.4. Randomness and adjacency

B1040–1052 proves the result for a finite exterior random variable with normalized law, independent of the scenario. The random batches of the other records can be encoded in that variable.

The common record contributions use the same functions on both sides. The Gaussian noises are generated by the specified kernels.

The participation times of the special record can be dependent across time. The mixing weights must be fixed before seeing outputs.

B25–27, B85–90 and A402 correctly distinguish the intended add/remove application from fixed-size replacement.

The independence descriptions in A421, A444 and A682 are too short. They can be read as requiring temporal independence or allowing adaptive scenario selection.

**Replacement for B25–27, B59, B85–90, A402, A421, A444 and A682**

> The account covers addition or removal of one record with a common public divisor. Its complete participation schedule has a fixed finite law and can have dependence across steps. The other records' random schedule has the same law in both data sets and is independent of the special record's schedule. The stated account does not cover the fixed-size replacement experiment in U3.

The reference to balls-in-bins sampling in B87 is valid only when that construction respects these independence conditions.

**Replacement for B87**

> Examples include fixed schedules, independent inclusion, and balls-in-bins schedules generated independently for the records, provided the preceding common-baseline and independence assumptions hold.

### 5.5. Necessity and the illustrative numbers

A423 concludes that noise must pay for the entire accumulated sum. An upper bound cannot establish that necessity for every mechanism.

A425 computes an illustrative budget at \(K=10,H=10,C_1=C_2=1,B=1000\).

| Quantity | Value |
|---|---:|
| Clipped contribution | 0.00316227766 |
| Residual contribution when the radius term permits it | 0.1 |
| Total count-based budget | 0.10316227766 |
| Ratio | 31.6227766 |

The arithmetic is correct.

The \(H\) in U4 bounds the entire raw residual of the special record. In the U3 example, a raw gradient of 12 gives residual 11. The excess relative to the ordinary record is 10.

**Replacement for A423 and A425**

> The count-based upper bound has a residual contribution \(KH/B\). Some storage examples realize a contribution linear in the participation count up to the error radius. For \(H=10,K=10,B=1000,C_1=C_2=1\), the count-based budget is approximately 0.103162. In U3 the extra residual relative to the ordinary record is 10, while the special record's full residual can reach 11. The numerical comparison uses different adjacency and sampling assumptions.

**Replacement for A435**

> The residual-based bounds require a public bound valid for the special record at every history. The radius-only account remains valid without that bound.

### 5.6. The replacement examples

A431 correctly identifies a possible conditional displacement of \(2C_1\). It should distinguish this from the marginal output law.

**Replacement for A431**

> For a batch of size one, replacing a selected clipped contribution \(-C_1\) by \(+C_1\) gives conditional displacement \(2C_1\). The unconditional output law also depends on the probability of selecting that record.

A432 asserts that doubling the constants cannot give the two directional bounds. I independently verified a counterexample to the direct directional substitution.

Take \(T=B=\sigma=C_1=1\), \(H=0\), participation probability \(1/2\), and the two special gradients \(+1,-1\). The other contribution is zero.

The two actual output laws are
\[
 P=\tfrac12N(0,1)+\tfrac12N(1,1),\quad
 Q=\tfrac12N(0,1)+\tfrac12N(-1,1).
\]

Both directional divergences at \(\varepsilon=1\) are approximately \(0.093357975\).

The doubled one-sided comparison has mixture
\[
 U=\tfrac12N(0,1)+\tfrac12N(2,1)
\]
against \(V=N(0,1)\).

Here \(H_1(U\|V)\approx0.2104956\), while \(H_1(V\|U)=0\), since \(U\ge V/2\).

This defeats the direct pair of directional claims. It does not rule out using a larger symmetric envelope.

**Replacement for A432**

> Doubling \(C_1\) and \(H\) in the one-sided comparison does not preserve its two separate directional bounds for replacement adjacency. For example, take selection probability \(1/2\), unit noise and opposite unit clipped gradients. Both replacement divergences at \(\varepsilon=1\) are about 0.09336, while the reverse divergence of the doubled one-sided comparison is zero.

### 5.7. The open problem in A648

The later M2 file already supplies a valid fixed-size replacement account.

**Replacement for A648**

> M2 gives an account for independent uniform fixed-size batches and replacement adjacency. The smallest valid path budget, a sharp general noise calibration and a formal transcript-to-model post-processing statement remain open in this part of the library.

## 6. M2

### 6.1. State identity and hypotheses

M161–224 defines `EqOff`, `residual`, `state` and `value`.

`EqOff` requires equality of the gradient functions for every record except \(i_0\), at every time and every common history. The exceptional record may also agree.

`value` is the noiseless conditional mean.

M247–267 proves the state identity from the residual condition and
\[
 |b_t|H\le BC_2.
\]

For a batch of exactly \(B\) records this reduces to \(H\le C_2\). For arbitrary batches the cardinality condition is essential.

The upper bounds below the threshold require the residual bound for every record in both runs at every history. The general replacement bound only requires the bound for the exceptional record in both runs.

The identity is
\[
 e^{t+1}=\frac1B\sum_{i\in b_t}
 \left(g_{t,i}-\operatorname{clip}(g_{t,i},C_1)\right).
\]

When \(|b_t|\ne B\), this is a scaled sum with the fixed divisor.

**Replacement for M17–24, M28–31, D33, D45, D743–744 and D751**

> Suppose every record in both data sets has raw residual norm at most \(H\) at every history, and every possible batch satisfies \(|b_t|H\le BC_2\). Then the next error state is the sum of the current residuals divided by \(B\). In particular, batches of size \(B\) satisfy this condition when \(H\le C_2\).

### 6.2. Common histories and the shift bounds

M328–333 proves
\[
 \left(\sum_{t<T}\|v_t(y_{<t})-v'_t(y_{<t})\|^2\right)^{1/2}
 \le\frac{D_1\sqrt k+D_2\sqrt{k'}}B.
\]

Here \(k'\) excludes participation in the last step.

M353–357 proves the unrestricted version
\[
 \frac{D_1\sqrt k+D_2k'}B.
\]

M564–586 substitutes \(D_1=2C_1,D_2=2H\) and simplifies the count.

The common history \(y\) is essential. The prose sometimes describes the difference of two actual training trajectories.

For an elementary counterexample to that broader reading, take \(B=1,C_1=1,H=0\). Select the changed record only at the first step. Its gradients are \(+1\) and \(-1\). At the next step select a common record whose gradient is the sign of the first released output.

Under a shared-small-noise coupling the two actual mean sequences can differ by 2 at both steps. The norm is \(2\sqrt2\), although \(k=1\) and the theorem's common-history bound is 2.

**Replacement for M32–33, M65–67, M324–327, M351–352, D752 and D778**

> Fix the batches and one common released history. Evaluate both conditional mean functions at every prefix of that history. Below the threshold, the norm of the resulting difference vector is at most \(2(C_1+H)\sqrt{k}/B\). With a residual bound only for the exchanged record in both data sets, the general bound is \((2C_1\sqrt{k}+2Hk)/B\). The more precise versions exclude the last participation from the residual count.

### 6.3. Gaussian profile at zero distance

**M34–35 and M400 contain a false unconditional identification.**

M389 defines `pairDelta` as the hockey-stick divergence between two Gaussian laws.

M401 explicitly requires \(R>0\) and positive noise in `pairDelta_eq_deltaGauss`.

`DPLean/Core/GaussianProfile.lean` lines 28–30 defines `deltaGauss` through a formula containing division by the distance.

At \(R=0\), Lean's real division by zero gives
\[
 \operatorname{deltaGauss}(\varepsilon,0)
 =\tfrac12(1-e^\varepsilon)_+.
\]
The correct divergence of identical probability laws is
\[
 \operatorname{pairDelta}(\sigma,0,\varepsilon)
 =(1-e^\varepsilon)_+.
\]

For example, at \(\varepsilon=-1\), the two values are approximately \(0.3160602794\) and \(0.6321205588\).

The zero-distance case occurs with positive probability whenever \(K=0\) is possible.

M597–648 uses `pairDelta`. The main inequalities therefore survive this issue.

**Replacement for M34–37, M400, M595–596 and the Gaussian comparison in D752**

> For positive noise and every real \(\varepsilon\), the directed divergences are bounded by `pairDelta` at the stated distance. For positive distance \(R\), this equals `deltaGauss ε (R/σ)`. At zero distance the correct value is \(\max(1-e^\varepsilon,0)\).

For the binomial expression:

> For independent uniform size-\(B\) batches, average the individual Gaussian divergence bounds over \(K\sim\operatorname{Bin}(T,B/N)\), using the identical-law value when the distance is zero.

The phrase “as close as” can also suggest equality. The theorem proves an upper bound.

### 6.4. Random batches

`mixedRun_close_below` handles a common law on a countable batch-sequence index type. The formal measure assumptions are more general than probability measures. The probabilistic application needs a probability law.

`uniformRun_close_below` and `uniformRun_close_any` concern independent uniform batches with \(1\le B\le N\).

The divergence is bounded by an average of Gaussian divergences. This is different from a divergence calculated at the average distance. It can also be looser than a direct calculation for the hidden mixture.

**Replacement for M36–37, M65–66, D752, D778 and D998**

> The mixed-run result uses a common countably supported distribution over complete batch schedules. The binomial formulas use independent uniform subsets of \(B\) out of \(N\) records, with \(1\le B\le N\). They average Gaussian divergence upper bounds over the participation count.

### 6.5. Transfer from DP-SGD

The main statement is M1011–1018.

Its decisive hypothesis is `hacc`. For a fixed \(\varepsilon\) and one direction, it requires a bound for every pair of measurable adaptive vector families in the doubled space. They must agree away from record \(i_0\) and have norm at most \(C_1+H\).

The batch law, divisor, noise and horizon are common.

This is a genuine transfer result. The hypothesis does not already assume the error feedback privacy conclusion.

The block mechanism in M784–799 uses the vector
\[
 (\alpha\,\operatorname{clip}(g,C_1),
 \beta(g-\operatorname{clip}(g,C_1))),
\]
with
\[
 \alpha^2=\frac{C_1+H}{C_1},\qquad
 \beta^2=\frac{C_1+H}{H}.
\]

Then
\[
 \alpha^{-2}+\beta^{-2}=1,
\]
and M995–1006 proves the norm bound \(C_1+H\).

The independent Gaussian seed supplies the initial pending noise component. M911–919 proves the law representation, and the subsequent transfer argument averages over the seed.

The dimensions and the quantification over adaptive gradients are important. An accountant for one fixed dimension can transfer when that dimension is precisely the required doubled dimension, or when it includes an appropriate embedding.

M40–41 and D753 state the fixed-dimension exclusion too broadly.

The block choice requires \(C_1>0,H>0\). The case \(H=0\) has the direct zero-residual reduction.

**Replacement for M21–24, M38–42, M1008–1010, D33, D45, D57 and D753**

> For \(C_1,H>0\), the transcript law is obtained from a DP-SGD run in twice the original dimension and an independent Gaussian seed. At a fixed \(\varepsilon\) and direction, an accountant transfers if it covers every measurable adaptive pair of bounded record-vector families in that doubled space, with norm bound \(C_1+H\), the same batch law, divisor, noise, horizon and replacement relation. A result restricted to final-model release or to dimensions excluding the required block space is insufficient. For \(H=0\), the error state vanishes directly.

M1040–1048 proves the recurrence correspondence. It does not prove every desired statement about the laws of the released iterates.

**Replacement for M128 and the observer description in D732**

> The formal observer receives all noisy updates. Public initialization and step sizes determine the models from those updates. When every step size is nonzero, the complete model sequence also determines the noisy updates. `efRun_eq` verifies the underlying recurrence.

### 6.6. The two storage constructions

M1253–1307 and M1336–1404 implement distinct examples.

For the silent construction, the storage-phase residuals are zero and \(H\). The ordinary and special clipped gradients coincide.

For the opposite construction, the corresponding residuals are \(C_2\) and \(-H\). The clipped gradients differ by \(-2C_1\) when the exceptional record participates.

The table in D757–762 says that the storage phase displays no difference. That is true of the clipped error-state contribution. It is true of the complete update mean only in the silent construction.

**Replacement for D759–762**

> During the storage phase the clipped error-state contribution is \(C_2\) in both runs. The silent construction has identical complete update means through the drain step. In the opposite construction, each special participation also changes the clipped-gradient contribution by \(-2C_1/B\).

The final special means are
\[
 \min(kH/B,C_2)
\]
and
\[
 -\min(k(H+C_2)/B,C_2),
\]
respectively. The ordinary final means are zero.

The following conditions play separate roles.

| Condition | Role |
|---|---|
| \(n\ge1\) | A nonempty fill phase |
| \(n(H-C_2)\ge MC_2\) | Certifies the silent construction's residual bound |
| \(n(H-C_2)\ge H\) | Certifies the opposite construction's residual bound |
| \(k(H+C_2)\le BH\) | Keeps the opposite construction in the intended storage regime for a given schedule |
| \(M(H+C_2)\le BH\) | Gives the preceding condition for every possible count |

The identities alone need fewer assumptions than the claim that all their gradients respect the stated residual limit.

**Replacement for M44–53, M79–89 and D755–775**

> Let \(n\ge1\) and let \(k\) count participations during the \(M\) storage steps. The silent construction has final mean difference \(\min(kH/B,C_2)\) and equal earlier means. Its residual bound follows from \(n(H-C_2)\ge MC_2\). The opposite construction has signed final difference \(-\min(k(H+C_2)/B,C_2)\) when \(k(H+C_2)\le BH\). Its residual bound follows from \(n(H-C_2)\ge H\). The stronger condition \(M(H+C_2)\le BH\) suffices for all schedules.

### 6.7. Vacuity and boundary cases

M1398–1403 quantifies over an arbitrary index type with a distinguished record and over all batch sequences satisfying a cardinality requirement.

If that index type has fewer than \(B\) elements, the universal statement about batches is vacuous. The existence of gradient families remains meaningful. The theorem does not provide batches of that size.

The later uniform-law results impose \(1\le B\le N\). They remove this degeneracy.

When \(C_2=0\), the displayed final stored difference is zero. When \(M=0\) or \(k=0\), it is also zero. The vivid storage description requires positive \(C_2\) and a positive participation count.

M1397 acknowledges one of these edge cases. The opening presentation and D776 do not consistently do so.

**Replacement for M23–24, M47–48, M59–61, M1395–1397 and D773–776**

> For every \(H>C_2>0\), every positive storage length and every feasible batch size, there are step-dependent gradients with residual norms bounded by \(H\) that store a contribution linear in the number of storage-phase participations until the release saturates at \(C_2\). A positive observed difference requires at least one such participation.

### 6.8. Meaning of the threshold

The threshold is meaningful. It concerns the exact one-step residual identity and the existence of longer storage with a sufficiently long fill phase.

The comparisons in M59–61 and D776 use different quantities:

* Below the threshold there is a whole-transcript common-history upper bound proportional to \(\sqrt k\).
* Above it there are particular examples with a final mean displacement proportional to \(k\), up to saturation.

These do not establish a discontinuity in optimal noise as a function of \(H\). They do not give a universal safe/unsafe classification for every training procedure.

The explicit example at \(H=1.002C_2\) requires
\[
 n\ge\frac{1.002}{0.002}=501.
\]

It cannot fit in 420 steps. This is a hand calculation. It establishes a limitation of the displayed opposite construction.

**Replacement for M59–61, M136–137, D19, D45, D738, D776, D811 and D915**

> The threshold separates a sufficient condition for one-step residual storage from a regime admitting explicit longer-storage constructions. At \(H=C_2\), the transcript shift has a square-root participation upper bound. For \(H>C_2>0\), sufficiently long runs can exhibit a final shift linear in the storage-phase count up to saturation. These results establish no discontinuity in optimal privacy or noise at a fixed horizon.

**Replacement for the last numerical sentence of D776**

> A hand calculation gives \(n\ge501\) for the opposite construction when \(H=1.002C_2\), so that construction cannot fit in \(T=420\) steps.

### 6.9. Last-output laws and lower bounds

M1493–1544 proves the last-output laws and both directed lower bounds for the complete transcript.

For the silent example,
\[
 \sum_k\Pr(K=k)N(\min(kH/B,C_2),\sigma^2)
\]
is compared with \(N(0,\sigma^2)\).

For the opposite example the means have the opposite sign and \(H+C_2\) replaces \(H\). Reflection gives the equivalent positive-shift comparison.

The count is \(K\sim\operatorname{Bin}(M,B/N)\).

This is an exact law for the last output of the constructed time-dependent mechanism. It yields a lower bound for the complete transcript. It is different from the U3 good-path comparison.

M1746–1761 proves, in the direction special against ordinary,
\[
 \sigma\ge
 \frac25\min\left(\frac{Ms}{2N},C_2\right)
 \frac{\sqrt{\log(\varepsilon/(8\delta))}}{\varepsilon}.
\]

The conditions are correctly given in M55–57. They include positive noise, \(1\le B\le N\), \(n>0\), \(0<\varepsilon\le1\),
\[
 0<\delta\le\frac{\varepsilon}{8}e^{-6.25},
 \qquad MB/N\ge16/\varepsilon.
\]

The numerical value \(e^{-6.25}/8\) is approximately \(0.000241306767\).

The conditions are simultaneously feasible. For example, take \(C_1=C_2=1,H=2,n=2,M=80,B=200,N=1000,\varepsilon=1,\delta=10^{-6}\).

Then \(MB/N=16\), \(M(H+C_2)=240\le400=BH\), and the opposite-store noise lower bound is approximately \(0.16443814\).

**Replacement for D775**

> For positive Gaussian noise, feasible uniform batches and the stated parameter restrictions, the lower bound already follows from \(H_\varepsilon(P_{\rm special}\|P_{\rm ordinary})\le\delta\). The numerical examples below instead evaluate the exact last-output laws because they fall outside those restrictions.

### 6.10. Practitioner rules

M108–116 and D799–803 contain useful consequences. They need conditions that survive extraction from the surrounding section.

For batches of size at most \(B\), preclipping to \(C_1+C_2\) gives the required residual bound.

For larger batches, disabling error-state clipping is equivalent to a sufficiently large error radius when a finite maximum cardinality exists. With maximum cardinality \(N_{\max}\), one sufficient choice is
\[
 C_2\ge N_{\max}H/B.
\]

The DP-SGD comparison must cover the same sampling law and adjacency.

`uniformRun_close_any` addresses independent uniform fixed-size batches. It does not give the displayed binomial account for arbitrary batch laws.

Preclipping can introduce bias. Whether actual bias occurs depends on the data and gradients.

**Replacement for M108–116, D799–803, D813 and D917**

> With a fixed divisor \(B\) and batches of size at most \(B\), preclipping every raw gradient to \(C_1+C_2\) ensures the residual condition for the transfer theorem. With larger batches, preclipping to \(C_1+H\) and omitting error-state clipping gives the corresponding block reduction, equivalently using \(C_2\ge N_{\max}H/B\) when a finite maximum batch size is known. Both applications require an accountant covering the same sampling, adjacency, divisor, horizon, noise and adaptive doubled-space mechanisms. Preclipping can introduce clipping bias. Without preclipping, `uniformRun_close_any` supplies a separate account for independent uniform fixed-size batches when a suitable public residual bound is available.

## 7. M2 and the printed Poisson claim

M93–106 and D732–738 correctly distinguish the M2 time-dependent gradient examples from U3's fixed sample losses.

M2 contains no theorem evaluating `printedVar` in its own threshold construction.

The sentences in M99–101 and D805 assert a positive result under the Poisson reading. Other passages say that there is no conclusion for Poisson sampling.

The positive result requires more precise conditions. The reference to Lemma A.10 inherits the normalization and logarithm issues in Section 3.2 of this report.

There is a direct analytical argument for a qualified version.

Take fixed inclusion probability \(p=B/N\le1/5\) in both runs. Represent absence by a zero contribution in a shared universe. Use the common batch divisor and fresh independent inclusion at each step.

Assume all possible batches obey \(|b_t|H\le BC_2\). This is a strong condition for Poisson batches. If the maximum possible size is \(N_{\max}\), it requires \(N_{\max}H\le BC_2\).

The block sensitivity for a single added record is \((C_1+H)/B\). Define
\[
 z=\frac{\sigma_1B}{C_1+H},\quad
 L=\log(1/\delta),\quad
 \alpha=1+\frac{\sqrt8L}{\varepsilon}.
\]

Assume the actual conditions of [Theorem 11 of arXiv 1908.10530v1](https://arxiv.org/html/1908.10530v1) at \(p,z,\alpha\).

Adaptive composition then gives the Rényi divergence bound
\[
 \frac{2\alpha T(C_1+H)^2}{N^2\sigma_1^2}.
\]

Under the printed form with \(H\) substituted for \(G'\), the restriction \(H\le C_2\le C/B\) gives \(\min(C^2,H^2)=H^2\) for integer \(B\ge1\).

Using
\[
 (C_1+H)^2\le2(C_1^2+2H^2)
\]
gives a Rényi bound of at most \(\alpha\varepsilon^2/(8L)\).

The usual conversion to approximate DP gives
\[
 \frac{\alpha\varepsilon^2}{8L}+\frac{L}{\alpha-1}
 =
 \varepsilon\left(\frac{\varepsilon}{8L}+\frac1{\sqrt2}\right).
\]

At \(\varepsilon\le2.3L\), the multiplier is at most \(0.9946067812\). The constant 2.3 is conservative. The corresponding algebraic limit is \(8-4\sqrt2\approx2.34314575\).

This is an analytical argument outside Lean. It supports the qualified form. It does not prove every version of the printed Poisson claim.

**Replacement for M99–101 and D805**

> The following is an analytical consequence outside Lean. Use independent Poisson inclusion with the same public rate \(p=B/N\le1/5\), addition or removal represented by a zero contribution, a common divisor \(B\), and \(|b_t|H\le BC_2\) for every possible batch. Suppose \(H\le C_2\), \(\varepsilon\le2.3\log(1/\delta)\), and the noise multiplier \(\sigma_1B/(C_1+H)\) satisfies both order restrictions and the size restriction of Theorem 11 of arXiv 1908.10530v1 at order \(1+\sqrt8\log(1/\delta)/\varepsilon\). Then the block reduction and Rényi composition establish the printed variance form with \(H\) substituted for \(G'\).

**Replacement for M102–106, D33, D49, D57, D736 and D918**

> U3 establishes that the inequality as printed fails for these parameters and this reading, namely its specified fixed-size replacement experiment with all models released. M2 studies the mechanism with time-dependent gradients and gives no additional fixed-loss counterexample to Theorem 3.7. For independent inclusion, the conditional analytical result below applies under its extra hypotheses. The general printed guarantee under that sampling interpretation remains unsettled here.

D49 classifies M2 as one of three new tests of printed statements. Its own later description acknowledges that the fixed-loss disproof is U3.

**Replacement for D49**

> I2 and K2 examine printed guarantees in this round. M2 continues the analysis of the algorithm studied in U3 and gives numerical comparisons with the variance formula of Theorem 3.7.

The convergence theorem remains outside all these claims.

## 8. M2 numerical audit

### 8.1. Hand examples and feasibility

M44–61, D773–782.

| Quantity | Calculation | Result |
|---|---|---:|
| Silent fill residual in D780 | \(1+4/2\) | 3 |
| State after two fill steps | \(1+4\) | 5 |
| Ordinary state after four storage steps | \(5-4\) | 1 |
| Extra contribution after two participations | \(2\cdot3/10\) | 0.6 |
| Special state before drain | \(1+0.6\) | 1.6 |
| Final mean difference | \(\min(0.6,1)\) | 0.6 |
| Number of preceding equal means | \(2+4+1\) | 7 |
| First opposite example horizon | \(2+416+2\) | 420 |
| Second opposite example horizon | \(11+407+2\) | 420 |
| First storage feasibility test | \(416\cdot11\le1000\cdot10\) | True |
| Second storage feasibility test | \(407\cdot2.1\le1000\cdot1.1\) | True |
| Required fill at \(H=1.1,C_2=1\) | \(1.1/0.1\) | 11 |
| Required fill at \(H=1.002,C_2=1\) | \(1.002/0.002\) | 501 |

The D780 hand example is correct.

### 8.2. Noise requirements at \(\varepsilon=8,H=10\)

I used \(N=42000,B=1000,T=420,C_1=C_2=1\), with \(K\sim\operatorname{Bin}(416,1/42)\).

For the opposite example, after reflection the special distribution has means \(\min(0.011K,1)\). The ordinary distribution has mean zero.

For the variant, the two reflected distributions have means \(\min(0.011K,1)\) and \(-\min(0.009K,1)\).

I solved for the standard deviation giving the target divergence \(8\cdot10^{-6}\).

| Quantity | Recomputed value | Published rounding |
|---|---:|---:|
| Formula with \(G'=10\) | 0.0167579046 | 0.0168 |
| Formula with \(G'=23\) | 0.0384653479 | 0.0385 |
| Formula with \(G'=32\) | 0.0535047900 | 0.0535 |
| Opposite example, final-output lower limit | 0.0847060489 | 0.0847 |
| Variant, direction \(-H\) against \(H\) | 0.1229768546 | 0.1229 |
| Variant, reverse direction | 0.1142067396 | Unreported |
| General sufficient account threshold | 0.2001137375 | 0.2002 |

The lower-bound rounding is conservative. At \(0.0847\) the relevant divergence is \(8.0132751\cdot10^{-6}\). At \(0.1229\) it is \(8.1208557\cdot10^{-6}\).

At \(0.2002\), the general account gives \(7.9445405\cdot10^{-6}\).

Those calculations support the numerical inequalities. They do not give the smallest privacy noise for the complete mechanism.

**Replacement for M118–121 and D782–791**

> The following values are numerical. The opposite construction's last-output law requires standard deviation at least 0.0847. The variant with storage residuals \(-H\) and \(H\) requires at least 0.1229 in the direction \(-H\) against \(H\). Numerical inversion of the general transcript upper bound gives approximately 0.200114, so 0.2002 suffices under that account.

### 8.3. Interpretation of \(G'=23\) and \(G'=32\)

M120–121 and D787–793 present these numbers as if determined uniquely by the paper's assumptions.

They are choices of upper bounds for the time-dependent examples.

For \(H=10,C_1=C_2=1\), the largest absolute gradient is 11. During opposite storage the common gradient is 2 and the exceptional one is \(-11\). The largest contrast within a data set is 13.

For the variant the exceptional gradient can be \(+11\) in the other data set. Its contrast with 2 is 9.

Consequently, \(G=11,\sigma=13\) is a common valid set of bounds for both illustrative mechanisms. The value \(\sigma=22\) is a looser bound from the full range of possible gradients.

These choices give \(G'=23\) and \(G'=32\), respectively. The second value is unnecessary for the variant.

The paper's setting imposes one fixed loss per sample. These time-dependent examples are illustrative substitutions into its formula.

**Replacement for M120–121 and D787–793**

> For numerical comparison with the printed formula, the step-dependent examples admit the conservative common bounds \(G=11,\sigma=13\), giving \(G'=23\) and noise 0.0385. The looser choice \(\sigma=22\) gives \(G'=32\) and noise 0.0535. These are illustrative calibrations for constructed gradient schedules. The paper's fixed-loss assumption is outside these examples.

### 8.4. The near-threshold comparison

M121–122 and D795 use \(\varepsilon=1,H=1.1,n=11,M=407\).

The constant-pair DP-SGD examples are underspecified. I independently computed the composition of 420 one-dimensional sampled Gaussian steps by numerical Fourier inversion of the privacy-loss distribution.

Take all common clipped gradients equal to \(-2.1\). Replace one gradient by \(+2.1\). After subtracting the common mean, a selected record produces a shift of \(0.0042\), with probability \(1/42\).

| Comparison direction | Noise at the target | Opposite-store last-output divergence |
|---|---:|---:|
| Shift mixture against zero | 0.0086130803 | 0.57881077 |
| Zero against shift mixture | 0.0078394532 | 0.63222199 |
| Symmetric special gradients with common gradients zero | 0.0077472625 | 0.63877406 |

The first two values come from the two orders of a single explicitly specified pair.

They establish the reported approximate scale. They do not establish a uniform DP-SGD accounting threshold for every data set.

The second comparison in D795 uses the square-root participation formula outside its stated error feedback hypotheses.

I obtained
\[
 \sigma_{\rm reference}=0.0562757931.
\]

At noise 0.0563, the actual opposite-store last-output divergence is approximately \(0.0007772180\). This is 97.15 times the target. At the more precise reference noise the divergence is \(0.0007803764\).

The reference is useful as a hypothetical comparison. `uniformRun_close_below` cannot be applied as a theorem to this example because \(1.1>1\).

There is also a numerical separation at \(H=10\). At noise 0.05, the square-root expression gives \(6.41218\cdot10^{-6}\), while the opposite last-output divergence is approximately 0.01922956.

**Replacement for M121–122 and D795**

> For \(\varepsilon=1,H=1.1,n=11,M=407\), a numerical comparison uses 420 independent fixed-size sampled Gaussian steps with constant common gradients \(-2.1\) and one replacement by \(+2.1\). The two directional target noises are approximately 0.008613 and 0.007839. At those noises the opposite construction's last-output divergences are approximately 0.579 and 0.632. Using the square-root participation expression as a hypothetical reference gives noise 0.0563 and last-output divergence approximately 0.000777. The below-threshold error feedback theorem does not apply at \(H=1.1>C_2=1\).

## 9. Prior work and novelty

I searched the publicly accessible literature again on 29 December 2026, using mathematical descriptions, paper identifiers and subject terms. I did not inspect project repositories, earlier project reviews or other copies of the supplied sources.

### 9.1. U3

The primary source is [arXiv 2311.14632v2](https://arxiv.org/html/2311.14632v2).

I did not find an earlier accessible report giving this particular fixed-loss, fixed-size, full-transcript failure of the printed privacy implication.

I did find the relevant earlier analysis of parameter restrictions in [arXiv 1908.10530v1, Theorem 11](https://arxiv.org/html/1908.10530v1).

The public [OpenReview page](https://openreview.net/forum?id=uFbWHyTlPn) did not provide readable review content through the available access. The [ICLR proceedings page](https://proceedings.iclr.cc/paper_files/paper/2024/hash/acfcb9e8f066f14cab7368e07cfab5be-Abstract-Conference.html) provided publication metadata and an abstract. I did not establish full-text equivalence with the proceedings edition.

I did not read PDFs or independently inspect the implementation. I could not verify the complete historical list of searches described in R115–118 and A629.

**Replacement for R113–118, A388 and A629**

> To our knowledge, the accessible literature contains no earlier report of this specific fixed-loss counterexample under fixed-size sampling, replacement adjacency and full-transcript release. The literature search was incomplete. The public reviews and full proceedings text were unavailable for comparison.

### 9.2. U4

The strongest prior-art issue concerns `adaptive_budget_mixture_le`.

The single-scenario result is known from:

* [arXiv 2209.15596, Theorem 11](https://arxiv.org/html/2209.15596).
* [arXiv 2210.17520, Theorem 1](https://arxiv.org/html/2210.17520).

A Gaussian trade-off formulation appears in [arXiv 1905.02383, Definition 2.6 and equation (6)](https://arxiv.org/html/1905.02383).

These results give an elementary derivation of the main U4 mixture inequality.

Let \(Q\) be the common baseline transcript law and \(P_j\) the transcript law in scenario \(j\). For any event \(S\), put \(a=Q(S)\).

The adaptive Gaussian DP bound gives
\[
 \Phi(\Phi^{-1}(a)-R_j/\sigma)
 \le P_j(S)\le
 \Phi(\Phi^{-1}(a)+R_j/\sigma).
\]

Multiply the inequalities by \(p_j\) and sum.

For the scalar comparison laws, the upper limits are achieved simultaneously by the same upper half-line of baseline probability \(a\). The lower limits are achieved simultaneously by the same lower half-line.

Taking the supremum over \(a\) gives both directed hockey-stick inequalities. This works because the baseline is common and all budgets have the same sign.

Thus the main probability-mixture statement follows easily from the known single-scenario result. I did not find the exact Lean statement with arbitrary unnormalized weights in the sources examined.

The fixed-per-step mixture precedent is [arXiv 2310.15526, Lemmas 4.3, 4.5 and 4.6](https://arxiv.org/html/2310.15526). Related mixture and tightness results occur in [arXiv 2401.10294, Theorem 3.1 and Section 3.3](https://arxiv.org/html/2401.10294).

The cited limitation concerning adaptive privacy filters is supported by [arXiv 2602.06756, Corollary 3.3](https://arxiv.org/html/2602.06756). U4 fixes its scenario weights in advance.

The earlier Gaussian comparison inequality attributed to Kahane is already associated with work from 1985 in the literature. See [arXiv 1305.6221, Theorem 2.1 and its surrounding discussion](https://arxiv.org/html/1305.6221). I could not justify presenting 1986 as the unique original date from the material examined.

The energy inequality follows easily from firm nonexpansiveness, induction and the triangle inequality. I did not find an earlier exact statement of the same multi-step estimate applied to this error feedback model.

**Replacement for B97–109, A427, A445 and A630**

> These results are partly known. Adaptive Gaussian DP with one path budget is established in Theorem 11 of arXiv 2209.15596 and Theorem 1 of arXiv 2210.17520. The fixed-weight mixture bound with a common baseline follows easily by applying the Gaussian trade-off bound to each scenario at the same baseline event probability and then averaging. Fixed-per-step mixture bounds appear in Lemma 4.5 of arXiv 2310.15526. The multi-step energy inequality follows easily from firm nonexpansiveness. We did not find an earlier statement of its specific application to these error feedback budgets. The search was incomplete.

For the historical comparison inequality:

> The proof uses Kahane's established Gaussian comparison inequality.

### 9.3. M2

The basic one-step storage criterion has an earlier source.

[Appendix A of arXiv 2311.14632v2](https://arxiv.org/html/2311.14632v2#A1), particularly the error recurrence around equations (8) and (9), already supplies the ingredients.

If the state has norm at most \(C_2\), clipping returns the entire state. The next state is the current scaled residual sum. When that sum has norm at most \(C_2\), induction proves the stated identity.

The threshold implication therefore follows easily from the original recurrence.

The general fixed-size replacement account follows easily from U4's energy inequality by bounding the changed record's residual difference by \(2H\) and averaging over the count.

I did not find the same doubled-space adaptive DP-SGD transfer or the two explicit storage-and-release constructions in the accessible earlier sources.

[arXiv 2601.15061, Section 3.3, equations (7) and (8), and Section 4.1, equations (9)–(11)](https://arxiv.org/html/2601.15061) discusses the earlier error feedback update and uses a related scheme with multiple states. The statement that later work uses this error feedback needs this distinction.

[arXiv 2404.10995v2, Algorithm 1](https://arxiv.org/html/2404.10995v2) is also related prior work on privacy and error feedback. I found no matching statement of the specific M2 transfer and lower constructions there.

**Replacement for M139–143, D33, D807 and D939**

> The threshold result is partly known. The one-step state identity under the residual-size condition follows easily from the recurrence in Appendix A of arXiv 2311.14632v2. The general fixed-size replacement account follows easily from the energy inequality in U4. To our knowledge, the accessible literature contains no earlier statement of the same doubled-space adaptive DP-SGD transfer or these two explicit storage constructions. The search was incomplete. Section 3.3 of arXiv 2601.15061 discusses the original update, and Section 4.1 uses a related method with multiple error states.

## 10. Numerical labels and document differences

### 10.1. Numbers outside Lean

The following numerical statements require explicit identification as numerical calculations or analytical examples. Some nearby passages already contain suitable labels. The table identifies where the qualification is missing or inadequate.

| Location | Numbers or claim | Required classification |
|---|---|---|
| R20–23 | \(h\le1/4\), \(1.7\cdot10^{-8}\), 0.012 | Numerical. The two-sided value requires correction. |
| R57–59 | 0.0026, 0.109, 0.685, \(2.2\cdot10^{-12}\) | Already labelled numerical. Specify the comparison laws. |
| R80–84 | 0.018, 0.088, 0.129, 0.008, 0.16 and eventual order conditions | Numerical or analytical. The literal order claim requires correction. |
| R93 | Radius 3.01, gradient 4.01, 0.54 | Numerical. Include the changed jump step. |
| R102–105 | Approximately 100 and final step size 100 | Numerical. Neither gives a proven minimum. |
| A369 | Approximately 10 participations, 0.01, 0.1, 5.4 and 0.05 standard deviations | Hand calculations and numerical comparisons. |
| A373 | Proof-condition checks and the 2000-step example | Analytical and numerical, with the qualification in Section 3.2. |
| A381–386 | All variant divergences | Already under a numerical heading. Several specifications require correction. |
| A395 | All \(h\le1/4\) | Generalization beyond the identified numerical point. |
| A425 | 0.003, 0.1, 0.103 and ratio 32 | Correct hand calculations for the count-based budget. |
| A431–432 | Conditional displacement and failure of doubled directional bounds | Analytical examples outside Lean. |
| M99–101, D805 | 2.3 | Derived analytical sufficient constant outside Lean. |
| M118–122, D782–795 | All reported noise thresholds and divergences | Numerical. The comparison mechanisms require specification. |
| D776 | \(1.002C_2\), impossibility in 420 steps | Hand calculation using \(n\ge501\). |
| D780 | 5, 1, 1.6, 0.6 and seven earlier updates | Correct hand calculation, already labelled. |

The exact fractions, integer parameter values and inequalities occurring in the Lean theorem statements do not require numerical labels.

Experimental parameter values need source attribution. They are reported experimental settings, even when the formal witness reuses them.

### 10.2. Differences between the documents and module descriptions

| Locations | Difference |
|---|---|
| R7–16 and A341 | A states replacement immediately. R delays the detail. Both need the proof's different interpretation near the opening. |
| R18–19 and A56 | R proves the zero-state reduction. A56 overstates it as a privacy guarantee. |
| R32–34 and A348 | R gives the model-dependent plateaus and initialization. A presents a simplified time schedule. |
| R43–47 and A364 | The result is a directed transcript lower bound. The document's numerical sentence can suggest an exact transcript divergence. |
| R63–71 and A369 | The formal test requires a good path. The document describes essentially the final threshold alone. |
| R78–84 and A373 | Both inherit the same problem with the interpretation of Lemma A.10. |
| R93 and A383 | Neither supplies all trajectory changes needed for the numerical radius variant. |
| A384 | The unit-step and addition examples lack enough detail for reproduction. |
| B10–17 and A406–408 | Both omit the nonnegative-budget requirement in their short descriptions. |
| B39–42 and A418 | The document associates the abstract sharpness witness too directly with U3. |
| B55–63 and A419–425 | The document does not clearly distinguish the entire raw residual from the additional residual relative to an ordinary record. |
| B85–90 and A421 | The finite independent exterior randomness assumption is clearer in Lean. |
| M34–35 and D752 | The identification with the Gaussian profile needs a zero-distance case. |
| M44–57 and D757–775 | The document's common phase table hides the direct clipped-gradient difference in the opposite example. |
| M55–57 and D775 | The module explicitly states the lower-bound direction. The document should preserve it. |
| M99–105 and D736, D805, D918 | The conditional positive Poisson assertion conflicts with the unrestricted statements that no conclusion is given. |
| M118–122 and D795 | D adds the 0.0563 comparison. Its use outside the threshold needs qualification. |
| A648 and D738 | A describes fixed-size replacement accounting as open. M2 supplies an account. |

### 10.3. Inventory and historical verification

The source lengths and theorem lists agree with the supplied material.

| Document location | Lean file lines | Listed names checked |
|---|---:|---:|
| A664, U3 | 1570 | 16 |
| A665, U4 | 1060 | 12 |
| D981, M2 | 1767 | 23 |

I found no missing listed theorem or incorrect listed name.

A36, A59, A398, A437, A621, A672–676, A685, D39, D59, D927, D987–991 and D1000 contain historical statements about earlier reviews, checks or authorship.

I could not independently verify the historical job counts 9217 and 9230, the historical theorem counts 19968 and 21472, the reports of complete review coverage, or the claim that all prose issues were corrected.

The supplied assumptions establish compilation and the permitted axiom set. They do not establish semantic agreement with a paper or the accuracy of all prose.

**Replacement for the review-completeness claims in A36, A59, A398, A437, A621, A676, D39, D59, D927 and D991**

> The Lean checks establish the formal statements under their definitions and hypotheses. Agreement with the cited papers, interpretation of the models and numerical claims require separate verification.

**Replacement for A672–675 and D987–990**

> The library builds successfully. The theorem axiom check reports only `propext`, `Classical.choice` and `Quot.sound`. The supplied Lean sources contain no `sorry`.

**Replacement for the audit-status sentences in A685 and D1000**

> Independent semantic auditing of the error feedback modules and their public descriptions was performed on 29 December 2026. Historical authorship and review records were outside the material independently verified in that audit.

## 11. Lean tests requested

The following test isolates the zero-distance issue in M2. It uses the existing definitions and lemmas. I have not run it.

**File `ZeroDistanceProfile.lean`**

```lean
import DPLean.Correlated.ErrorFeedbackThreshold
import DPLean.Core.NormalCDF

open DPLean
open DPLean.FeedbackThreshold
open MeasureTheory ProbabilityTheory
open scoped ENNReal

example :
    deltaGauss (Real.log (1 / 4)) 0 <
      pairDelta 1 0 (Real.log (1 / 4)) := by
  have hc := congrArg ENNReal.toReal
    (Curve.stdNormalCDF_neg 0)
  rw [neg_zero,
    ENNReal.toReal_sub_of_le
      (Curve.stdNormalCDF_le_one 0) ENNReal.one_ne_top,
    ENNReal.toReal_one] at hc

  have hd :
      deltaGauss (Real.log (1 / 4)) 0 ≤
        Curve.stdNormalCDF 0 := by
    unfold deltaGauss
    simp only [div_zero, zero_div, zero_add]
    exact tsub_le_self

  apply lt_of_not_ge
  intro h
  have hh := h.trans hd
  unfold pairDelta at hh

  have hu := apply_le_hockeyStick
    (Real.log (1 / 4))
    (gaussianReal 0 (1 ^ 2))
    (gaussianReal 0 (1 ^ 2))
    MeasurableSet.univ

  rw [measure_univ,
    Real.exp_log (show (0 : ℝ) < 1 / 4 by norm_num),
    mul_one] at hu

  have h1 := hu.trans (add_le_add le_rfl hh)
  have hf : Curve.stdNormalCDF 0 ≠ ⊤ :=
    ((Curve.stdNormalCDF_lt_one 0).trans
      ENNReal.one_lt_top).ne

  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, hf⟩) h1

  rw [ENNReal.toReal_one,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)] at h2
  linarith
```

The expected mathematical result is strict inequality. At \(\varepsilon=\log(1/4)\), the actual identical-law divergence is \(3/4\). The expression `deltaGauss ε 0` evaluates to \(3/8\).

This test concerns the explanatory identification in M34–35 and M400. The existing theorem `pairDelta_eq_deltaGauss` already has the necessary strict positivity hypothesis.