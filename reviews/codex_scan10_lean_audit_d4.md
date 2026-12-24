# codex review (lean audit d4: counts and centres, exact data size, winner of a noisy vote), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| S3. Joint Gaussian release | OK | The exact parameter and the two separate Gaussian bounds are correct. |
| S3. Algorithm 1 weights | PROBLEM | `OptimalWeights` omits the printed constraint \(w_i\leq1\). The objective also requires an interpretation. |
| S3. Sampling and calibration | PROBLEM | The displayed rate is correct. The existence of a smallest positive noise scale requires qualification. |
| S3. Reconstruction game | OK | The measure and finite definitions agree for probability channels. The indexed interpretation is defensible. |
| S3. Four candidates | OK | Success \(0.6718036043\) exceeds budget \(0.6276025368\). The example satisfies the printed weight constraints. |
| S3. 800 clusters | OK | Success \(0.0011581190\) exceeds budget \(0.001\). The example satisfies the printed weight constraints. |
| S3. Repair | PROBLEM | The mathematics is sound. The opening claims more generality than the hypotheses of the adaptive theorem support. |
| S3. Prior art | PROBLEM | The Gaussian repair follows easily from established results. The specific reconstruction examples appear distinct. |
| S2. Published guarantee | PROBLEM | The opening attributes a histogram guarantee to a theorem about final centres. The public-size assumption needs immediate disclosure. |
| S2. Truncation and completions | OK | The strict prefix rule and both completions are implemented correctly. The output ordering needs a prose qualification. |
| S2. Histogram counterexamples | OK | The exact two-bin probability, general lower bound, small-\(\delta\) theorem and numerical certificates check out. |
| S2. Loop counterexample | OK | The witness preserves the first histogram through fifteen additional iterations. It establishes a failure for that final state. |
| S2. Loop repairs | PROBLEM | The abstract loop has a fixed candidate count per iteration. The module overstates its coverage of Algorithm 1. |
| S2. Replacement sensitivity | PROBLEM | Attainment requires two reachable voting regions. The prose omits this hypothesis. |
| S2. Prior art | OK | The replacement correction is known. A more direct precedent exists in the cited soft-voting paper. |
| S4. Winner law | OK | `argmax_law_eq_winProb` establishes the intended law for positive noise and at least one candidate. |
| S4. Integer supremum | OK | Both directed suprema, their common value and nonattainment have the intended quantifiers. |
| S4. Fixed candidate gap | OK | The result is correct. I independently verified a stronger bound using centering. |
| S4. General Euclidean changes | OK | The maximum at two candidates and the supremum for every fixed \(K\geq2\) are correct. |
| S4. Moved votes | OK | The equality example and its integer qualification are correct. |
| S4. Prior art | PROBLEM | Earlier work contains the binary Gaussian difference calculation. Several extensions follow easily from established Gaussian testing results. |
| S4. Numerical wording | PROBLEM | The numerical values reproduce. Some rounded values are described as literal lower bounds. |
| Lean verification | OK | All 87 main theorem checks passed. Every checked theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. |

## 1. Verification record

I checked copies of the three files with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`. I ran one Lean process at a time. I ran no library build.

I confined all audit files to `scratch/night10/codex_l10_d4/`. The original three files had unchanged SHA-1 hashes at the end of the audit.

I compared the statements with `reviews/codex_scan9_synth_check.md`, particularly lines 400–1000, 1001–1611, 1612–1930 and 2627–2810. I also checked the relevant definitions in the imported modules.

### Axiom checks

Each theorem in the following lists produced exactly the same axiom list.

```lean
[propext, Classical.choice, Quot.sound]
```

**CountCenterRelease.lean, 32 theorems**

```text
jointRelease_gdp_iff
jointRelease_gdp_iff_remove
jointParam_lt
one_div_lt_jointParam
counts_alone_gdp
centers_alone_gdp
isLUB_jointParam
scalar_domination_iff
one_record_gdp_iff
one_record_not_gdp_one
measureRecon_finite
MeasureSecretProtected.bind
measureSecretProtected_of_dominates
testBound_of_scalarPower
scalarPower_le_of_testBound
dominates_sampledRelease
repaired_release_protected
repaired_run_protected
printedRate_eq_two
oneRoundClaim_sqrt_two
fourBudget_lt
four_printed_parameters
four_winProb_gt
four_secrets_success
four_secrets_not_protected
not_oneRoundClaim_four
many_printed_parameters
manyRate_mem
many_secrets_success
many_success_gt
many_secrets_not_protected
not_oneRoundClaim_many
```

**ExactSizeHistogram.lean, 32 theorems**

```text
truncate_sort
truncate_of_not
truncRelease_leakEvent_eq_zero
le_exactSizeRelease_leakEvent
exactSizeRelease_two_leakEvent
exactSizeRelease_three_leakEvent_gt
delta_ge_of_dp
noisyHist_gdp
noisyHist_postprocess_gdp
truncRelease_public_gdp
truncRelease_noisyTotal_gdp
existsUnique_printedNoise
calibration_bounds
printedNoise_sixteen_bounds
exactSize_printed_fails
exactSize_printed_fails_one
exactSize_printed_fails_small_delta
printed_one_delta_gt
printed_sixteen_delta_gt
printed_sixteen_three_delta_gt
printed_sixteen_fails
small_example
runLoop_gdp
runLoop_public_dp
runLoop_noisySize_gdp
runLoop_record
runLoop_record_fails
runLoop_exactSize_fails
voteCounts_sens_replace
dist_voteCounts_replace
noisyHist_replace_gdp_iff
runLoop_replace_dp
```

**GaussianWinnerSup.lean, 23 theorems**

```text
gaussProfile_eq_Phi
winnerDelta_isGreatest
argmax_law_eq_winProb
winnerDelta_le_gaussProfile
winnerDelta_le_mean_outerGain
exists_uniform_gap
sSup_oneCountValues_lt
sSup_voteValues_lt
voteValues_isLUB
added_vote_isLUB
removed_vote_isLUB
oneCountValues_isLUB
tendsto_winnerProfile
winner_dp_iff
winner_dp_fixed
winProb_two_zero
oneCountValues_two_isGreatest
l2Values_two_isGreatest
l2Values_isLUB_of_two_le
l2Values_isGreatest
moved_vote_le
moved_vote_attained
added_bound_lt_moved_vote
```

I found no `sorry`, `admit`, custom axiom or `native_decide` in the three source files.

## 2. S3. CountCenterRelease.lean

### 2.1. Published statement and observer

**Lines 9–13, 31–51, 1971–1982. PROBLEM**

I checked [SecPE v1](https://arxiv.org/html/2510.10990v1), dated 13 October 2025. The relevant passages are Definition 3.1, Equation (6), Algorithms 1 and 2, Theorem 1, Appendix C.1 and Theorem 5.

Theorem 1 and Theorem 5 both specify the joint release. Their displayed formulas agree. Both use Algorithm 1 with \(T=1\).

Algorithm 2 explicitly returns every noisy cluster centre and every noisy cluster size. The observer in the Lean file is appropriate.

The indexed reconstruction interpretation is supported by Appendix C.1. Definition 3.1 itself names a fixed secret as the reconstruction target. Its surrounding text also discusses changing the presence of a secret.

[Hush! v1, Definition 3.1](https://arxiv.org/html/2506.00201v1) gives the precise indexed formulation. Its candidate inputs share the secret incidence structure.

The module identifies the indexed interpretation in its opening. It should also identify the ambiguity in Definition 3.1.

**Replacement for lines 9–13**

> We study Theorems 1 and 5 of SecPE v1 under the indexed reconstruction game used in Appendix C.1 and in Hush!, Definition 3.1. SecPE’s displayed Definition 3.1 names a fixed secret as the target. We interpret the target as the random index of a candidate secret value. The observer receives every noisy count and every noisy centre. Under independent Gaussian noises and fixed public anchors, the inequality as printed fails for these parameters.

This wording preserves the verdict of the earlier report.

### 2.2. The release mechanism

**Lines 122–169, 1019–1029, 1168–1173. OK**

`PublicClusters` contains a public size, centre and assignment function.

`members` clips each selected private vector before assignment. `newCount` and `newCenter` implement

\[
N_k=n_k+m_k,\qquad
C_k=\frac{n_kc_k+\sum_{i\in S_k}\widehat x_i}{n_k+m_k}.
\]

`stdNoise` uses a finite product of independent Gaussian laws. Within each cluster the scalar and vector noises are independent.

`jointRelease` uses

\[
\widetilde N_k=N_k+\sigma Z_k,\qquad
\widetilde C_k=C_k+\frac{2R\sigma}{n_k}Z'_k.
\]

I checked the coefficient directly against Algorithm 2, line 13, and Equations (7) and (9).

**The centre standard deviation really is \(2R\sigma/n_k\) in every orthonormal coordinate.** The public denominator is \(n_k\). The centre mean uses the updated denominator \(n_k+m_k\).

`sampledRelease` averages over every subset with independent Bernoulli probabilities. The sample itself remains hidden.

`referenceRelease` removes protected contributions while retaining the original sampling law. This supplies the common comparison experiment needed in the proof.

### 2.3. Fixed public anchors and the modelling table

**Lines 38–51, 120–141. PROBLEM**

The modelling table correctly discloses two important additional hypotheses.

* Every public centre has norm at most \(R\).
* Every printed sampling rate belongs to \([0,1]\).

The bound on public centres is used in the printed sensitivity argument. The theorem statements expressly clip private vectors.

Several other choices need disclosure.

Algorithm 2 initializes \(e_k\) as the public sum \(n_ke_k\). It subsequently updates that variable. Its assignment instruction nevertheless refers to the nearest public centre. The Lean assignment uses the fixed public centre.

Theorem 1 supports the fixed-anchor interpretation. The earlier report also addressed the running-sum interpretation for the 800-cluster construction at lines 1310–1316. The Lean mechanism contains no processing order or mutable assignment state.

The following rows would complete the material qualifications.

| Choice | Proposed replacement sentence |
|---|---|
| Assignment | “We assign each sampled vector to a fixed public anchor. Algorithm 2 reuses the centre variable for a running sum. The formalization follows the nearest-public-anchor wording of Theorems 1 and 5.” |
| Public cluster sizes | “Every public cluster has positive size. This is required by the displayed noise formula.” |
| Sampling visibility | “The observer receives the noisy statistics. The Bernoulli sampling outcomes remain internal.” |
| Incidence structure | “The protected record sets, weights, sampling probabilities and noise scale are fixed across the candidate secret values.” |
| Candidate representations | “Different candidate secret values may have identical embeddings.” |
| Secret comparison | “The reference experiment removes the protected contributions while retaining the original public parameters and sampling probabilities.” |
| Geometry | “The examples use Euclidean nearest-anchor assignment. The repair allows any fixed public assignment rule satisfying the stated measurability conditions.” |
| Public clustering | “The formalization starts from given public clusters. It does not formalize the public clustering algorithm or the embedding model.” |

The constructed public centres are realizable as cluster means. Take 100 public vectors equal to each specified centre.

### 2.4. The linear program

**Lines 34–36, 45, 1953–1964. PROBLEM**

This is the most important discrepancy in S3.

Equation (6) of [SecPE v1](https://arxiv.org/html/2510.10990v1) explicitly imposes

\[
0\leq w_i\leq1.
\]

It displays an objective of the form \(\max_{x_i\in D_{\rm pri}}w_i\).

`OptimalWeights` imposes nonnegativity and the secret-specific budget constraints. Its objective maximizes the sum of the weights. It omits the upper bound \(w_i\leq1\).

The sum objective is a defensible interpretation. The prose surrounding Equation (6) describes including as many examples as possible. The underlying [Hush! linear program](https://arxiv.org/html/2506.00201v1) explicitly maximizes the sum and includes the upper bound of one.

The missing upper bound has real consequences.

I verified the following example in Lean in the scratch copy, lines 2392–2402.

Take one record, one secret,

\[
p=\Phi(-1),\qquad r=\Phi(1).
\]

Then \(\eta=2\). The formal `OptimalWeights` accepts \(w=2\). Its printed rate is \(1/2\). Equation (6) excludes this weight.

There is a second consequence. A record belonging to no protected set can make the formal optimization problem unbounded. The printed box constraint prevents that problem.

The counterexamples survive this discrepancy.

* In the four-candidate example, the budget forces \(w\leq1\).
* In the 800-cluster example, both individual budgets are strictly below one.
* The weights used in the examples maximize every coordinate simultaneously. They also maximize the total weight.

The general `OneRoundClaim 1` is an interpretation of the theorem. It is not an exact transcription of the printed optimization problem.

**Replacement for lines 34–36**

> `secretBudget` and `printedRate` implement the displayed budget and sampling formulas. `OptimalWeights` maximizes total weight under nonnegativity and the secret constraints. This follows the objective in Hush! and the explanation accompanying SecPE Equation (6). The formal definition omits the printed upper bound of one on each weight. Both counterexamples satisfy that bound and maximize every weight simultaneously.

**Replacement for line 45**

> The weights in both examples satisfy the displayed box and secret constraints. Their sampling probabilities and noise scales follow from Algorithm 1.

The declaration comment at lines 1956–1957 has the same problem.

**Replacement**

> This predicate formalizes the total-weight interpretation of the objective, with nonnegative weights and the secret budget constraints. Both concrete examples also satisfy the printed upper bounds on individual weights.

### 2.5. Sampling and `IsPrintedScale`

**Lines 1021–1029, 1122–1158, 1963–1969, 1984–2009. PROBLEM**

`secretBudget` is correct for interior probabilities.

\[
\eta_j=\Phi^{-1}(1-p_j)-\Phi^{-1}(1-r_j).
\]

`printedRate` correctly implements

\[
\rho_i=\frac{w_i}{(\max_jw_j)\sum_jw_j}.
\]

The issue demonstrated by `printedRate_eq_two` is genuine. A single weight \(1/2\) gives rate \(2\).

The paper supplies no general guarantee that the displayed formula produces valid probabilities.

For one round, the normalized scalar experiment in `scalarMixture` is

\[
P_j=\mathcal L(L_j/\sigma+Z),\qquad Q=\mathcal L(Z),
\]

where \(L_j\) counts sampled protected records.

The formal `scalarPower` equals

\[
B_j(p_j)=
\mathbb E\!\left[\Phi\!\left(\Phi^{-1}(p_j)+L_j/\sigma\right)\right].
\]

This is correct. Every nonnegative shift has an optimal upper-tail test at the same reference level.

`testBound_of_scalarPower` and `scalarPower_le_of_testBound` establish the required equivalence for valid parameters. In particular, the calibration controls randomized measurable tests.

#### The `IsLeast` set

The set at line 1969 is

\[
\{\tau>0:\ \forall j,\ B_j(p_j;\tau)\leq r_j\}.
\]

Its quantifiers are correct for simultaneous scalar calibration.

The paper takes the maximum of the individual minimum noise scales. These formulations agree for a finite collection of secrets when the individual minima exist. The scalar powers are nonincreasing in the positive noise scale.

Lean does not prove general existence of the minima. The secret type in `OneRoundClaim` also has no finiteness assumption.

A feasible set can contain every positive scale and have no least element. I verified this in Lean for a zero sampling probability and \(p=1/4,r=1/2\), scratch lines 2411–2420.

The phenomenon also occurs with valid positive rates. For example, take two independent one-record secrets with \(p=1/4,r=3/4\). Under the printed box constraints both maximizing weights can be one. Both rates are \(1/2\). Each scalar power is bounded above by \(5/8\), so every positive noise scale is feasible.

The concrete examples have genuine positive minima. `isPrintedScale_singleton` proves their existence and minimality.

**Replacement for the calibration description at lines 35–36**

> `IsPrintedScale` requires a least positive noise scale satisfying every scalar budget. For finitely many secrets whose individual positive minima exist, this agrees with the maximum prescribed by Algorithm 1. The two examples establish their minima explicitly.

**Replacement for lines 1971–1975**

> `OneRoundClaim lam` states the one-round reconstruction inequality under the specified interpretation of the weights and the indexed game. It assumes positive public sizes and radius, bounded public centres, valid sampling rates, invariant parameters and an attained positive scalar calibration. The factor `lam` multiplies both noise scales.

### 2.6. Exact joint parameter and sharpness

**Lines 146–148, 286–305, 350–430, 498–514, 541–570, 616–681. OK**

For the addition of one record, let \(x\) denote its clipped vector. Let \(c\) be the current background centre. Let \(n\) be the public cluster size and \(m\) the number of sampled background records in that cluster.

The centre displacement is exactly

\[
\frac{x-c}{n+m+1}.
\]

Whitening the joint output gives

\[
\mu_{\rm joint}
=
\frac1{\sigma}
\sqrt{
1+
\left(
\frac{n}{n+m+1}
\frac{\|x-c\|}{2R}
\right)^2
}.
\]

The two directed equivalences at lines 498 and 510 have the correct order of the measures.

The count displacement alone guarantees a nonzero joint displacement. The exact Gaussian characterization therefore applies without a degeneracy problem.

`jointParam_lt` requires the public centre bound. `one_div_lt_jointParam` correctly requires that the clipped record differ from the background centre.

#### The `IsLUB` set

`isLUB_jointParam`, lines 627–637, ranges over positive natural public sizes in a particular one-cluster family.

The remaining parameters are fixed. The background sample is empty. The private vector and public centre are opposite points on the radius-\(R\) sphere.

The set is nonempty. The value at \(n=1\) is already positive.

The exact least upper bound in the theorem is

\[
\frac{\sqrt2}{\sigma}.
\]

The universal upper bound comes separately from `jointParam_lt`. Together these statements establish sharpness for the full bounded model in a space containing a unit vector.

`scalar_domination_iff` quantifies over the same opposite-vector family. It proves necessity of the factor \(\sqrt2\). The general upper bound supplies sufficiency.

The sample at lines 662–681 has \(n=1,R=\sigma=1\), with centre \(-1\) and private vector \(1\). Its parameter is

\[
\sqrt{1+(1/2)^2}=\sqrt5/2.
\]

This agrees with Section 7.2 of the earlier report.

**Replacement for lines 55–58**

> For an added or removed sampled record, let \(x\) be its clipped vector and \(c\) the background centre. The exact joint Gaussian parameter is \(\sqrt{1+[n\|x-c\|/(2R(n+m+1))]^2}/\sigma\). It exceeds \(1/\sigma\) when \(x\neq c\). With bounded public centres it is strictly below \(\sqrt2/\sigma\).

**Replacement for lines 61–62**

> For opposite vectors and positive public cluster sizes, the least upper bound of the joint Gaussian parameter is \(\sqrt2/\sigma\). The universal upper bound and this family establish that \(\sqrt2\) is the smallest uniform noise factor for scalar Gaussian domination.

**Replacement for line 71**

> Each marginal release satisfies the \(1/\sigma\)-GDP upper bound. The centre bound uses bounded public centres.

The last qualification matters. The centre marginal can have zero displacement. Its exact parameter need not equal \(1/\sigma\).

### 2.7. Reconstruction game and nonvacuity

**Lines 691–714, 722–744, 947–1006. OK**

I compared these definitions with `DPLean/Extraction/SecretComposition.lean`, lines 94–104.

Both versions use the same prior condition.

\[
\pi_a\geq0,\qquad\sum_a\pi_a=1,\qquad \pi_a\leq p.
\]

Both quantify over randomized decoders satisfying `IsLaw`.

The measure version uses

\[
\sum_a\pi_a\int D(\omega,a)\,dP_a(\omega).
\]

`measureRecon_finite` proves the corresponding double-sum identity for finite discrete outputs and nonnegative channel entries.

On finite discrete output spaces every decoder is measurable. For probability channels, the two protection predicates therefore agree.

Neither protection predicate independently enforces channel normalization. The applications provide the probability or channel hypotheses separately. The sampled Gaussian releases satisfy them.

There is one general vacuity condition. If

\[
|X|p<1,
\]

there is no admissible prior. I proved the resulting vacuity of `MeasureSecretProtected` in the scratch copy, lines 2404–2409.

Both concrete examples satisfy \(|X|p=1\). Their admissible uniform priors exist. In fact these priors are forced by the cap.

`measureSecretProtected_of_dominates` has substantive hypotheses. It requires a common comparison law, domination for every candidate, absolute continuity of the scalar experiment and the test-power budget. The repair establishes the required domination independently.

The result is a valid common-reference reconstruction implication. The displayed trade-off definition in SecPE’s proof of Lemma 3.2 has a separate issue. The Lean theorem supplies the mathematically meaningful implication.

**Replacement for lines 24–26**

> The marginal Gaussian bounds remain valid under their stated hypotheses. The common-reference reconstruction implication also remains valid. `measureSecretProtected_of_dominates` proves it for measurable randomized attacks and a dominating experiment satisfying the test-power budget.

### 2.8. Four-candidate counterexample

**Lines 1456–1549, 1675–1786, 1933–1937, 2053–2154. OK**

One protected secret slot has four possible values. There are four public clusters, each of size 100.

Let \(a=49/50\), \(b=\sqrt{1-a^2}\). The public anchors and private vectors are

\[
c_i=-ae_0+be_i,\qquad x_i=ae_0+be_i.
\]

Every vector has norm one. The intended anchor is uniquely nearest. The own-anchor distance is \(49/25\).

The standardized centre displacement is \(98/101\).

The printed weight, rate and scalar scale are all one.

The score projection gives independent standard normal scores, with one shifted by

\[
v=\sqrt{1+(98/101)^2}.
\]

The disjoint success events in `cexWin` correctly implement selection of the largest score. `exists_isNearest` supplies the assignment required by the negated universal claim.

My independent numerical integration gives the following values.

| Quantity | Recomputed value | Status |
|---|---:|---|
| Budget \(r\) | 0.627602536781 | Lean proves \(r<0.63\) |
| Joint standardized shift | 1.393368697025 | Exact expression in Lean |
| Success | 0.671803604266 | Exact integral in Lean |
| Success at shift \(1.39\) | 0.670833497866 | Lean proves \(>0.6324\) |
| Exact-CDF sum over the 24 certificate intervals | 0.632466673415 | Independent numerical check |
| One-record Gaussian obstruction | 1.118033988750 | Lean proves \(\sqrt5/2\) |

The numerical values requested in the question reproduce.

**Replacement for line 63**

> The first example has one protected secret with four candidate values.

“Four secrets” is ambiguous here. The formal secret type has cardinality one.

This example is far from the experimental prior and dataset sizes. It is a mathematical counterexample to the general inequality.

### 2.9. The 800-cluster counterexample

**Lines 2161–2176, 2207–2241, 2291–2348. OK**

The secret incidence structure consists of two singleton sets.

The first record carries the attacked secret. The second record has a fixed embedding and its own secret.

There are 799 informative anchors and one background anchor.

`manyData` maps 10,000 candidate indices onto 799 informative embeddings by reduction modulo 799. The attacker guesses one representative index for each informative embedding.

The prior is uniform over 10,000 indices. The success calculation correctly includes the loss arising from the repeated embeddings.

Let \(W(v)=\int\phi(z)\Phi(z+v)^{798}\,dz\). Then the success is

\[
\frac{1-q+799qW(v)}{10000}.
\]

I independently solved the calibration equation and integrated the winning probability.

| Quantity | Recomputed value | Status |
|---|---:|---|
| \(p\) | 0.0001 | Exact Lean parameter |
| \(r\) | 0.001 | Exact Lean parameter |
| \(r/p\) | 10 | Exact arithmetic |
| \(\eta\) | 0.628784179288 | Lean bounds \(0.62871<\eta<0.63\) |
| \(q\) | 0.795185401398 | Lean bounds \(0.79<q<0.7953\) |
| \(1/\sigma\) | 0.691242542306 | Numerical |
| \(\sigma\) | 1.446670218914 | Exact expression in Lean |
| \(v\) | 0.963155720501 | Lean proves \(v>0.959\) |
| \(W(v)\) | 0.017905593476 | Numerical |
| \(W(0.959)\) | 0.017731039382 | Lean proves \(>0.0166\) |
| Exact-CDF sum over the 60 certificate intervals | 0.016687983924 | Independent numerical check |
| 800-cluster success | 0.001158118956 | Lean proves \(>0.001068\) |
| 400-cluster success | 0.000957776135 | Numerical |

The rational estimates used by the Lean proof imply a lower bound exceeding \(0.0010688086\). The advertised \(0.001068\) is safe.

The earlier report obtained the stronger certificate \(0.001086984457\) using another argument. The Lean certificate is sufficient.

The use of 800 clusters, \(p=10^{-4}\), and \(r/p=10\) agrees with the reported experimental choices. Table 1 gives five or ten iterations. The paper also reports a single-Gaussian approximation to the mixture.

The constructed private dataset contains only two records. It uses specially chosen embeddings and one round. These differences are important for practical interpretation.

**Replacement for lines 17–22**

> The second example has two private records, two secret slots and 800 public clusters of size 100. The attacked secret has 10,000 equiprobable candidate values represented by 799 distinct informative embeddings. Its reconstruction success exceeds 0.001068. The prior, budget ratio and cluster count occur in the experiments. The private dataset, geometry and one-round execution are constructed. The examples establish no reconstruction result for the experimental models or datasets.

**Replacement for lines 92–93**

> Numerical integration gives success approximately 0.001158119 for 800 clusters and 0.000957776 for 400 clusters. The latter value lies below the budget of 0.001. These numerical evaluations are outside the Lean proofs.

The original numerical paragraph is correctly labelled. The replacement limits the conclusion to the evaluated attack.

### 2.10. The repair and adaptive rounds

**Lines 26–27, 68–69, 84–87, 1189–1256, 1266–1269, 1332–1369, 1990–1994. PROBLEM**

The repair proof is mathematically sound.

`dominates_sampledRelease` supplies the central argument. Conditional on the background and a protected sample of size \(\ell\), the joint standardized displacement is at most

\[
\sqrt2\,\ell/\sigma.
\]

Multiplying both standard deviations by \(\sqrt2\) gives the scalar comparison shift \(\ell/\sigma\).

`repaired_release_protected` requires valid rates, bounded public centres, positive scales, \(0<p<1\), scalar calibration and equality of candidate data outside the protected set.

`oneRoundClaim_sqrt_two` additionally assumes \(0<p_s<1\) for every secret. This assumption is outside `OneRoundClaim`.

The optimal-weight proof and minimality of the noise scale are unused in the repair itself. The repair works for any admissible sampling law satisfying the scalar budget.

`secpeRun` releases the full list of count-centre outputs. Its public clusters may depend measurably on previous outputs. The sampling rates, radius and scale remain fixed.

`repaired_run_protected` assumes a `TestBound` for the product of \(T\) scalar experiments. It proves that this scalar calibration transfers to the adaptive joint release.

The product calibration carries genuine content. The theorem does not establish existence of an optimal \(T\)-round noise scale.

The opening incorrectly suggests that the one-round hypotheses suffice unchanged for every \(T\).

**Replacement for lines 26–27 and 68–69**

> For one round, multiplying both noise standard deviations by \(\sqrt2\) restores the reconstruction guarantee under the stated hypotheses and interior prior caps. For \(T\) adaptive rounds, the same factor suffices when the product of \(T\) independent scalar experiments satisfies the reconstruction test budget. Public clusters may depend measurably on the previous releases. Sampling probabilities remain fixed.

**Replacement for lines 84–87**

> Conditional on the background, \(\ell\) sampled protected records have joint standardized displacement at most \(\sqrt2\ell/\sigma\). Increasing both noise scales by \(\sqrt2\) gives domination by the scalar mixture. The reference law is common to the candidate values. Adaptive domination and an affine upper bound on the scalar test-power curve give the reconstruction guarantee.

The affine bound applies to attainable testing power. Calling it an upper bound on the trade-off curve can confuse the two complementary conventions.

### 2.11. Prior art

**Lines 100–106. PROBLEM**

My prior-art verdict is **partly known**.

The exact Gaussian norm calculation follows easily from [Balle and Wang, Theorem 8](https://arxiv.org/html/1805.06530v2). The composition of independent Gaussian contributions follows from [Dong, Roth and Su, Theorem 3.2 and Corollary 3.3](https://arxiv.org/html/1905.02383).

There is also a direct clustering precedent. [FastLloyd](https://arxiv.org/html/2405.02437) accounts separately for a noisy relative sum and a noisy count. Its Gaussian accounting combines their squared parameters. Equal allocation of the squared Gaussian budget immediately gives the familiar \(\sqrt2\) factor for two equally normalized contributions.

The sampled scalar comparison experiment has a precedent in [Hush!, Section 4](https://arxiv.org/html/2506.00201v1).

I repeated searches for the SecPE counterexample, joint Gaussian calibration, secret clustering, reconstruction and corrections. I checked the relevant discussions of [Distributed and Private Textual Data Synthesis from Embeddings](https://arxiv.org/html/2609.10104v2) and [Soft Voting for Policy-Aware Private Data Synthesis](https://arxiv.org/html/2610.11285v1).

I did not find an earlier public report of either indexed reconstruction violation.

#### Maximal leakage

The results of Issa and co-authors are relevant background for the reconstruction objective.

They are especially relevant to `SecretComposition.lean` and the separate additive-composition claim.

The [2022 binary-input result](https://ieeexplore.ieee.org/document/9834392/) and the [2026 adaptive-composition abstract](https://infoscience.epfl.ch/entities/publication/2b05d016-fda7-4d1f-b0b3-752702658d1a) concern composition under leakage constraints. The latter reports exact two-stage results in a nondegenerate regime. I checked the accessible abstracts. I did not establish full-text overlap with the 2026 result.

Here the adaptive proof composes dominating statistical experiments. It uses the complete scalar testing bounds. The maximal-leakage composition results do not supply the missing joint Gaussian analysis.

**Replacement for lines 102–104**

> The Gaussian displacement calculation and the \(\sqrt2\) noise allocation follow easily from established Gaussian mechanism and composition results. FastLloyd previously accounted jointly for noisy cluster sums and counts. Hush! provides a precedent for the sampled Gaussian comparison experiment and indexed reconstruction game. We did not find an earlier report of the two reconstruction violations for SecPE’s joint count and centre release.

## 3. S2. ExactSizeHistogram.lean

### 3.1. What the published theorem covers

**Lines 13–31, 94–116. PROBLEM**

I checked [PE-means v1](https://arxiv.org/html/2606.00342v1), dated 29 May 2026, and [PE-means v2](https://arxiv.org/html/2606.00342v2), dated 2 July 2026.

The theorem numbers in the module are correct.

| Version | Main theorem | Returned output |
|---|---|---|
| v1 | Theorem III.1 | Final centres of Algorithm 1 |
| v2 | Theorem 3.1 | Final centres of Algorithm 1 |

Both versions declare the dataset size and dimension public. Both subsequently define adjacency by adding or removing a record.

Algorithm 2 returns a truncated noisy histogram. The privacy proofs treat the raw Gaussian histogram as the only private access in each iteration.

The module eventually distinguishes the histogram and the centres. It does so after its highlighted failure claim.

The wording “the guarantee as printed fails” is too broad for the formal result. The relevant assertion is the intermediate histogram guarantee relied upon by the proof.

The public-size assumption appears at lines 98, 102 and 109. It needs to appear in the opening.

**Replacement for lines 13–25**

> PE-means v1, Theorem III.1, and v2, Theorem 3.1, concern the final centres returned by Algorithm 1. This file studies the truncated histogram returned by Algorithm 2. Both versions declare the dataset size public and also specify add/remove adjacency. We adopt the latter relation, allowing the size to change between neighbouring datasets. Under either specified completion of the truncation rule, the intermediate histogram guarantee used by the printed proof fails for \(\epsilon=1,\delta=10^{-5}\) at the one-round and sixteen-round calibrations. The Lean results concern histogram disclosure. The separate final-centre analysis appears in the referee report.

**Additional opening sentence**

> Restricting add/remove adjacency to one fixed public size leaves no adjacent pairs. Under replacement adjacency, the exact size is invariant and the raw histogram has sensitivity \(\sqrt2\) whenever two voting regions are reachable.

This qualification is material to both versions.

### 3.2. Literal truncation and output ordering

**Lines 145–159, 196–215, 279–334, 363–379. OK with a prose qualification**

Algorithm 2 has the following operations in both versions.

1. Add Gaussian noise to the single-vote histogram.
2. Sort the noisy counts in descending order.
3. Find the least prefix whose sum is strictly greater than \(N\).
4. Replace all subsequent counts by zero.
5. Return the histogram.

`before` orders counts by decreasing value and resolves ties by candidate index.

`sortedPrefixSum` sums the prefix through a specified candidate.

`truncate` preserves an entry exactly when no earlier prefix has crossed the threshold, provided a crossing exists.

This handles negative noisy counts correctly. A prefix sum may later decrease. The definition retains the first crossing.

`truncate_sort` proves the literal sorted-position formula for `fill = id`.

The keep-none completion follows from the shared crossing branch and `truncate_of_not`.

Both completions are meaningful. The pseudocode gives no instruction when the defining minimum is over an empty set. That event has positive probability.

There is a small output-format distinction.

`truncRelease` returns counts indexed by the original candidates. The pseudocode overwrites the histogram with its sorted order. Weighted clustering needs to preserve the association with the candidates, but the displayed pseudocode leaves that association implicit.

The leak event is invariant under permutations. The counterexample survives either output format.

**Replacement for lines 35–38**

> `truncate` keeps the original candidate indices and selects the shortest descending prefix whose sum exceeds the threshold. `truncate_sort` proves the sorted-position formula for the keep-all completion. Both completions use the same crossing rule. The distinguishing event depends only on the released sum and the existence of a zero entry, so it also applies to a histogram returned in sorted order.

**Replacement for line 111**

> The paper leaves the no-crossing event unspecified. We study two completions, retaining all entries and replacing all entries by zero.

### 3.3. Noise convention and calibration

**Lines 18–20, 39–40, 110, 994–1020. OK**

Both versions display covariance \(\sigma I_n\) in Algorithm 2.

Both privacy proofs describe independent noise with standard deviation \(\sigma\). Their GDP argument uses \(1/\sigma\).

The Lean choice is faithful to the proof convention.

`PrintedNoise` requires a positive \(\mu\) satisfying

\[
\delta_G(\epsilon;\mu)=\delta,\qquad
\sigma=\frac{\sqrt T}{\mu}.
\]

The Gaussian expression agrees with v2 Theorem 2.6 and the calibration step in the proof of Theorem 3.1.

`existsUnique_printedNoise` proves existence and uniqueness for \(\epsilon\geq0\) and \(0<\delta<1\).

The definition also permits \(T=0\), which produces \(\sigma=0\). The substantive release and failure results impose \(T\geq1\) or a positive noise scale.

**Replacement for line 20 and the small-\(\delta\) sentence at lines 21–22**

> For every \(\epsilon>0\) and integer \(T\geq1\), one released histogram fails the calibrated target for all sufficiently small positive \(\delta\). The mechanism uses the standard-deviation convention of the privacy proofs.

**Replacement for line 110**

> The privacy proofs treat \(\sigma\) as the standard deviation. Algorithm 2 displays covariance \(\sigma I_n\). We use the proof convention. Under the literal covariance convention the histogram lower bound applies with standard deviation \(\sqrt{\sigma}\).

### 3.4. The distinguishing event

**Lines 47–54, 443–570, 625–735, 815–941. OK**

`leakEvent` means

\[
E_N=\{y:\ (\exists i,\ y_i=0)
\ \land\ N<\textstyle\sum_i y_i\leq N+1\}.
\]

It requires **at least one zero entry**. It permits several zero entries.

For the larger neighbour, any crossing at threshold \(N+1\) gives a retained sum greater than \(N+1\).

For a failure to cross, the keep-all completion has almost surely no zero coordinate. The keep-none completion has sum zero.

Both give probability zero for \(E_N\).

For the smaller dataset, all \(N\) records vote for one candidate. A sufficient event consists of noise in \((0,1]\) on that candidate and noise at most \(N\) on every other candidate.

Its probability is

\[
\left(\Phi(1/\sigma)-\tfrac12\right)
\Phi(N/\sigma)^{m-1}.
\]

The exact two-candidate expression is

\[
\Phi(1/\sigma)\Phi((N+1)/\sigma)
-\tfrac12\Phi(N/\sigma).
\]

The limiting lower bound follows by allowing arbitrarily large multisets.

The formal assumptions require a nonempty record type and at least two candidates. There is no requirement that the voting map reach two candidates for this counterexample. A constant voting map suffices.

The theorem `delta_ge_of_dp` quantifies over a single mechanism at a fixed \(\sigma\) on the unbounded multiset domain. A sample-size-dependent choice of \(\sigma\) would require a separate analysis.

**Replacement for line 47**

> The event \(E_N\) occurs when at least one released entry is exactly zero and the sum of the released entries lies in \((N,N+1]\).

**Replacement for lines 53–54**

> For every fixed positive noise scale, nonempty record domain and finite candidate set of cardinality at least two, add/remove privacy of the released histogram implies \(\delta\geq\Phi(1/\sigma)-1/2\) for every finite real \(\epsilon\). The proof uses multisets of unbounded size.

**Replacement for lines 80–84**

> With \(N+1\) records, a crossing gives a released sum greater than \(N+1\). Without a crossing, the keep-all completion almost surely has no zero entry, while the keep-none completion has sum zero. With \(N\) records voting for one candidate, noise in \((0,1]\) on that candidate and noise at most \(N\) on the others suffice for the event. The three-candidate proof adds a disjoint family of cases in which the second entry causes the first crossing.

### 3.5. General failure conditions

**Lines 55–57, 86, 1144–1244. PROBLEM**

The stated one-release condition is correct.

\[
3\mu^2\leq2\epsilon.
\]

The general \(T\)-release calibration additionally requires

\[
\sqrt T\leq
\exp\left(
\frac{(\epsilon/\mu-\mu/2)^2-\mu^2}{2}
\right).
\]

`exactSize_printed_fails_small_delta` derives the sufficient interval

\[
0<\delta\leq
\delta_G\left(
\epsilon;\min\left\{1,\frac{\epsilon}{\sqrt T+1}\right\}
\right).
\]

These results establish failure for any tested \(\epsilon'\) at the fixed target \(\delta\).

Line 86 states two inequalities without their domains.

The inequality

\[
\delta_G(\epsilon;\mu)\leq
\mu\phi(\epsilon/\mu-\mu/2)
\]

requires the condition used at lines 1144–1146.

It is false in general. At \(\epsilon=1,\mu=4\), the left side is approximately \(0.9267113\), while the right side is approximately \(0.3451093\).

The second strict inequality requires \(t>0\).

**Replacement for lines 55–57**

> For one release, \(3\mu^2\leq2\epsilon\) suffices for failure at the Gaussian target. For \(T\geq1\), an additional sufficient condition is \(\sqrt T\leq\exp(((\epsilon/\mu-\mu/2)^2-\mu^2)/2)\). In particular, the failure holds for every positive target \(\delta\) up to \(\delta_G(\epsilon;\min\{1,\epsilon/(\sqrt T+1)\})\).

**Replacement for line 86**

> For \(\mu>0\) and \(\mu^2\leq2\epsilon\), the proof uses \(\delta_G(\epsilon;\mu)\leq\mu\phi(\epsilon/\mu-\mu/2)\). For \(t>0\), it uses \(\Phi(t)-1/2>t\phi(t)\).

### 3.6. The loop and the counterexample

**Lines 42–43, 62–63, 1360–1381, 1422, 1524–1610. PROBLEM in the description**

`Iteration` contains a candidate count `m`, a state-dependent voting map, a threshold, a completion and a Markov kernel.

The number `m` belongs to the iteration object. It can vary between entries in the list. It cannot depend directly on the current random state.

Algorithm 1 in v2 changes \(L\) depending on the noisy histogram. This changes the next population size. The formal loop does not instantiate that adaptive population rule.

Version 1 contains an additional issue. Its population update uses \(N\sigma^2\) in the denominator. Under varying-size adjacency, this is another dependence on the exact private size. Version 2 uses \(k(L+1)\sigma^2\).

The abstract loop has meaningful content. It proves a generic composition result for the specified class of iterations. Calling it the full loop of Algorithm 1 overstates the formalization.

#### `runLoop_exactSize_fails`

The witness is precise.

| Component | Formal witness |
|---|---|
| State | Two real-valued histogram entries |
| Initial law | Point mass at zero |
| Voting map | Constant candidate zero |
| Completion | Keep all |
| First iteration | Store the truncated histogram |
| Remaining fifteen iterations | Keep the previous state |
| Final observation | First truncated histogram |

`runLoop_record`, line 1563, proves that this loop has exactly the same output law as `exactSizeRelease`.

`runLoop_record_fails` covers both completions. `runLoop_exactSize_fails` selects the keep-all witness.

The witness meets every requirement of the abstract existential theorem. The subsequent iterations intentionally preserve the first disclosure. There is no weighted clustering or final-centre computation in this example.

**Replacement for lines 42–43**

> `Iteration` and `runLoop` formalize a class of adaptive histogram procedures with a prescribed candidate count for each iteration. Voting rules may depend on the public state. A Markov kernel updates the state using the truncated histogram. The file does not instantiate the complete population update or weighted clustering procedure of Algorithm 1.

**Replacement for lines 62–63**

> A sixteen-iteration example stores the first exact-size truncated histogram and preserves it for the remaining fifteen iterations. Its final state violates \((1,10^{-5})\)-DP at the sixteen-round calibration. This is a histogram disclosure example.

**Additional modelling-table row**

> The iteration list fixes each histogram dimension in advance. The state-dependent population-size rule of Algorithm 1 is outside the instantiated loop. Version 1 also uses the exact size in its population update.

### 3.7. Public and noisy threshold repairs

**Lines 26–28, 69–76, 962–986, 1442–1519, 1620–1668. PROBLEM in the scope**

The one-release results are correct.

A fixed public threshold is a measurable post-processing operation. Using the sum of the noisy counts is also post-processing.

`runLoop_gdp` requires three substantive premises.

* The initial state is \(\mu_0\)-GDP.
* Every relevant vote histogram has sensitivity bounded by \(\Delta\).
* The threshold, viewed as a function of the state, is identical on adjacent datasets.

It concludes

\[
\sqrt{\mu_0^2+T(\Delta/\sigma)^2}\text{-GDP}.
\]

`runLoop_public_dp` uses a data-independent initial probability law and public state-dependent thresholds.

`runLoop_noisySize_gdp` releases one independent Gaussian estimate of the size. Its bound is

\[
\sqrt{\frac1{\sigma_0^2}+\frac T{\sigma^2}}\text{-GDP}.
\]

Adding this size release incurs an additional privacy cost. A target guarantee requires a joint calibration.

`runLoop_replace_dp` correctly uses the exact size under replacement adjacency. It scales the printed histogram noise by \(\sqrt2\).

**Replacement for lines 26–28**

> The raw Gaussian histogram retains the stated add/remove guarantee. Every loop in the formalized class with a data-independent initial law and public state-dependent thresholds satisfies the target at the printed calibration. A separately released noisy size can also supply the threshold, with its privacy cost included in the composition.

**Replacement for lines 71–73**

> If the initial state is \(\mu_0\)-GDP, every vote histogram has sensitivity at most \(\Delta\), and threshold functions agree on adjacent datasets, the formalized loop is \(\sqrt{\mu_0^2+T(\Delta/\sigma)^2}\)-GDP. With one independent noisy size of standard deviation \(\sigma_0\), the add/remove bound is \(\sqrt{1/\sigma_0^2+T/\sigma^2}\).

### 3.8. Replacement sensitivity and necessity

**Lines 74–76, 1620–1650. PROBLEM**

The formal result is correct.

Replacing one record changes the histogram by \(e_i-e_j\) when the records vote for different candidates. Its norm is \(\sqrt2\).

When the voting map is constant, every replacement leaves the histogram unchanged. The exact sensitivity is zero.

`noisyHist_replace_gdp_iff` explicitly requires

```lean
hv : ∃ x x', vote x ≠ vote x'
```

The module omits this hypothesis.

The necessity result concerns the raw Gaussian histogram. The loop theorem provides a sufficient repair for the eventual processed output.

**Replacement for lines 74–76**

> Under replacement adjacency the histogram sensitivity is at most \(\sqrt2\). It equals \(\sqrt2\) whenever two records can vote for different candidates. Under that hypothesis the raw noisy histogram is \(\mu\)-GDP exactly when \(\mu\geq\sqrt2/\sigma\). The formalized loop may use the exact size and attains the target guarantee with noise \(\sqrt2\) times the printed scale.

### 3.9. Independent numerical checks

I solved the analytic Gaussian calibration equation independently using numerical root finding. I evaluated the relevant Gaussian probabilities and integrated the three-candidate limit.

| Quantity | Recomputed value | Module status |
|---|---:|---|
| \(\delta_G(1;0.265)\) | \(8.2535268612\times10^{-6}\) | Lean lower endpoint check |
| \(\delta_G(1;0.27)\) | \(1.1269803625\times10^{-5}\) | Lean upper endpoint check |
| Calibrated \(\mu\) | 0.268051123211 | Numerical, correctly labelled |
| \(T=1\), \(\sigma\) | 3.730631634816 | Numerical, correctly labelled |
| \(T=16\), \(\sigma\) | 14.922526539264 | Numerical, correctly labelled |
| \(T=1\), limiting histogram deficit | 0.105670016272 | Lean proves \(>0.1\) |
| \(T=16\), limiting histogram deficit | 0.026714235768 | Lean proves \(>0.026\) |
| Three candidates, large \(N\), \(T=16\) | 0.039784077537 | Numerical, correctly labelled |
| Replacement deficit at \(\epsilon=1\) | 0.000798105163 | Numerical, correctly labelled |
| Replacement \(\epsilon\) at \(\delta=10^{-5}\) | 1.465169960355 | Numerical, correctly labelled |
| \(N=1,\sigma=5\), two-bin event | 0.090029552886 | Lean proves \(>2/25\) |
| Raw \(\delta_G(1;1/5)\) | \(1.7546333319\times10^{-8}\) | Lean proves \(\leq10^{-5}\) |
| \(\delta_G(1;\sqrt{2/3})\) | 0.067836328604 | Numerical, correctly labelled at line 1213 |
| Experimental \(5000^{-1.1}\) | 0.000085336140129 | External experimental convention |

For the three-candidate limit I evaluated

\[
\Phi(1/\sigma)-\frac12+
\int_{-\infty}^{0}\phi(z)
\left[
\Phi(1/\sigma-z)^2-\Phi(-z)^2
\right]\,dz.
\]

The 26-box certificate also checks independently. For \(14<\sigma\leq15.1\), the constants used in the formal proof give

\[
0.02635(0.9999)^2+
26(0.0079)^2/2
=
0.0271560602635.
\]

For \(0<\sigma\leq14\), the separate bound is

\[
0.0284(0.9999)^2=0.028394320284.
\]

The certified \(0.027\) claim is safe.

The numerical replacement calculation represents the worst-case Gaussian transcript with the replacement sensitivity attained in every round.

**Replacement for lines 91–92**

> At the printed calibration, numerical evaluation of the worst-case replacement Gaussian transcript gives \(\delta\approx0.000798105\) at \(\epsilon=1\), or \(\epsilon\approx1.46517\) at \(\delta=10^{-5}\). These values are upper bounds for subsequent processing.

### 3.10. Version-specific verdicts and practical relevance

**Lines 94–116. PROBLEM**

Line 98 mentions only the keep-all completion. The formal results now cover both completions.

Line 100 refers to “the pair of this file.” The file contains several pairs. The earlier report’s small final-centre privacy-loss calculation concerns a specific construction, described at lines 587–633 of that report.

Line 101 can be read as attributing replacement adjacency directly to the printed theorem. The paper expressly uses add/remove adjacency.

The following text gives the precise distinctions.

| Existing lines | Proposed replacement sentence |
|---|---|
| 98 | “For both versions, under varying-size add/remove adjacency, the intermediate histogram guarantee fails for both the keep-all and keep-none completions.” |
| 99 | “The referee report gives a separate final-centre counterexample under a specified implementation and initialization. That construction is outside this Lean file.” |
| 100 | “For the particular one-round, two-candidate, same-bin example with \(N=5000\) and the keep-all completion, the referee report obtains a small final-centre privacy-loss bound.” |
| 101 | “Under the alternative fixed-size replacement interpretation, the sensitivity-one calculation fails when a replacement moves a vote between candidates.” |
| 102 | “On a domain restricted to a fixed size, the printed add/remove relation has no adjacent pairs.” |
| 113 | “The histogram examples use two or three candidates. For one cluster, two initial candidates correspond to \(L=2\) in v1 and \(L=1\) in v2.” |

The experiments use \(\delta=N^{-1.1}\), as reported in [v2, Section 4.1](https://arxiv.org/html/2606.00342v2).

The reference target \(10^{-5}\) is therefore an illustrative calibration. The repeated-record configurations are constructed examples. The separate final-centre construction in the earlier report uses extremely high dimension.

The measured clustering losses remain empirical results.

### 3.11. Prior art

**Lines 123–129. OK with a more direct citation**

I repeated searches for the histogram truncation event, exact-size access, privacy corrections, add/remove adjacency and errata.

I did not find an earlier public report of this particular event in PE-means.

The replacement calculation is well established.

[Zero-Budget Denoising, Section 3](https://arxiv.org/html/2612.29134v1) explicitly uses public fixed size and replacement sensitivity \(\sqrt2\). Its version history confirms the submission date of 17 December 2026.

[Soft Voting for Policy-Aware Private Data Synthesis, Corollary 5.3](https://arxiv.org/html/2610.11285v1) gives an even closer result. Its hard-vote sensitivity is exactly \(\sqrt2\) when a protected edge crosses a voting boundary and zero otherwise.

Earlier, [Scalable Private Learning with PATE, Proposition 8](https://arxiv.org/html/1802.08908v1), used the two-coordinate change for Gaussian vote aggregation. [Privacy-Preserving In-Context Learning for Large Language Models, Theorem 3](https://arxiv.org/html/2305.01639v2), explicitly identified the same vote sensitivity.

The local precedent at `DPLean/Literature/Alignment.lean`, lines 633–638 and 870–875, is correctly cited.

**Replacement for lines 125–129**

> We did not find an earlier public report of this exact-size truncation event. The replacement sensitivity of hard voting is known. PATE, Proposition 8, and the Gaussian voting analysis of Wu et al., Theorem 3, account for changes to two counts. Soft Voting, Corollary 5.3, gives the exact boundary-crossing criterion. Zero-Budget Denoising explicitly uses the fixed-public-size interpretation for private evolution. The threshold repairs use standard Gaussian composition and post-processing.

## 4. S4. GaussianWinnerSup.lean

### 4.1. Is `winProb` really the winner law?

**Lines 12–19, 390–399, 794–809. OK**

`DPLean/Selection/GaussianVote.lean`, lines 180–181, defines `winProb` using strict inequalities against every other noisy count.

Its theorem `sum_winProb`, lines 235 onward, proves that these strict-win probabilities sum to one for \(K\geq1,\sigma>0\).

`argmax_law_eq_winProb` assumes a measurable selection function satisfying

```lean
∀ y i, y i ≤ y (sel y)
```

This is exactly the maximum-selection condition.

Each strict-win event is contained in the event that the selector chooses that candidate. Both families of probabilities sum to one. The pointwise inequalities therefore become equalities.

This establishes the law for every measurable tie-breaking rule.

`winnerDelta` uses the finite hockey-stick divergence. Its imported definition at `DPLean/Selection/BoxNoDominatingPair.lean`, line 101, is the sum of positive parts.

`winnerDelta_isGreatest` maximizes over all subsets of candidate indices. Every possible event observed from the winner is included.

There is no release of the winning score, margin, noisy histogram or ordering.

**Replacement for lines 12–14**

> Let \(K\geq1\) and \(\sigma>0\). The mechanism adds independent \(N(0,\sigma^2)\) noise to the \(K\) counts and releases the index of a largest noisy count. `argmax_law_eq_winProb` proves that every measurable rule for selecting a maximum has the same law.

**Replacement for lines 17–19**

> For a nonzero displacement with Euclidean norm \(d\), the full noisy vector has profile \(\delta_G(\epsilon;d/\sigma)\). Identical input vectors have profile zero for \(\epsilon\geq0\).

The positive-displacement qualifier is needed for the displayed expression containing division by \(\mu\).

### 4.2. Adjacencies and extremum sets

**Lines 550, 814, 964–1018, 1053–1163, 1169–1270. OK**

I checked every `IsGreatest` and `IsLUB` in the file.

| Theorem | Set and quantifiers | Verdict |
|---|---|---|
| `winnerDelta_isGreatest`, 394 | All winner events for one ordered input pair | OK |
| `oneCountValues_isLUB`, 1000 | Union over \(K\), arbitrary real counts, one coordinate changing by at most \(\Delta\), both directions | OK |
| `oneCountValues_two_isGreatest`, 1053 | Exactly two real-valued counts with one coordinate change | OK |
| `added_vote_isLUB`, 1096 | All natural histograms and added-vote coordinates, larger histogram first | OK |
| `removed_vote_isLUB`, 1109 | All natural histograms and added-vote coordinates, smaller histogram first | OK |
| `voteValues_isLUB`, 1123 | Union over \(K\), natural histograms, either direction of one added vote | OK |
| `l2Values_two_isGreatest`, 1186 | Exactly two real-valued counts, arbitrary displacement of norm at most \(\Delta\) | OK |
| `l2Values_isGreatest`, 1200 | Union over \(K\) of the real Euclidean-change sets | OK |
| `l2Values_isLUB_of_two_le`, 1247 | At each fixed \(K\geq2\), all real counts and all admissible Euclidean displacements | OK |

`VoteAdj` is defined in `GaussianVote.lean`, line 502. It requires a difference of exactly one in one coordinate.

`OneCountAdj` allows arbitrary real counts and signed changes satisfying \(|d|\leq\Delta\). It includes zero displacement.

`L2Adj` permits changes in any number of coordinates under a joint norm bound.

Every intended set with \(K\geq1\) is nonempty. The two-coordinate constructions explicitly exhibit the required maxima.

There is an edge case at \(K=0\).

`oneCountValues 0` and `voteValues 0` are empty. I confirmed both identities in the scratch copy, lines 1355–1356. The real `sSup` convention gives zero. The proof explicitly handles this case at lines 985–989 and 592.

The zero-candidate case does not affect any stated sharp supremum. It is a formal convenience with no winner mechanism.

At \(K=1\), every winner distribution is constant. The strict inequality is genuine and immediate.

### 4.3. Integer histograms and the unrestricted supremum

**Lines 37–48, 764–788, 993–1049, 1078–1163. OK**

The sharpness construction is faithful to Section 4 of the earlier report.

One distinguished candidate receives \(a\) votes of weight \(\Delta\). The remaining \(m\) candidates have count zero.

The proof chooses \(m\) so that

\[
1\leq m\Phi(-x)\leq2.
\]

The maximum of the competing Gaussian noises then concentrates around \(x\).

The two directions use different target thresholds. This matters because the divergence is directed.

`exists_votes_gt` establishes arbitrarily close approximations for both directions. Setting \(\Delta=1\) supplies natural-number histograms.

`voteValues_isLUB` includes explicit nonattainment. `winner_dp_iff` quantifies over every candidate count, both neighbouring directions and every output event.

The candidate count, histogram and maximizing event may depend on \(\epsilon\). The result is pointwise in \(\epsilon\).

`tendsto_winnerProfile` proves convergence along all sufficiently large \(K\) for real-valued one-coordinate changes. The integer theorem establishes the unrestricted supremum. It does not separately establish convergence of the integer supremum along every \(K\).

**Replacement for lines 39–48**

> For one real count changing by at most \(\Delta\), the supremum at every fixed \(K\geq1\) is strictly below \(\delta_G(\epsilon;\Delta/\sigma)\). As \(K\) tends to infinity, these real-count suprema converge to that Gaussian value. For natural histograms with one added or removed vote, each direction separately has the unattained supremum \(\delta_G(\epsilon;1/\sigma)\) over all candidate counts and histograms. Consequently the winner admits a smaller deficit at every fixed \(K\), while the uniform bound over all \(K\) equals the full-histogram bound. For two real counts with one coordinate changing by at most \(\Delta\), the attained maximum is \(\delta_G(\epsilon;\Delta/(\sqrt2\sigma))\).

### 4.4. A stronger fixed-candidate bound

**Lines 39–41, 562–603, 96–107. PROBLEM for novelty wording**

The explicit bound in the file is correct.

It uses anti-concentration of the largest competing Gaussian count and strict maximality of `cutGain`.

There is a shorter proof of strictness. It also gives a stronger bound.

For \(K\geq2\), let

\[
P=I-\frac1K\mathbf1\mathbf1^\top.
\]

Subtracting a common scalar from every count preserves the winner for every realization of the noise.

For a change of one coordinate,

\[
\|P(de_i)\|_2
=
|d|\sqrt{1-\frac1K}.
\]

Apply the ordinary Gaussian upper bound to the centred counts. This yields

\[
\boxed{
\delta_{\rm winner}(\epsilon)
\leq
\delta_G\left(
\epsilon;
\frac{\Delta}{\sigma}\sqrt{1-\frac1K}
\right).
}
\]

Strict monotonicity of the Gaussian profile gives the fixed-candidate gap immediately.

I formalized this argument independently in the scratch copy at lines 1358–1394. Lean accepted `audit_centered`. Its axiom list is exactly the standard three axioms.

The proof uses translation invariance of `winProb` and `winnerDelta_le_gaussProfile`. It requires no anti-concentration result.

For \(\sigma=2,\epsilon=1/2,\Delta=1\), the comparison is as follows.

| \(K\) | Bound proved in the project file | Centring bound verified in scratch |
|---:|---:|---:|
| 2 | 0.043410989715 | 0.015954121243 |
| 10 | 0.052266287628 | 0.044907085589 |

At \(K=2\) the centring bound is exact for real counts.

I searched again for earlier explicit statements using centring, translation invariance, Gaussian report-noisy-max and histogram projection. I did not find this precise fixed-\(K\) statement in the inspected sources.

Its mathematical difficulty warrants the verdict **follows easily from** Gaussian sensitivity and translation invariance.

The unrestricted integer lower bound retains a separate novelty claim.

**Replacement for the strictness part of lines 105–107**

> We did not find an earlier statement of the sharp unrestricted supremum for integer add/remove histograms. Strict improvement at a fixed candidate count also follows easily from translation invariance of the winner and the Gaussian sensitivity bound applied to centred counts. This file gives an independent proof using anti-concentration.

### 4.5. General Euclidean changes

**Lines 50–54, 1186–1270. OK**

The general Euclidean upper bound is the full Gaussian profile at \(\Delta/\sigma\).

At two candidates the extremal displacement is

\[
\left(\frac{\Delta}{\sqrt2},-\frac{\Delta}{\sqrt2}\right).
\]

Its norm is \(\Delta\). The noisy difference has variance \(2\sigma^2\). The mean change in that difference is \(\sqrt2\Delta\).

The remaining free shift of the difference can be chosen to put the argmax decision boundary at the optimal Gaussian likelihood-ratio threshold.

`l2Values_two_isGreatest` proves actual attainment.

For \(K>2\), the file introduces additional counts tending to \(-\infty\). The two distinguished candidates then have limiting selection probabilities equal to their binary probabilities.

`l2Values_isLUB_of_two_le` proves a supremum for every fixed \(K\geq2\). It contains no assertion that the supremum is attained for \(K>2\).

The centring argument explains why there is no strict improvement in the Euclidean supremum. The binary extremal displacement already has coordinate sum zero.

**Replacement for lines 50–54**

> Under general real-valued changes of Euclidean norm at most \(\Delta\), two candidates attain the full Gaussian value \(\delta_G(\epsilon;\Delta/\sigma)\). For every fixed \(K\geq2\), this value is the supremum. The proof for larger \(K\) uses a sequence of increasingly disadvantaged additional candidates. Attainment is established at \(K=2\).

### 4.6. Moved votes

**Lines 56–58, 92, 1276–1324. OK**

`moved_vote_le` compares the two histograms

\[
n+e_a,\qquad n+e_b,\qquad a\neq b.
\]

The common background \(n\) is real-valued. Their displacement has norm \(\sqrt2\).

`moved_vote_attained` proves the exact identity

\[
D_{e^\epsilon}
\left(
M_\sigma(1,\epsilon\sigma^2)
\parallel
M_\sigma(0,1+\epsilon\sigma^2)
\right)
=
\delta_G(\epsilon;\sqrt2/\sigma).
\]

The counts are nonnegative for the stated range \(\epsilon\geq0\).

`added_bound_lt_moved_vote` supplies the natural-number instance when \(\epsilon\sigma^2\) is a natural number. The integer condition is sufficient for this witness.

For nonintegral \(\epsilon\sigma^2\), the file establishes the upper bound on natural histograms. It leaves their exact supremum open.

The result is a sharp one-release hockey-stick comparison. It does not establish a single binary experiment attaining every point of the Gaussian trade-off curve simultaneously.

**Replacement for lines 56–58**

> For one moved vote, the universal bound is \(\delta_G(\epsilon;\sqrt2/\sigma)\). Two real-valued counts attain it at \((1,\epsilon\sigma^2)\) and \((0,1+\epsilon\sigma^2)\). When \(\epsilon\sigma^2\) is an integer, these are natural histograms and their divergence exceeds the add/remove bound \(\delta_G(\epsilon;1/\sigma)\).

### 4.7. The scalar threshold argument

**Lines 71–81, 118–195, 432–473, 643–788. PROBLEM in the explanation**

`cutGain` is the signed gain

\[
\Phi(t+\mu)-e^\epsilon\Phi(t).
\]

`posGain` takes its positive part.

The argument for an increased count uses the positive part of the gain. The opposite directed comparison uses the reflected argument \(-t-\Delta/\sigma\).

`cutGain` has a unique maximum at

\[
t_*=-\epsilon/\mu-\mu/2.
\]

The anti-concentration estimate is valid for \(K\geq2\). The proof separately handles \(K=1\).

The sharpness paragraph uses \(x=a/\sigma-t\). This is the unit-vote specialization. The general weighted statement uses \(x=\Delta a/\sigma-t\).

The displayed Gaussian tail inequality requires a nonnegative increment.

**Replacement for lines 71–81**

> For a one-coordinate change of size \(0\leq d\leq\Delta\), condition on the other noisy counts. The resulting binary comparison has probabilities \(\Phi(t)\) and \(\Phi(t+d/\sigma)\). The two directed divergences are bounded by expectations of the positive parts of `cutGain` at \(t\) and at the reflected threshold \(-t-\Delta/\sigma\), using \(\mu=\Delta/\sigma\). For \(K\geq2\), the competing maximum supplies the anti-concentration bound. For sharpness with votes of weight \(\Delta\), set \(x=\Delta a/\sigma-t\) and \(m=\lceil1/\Phi(-x)\rceil\). The proof uses \(\Phi(-(x+s))\leq e^{-sx}\Phi(-x)\) for \(s\geq0\).

### 4.8. Numerical reproduction

**Lines 60–65. PROBLEM in rounding terminology**

I independently integrated

\[
W_K(a)=
\int_{\mathbb R}
\phi(z)\Phi(z+a/\sigma)^{K-1}\,dz.
\]

For each integer \(0\leq a\leq40\), I evaluated both directions of the comparison between the distinguished counts \(a\) and \(a+1\).

Symmetry among the remaining candidates reduces the directed divergences to the two binary event calculations.

All the advertised decimal values reproduce.

| Quantity | Recomputed value | Printed value |
|---|---:|---:|
| Complete histogram, one added vote | 0.052440323288 | 0.052440 |
| Family maximum, \(K=2\) | 0.015091504269 | 0.015092 |
| Family maximum, \(K=100\) | 0.042143408472 | 0.042143 |
| Family maximum, \(K=2000\) | 0.045665116208 | 0.045665 |
| Family maximum, \(K=10^6\) | 0.048507461704 | 0.048507 |
| Two real counts, one-coordinate change | 0.015954121243 | 0.015954 |
| Explicit upper bound, \(K=2\) | 0.043410989715 | 0.043411 |
| Explicit upper bound, \(K=10\) | 0.052266287628 | 0.052266 |
| Moved-vote profile | 0.123724879557 | 0.123725 |

The maximizing family members are as follows.

| \(K\) | Background count \(a\) | First histogram in the directed comparison |
|---:|---:|---|
| 2 | 4 | Smaller |
| 100 | 2 | Larger |
| 2000 | 4 | Larger |
| \(10^6\) | 7 | Larger |

The numerical paragraph is explicitly labelled as numerical. That is correct.

The sentence describing all its displayed numbers as lower bounds is inaccurate. In particular, \(0.015092\) is larger than the achieved \(0.015091504269\). The printed \(K=10\) upper bound also rounds downward.

**Replacement for lines 60–65**

> For \(\sigma=2,\epsilon=1/2\) and one added or removed vote, the following values are numerical approximations. The full Gaussian profile is approximately 0.0524403233. Searching both directions with one populated bin and integer background counts from 0 through 40 gives achieved deficits of approximately 0.0150915043, 0.0421434085, 0.0456651162 and 0.0485074617 for \(K=2,100,2000,10^6\), respectively. The underlying achieved deficits provide lower bounds. For two real counts with one coordinate changing by at most one, the exact formula evaluates to approximately 0.0159541212. The explicit upper-bound formula evaluates to approximately 0.0434109897 and 0.0522662876 at \(K=2\) and \(K=10\). For one moved vote the Gaussian profile is approximately 0.1237248796.

At these parameters \(\epsilon\sigma^2=2\). The moved-vote value is attained by the integer histograms \((1,2)\) and \((0,3)\).

### 4.9. Prior art and published privacy comparisons

**Lines 88–107. PROBLEM**

I repeated searches through 24 December 2026 for Gaussian report-noisy-max, GNMax, private voting, private selection, binary Gaussian aggregation, sign compression, \(f\)-DP, privacy profiles and tight lower bounds.

The earlier report’s three references are appropriate. Their scopes need to remain explicit.

| Source | Relevant result |
|---|---|
| [On the Privacy of Selection Mechanisms with Gaussian Noise, Theorem 8](https://arxiv.org/html/2402.06137v2) | Pure-DP analysis of Gaussian report-noisy-max with bounded query ranges. |
| [Privacy Profiles for Private Selection, Theorems 3.2 and 3.3](https://arxiv.org/html/2402.06701) | Hockey-stick upper bounds for more general noisy selection problems. |
| [Beyond Laplace and Gaussian, Theorem 2 and Appendix C.3](https://arxiv.org/html/2506.12553v2) | Generalized Gaussian private argmax. The proof uses monotonicity under addition and bounded coordinate changes. |
| [Scalable Private Learning with PATE, Proposition 8](https://arxiv.org/html/1802.08908v1) | Data-independent GNMax Rényi bound \(\lambda/\sigma^2\), with a teacher changing two vote counts. |
| [Privacy-Preserving In-Context Learning for Large Language Models, Theorem 3](https://arxiv.org/html/2305.01639v2) | Gaussian noisy voting through the full noisy histogram and replacement sensitivity \(\sqrt2\). |
| [Tight and Practical Privacy Auditing for Differentially Private In-Context Learning, v1, Lemma III.1 and Appendix D](https://arxiv.org/html/2511.13502v1) | Binary Gaussian vote differences and the corresponding threshold test probabilities. |
| [Privacy Amplification for the Gaussian Mechanism via Bounded Support](https://arxiv.org/html/2403.05598) | Gaussian sign compression, per-instance Rényi analysis and Fisher information. |
| [Balle and Wang, Theorems 5 and 8](https://arxiv.org/html/1805.06530v2) | Exact Gaussian hockey-stick characterization and calibration. |
| [Gaussian Differential Privacy, Theorem 2.7 and Section 3](https://arxiv.org/html/1905.02383) | Gaussian testing, sensitivity and composition. |

The Xia, Liu and Xiong paper is especially relevant to the extensions.

Its v1 appendix considers binary vote counts of the form

\[
(k,T-k),\qquad(k-b,T-k+b).
\]

The two noisy differences have variance \(2\sigma^2\). The standardized mean difference is \(2b/(\sqrt2\sigma)\).

It also writes the true-positive and false-positive probabilities of the threshold-at-zero decision. Setting \(b=1\) supplies the binary moved-vote experiment used by the Lean result.

The Lean witness chooses a background difference depending on \(\epsilon\), so that the binary winner event attains the optimal Gaussian hockey-stick value.

This is an easy consequence of that binary calculation and Gaussian hypothesis testing.

#### Individual novelty verdicts

| Result | Verdict |
|---|---|
| Gaussian full-vector upper bound | Known |
| Conditioning on the competing counts | Partly known |
| Exact binary Gaussian difference law | Known |
| Exact real one-coordinate maximum for \(K=2\) | Follows easily from binary Gaussian testing |
| General \(L_2\) maximum for \(K=2\) | Follows easily from the optimal Gaussian half-space test |
| General \(L_2\) supremum for every fixed \(K\geq2\) | Follows easily from the binary construction and a limiting argument |
| Moved-vote \(\sqrt2/\sigma\) upper bound | Known |
| Moved-vote attainment at the specified integer parameters | Follows easily from the binary calculation |
| Uniform strictness for fixed \(K\) under one-coordinate changes | Follows easily from centring and Gaussian sensitivity |
| Explicit anti-concentration bound in the file | We did not find this exact bound in the inspected sources |
| Sharp unattained supremum over integer add/remove histograms | We did not find an earlier statement in the inspected sources |
| Separate sharpness in both ordered directions | We did not find an earlier statement in the inspected sources |

#### Comparison with claims of better or equal privacy

The data-processing guarantee is valid under each adjacency when the complete-histogram sensitivity is calculated for that adjacency.

A winner-only release can have better privacy for a fixed count configuration. Data-dependent GNMax accounting specifically exploits this.

For one added or removed vote, the present fixed-\(K\) result establishes a uniform strict improvement in the one-release hockey-stick deficit.

For unbounded \(K\), the exact add/remove envelope returns to the Gaussian value.

For general Euclidean changes, the binary example attains the full Gaussian value. For one moved vote, the same phenomenon occurs at the specified integer parameters.

A fixed-order Rényi improvement is compatible with equality of the pointwise hockey-stick envelope. The maximizing configurations may depend on the divergence and its parameter.

`GaussianVote.lean`, lines 480–508, supplies the binary moment comparison and Gaussian upper bound. Those two theorems by themselves establish non-strict inequalities. The current module correctly labels its comment about possible Rényi savings as outside its Lean results.

**Replacement for lines 94–107**

> The privacy analysis of Gaussian noisy selection is partly known. Lebensold, Precup and Balle study bounded-range Gaussian report-noisy-max. Privacy Profiles for Private Selection gives hockey-stick upper bounds for more general selection problems. Beyond Laplace and Gaussian studies dimension-independent private argmax guarantees under monotone count changes. PATE and the Gaussian voting analysis of Wu et al. account for the two-coordinate displacement of a moved vote. Xia, Liu and Xiong derive the binary Gaussian difference law and winner probabilities. The binary extremal values and the general Euclidean construction follow easily from Gaussian hypothesis testing. Strict improvement for one changed coordinate at fixed \(K\) also follows from centring the counts. We did not find an earlier statement of the sharp unattained supremum over integer add/remove histograms or of sharpness in each ordered direction separately.

## 5. Numbers and publication labels

The following classification covers the numerical claims in the module docstrings.

| File and lines | Classification |
|---|---|
| S3, 15–18 | Exact input parameters and certified strict inequalities. |
| S3, 20–21 | Experimental parameters from the paper. The attribution is explicit. |
| S3, 55–67 | Exact formulas, example parameters and certified rate bounds. The sharpness sentence needs the normalization qualification in Section 2.6. |
| S3, 80–82 | Exact constructed displacement. The 800-cluster attack additionally requires the representative-index qualification. |
| S3, 92–93 | Numerical values correctly labelled outside Lean. |
| S2, 13–14 | Version dates verified against the publication history. |
| S2, 20–30 | Certified target failures and an explicitly attributed experimental convention. |
| S2, 49–65 | Exact formulas and certified bounds, subject to the domains identified above. |
| S2, 69–76 | Exact composition and sensitivity formulas. Attainment needs the reachable-region condition. |
| S2, 84 | The 26 disjoint boxes occur in the actual Lean proof. |
| S2, 90–92 | Numerical values correctly labelled outside Lean. |
| S4, 23–58 | Exact sensitivity constants, extrema and witnesses. The adjacency qualifiers are essential. |
| S4, 60–65 | All decimal evaluations are labelled numerical. The rounded-bound terminology needs replacement. |
| S4, 71–84 | Mathematical constants verified against the formal arguments. The weighted sharpness formula and tail inequality need the qualifications above. |

I found no unlabelled empirical decimal presented as a Lean-certified numerical evaluation in the three module docstrings. The material numerical wording issue is the distinction between a rounded approximation and a directed certified bound in `GaussianWinnerSup.lean`, lines 60–65.