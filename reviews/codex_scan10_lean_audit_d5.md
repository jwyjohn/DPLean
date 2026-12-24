# codex review (lean audit d5: noisy power iteration, profile of private tuning), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| P2. Lean verification | OK | All 17 main declarations pass the axiom checks. |
| P2. Algorithm 2 and noise calibration | OK | The implementation reproduces the intended algorithm and calibration formula. |
| P2. Equation number | PROBLEM | The current arXiv HTML numbers the calibration inequality (21). The docstring calls it (11). |
| P2. Adjacency | PROBLEM | Theorem 5.2 leaves matrix adjacency unspecified. The bounded-domain interpretation is defensible and requires explicit qualification. |
| P2. Input rank and sign convention | PROBLEM | The opening omits two relevant modelling choices. |
| P2. Normalized counterexample | OK | The proof concerns the actual returned pair. All three certified violations are genuine. |
| P2. Experimental relevance | PROBLEM | The total budgets are identified correctly. The experimental per-call budgets remain unknown. |
| P2. General GDP repair | PROBLEM | The theorems are correct. The prose omits the Bessel condition in one material claim. |
| P2. Explanation of the randomized test | PROBLEM | The density comparison requires conditioning on the sign. The stochastic comparison needs more precise wording. |
| P2. Numerical calculations | OK | All displayed numerical approximations and upward-rounded multipliers reproduce. |
| P2. Classical Gaussian failure at 9 | PROBLEM | The claim is correct. Its formal verification status needs clarification. |
| P2. Prior art | PROBLEM | The partly known verdict is appropriate. Two relevant calibration precedents are missing. |
| H2. Lean verification | OK | All 36 main declarations checked use only standard axioms. |
| H2. Selection mechanism and ties | OK | The definition implements independent geometric repetition with uniform tie-breaking. |
| H2. Maximum and least-parameter statements | OK | The sets have the intended quantifiers and genuine witnesses. |
| H2. Scope of the general statement | PROBLEM | The prose needs the universe restriction and the nonnegative target-delta condition. |
| H2. Three regimes | OK | The formulas, thresholds and boundary values agree with the referee report. |
| H2. Description of optimal orders | PROBLEM | The prose overstates what is established about the form of every optimizer. |
| H2. Rational example | OK | Exact independent evaluation gives \(260/343\). |
| H2. Theorem 3 formula | OK | The Lean expression agrees with the geometric specialization of the published accountant. |
| H2. Interpretation of Theorem 3 | PROBLEM | The comparison needs clearer statements about the class envelope, score assumptions and applicability. |
| H2. Numerical advantages | PROBLEM | The numbers reproduce. The distinction between exponential factors and epsilon savings needs emphasis. |
| H2. Proof description | PROBLEM | The integral multiplier is missing. One parameter-dependence claim is false. |
| H2. Distinct scores | PROBLEM | The nonattainment claim requires a finite alphabet with distinct deterministic scores. |
| H2. Prior art | PROBLEM | The exact-profile verdict survives the new search. The wording needs qualification and additional precedents. |
| H2. Consistency with `BestOfKPatient.lean` | OK | The geometric one-record pure-DP thresholds agree exactly. |

## 1. Verification procedure

I checked the supplied files against the following references.

* `reviews/codex_scan9_peft_check.md`, Sections 3 and 7.4.
* `reviews/codex_scan9_tuning_check.md`, Sections 1, 3 and 6.1.
* `reviews/codex_scan10_lean_audit_d2.md`, Section 2.
* [arXiv 2605.08443v1](https://arxiv.org/html/2605.08443v1), dated 8 May 2026.
* [arXiv 2402.13087v3](https://arxiv.org/html/2402.13087v3), dated 25 August 2025.

I checked copies of both Lean files with the requested compiler options. I ran one Lean process at a time. Both completed successfully.

I also ran additional Lean tests for several suspected boundary cases. I independently recalculated the numerical examples using exact rational arithmetic, numerical integration, root finding and randomized simulation.

I changed no project files outside `scratch/night10/codex_l10_d5/`. I did not run `lake build`. I used HTML sources for the paper comparisons.

### 1.1. Axiom results

Every declaration below returned exactly the following dependencies.

```lean
[propext, Classical.choice, Quot.sound]
```

There were no dependencies on `sorryAx` or additional axioms.

**`DPLean/Noise/PowerIterationRelease.lean`**

```text
norm_leftFactor_le
norm_rightFactor_le
gramSchmidtRule_isOrthRule
gramSchmidtRule_neg
rawPowerDP_gdp
powerDP_gdp
powerDP_repair
rawPowerDP_gdp_of_odd
powerDP_gdp_of_odd
powerDP_repair_gramSchmidt
frob_rankOne
factors_rankOne
paperSigma_eq_classicalSigma
delta_rankOne_three
delta_rankOne_six
delta_rankOne_nine
not_dp_paperSigma
```

**`DPLean/Selection/BestOfKProfile.lean`**

```text
bestOfK_eq
isProbabilityMeasure_bestOfK
chain_le
exists_pure_part
finite_bound
bestOfK_bound_real
bestOfK_le_tunedDelta
tunedDelta_eq
tunedDelta_one
opt_symIndist
opt_attains
isGreatest_tunedDelta
bestOfK_symIndist
tunedGuarantee_iff
bestOfK_dp
tunedDelta_flat
tunedDelta_block
tunedDelta_ray
tunedDelta_strictAnti
tunedDelta_eq_leak_iff
tunedDelta_pure_iff
rational_values
rational_symIndist
rational_witness
rational_isGreatest
le_envelope
rankSup_eq
isLeast_baseSet
baseSet_eq_empty
accountantEps_eq
isLeast_log_of_tunedDelta
tunedDelta_zero
accountant_not_applicable
accountant_comparison
accountant_comparison_small_delta
accountant_comparison_zero
```

## 2. P2. PowerIterationRelease.lean

### 2.1. Algorithm 2

**Lines 112 to 170. Verdict OK.**

I compared the definitions directly with [Algorithm 2 and Section 4.1](https://arxiv.org/html/2605.08443v1#S4.SS1).

| Lean definition | Lines | Comparison |
|---|---:|---|
| `Rows` and `frob` | 112 to 115 | The representation and Frobenius norm agree. |
| `leftFactor` | 118 to 119 | Computes \(WQ^\top\). The result is stored by columns. |
| `rightFactor` | 122 to 123 | Computes \(P^\top W\). |
| `powerStep` | 141 to 142 | Reproduces the two projection and orthonormalization operations. |
| `powerIter` | 145 to 147 | Performs exactly \(k+1\) iterations. |
| `factors` | 150 to 151 | Uses the final normalized \(Q\) and the final normalized \(P\). |
| `noise` | 154 to 155 | Independent isotropic Gaussian noise in both factors. |
| `rawPowerDP` | 159 to 161 | Hidden standard Gaussian initialization and the two noisy factors. |
| `powerDP` | 165 to 167 | Applies the final row orthonormalization to the noisy right factor. |
| `gramSchmidtRule` | 137 to 138 | Ordinary oriented Gram-Schmidt with normalization. |
| `paperSigma` | 1767 | Correct expression for equality in the sufficient noise condition. |

The algorithm returns the right factor followed by the left factor. Lean stores them in the opposite order. This is a measurable permutation and has no privacy consequence.

The use of \(k+1\) is correct. Algorithm 2 needs at least one iteration to define its final \(A\). The Lean index \(k=0\) represents one iteration.

The paper specifies Gaussian initialization without fully specifying its covariance or sign convention. Independent standard Gaussian entries are a natural implementation.

The output is a genuine probability distribution. I additionally proved this in the scratch copy for arbitrary `IsOrthRule`, dimensions, iteration index and noise parameters. The proof uses the measurability established at lines 180 to 200.

This excludes a possible vacuity arising from `Measure.map` on a nonmeasurable function.

### 2.2. Equation number and version

**Lines 8 to 12, 43 to 44, 76, 80, 87, 1766 to 1771 and 1784 to 1808. Verdict PROBLEM.**

The mathematical expression is correct.

\[
\sigma\geq
\frac{\sqrt{2\log(1.25/\delta_0)}}{\epsilon_0}.
\]

Theorem 5.2 specifies \(\delta_0>0\). It imposes no printed upper bound on \(\epsilon_0\).

The current [arXiv v1 HTML, Theorem 5.2](https://arxiv.org/html/2605.08443v1#S5.SS2) labels this inequality **(21)**. Its proof repeats the expression in (22).

I independently checked the original HTML markup. The corresponding equation identifier is `S5.E21`. Equation (11) in this HTML is a trace identity inside the proof of Lemma 5.1.

The previous referee report uses (11). The requested HTML-only audit does not establish whether another rendering uses that number.

**Replacement for every reference to “Eq. (11)”**

> the noise condition in Theorem 5.2 of arXiv 2605.08443v1, displayed as equation (21) in the arXiv HTML

Using the theorem number alone also identifies the expression unambiguously.

### 2.3. Adjacency and input domain

**Lines 8 to 10, 26, 30 to 39, 78 to 79 and 169 to 170. Verdict PROBLEM.**

The paper explicitly defines two dataset adjacency relations.

* Definition 3.1 permits the addition, removal or substitution of one sample.
* Definition 3.4 permits the addition or removal of one client's complete dataset.

Section 3.2 describes a trusted server, secure communication and an external observer of the final fine-tuned model. [FedPower, Section 3.2](https://arxiv.org/html/2605.08443v1#S3.SS2)

Theorem 5.2 concerns a single invocation of PowerDP. It does not define a separate adjacency relation on input matrices.

`BoundedPair` defines

\[
W\sim W'
\quad\Longleftrightarrow\quad
\|W\|_F\le C,\quad\|W'\|_F\le C.
\]

This is a fair worst-case interpretation of the information supplied to the standalone mechanism. The interpretation allows arbitrary replacement of one bounded input matrix.

The paper does not explicitly identify every such pair with a neighboring pair of training datasets.

The distinction matters. For the counterexample,

\[
\|W_1\|_F=\|W_2\|_F=C,
\qquad
\|W_1-W_2\|_F=\sqrt2C.
\]

A hypothetical adjacency condition \(\|W_1-W_2\|_F\le C\) would exclude this pair. The paper supplies no such condition in Theorem 5.2.

The aggregation of multiple clipped client contributions can also impose additional restrictions on the possible neighboring aggregates. These restrictions depend on the training protocol.

There is a second qualification. Section 4.1 describes \(W\) as a full-rank target matrix. Algorithm 2's explicit input specification only states the matrix dimensions and norm bound. Algorithm 3 produces reconstructed low-rank products and their averages.

The interpretation allowing rank-deficient matrices is therefore defensible. The modelling table currently presents it as completely unambiguous.

For fixed finite iteration count, the strict rank-one violations also persist under sufficiently small full-rank perturbations of the particular inputs. The power iteration is continuous at the rank-one construction for almost every start. Gaussian smoothing and dominated convergence preserve a strict test margin under sufficiently small perturbations. This extension is an external mathematical observation. The Lean file does not prove it.

**Replacement for lines 26 and 78 to 79**

> We interpret the one-call guarantee as applying to arbitrary replacements of a matrix whose Frobenius norm is at most \(C_W>0\). Theorem 5.2 gives no separate matrix adjacency relation. The two rank-one inputs satisfy this bounded-domain interpretation. The file does not establish which pairs of matrices arise from neighboring training datasets in Algorithm 3.

**Replacement for the relevant modelling-table rows**

| Choice | Proposed wording |
|---|---|
| Matrix adjacency | All pairs in the Frobenius ball. This is our interpretation of the standalone guarantee. The paper leaves one-call matrix adjacency unspecified. |
| Input rank | Rank-deficient matrices are allowed by Algorithm 2's displayed input conditions. Section 4.1 also uses the term “full-rank target matrix”. |
| Target rank and dimensions | We use target rank one and may take \(m=n=768\). The formal theorem covers \(m\ge2,\ n\ge768\). |
| Initialization | Independent standard Gaussian entries, with the initial matrix hidden. This is a choice consistent with Gaussian initialization. |
| Orthonormalization | Ordinary oriented Gram-Schmidt. The paper leaves the complete orientation convention unspecified. |
| Noise | Independent Gaussian entries of standard deviation \(\sigma C_W\) in both factors. |
| Observer | The observer of Algorithm 2 receives both returned factors. The primary FedPower adversary in Section 3.2 receives the final model. |
| Training | No assertion about neighboring training datasets, the full transcript or the end-to-end privacy budget is made here. |

The remaining rows concerning normalization, positive iteration counts and canonical signs are appropriate.

### 2.4. Opening verdict and experimental budgets

**Lines 8 to 15. Verdict PROBLEM.**

The file already distinguishes the experimental total budgets from the one-call examples. This is correct.

The opening needs to make that distinction immediately. It also needs \(C_W>0\), the sign convention and the adjacency interpretation.

The condition \(C_W>0\) is material. At \(C_W=0\), the only admissible matrix is zero.

The paper reports six clients, client sampling probability \(0.5\), rank eight, batch size 128, 200 rounds, clipping threshold 2 and sample-level privacy budgets 3, 6 and 9 at \(\delta=10^{-5}\). [FedPower, Section 6.1](https://arxiv.org/html/2605.08443v1#S6.SS1)

**The experimental budget of one PowerDP call cannot be recovered from these published settings.**

The paper does not provide the complete per-call noise multipliers, exact accounting computation or numerical local-step schedule needed to reconstruct it.

Dividing the totals by 200 gives \(0.015,\ 0.030,\ 0.045\). These are arithmetic values for a hypothetical equal allocation under basic composition. The paper invokes moment accounting and subsampling. Those three quotients have no established status as experimental one-call budgets.

The same issue applies to the per-call delta.

The referee report proves that the rank-one pair passes throughout

\[
0<\epsilon_0\le2,\qquad \delta_0=10^{-5}.
\]

Section 3.7 also extends the argument to general bounded sign-symmetric Gaussian mixtures. The result applies to the symmetric PowerDP construction under its stated assumptions.

The experimental parameters supplied in Section 6.1 do not establish that the experiments fall within this interval.

**Replacement for lines 8 to 15**

> We examine the single-call privacy inequality in Theorem 5.2 of arXiv 2605.08443v1. We interpret adjacency as arbitrary replacement within the Frobenius ball of radius \(C_W>0\). We use ordinary oriented Gram-Schmidt. The observer receives the noisy left factor and the orthonormalized noisy right factor returned by Algorithm 2.
>
> At target rank one, \(m\ge2,\ n\ge768,\ \delta_0=10^{-5}\), and one-call budgets \(\epsilon_0\in\{3,6,9\}\), take \(\sigma=\sqrt{2\log(1.25/\delta_0)}/\epsilon_0\). Under this interpretation, the inequality as printed fails for these parameters.
>
> The experiments report total sample-level budgets of 3, 6 and 9 over 200 rounds at rank eight. The published settings do not determine their one-call budgets. These counterexamples establish no violation of the reported experimental budgets.
>
> The individual projection bounds and final post-processing argument remain valid. Sufficient joint Gaussian calibrations are given below.

### 2.5. Rank-one law and violation theorems

**Lines 1411 to 1502, 1615 to 1673 and 1747 to 1820. Verdict OK.**

`frob_rankOne` proves the exact norm of the chosen inputs.

`factors_rankOne` proves the common-sign representation for every positive iteration count. Its hypotheses are \(C>0\) and \(Q_{0b}\ne0\).

`pdp_start_ae` establishes the nonzero-coordinate condition almost surely for a Gaussian start.

The common sign is

\[
s=\frac{Q_{0b}}{|Q_{0b}|}.
\]

The factors are \(sCe_a\) and \(sCe_b\). The Gaussian initialization makes the sign fair.

The counterexample uses genuine distinct coordinates. The proof of `not_dp_paperSigma` constructs them from \(m\ge2\) and \(n\ge768\). It invokes the proved norm identities to establish adjacency.

The directional argument is also correct. `DPLean/Core/Indist.lean`, lines 104 to 110, defines `Indist c P Q` by bounding the probability under \(Q\) using the probability under \(P\).

Consequently, the order of the arguments in `delta_rankOne_three`, `delta_rankOne_six` and `delta_rankOne_nine` tests the intended deficit.

The variable \(\delta\) in those theorems is the candidate additive privacy parameter. The noise remains fixed at the calibration for \(10^{-5}\).

Their privacy hypothesis is a candidate inequality whose consequences are being tested. The numerical violation is proved independently in Part H.

There is no assumption of a separating event or of a positive privacy deficit in the public theorems.

The proof at 6 exceeds the original Lean target in Section 7.4 of the referee report.

\[
0.00064>1/2000.
\]

**Replacement for lines 43 to 47**

> For every positive number of power iterations, every \(C>0\), \(m\ge2\) and \(n\ge768\), the stated rank-one mechanism violates the one-call privacy inequality at each of the three budgets. The respective lower bounds on every valid additive parameter are \(1.15\cdot10^{-5}\), \(6.4\cdot10^{-4}\) and \(6\cdot10^{-3}\). For a nonzero initial coordinate \(Q_{0b}\), which holds almost surely, the two noiseless factors share the sign of that coordinate.

### 2.6. The GDP repairs

**Lines 23 to 25, 48 to 53, 69 to 77, 130 to 138 and 208 to 471. Verdict PROBLEM in prose.**

The mathematical repairs are correct.

`IsOrthRule` requires both measurability and

\[
\sum_i\langle O(A)_i,x\rangle^2\le\|x\|^2.
\]

The second condition carries essential mathematical content. It gives the projection bounds.

The result accommodates zero vectors arising from rank-deficient inputs.

`gramSchmidtRule_isOrthRule` and `gramSchmidtRule_neg` prove the required properties of the concrete Gram-Schmidt implementation. The user of the counterexample need not assume them.

For fixed initialization, the two concatenated noise-free outputs \(a,b\) satisfy

\[
\|a-b\|^2\le8C^2.
\]

The joint standard deviation is \(\sigma C\). The resulting GDP parameter is \(2\sqrt2/\sigma\).

For odd rules, the coupling chooses the sign giving the smaller distance. The key identity is

\[
\min\{\|a-b\|^2,\|a+b\|^2\}
=\|a\|^2+\|b\|^2-2|\langle a,b\rangle|
\le4C^2.
\]

The code establishes that the chosen reflection preserves the Gaussian law. Lines 422 to 430 prove the necessary evenness of the sign-selection event.

This justifies \(2/\sigma\).

Both results cover the raw and normalized mechanisms. The approximate-DP corollaries follow from the Gaussian profile.

The phrase “covers each measurable rule” at line 77 is false without the Bessel condition. A measurable map can multiply a unit vector by an arbitrarily large constant.

The sufficient GDP bounds also require \(C>0\) and \(\sigma>0\).

**Replacement for lines 48 to 53 and 76 to 77**

> The projection bounds hold for rules satisfying `IsOrthRule`. These rules are measurable and satisfy Bessel's inequality in every dimension. For \(C,\sigma>0\), both the raw and released mechanisms are \(2\sqrt2/\sigma\)-GDP for every such rule and every positive number of power iterations. If the rule is also odd, both mechanisms are \(2/\sigma\)-GDP. Ordinary oriented Gram-Schmidt satisfies these hypotheses. Each GDP bound gives the corresponding sufficient approximate-DP calibration through the exact Gaussian profile.

**Replacement for lines 69 to 72**

> For odd rules, simultaneous negation of the start negates both noiseless factors. We choose the orientation of the second start that minimizes the joint distance. The decision to negate the start is unchanged under \(Q\mapsto-Q\). The resulting reflection therefore preserves the Gaussian law. The squared joint distance is at most \(4C^2\).

### 2.7. Explanation of the normalized-output test

**Lines 61 to 67, 553 to 557, 935 to 939, 996 to 999 and 1522 to 1568. Verdict PROBLEM in prose.**

The randomized test is legitimate. It uses only the released factors and an independent Gaussian radius.

The formal thresholds are exactly

\[
w=\frac54,\qquad t=\frac{23}{5},\qquad h=\frac{11}{2}.
\]

The acceptance condition is

\[
|B_{a_2}|\le w,\qquad
|B_{a_1}+\|G'\|U_{b_1}|>\sqrt2\,t.
\]

This matches the docstring.

Three claims need qualification.

1. `pdp_swap` exchanges the radii of independent **standard** Gaussian vectors.
2. `pdp_lower` gives a measure comparison after reducing the test to the positive-sign case. The unconditioned signed mixture does not have the stated one-sided density comparison.
3. `pdp_upper` establishes stochastic domination of the absolute coordinate. It does not establish pointwise shrinkage.

The statement that the reconstructed vector has “almost the law” of the original vector also lacks a specified distance and error bound.

The Lean proof uses the factor

\[
\exp\left(
-\frac{\ell h(h^2+1)}{2(n-1)}
\right).
\]

The referee report uses the slightly stronger factor with \(h^3\) in the numerator. The Lean version is sufficient.

**Replacement for lines 63 to 67**

> The test is invariant under simultaneous sign reversal. We may therefore evaluate its probability with the common sign fixed to \(+1\). Exchanging the radii of two independent standard Gaussian vectors preserves their joint law. Under the first input, the law of \(X=\|G'\|U_{b_1}\) dominates \(e^{-\ell h(h^2+1)/(2(n-1))}\) times the restriction of \(N(\ell,1)\) to \([0,h]\), where \(h=11/2\). Under the second input, \(|X|\) is stochastically dominated by \(|N(0,1)|\). These comparisons give bounds on the two test probabilities in terms of the normal distribution function.

### 2.8. Independent numerical verification

**Lines 45 to 46 and 80 to 88. Verdict OK for the numbers.**

I used

\[
z=\sqrt{2\log125000}=4.844805262605389,
\qquad \ell=\epsilon_0/z.
\]

For an ordinary Gaussian shift of sensitivity \(C_W\), the exact additive parameter is

\[
\Phi(\ell/2-\epsilon_0/\ell)
-e^{\epsilon_0}\Phi(-\ell/2-\epsilon_0/\ell).
\]

For the raw pair I independently integrated the signed-mixture likelihood ratio from Section 3.4 of the referee report.

| \(\epsilon_0\) | \(\sigma\) | Ordinary Gaussian | Raw signed pair |
|---:|---:|---:|---:|
| 1 | 4.8448053 | \(4.113692\cdot10^{-8}\) | \(1.013256\cdot10^{-9}\) |
| 2 | 2.4224026 | \(1.336397\cdot10^{-7}\) | \(1.780557\cdot10^{-6}\) |
| 3 | 1.6149351 | \(3.223929\cdot10^{-7}\) | \(3.830612\cdot10^{-5}\) |
| 6 | 0.8074675 | \(2.527079\cdot10^{-6}\) | 0.003458809 |
| 9 | 0.5383117 | \(1.358814\cdot10^{-5}\) | 0.041100974 |

All five raw-pair values in the docstring round correctly.

#### Actual normalized-output deficit at \(n=768\)

I used the common reference distribution with a standard Gaussian left factor and an independent uniform spherical right direction.

For input \(i\), the likelihood relative to this reference is

\[
L_i(B,U)=
\frac{e^{-\ell^2}}2
\left[
e^{\ell B_i}M_n(\ell U_i)
+
e^{-\ell B_i}M_n(-\ell U_i)
\right],
\]

where

\[
M_n(t)=\mathbb E_{R\sim\chi_n}e^{tR}.
\]

The normalized-output deficit is

\[
\mathbb E[(L_1-e^{\epsilon_0}L_2)_+].
\]

This expression integrates out the hidden Gaussian radius and the common sign.

I performed randomized Sobol importance sampling with 16 independent scrambles. The larger run used \(2^{18}\) samples per scramble. I integrated the first left coordinate analytically.

I separately checked the calculation by deterministic quadrature using 80, 120 and 160 integration nodes.

| \(\epsilon_0\) | Simulation | Quadrature | Lean strict lower bound |
|---:|---:|---:|---:|
| 3 | \(3.732370\cdot10^{-5}\) | \(3.73237041\cdot10^{-5}\) | \(1.15\cdot10^{-5}\) |
| 6 | 0.003409650 | 0.00340964702 | 0.00064 |
| 9 | 0.040717258 | 0.04071722543 | 0.006 |

The estimated simulation standard errors were approximately \(5.1\cdot10^{-11}\), \(5.3\cdot10^{-9}\) and \(5.6\cdot10^{-8}\).

Your simulation agrees with these values at its reported precision.

The reverse directional deficit is identical by coordinate exchange.

The normalized values are slightly smaller than the raw-pair values. The loss of the right radius has a measurable effect.

The actual formulas used in the Lean event certificate give the following numerical lower estimates before conservative rounding.

| \(\epsilon_0\) | Evaluated event bound | Lean-certified bound |
|---:|---:|---:|
| 3 | \(1.18365595\cdot10^{-5}\) | \(1.15\cdot10^{-5}\) |
| 6 | 0.00065123334 | 0.00064 |
| 9 | 0.00617820282 | 0.006 |

The simulation and quadrature values are numerical evidence. The final column is formally proved.

#### The interval \(0<\epsilon_0\le2\)

The analytic bound from Section 3.6 of the referee report reproduces as

\[
U(2)=3.355798672636128\cdot10^{-6}.
\]

I checked the monotonicity argument. On the region where the positive part is active, the derivative lower bound is nonnegative throughout this interval.

The claimed bound \(U(2)<3.356\cdot10^{-6}\) is correct.

The normalized pair passes by post-processing.

Section 3.7 extends the bound to the sign-symmetric class using the Gaussian correlation argument for centered slabs, orthogonal extremal directions and Gaussian attenuation.

**Replacement for lines 83 to 85**

> The following values are numerical and concern the raw signed pair. At \(\epsilon_0=1,2,3,6,9\), its least additive parameters are approximately \(1.01\cdot10^{-9},1.78\cdot10^{-6},3.83\cdot10^{-5},0.00346,0.0411\). Sections 3.6 and 3.7 of the referee report prove on paper that the calibration passes for \(0<\epsilon_0\le2\) at \(\delta_0=10^{-5}\) under the stated sign-symmetry assumptions. The present Lean file does not formalize that interval result.

#### Required noise multipliers

I solved the exact Gaussian profile equation numerically for \(\delta=10^{-5}\).

| \(\epsilon\) | General rule | Rounded upward | Odd rule | Rounded upward |
|---:|---:|---:|---:|---:|
| 3 | 2.43551105 | 2.44 | 1.72216638 | 1.73 |
| 6 | 2.67488950 | 2.68 | 1.89143251 | 1.90 |
| 9 | 2.86223350 | 2.87 | 2.02390472 | 2.03 |

All six rounded factors are correct. Lines 86 to 88 correctly describe them as sufficient calibrations and label them numerical.

### 2.9. Classical Gaussian calibration at 9

**Lines 80 to 82. Verdict PROBLEM in verification status.**

The docstring does explicitly identify the ordinary Gaussian failure at 9.

The reference `DPLean/Noise/ClassicalGaussianRange.lean`, lines 1137 to 1140 and 1176 to 1202, directly certifies the ordinary Gaussian results at 8 and 10.

Its monotonicity theorem at line 211 establishes the positive conclusions at 3 and 6 from the result at 8.

The audited PowerDP file contains no separate ordinary Gaussian theorem at 9.

I additionally proved the following statement in the scratch copy.

```lean
1 / 100000 < calibProfile (√(2 * Real.log 125000)) 9
```

This proof passed the axiom check with only the three standard axioms.

The result is therefore independently Lean-verified during this audit. It remains outside the two supplied project files.

The ordinary Gaussian distinction is important. At 3 and 6, the ordinary Gaussian deficit is below \(10^{-5}\). The joint rank-one release violates that target. At 9, both calculations exceed it.

**Replacement for lines 80 to 82**

> The classical calibration already fails at \(\epsilon_0=9,\delta_0=10^{-5}\) for an ordinary Gaussian shift of length \(C_W\). Numerically, the least additive parameters for that shift at \(\epsilon_0=3,6,9\) are \(3.22393\cdot10^{-7},2.52708\cdot10^{-6},1.35881\cdot10^{-5}\), respectively. The examples at 3 and 6 isolate the additional joint-release problem. The present module proves the PowerDP violations.

### 2.10. Prior art

**Lines 90 to 99. Verdict PROBLEM in completeness.**

I repeated the search for the specific paper, sensitivity through low-rank refactorization, joint noisy factor release, randomized power iteration and normalized rank-one counterexamples.

The referee report's **partly known** classification remains appropriate.

I independently read the [Pith machine review of 12 May 2026](https://pith.science/paper/2605.08443). It specifically questions the sensitivity calculation through reconstruction, clipping, projection and orthonormalization. It does not establish the rank-one law or calculate the normalized deficit.

I also verified the citation in [FedLoVA v1, Appendix A.6](https://arxiv.org/html/2611.10248v1#A1.SS6). It concerns evaluation under equal communication budgets.

The classical calibration limitation has established precedents.

* [Balle and Wang, 2018](https://arxiv.org/abs/1805.06530) discuss the limitation of the classical calibration and develop analytical Gaussian calibration.
* [Zhao et al., Theorem 1 and Remark 2](https://arxiv.org/html/1911.12060) explicitly analyze failures at large epsilon. Their numerical example for \(\delta=10^{-5}\) places the classical threshold near 8.43.
* [Vinterbo, Section 4](https://arxiv.org/html/2012.10523) analyzes the failure region through the exact Gaussian criterion.

The general joint Euclidean sensitivity calculation follows easily from the Gaussian mechanism and the factor norm bounds. The sign-symmetric coupling supplies a sharper sufficient bound.

I did not find an earlier public calculation of the normalized rank-one violations at the specified budgets.

The claim about one citing work is inherently dependent on the citation index and search date. The substantive citation can be stated without implying a complete inventory.

**Replacement for lines 92 to 99**

> The sensitivity concern is partly known. The Pith machine review dated 12 May 2026 questions the sensitivity calculation through reconstruction, clipping and projection. FedLoVA, arXiv 2611.10248v1, cites the work in a discussion of equal communication budgets. The limitations of classical Gaussian calibration at large budgets are established in Balle and Wang, Zhao et al., Theorem 1 and Remark 2, and Vinterbo, Section 4. The general joint Gaussian bound follows easily from the individual factor norm bounds. We did not find an earlier public calculation of these normalized rank-one violations. Our search is incomplete.

## 3. H2. BestOfKProfile.lean

### 3.1. Selection law and observer

**Lines 9 to 19, 144 to 198, 236 to 240 and 376 to 422. Verdict OK.**

The definition of `bestOfK` implements

\[
K\sim\operatorname{Geom}(\gamma),\qquad
\Pr(K=k)=\gamma(1-\gamma)^{k-1},\quad k\ge1.
\]

Conditional on the dataset, the executions are independent and identically distributed.

The product measure in line 194 supplies independence. The external geometric weights supply a data-independent repetition count.

`tieShare` assigns probability \(1/m\) to each of the \(m\) winning executions. Repeated copies of the same output count as separate executions.

This is the intended convention.

`tie_eq_first` proves equality of the released-output law under uniform tie-breaking and first-index selection.

`bestOfK_eq` proves the selection density

\[
w_P(y)=
\frac{\gamma}
{(1-(1-\gamma)L_P(y))(1-(1-\gamma)W_P(y))}.
\]

Here

\[
L_P(y)=P\{x:s(x)<s(y)\},
\qquad
W_P(y)=P\{x:s(x)\le s(y)\}.
\]

`isProbabilityMeasure_bestOfK` proves normalization.

The observer receives the selected execution's complete output. The definition exposes no separate count, execution index, rejected candidate or internal tie-breaking variable.

A private validation result used to determine the score must be included in the protected one-run output under the model described in the docstring.

These choices agree with Section 1 of the referee report.

### 3.2. The maximum over all base mechanisms

**Lines 1374 to 1398, 1659 to 1676 and 1846 to 2005. Verdict OK for the Lean statement.**

`tunedValues` at lines 1937 to 1940 contains exactly the real numbers

\[
S_P(E)-e^{\epsilon'}S_Q(E)
\]

arising from the following existential choices.

| Choice | Formal requirement |
|---|---|
| Output type | \(\Omega:\texttt{Type}\) |
| Measurable structure | Any `MeasurableSpace Ω` |
| Base distributions | Probability measures \(P,Q\) |
| Privacy | Both directions of \((\epsilon,\delta)\)-DP |
| Score | One common measurable function \(\Omega\to\mathbb R\) |
| Event | Any measurable subset of \(\Omega\) |
| Observer | The selected output under `bestOfK` |

The set ranges over ordered pairs. Both orientations occur because the base condition is symmetric.

The pair formulation is sufficient for the universal mechanism problem. Any valid pair can be realized on a two-element dataset domain with symmetric adjacency.

The formal score restriction matters. Arbitrary abstract total orders need not admit a measurable real representation. The theorem covers all measurable real score functions.

The maximum is genuinely attained.

`isGreatest_tunedDelta` constructs a witness using `Fin 7`, the two probability laws, `optScore` and `optEvent`. It proves the required base privacy inequalities and evaluates the selected probabilities.

The proof does not assume an optimal mechanism.

The upper-bound theorem `bestOfK_le_tunedDelta` is universe-polymorphic. The finite witness already attains the universal bound in `Type`.

The result is equally sharp for arbitrary measurable output spaces. The literal `IsGreatest` set uses the small universe.

Some points of `Fin 7` have zero mass at degenerate parameters. The theorem provides an alphabet of size seven. It makes no universal lower bound on the necessary support size.

**Replacement for lines 16 to 19 and 38 to 39**

> The maximum ranges over measurable output spaces in Lean's `Type`, ordered pairs of probability laws satisfying both \((\epsilon,\delta)\) inequalities, a common measurable real-valued score and a measurable event of the winning output. Ties are allowed. The upper bound holds in every universe. For every admissible parameter tuple, a witness on an alphabet of at most seven symbols attains the maximum.

### 3.3. The universal guarantee and boundary conditions

**Lines 36 to 51, 1841 to 1843 and 1957 to 2005. Verdict PROBLEM in prose.**

The exact parameters for `isGreatest_tunedDelta` are

\[
0<\gamma<1,\quad
\epsilon\ge0,\quad
0\le\delta\le1,\quad
\epsilon'\ge0.
\]

The theorem `tunedGuarantee_iff` additionally requires

\[
\delta'\ge0.
\]

The general statement in the docstring omits this condition.

The omission has a concrete mathematical consequence. `TunedGuarantee` converts the real target delta using `ENNReal.ofReal`. A negative target is converted to zero.

I verified the following example in Lean.

\[
\gamma=\frac12,\qquad
\epsilon=\epsilon'=\delta=0,\qquad
\delta'=-1.
\]

`TunedGuarantee` holds because the converted target is zero. The real inequality \(0\le-1\) fails.

The other boundary conditions are handled correctly.

* At \(A=1\), `tunedDelta_one` gives \(\delta/G\).
* At \(\delta=1\), the profile is identically one.
* At \(c=1\), `tunedDelta_zero` provides the exact total variation value for \(A>1\).
* The pure-DP threshold theorem assumes \(A>1\).
* The strict-decrease theorem assumes \(A>1\) and \(\delta<1\).

The general theorem includes the degenerate cases. Several individual formulas have narrower hypotheses.

**Replacement for lines 36 to 51**

> Assume \(0<\gamma<1\), \(\epsilon,\epsilon'\ge0\) and \(0\le\delta\le1\). The maximum is `tunedDelta`. For \(\delta'\ge0\), `TunedGuarantee` holds exactly when this maximum is at most \(\delta'\). At \(A=1\) the profile is \(\delta/G\). At \(\delta=1\) it is one. The nondegenerate three-regime description and strict-decrease results below use \(A>1\) and \(\delta<1\).

### 3.4. Every extremum statement

**Lines 1937 to 1953, 2280 to 2283 and 2293 to 2553. Verdict OK.**

| Statement | Set and attainment |
|---|---|
| `isGreatest_tunedDelta`, line 1943 | All admissible ordered probability pairs, measurable real scores and measurable events. The seven-symbol construction proves membership. |
| `rational_isGreatest`, line 2280 | The same universal set at the rational parameters. The maximum follows from the general theorem. The separate six-symbol witness attains it. |
| `rankSup_eq`, line 2364 | The image of \([0,1]\) under the rank-factor expression. The proof establishes a greatest value at one of the three breakpoints. |
| `isLeast_baseSet`, line 2411 | All real multipliers \(a\ge1\) satisfying the envelope inequality on \([0,1]\). The proposed multiplier is proved feasible and minimal. |
| `isLeast_log_of_tunedDelta`, line 2450 | All nonnegative \(\epsilon'\) satisfying the universal tuned guarantee at the specified target. Feasibility and minimality are both proved. |
| `accountant_comparison`, line 2497 | The universal guarantee set at target \(94/147\). Its least nonnegative parameter is \(\log8\). |
| `accountant_comparison_small_delta`, line 2526 | The universal guarantee set at target \(180/343\). Its least nonnegative parameter is \(\log8\). |

There is no public `IsLUB` statement in either audited file.

`isLeast_baseSet` requires \(z\ge\delta\) and \(\delta<1\). The set is nonempty under those hypotheses.

`baseSet_eq_empty` proves the complementary impossibility when \(z<\delta\).

The inverse-profile theorem requires

\[
1\le c<A\rho^2.
\]

The target is explicitly defined by the exact profile at that \(c\). This is a valid inverse-profile statement. Strict decrease proves minimality.

`accountant_comparison_zero` proves feasibility at zero and positivity of the comparator. Minimality of zero follows from restricting the admissible parameter to nonnegative values. I checked the corresponding `IsLeast` statement separately in Lean.

No extremum statement is vacuous.

### 3.5. Three regimes and boundaries

**Lines 428 to 452, 935 to 939, 1405 to 1408, 1577 to 1587 and 2016 to 2185. Verdict OK.**

Set

\[
A=e^\epsilon,\qquad c=e^{\epsilon'},\qquad
G=\gamma+(1-\gamma)\delta,\qquad
\rho=\frac{G+A}{AG+1}.
\]

When \(A>1\) and \(\delta<1\),

\[
1<\rho<A.
\]

Consequently,

\[
1<\rho^3<A\rho^2.
\]

The ordering of the three regimes is correct.

| Regime | Condition | Formal result |
|---|---|---|
| Ray | \(1\le c<\rho^3\) | `tunedDelta_ray` |
| Block | \(\rho^3\le c\le A\rho^2\) | `tunedDelta_block` |
| Flat | \(c\ge A\rho^2\) | `tunedDelta_flat` |

The boundary \(c=\rho^3\) belongs to the block statement. The mixed interval has zero length there.

The boundary \(c=A\rho^2\) belongs to both the block and flat statements. Their values agree. At that boundary the accepted common interval has zero length.

The exact flat value is

\[
\frac{\delta}{G}.
\]

The pure-DP specialization is

\[
\delta^*(\epsilon')=0
\quad\Longleftrightarrow\quad
c\ge A\left(\frac{\gamma+A}{A\gamma+1}\right)^2.
\]

The value at \(c=1\) is

\[
\frac{\delta+\gamma(1-\delta)(A-1)/(A+1)}{G}.
\]

At \(\delta=0\), this reduces to \((A-1)/(A+1)\).

The report uses coordinates \(u_Z,v_Z,a_0,a_1,b_0\). Substituting

\[
L=(1-\gamma)(1-\delta)=1-G
\]

into its formulas gives

\[
u_Z=\frac{AG+1}{1+A},
\qquad
v_Z=\frac{G+A}{1+A}.
\]

Their ratio is exactly `topRatio`.

The report's conditions \(r=c^{1/3}\) and \(s=\sqrt{c/A}\) produce the same boundaries.

The hypotheses `hA` and `hc` are essential to the optimization argument. They ensure the required slope ordering, positive denominators and valid endpoint comparisons. The code handles \(A=1\) separately.

### 3.6. Optimal order and nonattainment

**Lines 30 to 32, 44 to 46 and 112 to 113. Verdict PROBLEM.**

The formal construction proves that a particular score order attains the maximum. It does not classify all maximizers.

The distinction matters in the flat regime, at regime boundaries and whenever some symbol masses vanish.

In the block witness, the two leak symbols occupy the highest score level. Among the remaining common symbols, the \(Q\)-favoring component precedes the \(P\)-favoring component.

In the ray witness, a positive mixed group contains both common symbol types.

The claim about distinct scores needs the restriction from `reviews/codex_scan9_tuning_check.md`, lines 1205 to 1223.

For a **finite alphabet with distinct deterministic scores**, the nondegenerate ray optimum is a supremum. Finer finite interleavings approach it.

A continuous implementation can attain the same value with probability zero of a score tie. Both common types can use continuous scores on the same interval. The released execution retains its type.

These are separate mathematical statements. The current limits paragraph conflates them.

**Replacement for lines 30 to 32**

> A six-symbol witness attains the maximum. Its highest score is shared by the two leak symbols. Half of the common \(Q\)-favoring mass comes next. A tied group contains the remaining \(Q\)-favoring mass and part of the \(P\)-favoring mass. The remaining \(P\)-favoring mass has the lowest score.

**Replacement for lines 44 to 46**

> In the flat regime, the value is \(\delta/G\), attained through the leak symbols. In the block regime, an attaining witness places the common \(Q\)-favoring symbols before the common \(P\)-favoring symbols. In the ray regime, our attaining witness uses a mixed group of equal scores. The block and flat formulas agree at their shared boundary.

**Replacement for lines 112 to 113**

> In the nondegenerate ray regime, the finite witness uses a mixed score level. The referee report proves on paper that finite alphabets with distinct deterministic scores can approach the maximum arbitrarily closely. It also gives a continuous implementation that attains the maximum with probability zero of a score tie. These additional results are outside the present Lean file.

### 3.7. Rational example

**Lines 26 to 34 and 2197 to 2283. Verdict OK.**

The one-run laws are

\[
P=\frac1{105}(15,0,5,16,5,64),
\]

\[
Q=\frac1{105}(0,15,40,2,40,8).
\]

The scores are \((4,4,3,2,2,1)\).

Both probability vectors sum to one.

The two directional one-run hockey-stick divergences at multiplier 8 are exactly \(1/7\). The two leak symbols account for these values.

I recomputed the winner probabilities from the geometric probability generating function

\[
\phi(t)=\frac{\gamma t}{1-(1-\gamma)t}.
\]

For a tied level with total mass \(w\) and strictly lower mass \(L\), an individual symbol of mass \(p_i\) wins with probability

\[
\frac{p_i}{w}\bigl(\phi(L+w)-\phi(L)\bigr).
\]

The resulting winner distributions are

\[
S_P=\frac1{686}(392,0,56,96,30,112),
\]

\[
S_Q=\frac1{686}(0,392,224,3,60,7).
\]

For \(E=\{0,3,5\}\),

\[
S_P(E)=\frac{300}{343},
\qquad
S_Q(E)=\frac5{343}.
\]

Therefore,

\[
S_P(E)-8S_Q(E)
=\frac{300-40}{343}
=\boxed{\frac{260}{343}}.
\]

The positive terms of the directional deficit are precisely the three selected coordinates.

The general witness specializes to the same construction with one zero-mass symbol.

The intermediate constants are

\[
G=\frac14,\qquad
\rho=\frac{11}{4},\qquad
r=2,\qquad
\operatorname{mixCoord}(G)=\frac58,
\]

\[
\operatorname{mixEnd}=\frac25,\qquad
\operatorname{acceptEnd}=1.
\]

The regime boundaries are

\[
\rho^3=\frac{1331}{64},
\qquad
A\rho^2=\frac{121}{2}.
\]

I independently evaluated the defining integral at the four stated points.

| \(c\) | Exact value | Numerical evaluation | Regime |
|---:|---:|---:|---|
| 1 | \(19/21\) | 0.904761905 | Ray |
| 8 | \(260/343\) | 0.758017493 | Ray |
| 32 | \(326/539\) | 0.604823748 | Block |
| \(121/2\) | \(4/7\) | 0.571428571 | Flat |

All four values are formal Lean results. The final result holds for every \(c\ge121/2\).

### 3.8. Comparison with Theorem 3

**Lines 53 to 65, 106 and 2291 to 2446. Verdict OK for the formula. PROBLEM for its description.**

I checked [arXiv 2402.13087v3](https://arxiv.org/html/2402.13087v3), including Proposition 1, Algorithms 2 to 4, Theorems 2 and 3, Sections V and VI-C, and Appendix B-C.

Theorem 3 gives

\[
\epsilon_{\mathcal H}
=
\epsilon_f+
\max_{a\in[0,1]}
\log\frac{\omega_\xi(1-a)}{\omega_\xi(f(a))}.
\]

Algorithm 3 computes \(\epsilon_f\) from the trade-off function \(f\) at

\[
z=\frac{\delta_{\mathcal H}}{\omega_\xi(1)}.
\]

For geometric repetition,

\[
\omega_\xi(t)=
\frac{\gamma}{(1-(1-\gamma)t)^2},
\qquad
\omega_\xi(1)=\mathbb E[K]=\frac1\gamma.
\]

Consequently,

\[
z=\gamma\delta'.
\]

Proposition 1 gives the trade-off function implied by a single approximate-DP guarantee.

\[
f_{\epsilon,\delta}(x)=
\max\left\{0,1-\delta-Ax,\frac{1-\delta-x}{A}\right\}.
\]

Set

\[
y(x)=1-f_{\epsilon,\delta}(x).
\]

Then

\[
y(x)=\min\left\{Ax+\delta,\,
1-\frac{1-\delta-x}{A},\,1\right\}.
\]

This is exactly `envelope` at line 2293.

Substituting the geometric derivative into Theorem 3 yields

\[
B=\max_{x\in[0,1]}
\frac{\gamma+(1-\gamma)y(x)}
{\gamma+(1-\gamma)x}.
\]

The derivative ratio contributes \(2\log B\).

The maximum is attained at one of

\[
0,\qquad \frac{1-\delta}{1+A},\qquad 1-\delta.
\]

`rankSup_eq` proves the correct three-breakpoint formula.

For \(z\ge\delta\) and \(\delta<1\), Algorithm 3 gives

\[
A_z=\max\left\{1,
A-\frac{(z-\delta)(1+A)}{1-\delta}\right\}.
\]

Therefore,

\[
\boxed{\epsilon'_{\mathrm{Th3}}=\log A_z+2\log B}.
\]

`accountantEps` and `accountantEps_eq` reproduce this expression exactly.

#### The applicability condition

Algorithm 3 returns infinity if \(z<1-f(0)\). Here \(1-f(0)=\delta\).

Consequently,

\[
\delta'<\delta/\gamma
\]

precludes a finite result from this class-level conversion.

The empty-set proof at lines 2433 to 2439 captures this fact correctly.

There is a formalization detail. `accountantEps` is a real-valued expression involving `sInf`. Lean assigns a value to an empty infimum in the ambient real order. Hence the definition alone does not represent infinity outside the applicability domain.

The qualification at lines 2302 to 2305 is essential. The same condition belongs in the module docstring.

#### Fairness of the comparison

Theorem 3 is a general result for a supplied one-run trade-off guarantee. The file uses the common trade-off lower bound implied by the \((\epsilon,\delta)\) class.

The phrase “largest trade-off envelope” at line 106 reverses the relevant ordering.

The function \(f_{\epsilon,\delta}\) is a lower bound on the admissible trade-off functions. Its complement \(y\) is an upper bound on event probabilities.

The event envelope is attainable for each \(x\). A Bernoulli pair with probabilities \(x\) and \(y(x)\) satisfies the required inequalities in both directions.

Thus the comparison fairly evaluates what the accountant gives from the same one-run information.

A particular known Gaussian mechanism or training algorithm may supply a stronger trade-off function.

There is also a score-convention distinction.

* Algorithm 2 in the paper updates the winner only for a strictly larger score. This implements first-index selection.
* The density derivation preceding Theorem 3 discusses injective scores and continuous score densities.
* Lean handles arbitrary measurable real scores, atoms and ties.

The first-index convention agrees with the Lean winner law by exchangeability.

The geometric accountant expression also admits a direct justification with ties. The two density denominators are controlled separately by \(B\), using the strict and weak score events. Thus \(w_P\le B^2w_Q\). Also \(w_P\le1/\gamma\). Applying the one-run \((\log A_z,z)\) inequality to the bounded winning density gives the additive term \(z/\gamma=\delta'\).

The Lean module does not formalize this general accountant-validity argument. Line 115 correctly identifies that limitation.

No failure of Theorem 3 is established or needed for this comparison.

**Replacement for lines 53 to 59**

> We specialize Theorem 3 of arXiv 2402.13087v3 to geometric repetition and the common trade-off guarantee implied by one-run \((\epsilon,\delta)\)-DP. The theorem gives a sufficient parameter from the supplied trade-off function. We compare that parameter with the exact worst-case profile for the same one-run information. A particular mechanism may admit a stronger trade-off guarantee.
>
> The conversion requires \(z=\delta'/\mathbb E[K]=\gamma\delta'\ge\delta\). For \(\gamma=1/8\) and \(\delta=1/7\), it gives no finite parameter for \(\delta'<8/7\). The exact profile nevertheless gives the guarantee \((\log8,260/343)\).

**Replacement for the modelling-table row at line 106**

> We use the lower trade-off bound \(f_{\epsilon,\delta}\) from Proposition 1, equivalently the upper event-probability envelope \(y=1-f_{\epsilon,\delta}\). For geometric repetition and \(\gamma\delta'\ge\delta\), the specialization of Algorithms 3 and 4 is \(\log A_z+2\log B\).

**Additional modelling-table row**

> The published selection algorithm retains the first maximizer. Exchangeability gives the same released-output law as the uniform tie rule used here. The Lean proof permits measurable scores with atoms and ties.

### 3.9. Independent accountant calculations

**Lines 57 to 69 and 2491 to 2562. Verdict OK for all numerical values.**

#### Example 1

\[
\gamma=\frac18,\quad A=8,\quad\delta=\frac17.
\]

Then

\[
\delta\mathbb E[K]=\frac87.
\]

Every meaningful target \(\delta'\le1\) lies below the conversion threshold.

The exact profile at \(c=8\) is \(260/343\). Both claims reproduce.

#### Example 2

\[
\gamma=\frac14,\quad A=8,\quad
\delta=\frac17,\quad\delta'=\frac{94}{147}.
\]

The calculation gives

\[
G=\frac5{14},\qquad z=\frac{47}{294},
\]

\[
A_z=\frac{219}{28},\qquad B=\frac{26}{9}.
\]

Hence

\[
A_zB^2=\frac{12337}{189}
=65.2751322751\ldots
\]

The accountant gives approximately \(4.178611141\).

The exact least epsilon is \(\log8=2.079441542\ldots\).

The saving in epsilon is approximately \(2.099169599\).

The exact profile at the accountant multiplier is \(2/5\).

The formal conclusion proves the exact fraction. The numerical inequality \(12337/189>65\) is a direct arithmetic consequence. It is absent from the theorem's displayed conclusion. I checked it separately in Lean.

#### Example 3

\[
\gamma=\frac18,\quad A=8,\quad
\delta=\frac1{63},\quad\delta'=\frac{180}{343}.
\]

I obtained

\[
G=\frac5{36},\qquad z=\frac{45}{686},
\]

\[
A_z=\frac{45845}{6076},
\qquad B=\frac{586}{143}.
\]

Therefore,

\[
A_zB^2
=\frac{3935747405}{31062031}
=126.7060548938\ldots
\]

The accountant gives approximately \(4.841869875\).

The exact least epsilon is again \(\log8\).

The saving is approximately \(2.762428334\).

The strict comparison with \(\log126\) is explicitly proved at lines 2526 to 2529.

#### Example 4

\[
\gamma=\frac1{100},\quad
A=\frac{10001}{10000},\quad
\delta=0,\quad\delta'=\frac1{10000}.
\]

The exact profile at zero is

\[
\delta^*(0)=\frac1{20001}<\frac1{10000}.
\]

The least admissible epsilon is zero.

The accountant has

\[
A_z=\frac{10000979999}{10000000000},
\qquad B=\frac{336700}{336667}.
\]

Its epsilon is approximately \(0.000294024901\), strictly positive.

This example demonstrates a relative reduction of 100 percent, with a very small absolute epsilon difference.

#### Small-delta numerical examples

For \(\gamma=0.01\), \(\delta=10^{-7}\) and \(\delta'=10^{-4}\), I numerically integrated `mixDensity` and inverted `tunedDelta`.

| Base \(\epsilon\) | Theorem 3 | Exact least \(\epsilon'\) | Absolute saving |
|---:|---:|---:|---:|
| 1 | 2.953703269 | 2.868246893 | 0.085456375 |
| 8 | 17.144354463 | 17.125054097 | 0.019300366 |
| 0.1 | 0.296031854 | 0.263731578 | 0.032300276 |

All six displayed approximations at lines 67 to 68 round correctly.

The numbers 65 and 126 are lower bounds on the accountant's **exponential multiplier** \(e^{\epsilon'}\). They do not measure the improvement factor relative to the exact multiplier 8.

The two rational comparison targets are approximately 0.63946 and 0.52478. These are far from the small failure probabilities normally used in privacy applications.

The current prose labels the original rational example as illustrative. It gives insufficient emphasis to the same limitation in the two comparison examples.

**Replacement for lines 60 to 69**

> The next two rational comparisons use deliberately large target deltas to simplify the arithmetic. At \(\gamma=1/4,\delta=1/7,\delta'=94/147\), the exact least epsilon is \(\log8\). The class-level accountant gives \(\log(12337/189)\). At \(\gamma=1/8,\delta=1/63,\delta'=180/343\), the exact least epsilon is again \(\log8\). The accountant gives \(\log(3935747405/31062031)\). Its exponential multipliers exceed 65 and 126, respectively.
>
> For the separate example with \(\gamma=1/100,A=10001/10000,\delta=0,\delta'=1/10000\), zero epsilon is sufficient. The accountant gives a positive epsilon.
>
> Numerical calculations outside Lean give smaller absolute savings at \(\gamma=0.01,\delta=10^{-7},\delta'=10^{-4}\). For base epsilon 1, 8 and 0.1, the respective savings in epsilon are approximately 0.0855, 0.0193 and 0.0323.

### 3.10. Description of the proof

**Lines 73 to 93. Verdict PROBLEM in prose.**

The selection identity and the limiting argument are accurately described.

The potential argument is present in the code. The proof handles positive contributions from the \(Q\)-favoring component. Lines 768 to 880 establish the two expressions for the potential and split crossing segments at the boundary.

`chain_le` assumes an antiderivative with the required derivative. `hasDerivAt_potential`, at line 1031, supplies it through the fundamental theorem of calculus.

This hypothesis does not conceal a missing existence proof.

There are three issues in the reduction and path description.

#### Monotonicity

Lines 77 to 79 attribute the estimate to monotonicity in the law of one run. The precise relation is coordinatewise domination of finite subprobability mass functions.

`winMass_mono` proves that claim at line 1017. `sum_winMass` supplies the total-mass calculation.

Restricting a probability vector to its pure part of mass \(1-\delta\) reduces the total winning mass by

\[
1-\frac{\gamma(1-\delta)}{G}
=\frac{\delta}{G}.
\]

#### Coordinates

The transformation

\[
\alpha=\frac{AU-V}{A-1},
\qquad
\beta=\frac{AV-U}{A-1}
\]

requires \(A>1\).

The coordinates separate the two extremal common likelihood-ratio components. For arbitrary original outputs with intermediate likelihood ratios, both coordinates may move.

The code uses the separate \(A=1\) argument at lines 1188 to 1193.

#### Integral multiplier

The last sentence of line 86 omits the multiplier \(\gamma/(1-\gamma)\).

The actual bound is

\[
\delta^*(\epsilon')
=
\frac{\delta}{G}
+
\frac{\gamma}{1-\gamma}
\int_G^1\operatorname{mixDensity}(A,c,\alpha)\,d\alpha.
\]

`mixDensity` is the positive part of the optimized rate. This qualification is also relevant in the flat regime.

The omitted multiplier can exceed one when \(\gamma>1/2\). The unscaled inequality is therefore unsafe as a general statement.

**Replacement for lines 77 to 86**

> The reduction to leaky randomized response is known. For finite laws, `exists_pure_part` constructs subprobability masses of total mass \(1-\delta\) satisfying the two pure multiplicative inequalities. The winning masses are monotone under coordinatewise increases of these masses. The total-mass identity bounds the extra contribution by \(\delta/G\).
>
> For \(A>1\), traverse the common score levels from highest to lowest. The coordinates \(\alpha=(AU-V)/(A-1)\) and \(\beta=(AV-U)/(A-1)\) track the two extremal likelihood-ratio components. Both move from \(G\) to 1. At fixed \(\alpha\), the largest rate is obtained at \(\beta=\min\{1,(rA-1)\alpha/(A-r)\}\) when \(r<A\), and at \(\beta=1\) otherwise. The function `mixDensity` takes its positive part. The common contribution is bounded by \(\gamma/(1-\gamma)\) times its integral from \(G\) to 1. The case \(A=1\) follows separately from equality of the common parts.

### 3.11. Parameter dependence

**Lines 129 to 131. Verdict PROBLEM.**

The statement that the formulas depend only on \(A,c,G\) is false for the complete profile.

The path integrand and the chosen endpoints have that dependence. The full value also includes \(\delta/G\) and \(\gamma/(1-\gamma)\).

I verified the following counterexample in Lean.

Take

\[
A=8,\qquad c=64.
\]

The two parameter choices

\[
(\gamma,\delta)=\left(\frac18,\frac17\right)
\quad\text{and}\quad
(\gamma,\delta)=\left(\frac14,0\right)
\]

both give \(G=1/4\).

Their exact profiles are \(4/7\) and zero, respectively.

**Replacement for lines 129 to 131**

> The referee report uses a four-symbol experiment and a continuous path. The Lean proof decomposes finite laws, works with score-level masses and passes to general measurable scores by a limit. In the coordinates \(\alpha,\beta\), the integrand and the path endpoints depend only on \(A,c,G\). The complete profile adds \(\delta/G\) and multiplies the integral by \(\gamma/(1-\gamma)\).

### 3.12. Prior art and novelty

**Lines 77 and 117 to 127. Verdict PROBLEM in wording.**

I repeated the literature search on 24 December 2026.

The search covered exact privacy profiles, randomized private selection, geometric repetition, truncated negative binomial repetition, optimal hyperparameter accounting, hockey-stick divergence, adaptive selection, randomized stopping and worst-case score functions. It included searches restricted to 2024 through 2026.

The following precedents remain directly relevant.

| Component | Prior-art verdict | Source |
|---|---|---|
| Extremal four-symbol approximate-DP experiment | Known | [Kairouz, Oh and Viswanath, Theorem 2.5 and Sections 6.1 and 6.2](https://arxiv.org/html/1311.0776v4) |
| Simulation of arbitrary neighboring distributions | Known | [Murtagh and Vadhan, Definition 3.1 and Lemma 3.2](https://arxiv.org/html/1507.03113v2) |
| Two-denominator geometric winner probability | Known | [Liu and Talwar, proof of Theorem 3.2](https://arxiv.org/html/1811.07971v1) |
| Three-output selection sharpness constructions | Partly known | [Papernot and Steinke, Appendix D.3](https://arxiv.org/html/2110.03620v2) and [Xiang et al., Example 1](https://arxiv.org/html/2402.13087v3) |
| General selection divergence bound | Known | [Koskela et al., Theorem 4.1](https://arxiv.org/html/2402.06701v1) |
| Selection accounting from a trade-off function | Known | [Xiang et al., Theorem 3](https://arxiv.org/html/2402.13087v3) |
| Geometric pure-DP upper threshold | Follows easily | Substitution into Xiang et al., Theorem 3 |
| Exact approximate-DP three-regime profile | We did not find an earlier derivation | Closest source is Xiang et al., Theorem 3 and Section VI-C. |
| Optimal mixed order for the hockey-stick objective | We did not find an earlier derivation | Closest source is Xiang et al., Section VI-C. |
| Potential controlling the positive contribution of the second component | We did not find an earlier derivation | The argument in Section 3.5 of the referee report remains distinct from the identified selection bounds. |

The distinction between divergence measures is important.

Xiang et al., Theorem 2, studies Rényi divergence and injective score functions on finite alphabets. The present profile maximizes hockey-stick divergence. Its mixed-level witness does not establish a contradiction with that Rényi-divergence statement.

Section VI-C of the same paper asks how to choose a worst-case score and how that choice depends on the repetition law. H2 answers a specific instance of that question for the class defined by one approximate-DP guarantee.

I did not find an earlier exact three-regime approximate-DP profile for either geometric repetition or the full truncated negative binomial family.

The Lean file establishes the geometric case. The broader repetition-law results in the referee report retain their separate mathematical status.

The search is incomplete. It cannot establish absolute priority. Proceedings available only as PDF files were outside the requested reading method.

**Replacement for lines 121 to 127**

> The reduction to leaky randomized response is known from Kairouz, Oh and Viswanath, Sections 6.1 and 6.2, and Murtagh and Vadhan, Lemma 3.2. Liu and Talwar give the geometric winner-probability identity in the proof of Theorem 3.2. Papernot and Steinke, Appendix D.3, and Xiang et al., Example 1, give related three-output constructions. Koskela et al., Theorem 4.1, give a general selection divergence bound.
>
> The geometric pure-DP upper threshold follows easily from Xiang et al., Theorem 3. Their Theorem 2 concerns Rényi divergence. Section VI-C discusses the choice of a worst-case score. To our knowledge, the exact three-regime hockey-stick profile and the optimizing mixed order for the approximate-DP class have no earlier published derivation in the sources we searched.

## 4. Consistency with BestOfKPatient.lean

**`DPLean/Selection/BestOfKProfile.lean`, lines 149 to 150, 192 to 198, 2164 to 2185.**

**`DPLean/Selection/BestOfKPatient.lean`, lines 189 to 213, 1336 to 1340, 1596 to 1607, 1768 to 1781, 1829 to 1867 and 1988 to 2086.**

**Verdict OK.**

The two files use the same geometric repetition mass

\[
\Pr(K=k+1)=\gamma(1-\gamma)^k.
\]

The uniform tie weights agree definitionally after expanding the corresponding definitions.

`BestOfKPatient.uniformTieLaw_eq` identifies this law with its first-index selection mechanism. `BestOfKProfile.tie_eq_first` establishes the same equality through the fixed-count integrals.

For \(n=1\), the patient file gives

\[
R_1=\frac{A+\gamma}{1+\gamma A}.
\]

For geometric repetition, \(\eta=1\), its exact parameter is

\[
T_1=\epsilon+2\log R_1.
\]

The profile file gives

\[
\delta^*(\epsilon')=0
\quad\Longleftrightarrow\quad
e^{\epsilon'}\ge
A\left(\frac{\gamma+A}{A\gamma+1}\right)^2.
\]

Taking logarithms yields exactly

\[
\epsilon'\ge
\epsilon+2\log\frac{A+\gamma}{1+\gamma A}.
\]

The admissible parameter sets therefore agree at one record and \(\delta=0\).

The patient result uses Boolean replacement adjacency with a group containing exactly one record. Any symmetric neighboring pair can be represented on that domain. The upper-bound and sharpness interpretations agree.

At \(\epsilon=0\), the patient upper bound is zero. The profile file gives the same conclusion from `tunedDelta_one`.

There is also no conflict between finite attainment in H2 and strict event nonattainment in H1.

At the pure threshold, H2 maximizes

\[
S_P(E)-e^{T_1}S_Q(E).
\]

Its maximum is zero. A null event attains zero.

The patient theorem concerns whether a positive-probability event attains the likelihood ratio \(e^{T_1}\). It proves strictness for those events.

These statements are compatible.

**Proposed cross-reference sentence**

> At \(\delta=0\), the zero-profile threshold agrees with the geometric one-record result of `BestOfKPatient`. Attainment of a zero hockey-stick deficit permits a null event. The strict likelihood-ratio result in that file concerns events of positive probability.

## 5. Publication status of numerical claims

The following table distinguishes formal conclusions, direct arithmetic, source facts and numerical calculations.

| File and lines | Claim | Verification status |
|---|---|---|
| PowerIterationRelease 8 to 12 | Rank one, \(m\ge2,n\ge768,\delta_0=10^{-5}\), budgets 3, 6 and 9 | Lean theorem |
| PowerIterationRelease 11 | Calibration formula | Lean definition and equality theorem. HTML equation number needs correction. |
| PowerIterationRelease 14 to 15 | 200 rounds, rank eight, total budgets and experimental delta | Verified published experimental settings |
| PowerIterationRelease 20 | \(k+1\) iterations | Lean definition |
| PowerIterationRelease 45 to 46 | Three strict lower bounds | Lean theorems |
| PowerIterationRelease 50 to 53 | GDP parameters \(2\sqrt2/\sigma\) and \(2/\sigma\) | Lean theorems under the stated hypotheses |
| PowerIterationRelease 61 to 67 | Thresholds \(5/4,23/5,11/2\) and density factor | Lean definitions and lemmas |
| PowerIterationRelease 69 to 72 | Distance bounds \(2C,2\sqrt2C,4C^2\) | Lean proofs |
| PowerIterationRelease 80 | Ordinary Gaussian failure at 9 | Independently certified in the scratch audit. Absent from the supplied module's own conclusions. |
| PowerIterationRelease 81 to 82 | Ordinary Gaussian deficits at 3 and 6 | Correctly labelled numerical |
| PowerIterationRelease 83 to 84 | Five raw-pair deficits | Correctly labelled numerical |
| PowerIterationRelease 84 to 85 | Entire interval \(0<\epsilon_0\le2\) | External analytic proof. Correctly identified as outside the module. |
| PowerIterationRelease 86 to 88 | Six sufficient noise factors | Correctly labelled numerical |
| PowerIterationRelease 94 to 98 | Review date, paper versions and citation | Verified source facts |
| BestOfKProfile 11 | Geometric probability mass | Lean definition |
| BestOfKProfile 26 to 34 | Six-symbol example and four profile values | Lean theorems |
| BestOfKProfile 38 to 39 | Seven-symbol alphabet | Lean witness. Some masses may vanish. |
| BestOfKProfile 43 to 51 | Regime thresholds, pure threshold and zero-budget expression | Lean theorems under their respective hypotheses |
| BestOfKProfile 57 to 59 | Conversion threshold \(8/7\) | Lean theorem |
| BestOfKProfile 60 to 61 | \(94/147,\log8,\log(12337/189),2/5\) | Lean theorem |
| BestOfKProfile 61 | \(12337/189>65\) | Direct arithmetic. Independently checked in scratch Lean. |
| BestOfKProfile 62 to 63 | \(180/343,\log8,\log126\) comparison | Lean theorem |
| BestOfKProfile 64 to 65 | Least epsilon zero | Feasibility and comparator positivity formally proved. Minimality separately checked in scratch Lean. |
| BestOfKProfile 67 to 69 | Six decimal accountant and exact values | Correctly labelled numerical |
| BestOfKProfile 102 | \(\mathbb E[K]=1/\gamma\) | Exact geometric-series identity. No separate expectation theorem in this module. |
| BestOfKProfile 106 | Theorem 3 specialization | Algebraically verified against the published theorem. The module formalizes the specialized expression and example comparisons. |
| BestOfKProfile 112 to 113 | Distinct-score nonattainment | External proof with the finite-alphabet restriction. |
| BestOfKProfile 121 to 127 | Theorem numbers and prior-art citations | Verified against the identified HTML sources. |

The additional normalized-output estimates \(3.73237041\cdot10^{-5}\), \(0.00340964702\) and \(0.04071722543\) are numerical results of this audit. They have independent simulation and quadrature support. The certified post-normalization lower bounds remain the formal quantitative claims of `PowerIterationRelease.lean`.