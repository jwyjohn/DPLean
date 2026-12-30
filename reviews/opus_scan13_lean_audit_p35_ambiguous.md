# Independent audit of a Lean file, round 13, part p35_ambiguous (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

**Verdict: PASS WITH TEXT FIXES.** No theorem is false, vacuous or mis-stated. No statement or proof must change.

| File | Severity | Problem | Fix |
| :--- | :--- | :--- | :--- |
| `DPLean/Unlearning/AmbiguousTarget.lean` | serious | none | |
| lines 43–46 | moderate | "It excludes every δ allowed by equation (16)" leaves out the condition. Equation (16) also allows retraining laws with noise. The exclusion holds for the point masses of Proposition 3. | T4 |
| lines 50–54 | moderate | The Gaussian part does not say plainly that the paper has no such model. "(not in Lean as a claim about the paper)" can be read in two ways. The two directions are not written, and φ and Φ are not defined. | T5 |
| lines 84–89 | moderate | "Prior work" does not say what Theorem 3.1 of 2610.10519 bounds (ε of a Rényi guarantee, not δ) or what it assumes. | T8 |
| lines 9–10, 22–24, 36–41, 59–62, 74–79 | minor | Missing definition of certified removal; direction not written out; "k positive deletions"; status of the two mass conditions; "restriction beyond" does not name e < a². | T1, T2, T3, T6, T7 |
| lines 212, 222, 329 | minor | "proposed" is a leftover of the plan; the envelope family is not named; "same tails" and "mass one" need hypotheses. | T9–T11 |
| public theorems | minor, no replacement | 16 of 17 public theorems have no docstring of their own. The module docstring covers most of them; `densityMass`, `densityEven` and `commonDensity_nonneg` are not named anywhere. | |

I formed my view from the Lean file and the sources. The brief contains large parts of the referee report. I read the brief before the numerical work, and the referee report itself during that work. All programs and Lean tests are my own. The web pages were read through a tool that paraphrases a page, so statements about the papers rest on that.

## Answers

**1. Compilation.** Exit code 0, empty output. All 17 public theorems use only `propext`, `Classical.choice`, `Quot.sound` (`Tests.lean` in my folder): `finiteTargetBound`, `finiteTargetReal`, `uniformTargets`, `leastPointSlack`, `infiniteTargetBound`, `exampleOneBound`, `gaussianTargetBound`, `densityMass`, `densityEven`, `commonDensity_nonneg`, `commonLaw_probability`, `endpointCertificate`, `radiusSlack_eq`, `leastEndpointSlack`, `intervalCertificate`, `commonDensity_eq`, `leastIntervalSlack`. No `sorry`, `native_decide`, `axiom` or `decide`. Public: 24 (17 theorems, 7 definitions). Private: 35.

**2. Finite targets.** `Indist c P Q` means Q(S) ≤ c(P(S)) for each measurable S. `Curve.approx ε δ` is x ↦ e^ε·x + δ. `SymIndist` is both directions. So the hypothesis is L(S) ≤ e^ε·1[w ∈ S] + δ: the release is bounded by the retraining law.
- `finiteTargetBound`: singletons measurable, L a probability measure, T a nonempty finite set, any real ε, δ in [0, ∞], the hypothesis for each w in T. Then 1 − 1/N ≤ δ. `finiteTargetReal`: the same as real numbers, for δ ≠ ∞.
- This direction is one of the two in equation (16), so the theorem applies to it.
- Negative ε is correct: the proof uses S = {w}ᶜ, where the ε term is zero.
- Lean instance: `Bool`, ε = −7, gives 1/2 ≤ δ.
- Linear program over all events and all laws on N + 1 points, N = 1, 2, 3, 4, ε = −2, −0.5, 0, 1, 3. For ε ≥ 0 the optimum is 1 − 1/N, with one or two directions. For ε < 0 the optimum is never below 1 − 1/N.

**3. Attainment.** The `IsLeast` set uses `SymIndist`. The lower bound uses the first half only. That is sound and gives more.
- `0 ≤ ε` is needed. For ε < 0 and S = the whole space, the second direction is 1 ≤ e^ε + δ. With N = 1 and δ = 0 it fails; I proved in Lean that then no probability law works. For N = 2 and ε = −0.5 the two-sided optimum is 0.696735, not 0.5. In all tested cases with ε < 0 it is 1 − e^ε/N (numerical).
- N = 1 gives the value 0 (Lean instance). There is no coercion trap: 1/N ≤ 1, so the truncated subtraction is exact, and N ≠ 0 because T is nonempty.

**4. Infinite targets and the source.** `infiniteTargetBound`: T an infinite set, any real ε, the same one-sided hypothesis for each w in T; then 1 ≤ δ. `exampleOneBound`: the same for the points (c + 2, 1), c in [1, 3], in ℝ × ℝ.

| Statement of the docstring | Source v1 |
| :--- | :--- |
| Eq. (16): one law for all feasible data sets, ε ≥ 0, 0 ≤ δ < 1 | confirmed; two-sided; the retraining law can be any law |
| Least squares, one ReLU neuron, n ≥ 162k | confirmed (Example 1). k is the size of the forget set |
| Fitted weights, forget set, Hessian, initial n − 2k records agree | confirmed (Theorem 1, items 1 to 4) |
| Targets (c + 2, 1) for c in [1, 3] | confirmed (Theorem 1, item 6). The full range of c is [−1, 0] ∪ [1, 3]; for c in [−1, 0] the target is (0, 1) by a tie rule |
| Proposition 3 and B | confirmed: squared gap, each forget sample, each feasible data set, each model in the class; the retraining law is a point mass |
| δ ≥ 25/B | confirmed; printed in the text after Proposition 3 |
| B ≥ 100, 25/B ≤ 1/4 | my calculation: forget inputs are (2, t) with t > 2, so the outputs are t and 10 + t, gap 10, square 100. The source does not print a value of B |

"It excludes every δ allowed by equation (16)" is exact only for point-mass retraining laws (T4). In Lean: for δ < 1 no probability law satisfies `SymIndist` for all these targets. The docstring does not say that the paper is wrong, and calls its bound valid.

**5. Gaussian lower bound.** `gaussianTargetBound`: a > 0, any real e, any measure L, L(S) ≤ e^e·N(−a,1)(S) + δ and N(a,1)(S) ≤ e^e·L(S) + δ. Then `deltaGauss (2e) (2a)` ≤ (e^e + 1)·δ. `deltaGauss ε μ` = Φ(−ε/μ + μ/2) − e^ε Φ(−ε/μ − μ/2), the Gaussian profile, exact for the pair N(0,1), N(−μ,1) (`deltaGauss_exact`, any real ε).

Linear program with both directions at both endpoints. It uses exact interval masses, so its value is at or below the true optimum. D = `deltaGauss(2e,2a)/(1+exp e)`.

| e | a | e ≥ a² | program | D | 1/2 − E Φ(−a) |
| ---: | ---: | :--- | ---: | ---: | ---: |
| −2 | 0.5 | no | 0.864665 | 0.864665 | 0.458 |
| −1 | 1 | no | 0.664958 | 0.664958 | 0.442 |
| 0 | 0.5 | no | 0.191462 | 0.191462 | 0.191462 |
| 0.1 | 0.5 | no | 0.159013 | 0.153135 | 0.159013 |
| 0.5 | 1 | no | 0.238422 | 0.192494 | 0.238422 |
| 1 | 2 | no | 0.438159 | 0.238634 | 0.438159 |
| 3 | 1.9 | no | 0.024853 | 0.024869 | < 0 |
| 1 | 0.5 | yes | 0.00562723 | 0.00562723 | < 0 |
| 1 | 1 | yes | 0.0892611 | 0.0892611 | 0.0687 |
| 2 | 1.4 | yes | 0.0430275 | 0.0430278 | < 0 |

The bound holds everywhere. Below D the program differs only by the grid: for (2, 1.4) it goes 0.042972, 0.043025, 0.043025, 0.0430275 with 240, 480, 960, 1920 cells. The bound is tight at the tested e < 0. It is not tight in some cases with 0 < e < a²; there the optimum agrees with max{D, 1/2 − E Φ(−a)} (numerical). The file claims no tightness there.

**6. The density.** E = e^e, t = e/a, u(x) = φ(max(|x| − a, 0)), v(x) = φ(|x| + a), λ = (U − 1)/(U − L), L = `lowerMass`, U = `upperMass`.
- For |x| ≤ t: w = λu/E + (1 − λ)Ev. For |x| > t: w = (u + Ev)/(1 + E).
- Twelve pairs with e ≥ a² (table below): nonnegative on 200,001 points, |mass − 1| ≤ 2e-15, both conditions true.
- Search for a failure: 920 values of a from 1e-6 to 40 and 26 values of e for each, including e = a², then a local optimiser from 15 starts for each condition. **No failure found.** The margins are positive but can be very small. On e = a² with small a: 1 − L ≈ 0.665·a³ and U − 1 ≈ 0.0332·a⁵. This is a numerical statement, not a proof.
- Non-vacuity, **proved in Lean** in my folder: `lowerMass 3 1 ≤ 1` and `1 ≤ upperMass 3 1`. With them I instantiated `leastEndpointSlack` and `leastIntervalSlack` at e = 3, a = 1.
- `mixWeight` with U = L: Lean reads 0/0 as 0. Under the hypotheses U = L forces both to be 1, so each weight gives mass one, and the theorems are right (`weightFacts` treats this case). With a > 0 and e ≥ a² the case cannot occur: at x = 0 the first choice is φ(0)/E and the second is Eφ(a), with ratio exp(2e − a²/2) > 1; both are continuous there and ordered everywhere, so L < U.

**7. Endpoints.** `commonLaw_probability`: a > 0, e ≥ a², L ≤ 1 ≤ U give a probability law. `endpointCertificate`: the same hypotheses give both directions at −a and a with δ = D. `radiusSlack_eq`: a > 0 gives D = profile/(1 + E) in ℝ≥0∞. `leastEndpointSlack`: D is the least δ over all probability laws, two-sided at both endpoints.
Each of the four endpoint excesses equals D to 1e-12. The linear program agrees up to the grid error.

| e, a | D | L | U | largest interior excess − D |
| :--- | ---: | ---: | ---: | ---: |
| 1, 0.5 | 0.00562723 | 0.5105 | 1.6886 | −2.0e-3 |
| 1, 1 | 0.0892611 | 0.5957 | 1.0411 | −1.4e-2 |
| 2, 1.4 | 0.0430278 | 0.2749 | 1.2795 | −7.3e-3 |
| 0.05, 0.2 | 0.0581995 | 0.9923 | 1.0010 | −7.5e-3 |
| 3, 0.75 | 7.90610e-6 | 0.0796 | 9.1039 | −5.1e-6 |
| 3, 1 | 4.72980e-4 | 0.0895 | 6.3743 | −2.2e-4 |
| 4, 2 | 0.00729502 | 0.0473 | 2.4988 | −1.4e-3 |
| 0.01, 0.1 | 0.0352032 | 0.99934 | 1.0000003 | −3.9e-3 |
| 6, 1.5 | 7.71217e-6 | 0.0055 | 53.904 | −4.6e-6 |
| 9, 3 | 5.37039e-5 | 0.0004 | 21.877 | −1.5e-5 |
| 0.25, 0.5 | 0.104387 | 0.9269 | 1.0011 | −1.5e-2 |
| 5, 0.6 | 4.59e-18 | 0.0100 | 81.406 | −4.5e-18 |

At (5, 0.6) D is below the accuracy of the linear program, so that pair tests only the quadrature.

**8. Interval.** `intervalCertificate`: the hypotheses of question 7 and |m| ≤ a give both directions against N(m, 1) with the same D. `leastIntervalSlack`: D is the least δ over all probability laws for the whole interval. 21 means for each pair: every interior excess is below D (table). The density decreases in |x| at all grid points.
The example (5, 2.5): L = 0.02012, U = 1.85145, e = 5 < 6.25 = a². D = 0.00412697. The two-event bound ∫(max(p_m, p_a) − E²p_{−a})₊/(E + 2) is 0.00415008 at m = 2.15, the largest of seven tested means. The program with 13 means gives 0.00414588, also above D. So the sentence is true. But it does not say that e ≥ a² is the condition that fails (T7).

**9. Numbers.** Closed form and direct integration agree: 7.90610064e-6 and 2.25288996e-5. Roots: e = 2.95978 and 3.14680. All printed digits are right.

**10. Sentences.**
- More than Lean proves: "It excludes every δ allowed by equation (16)" (T4); the docstring of `commonDensity`, without its hypotheses (T11).
- Unclear: "k positive deletions", "initial n − 2k records agree" without a source, "the two directed comparisons", "a restriction beyond the mass conditions", "the corresponding values of e", φ and Φ.
- "Interval of Gaussian means": the docstring says "separate abstraction", but the words in brackets are hard to read. T5 says it plainly.
- All other sentences match a public theorem, a private lemma (`densityAnti` for the monotone density, `withinEndpoint` for the tail bound, `reflectCompare` for the reflection) or a section marked "not in Lean".

**11. Brief.** Targets 1 to 6 are complete.
- More: the lower bounds use one direction only; `gaussianTargetBound` holds for every real e (brief: e ≥ 0) and for any measure L; extra theorem `leastIntervalSlack`; explicit formula `commonDensity_eq`.
- Different: N(−a,1) → L → N(a,1) in place of N(a,1) → L → N(−a,1). The pair is symmetric, so this has no effect.
- Less: nothing in the statements. Three requests for the text are only partly met: the plain sentence that the Gaussian model is not the paper's setting, the statement that the point-mass bound holds "under the paper's own definition with point-mass retrained models", and the importance ("small to medium").

**12. Prior art.** Theorem 3.1 of arXiv 2610.10519v1 ("Why Forget-Only Unlearning Needs Memorization", 7 October 2026) assumes a two-sided (α, ε)-Rényi guarantee, α > 1, utility on empty requests, and N data sets that share a forget set, have equal or close fitted models, and have separated retraining targets. It concludes ε ≥ log N + (1/γ) log(1 − u), or a second bound, with γ = (α − 1)/α. It covers the idea "one release, N targets, disjoint sets, add the masses". It does not state a bound on δ, the value 1 − 1/N, its attainment, or δ ≥ 1. A Rényi guarantee implies an (ε, δ) guarantee, not the reverse, so its statement does not give the bound here.

| Result | Status | Depth |
| :--- | :--- | :--- |
| (i) Point-mass bound and attainment | PARTLY KNOWN, FOLLOWS EASILY | a remark |
| (ii) δ ≥ 1 for Example 1 | NOT FOUND; FOLLOWS EASILY from (i) and the printed targets | a remark, useful to readers of that paper |
| (iii) Gaussian endpoint lower bound | FOLLOWS EASILY from group privacy and the Gaussian profile, both KNOWN | a remark |
| (iv) Least density and interval statement | NOT FOUND | a small exact answer |

Also seen in search results, not opened: 2510.16629 (retrain equivalence), 2606.01527 (utility of approximate unlearning), 2603.03172 (retain sensitivity), 2410.22699 and 2510.09485 (private sampling), 2604.10274 and 2406.17964 (universally closest refinements). From the search summaries, none states (i) to (iv). The source itself has no remark that δ ≥ 1.

**13. Wording.** No "first" or "new" for a result, no software product, no local path, no statement that a paper is wrong. Version and theorem numbers are given for the source; T8 adds the version of 2610.10519.

## Replacements

All 11 were applied to a copy. The copy compiles with no output (exit code 0), and its code outside the comments is identical to the original.

**T1 (minor). The text never says what certified removal is.**

Old text:

```text
Data sets can give the same observations to a removal procedure. The procedure
then has one output law. Each feasible data set gives a retraining law.
```

New text:

```text
Certified removal compares the released model with the model retrained without
the deleted records. Different data sets can give the same observations to a
removal procedure. The procedure then has one output law, but each of these
feasible data sets has its own retraining law. The one output law must be close
to all of them.
```

**T2 (minor). The direction of the comparison is not written out.**

Old text:

```text
at each target w. This bounds L on the complement of each singleton by δ.
```

New text:

```text
at each target w: L(S) ≤ exp(ε) · 1[w ∈ S] + δ for every event S. The complement
of {w} then has L-mass at most δ. This is one of the two directions of `SymIndist`.
```

**T3 (minor). "k positive deletions" can be read as a kind of deletion; the source of the agreement is not named.**

Old text:

```text
ReLU neuron, k positive deletions and n ≥ 162k records. The fitted weights,
forget set, Hessian and initial n − 2k records agree. We assume the deterministic
retraining targets for c in [1, 3] from Theorem 1. We do not prove the network
calculation. These are theoretical parameters, not experimental settings.
```

New text:

```text
ReLU neuron, n ≥ 162k records and a forget set of k records. By Theorem 1 the
fitted weights, the forget set, the Hessian at these weights and the initial
n − 2k records agree. We take the retrained weights (c + 2, 1) for c in [1, 3]
from Theorem 1 as given. We do not prove the network calculation. These are
theoretical parameters, not experimental settings.
```

**T4 (moderate). Equation (16) allows a general retraining law. The exclusion holds only for the point-mass laws of Proposition 3.**

Old text:

```text
Proposition 3 assumes a uniform upper bound B on squared prediction gaps on
forget samples. The weights (0, 1) and (5, 1) give a gap of 10 there, so B ≥ 100.
The printed consequence δ ≥ 25/B is valid and 25/B ≤ 1/4. The bound δ ≥ 1
from the point masses is larger. It excludes every δ allowed by equation (16).
```

New text:

```text
Proposition 3 takes a point mass at the retrained weights as the retraining law.
It assumes a uniform upper bound B on squared prediction gaps on forget samples.
The weights (0, 1) and (5, 1) give a gap of 10 there, so B ≥ 100. The printed
consequence δ ≥ 25/B is valid and 25/B ≤ 1/4. For the same point masses
`exampleOneBound` gives the larger bound δ ≥ 1. So for Example 1 with these
point masses no pair with ε ≥ 0 and 0 ≤ δ < 1 satisfies equation (16). This says
nothing about retraining laws with noise, which equation (16) also allows.
```

**T5 (moderate). "abstraction of the example (not in Lean as a claim about the paper)" does not say plainly that the paper has no such model; the two directions are not given; φ and Φ are not defined.**

Old text:

```text
The interval of Gaussian means is a separate abstraction of the example
(not in Lean as a claim about the paper). For a > 0 and any real e,
`gaussianTargetBound` chains the two directed comparisons through any
intermediate measure. Reflection and translation give the pair with means
```

New text:

```text
This section is a separate model. It is not a statement about the paper, which
has no Gaussian retraining law and no interval of Gaussian means. Here a
retraining law is N(m, 1): a scalar weight m with added noise of variance one.
Below, φ and Φ are the density and the distribution function of N(0, 1).

For a > 0 and any real e, `gaussianTargetBound` uses two directed comparisons,
L(S) ≤ exp(e) · N(−a, 1)(S) + δ and N(a, 1)(S) ≤ exp(e) · L(S) + δ, and chains
them through L, which can be any measure.
Reflection and translation give the pair with means
```

**T6 (minor). The meaning and the status of the two conditions are missing.**

Old text:

```text
`commonDensity_eq` gives the formula. In the centre the density mixes
```

New text:

```text
These numbers are the masses of the two extreme choices below, so the conditions
say that a mixture has mass one. In a numerical search (not in Lean) both
conditions held at every tested pair with e ≥ a² > 0. This is not proved here, so
they stay as hypotheses.

`commonDensity_eq` gives the formula. In the centre the density mixes
```

**T7 (minor). "minimum", "corresponding" and "restriction" are not specified, and the failed condition e ≥ a² is not named.**

Old text:

```text
At e = 3 and a = 0.75 the minimum is about 7.9061e-6. A unit Gaussian at
the midpoint gives 2.25289e-5. At δ = 1e-5 and a = 0.75 the corresponding
values of e are 2.960 and 3.147. The interval conclusion needs a restriction
beyond the mass conditions. At e = 5 and a = 2.5 those conditions hold,
but disjoint events for means 2.15 and 2.5 give a lower bound about
0.00415008 using the opposite endpoint. D is about 0.00412697.
```

New text:

```text
At e = 3 and a = 0.75 the least δ is about 7.9061e-6. The release N(0, 1), a unit
Gaussian at the midpoint, needs δ about 2.25289e-5. For δ = 1e-5 and a = 0.75
the least e is about 2.960 with the common density and 3.147 with N(0, 1).
The two mass conditions alone do not give the interval conclusion. At e = 5 and
a = 2.5 they hold, but e < a² = 6.25. There D is about 0.00412697, while two
disjoint events for the means 2.15 and 2.5, compared with the mean −2.5, show
that every release for the interval needs δ of at least about 0.00415008.
```

**T8 (moderate). The reach of Theorem 3.1 is not stated.**

Old text:

```text
The point mass argument is partly known. Theorem 3.1 of arXiv:2610.10519
uses packing for a shared forget set and many targets with Rényi divergence.
Chaining is a known group privacy technique. The Gaussian profile is from
*Improving the Gaussian Mechanism for Differential Privacy* (arXiv:1805.06530).
We did not find the point mass consequence for Example 1 or the common
Gaussian interval density in the search of 30 December 2026.
```

New text:

```text
The point mass argument is partly known. Theorem 3.1 of arXiv:2610.10519v1 has
the same packing idea: one forget set, N data sets with equal or close fitted
models, and N separated retraining targets. It bounds the parameter ε of a
two-sided Rényi guarantee from below, with a leading term log N, and assumes
utility on empty requests. It does not state a bound on δ in an (ε, δ) guarantee.
Chaining is a known group privacy technique. The Gaussian profile is from
*Improving the Gaussian Mechanism for Differential Privacy: Analytical
Calibration and Optimal Denoising* (arXiv:1805.06530).
We did not find the point mass consequence for Example 1 or the common
Gaussian interval density in the search of 30 December 2026.
```

**T9 (minor). "proposed" is a leftover of the plan.**

Old text:

```text
/-- The proposed slack, in real units. -/
```

New text:

```text
/-- The slack D as a real number: the Gaussian profile at (2e, 2a) divided by 1 + exp e. -/
```

**T10 (minor). The family of the envelope is not named.**

Old text:

```text
/-- For positive a this gives the upper envelope. At negative a it gives the lower one. -/
```

New text:

```text
/-- For a ≥ 0 this is the upper envelope over |m| ≤ a of the densities of N(m, 1).
The value at -a is the lower envelope of the same family. -/
```

**T11 (minor). Equal tails and mass one need the hypotheses.**

Old text:

```text
/-- The two central choices have the same tails. The coefficient selects mass one. -/
```

New text:

```text
/-- A mixture of two choices. For 0 < a and a² ≤ e they agree where |x| > e / a. Under the
two mass conditions the coefficient gives total mass one. -/
```

## Statement or proof changes

None are needed. Optional: add the two mass conditions at (e, a) = (3, 1) as a public example of non-vacuity. The proofs are `lowerOK` and `upperOK` in `scratch/night13/audit_p35_ambiguous/Tests.lean`; they compile.

## Not checked

- A proof that e ≥ a² > 0 implies the two mass conditions. The evidence is numerical only.
- The value for 0 < e < a² (the max formula is an observation).
- The raw text of the papers; the tool paraphrases. I did not derive the minimisers of Example 1, or the constants 162, 23/8 and 25.
- The last part of 2610.10519 (about 22,000 characters) was not read.
- arXiv listings: one search page gave only one irrelevant result, and a second address gave an error. So the October to December 2026 search rests on general web search. OpenReview and Google Scholar were not searched.
- The formula in 1805.06530: I opened only the abstract page, which confirms the title. The library's own docstring gives the same attribution.
