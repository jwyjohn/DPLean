> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Public theorem | Verdict | Review finding |
|---|---|---|
| `balanced_order_isLeast` | **PASS** | Exact threshold, correct quantifiers, nonempty epochs, valid strict counterexamples below the threshold. |
| `balanced_moment_le` | **PASS** | Includes the critical order, all real shifts, \(k=1\), and arbitrary finite epoch counts. |
| `balanced_two_sided` | **PASS** | Correctly compares both allocation directions against the Poisson remove moment. |
| `balanced_epoch_le` | **PASS** | Correct for \(k\ge2\), \(a>0\), and the closed interval from the critical order through \(3/2\). |
| `balanced_core` | **PASS** | Moment assumptions and both ranges of \(r\) are correctly connected. |
| `balK_le` | **PASS** | Certified second moment bound, including both endpoints. |
| `balL_le` | **PASS** | Certificate covers every \(k\ge2\) and \(0\le r\le4/5\). |
| `balanced_moments` | **PASS** | All five moment identities hold under the stated hypotheses. |
| `balW_eq_average` | **PASS** | Correct normalization and balanced sign expansion. |
| `coshMean_basic` | **PASS** | Correct strict second moment bounds and fourth moment inequalities. |
| `coshMean_fourth` | **PASS** | Correct for every stated exponent \(p\ge0\). |
| `coshMean_log` | **PASS** | Correct variance dependent bound throughout the stated range. |
| `rpow_tangent_remainder` | **PASS** | Correct inequality, including \(y=0\). |
| `fractional_moment_le` | **PASS** | Correct boundedness, measurability and integrability hypotheses. |

### Verification evidence

**Semantics.** Unfolding the definitions gives the remove moment
\[
M_\pi(a,p)=
\mathbb E_{Z\sim N(0,I)}
\left[
\left(\sum_S\pi(S)\prod_{i\in S}e^{aZ_i-a^2/2}\right)^p
\right].
\]
The uniform sampler assigns weight \(\binom{2k}{k}^{-1}\) to each eligible subset. The Poisson sampler independently includes each coordinate with probability \(1/2\). `blockSampler` multiplies the epoch probabilities.

I independently proved in Finite.lean that these likelihood ratios are strictly positive and integrable after raising them to **every real power**. This excludes the Bochner integral degeneracy, including for \(1-p\).

* \(k=1\) gives \(T=2\) and threshold \(3/2\). A concrete Lean instantiation passed.
* All threshold denominators are positive. The zero denominator in `balV` at \(l=2k-1\) is harmless because the odd coefficient vanishes, explicitly handled in `Moments.lean:565–569`.
* At \(p=1\), both moments equal one.
* Empty epochs give unit moments at every order. `balanced_order_isLeast` correctly requires `[Nonempty κ]`.
* `OrderSharpK.lean:782–798` supplies strict reversal for sufficiently small positive shifts at every order strictly between one and the threshold. The `IsLeast` argument uses the midpoint and therefore also excludes \(r=1\).

**Certificate.** All five `decide +kernel` proofs passed fresh elaboration. `ncheck_sound` proves nonnegativity whenever \(m>0\) and \(a\le mr<b\). `Rep.nonneg` transfers this result through a strictly positive denominator.

| Certificate | Values of \(k\) | Certified interval |
|---|---|---|
| `exCheck₁` | 2 through 23 | \([0,1/3)\) |
| `exCheck₂` | 2 through 23 | \([1/3,13/16)\) |
| `unCheck₁` | Every \(k\ge24\) | \([0,1/3)\) |
| `unCheck₂` | Every \(k\ge24\) | \([1/3,13/16)\) |
| `varN_check` | Every \(k\ge2\) | \([0,13/16)\) |

The coverage includes \(r=0\), \(1/3\), and \(4/5\). The uniform proof includes the complete tail starting at \(m=24\).

**Kernel checks.** All seven source files passed `lake env lean` with Lean and Mathlib v4.34.1. Review.lean ran `#print axioms` on all 14 public theorems. Declarations.lean checked all 715 declarations, including private helpers. Only `propext`, `Classical.choice`, and `Quot.sound` occurred. No `sorry`, `native_decide`, unsafe options, or meaning changing notation or instances were found.

**Numerical sanity test.** One epoch, \(a=0.05\), with \(\Delta=M_{\rm uniform}-M_{\rm Poisson}\). The independent numerical test used Gauss–Hermite quadrature at 55 decimal digits.

| \(k\) | Critical order \(s\) | \(\Delta(s-0.001)\) | \(\Delta(s)\) | \(\Delta(s+0.001)\) |
|---|---|---:|---:|---:|
| 2 | \(7/6\) | \(+1.2795255\times10^{-10}\) | \(-2.3118101\times10^{-11}\) | \(-1.7627362\times10^{-10}\) |
| 3 | \(11/10\) | \(+1.1622944\times10^{-10}\) | \(-1.1426519\times10^{-11}\) | \(-1.4189660\times10^{-10}\) |

Increasing the quadrature nodes per coordinate from 10 to 14 changed every reported gap by less than \(5\times10^{-35}\).

### Required changes

**Theorem statements, proofs and certificates — none.**

**Documentation corrections.** [Exact replacement text for every identified passage](codex_night2_lean_review6_docstrings.md) is provided by file and line number.

1. **`Polynomial.lean:6–15,447,474,478,505`**. Correct the scaled certificate identity, the upper bound on \(\tau\), the normalization of `dN`, and the description of `logN`. `logN` represents `balLog` itself. Its callers perform the squaring.
2. **`Fractional.lean:7–8,15–16,133`**. State the boundedness and measurability requirements. The corrected residual vanishes to fourth order at one. Replace the claim about a second order zero with the precise convexity and derivative statement.
3. **`Tilt.lean:6–8,16,524,601`**. Specify the Gaussian variance and exponent range. `tiltZ_hasDerivAt'` computes the ordinary derivative. Clarify the expectation interpretation and the logarithmic bound.
4. **`Main.lean:8–11,107,116,134–135,193,326–327,386–387`**. Specify the remove direction, uniform subset law, positive finite epoch count for sharpness, common Gaussian shift, and inclusive order endpoints. Qualify the odd function integral statement.
5. **`Defs.lean:6–11,46` and `Moments.lean:6–8,342,363`**. State the score assumptions, distinguish the mixed moments from their bounds, and specify the degree cutoff of the linear functionals.
6. **`Core.lean:8–9,127` and `Polynomial.lean:129,731,1112`**. Clarify the interpolation range, logarithm parentheses, coefficient monotonicity, degree range, and distinction between the order \(p\) and offset \(\alpha\).

All review artifacts are confined to `scratch/codex_night2r/`. No project file was edited.