# Independent audit of a Lean file, round 13, part p36_secondmoment (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 15; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the brief, the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

File: `DPLean/Correlated/MixtureSecondMoment.lean` (607 lines). Not edited.

## Verdict: PASS WITH TEXT FIXES

No theorem statement and no proof must change. No serious problem. No moderate problem. Five minor text problems.

| No. | Place | Severity | Problem | Fix |
|---|---|---|---|---|
| 1 | Text above the table | minor | It does not say that a minimises B and that h and r are optimised. Without this the columns V and U are not defined. It does not say that the 256-band inputs have a large simulation error (referee: 24 % and 12 % for δ). It names the circular extension only for the four-band rows, but the 256-band rows use it too. It says "rounded" noise multipliers: the source prints two decimals and does not say that they are rounded. | Replacement 1 |
| 2 | Last table row | minor | "unreported" is not exact: the referee's program prints U/δ = 238 for this row (the report does not). I get 239. The two "no gain" cells have the values 0.006 and 0.815. | Replacement 2 |
| 3 | Source paragraph, item 1 | minor | It does not say that the proposal and the estimator are those of the source. "Lemma 1 ... gives E_R Y² ≤ Bδ" mixes two places: Lemma 1 gives Y ≤ B; the inequality for the second moment is written at the end of Section 7.2. | Replacement 3 |
| 4 | Source paragraph, last item | minor | "searches of ... GitHub" says too much. The referee read the commit titles of one public library, not a GitHub search. I made no GitHub search. The two papers on accounting without sampling for independent noise are not named. | Replacement 4 |
| 5 | Lines 114 to 126 | minor (optional) | The seven scalar definitions have no docstring. | Replacement 5 |

I formed my view of the Lean file, and read the source page, before I opened the brief, the referee report and the programs.

## 1. Compilation, axioms, counts

- The single-file check printed nothing (exit code 0, 18 s).
- `tests.lean` (a copy of the file with tests added) gives `#print axioms` for all 11 public theorems. Each one: `propext`, `Classical.choice`, `Quot.sound`. The only other output is one linter warning about an unused variable in my own test.
- No `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`, `set_option`.
- Public: 11 theorems and 12 definitions (23). Private: 20 (19 lemmas and the definition `share`).

## 2. Definitions

| Name | Mathematics | Powers |
|---|---|---|
| `mixValue π x` | L = Σ π_i x_i | none |
| `mixPower π x a` | S = Σ π_i x_i^a | real |
| `crossMass π x` | W = L² − Σ (π_i x_i)² | natural (2) |
| `mixExcess π x A` | g = max(L − A, 0) | none |
| `powerCoeff A a` | β = (a−1)^(a−1) / (a^a A^(a−1)) | real |
| `splitCoeff p a h` | c = p^(a−1) h^(−max(a−1, a/2)) | real |
| `crossCost A h M` | d = 27 M / (256 A³ (1−h)²) | natural (3 and 2) |

No convention trap in the range of the hypotheses. The bases a−1, a, A, x_i, h are positive. p is positive, since p ≥ π_i > 0 and the index set is not empty (the sum of the weights is 1). 1−h > 0 and 1−r > 0. So there is no negative base, no 0^0 and no division by zero. Outside the range (for example h = 1) `crossCost` would be 0 in Lean, but h < 1 is a hypothesis in every theorem that uses it.

## 3. The pointwise theorems

Common hypotheses: finite index type, π_i > 0, Σ π_i = 1, x_i > 0, A > 0.

- `excess_le_power`: also a > 1. Then g ≤ β S.
- `excess_sq_le_split`: also a > 1, π_i ≤ p for all i, 0 < h < 1. Then g² ≤ β S (c g + d(h, W²)).
- `excess_le_components`: also 0 < r < 1 (no a, no p). Then g ≤ Σ max(π_i x_i / r − A, 0) + d(r, W²).

My test (`pointwise.py`): 108,000 random cases, 1 to 20 indices, a in (1,2), a = 2, a > 2 (up to about 10), h and r down to 10⁻⁶ from 0 and from 1, very unequal weights; then a local search (18 starts for each lemma and each size).

| Theorem | Largest left/right, random | Largest, search |
|---|---|---|
| `excess_le_power` | 1.000000 | 1.000000000 |
| `excess_sq_le_split` | 0.999998 | 0.999999584 |
| `excess_le_components` | 0.999999 | 0.999999168 |

No violation. The value 1 is the expected limit: all x_i = aA/(a−1) gives equality in the first theorem; one dominant index with h → 1 or r → 1 gives the limit in the other two.

One index: then π = 1, so p ≥ 1. The case p < 1 is impossible (a Lean `example` in `tests.lean` proves 1 ≤ p). The theorem is not empty there: p = 1 is allowed, and any larger p is allowed too.

Non-vacuity: `tests.lean` applies each theorem to π = (1/3, 2/3), x = (6, 3), A = 1. There L = 4, g = 3, W = 8 (proved), so the left sides are not zero.

## 4. `secondMoment_le`

Hypotheses: Q any measure on a measurable space; X_i measurable and positive everywhere; π_i > 0 with sum 1, π_i ≤ p; A > 0; a > 1; 0 < h < 1; k real; D measurable, D > 0 everywhere, D ≥ e^(−k) S everywhere; L and W² integrable.
Conclusion: g²/D is integrable, and ∫ g²/D dQ ≤ e^k β min(δ, c δ + d(h, M)), δ = ∫ g dQ, M = ∫ W² dQ.

| Integral | Integrable? |
|---|---|
| ∫ g dQ | follows from 0 ≤ g ≤ L (`integrable_mixExcess`) |
| ∫ W² dQ | is a hypothesis |
| ∫ g²/D dQ | is a part of the conclusion (domination by B g) |

So no integral in the statement can be read as 0 by the convention. When L or W² is not integrable the theorem says nothing. Integrability of W² is needed only for the second bound, so the theorem asks slightly more than the first bound needs. This is no error.

- `min` is right: both bounds hold for the same h, and the common factor is nonnegative.
- Every real k is allowed. A negative k is only a stronger hypothesis on D.
- The proof uses no property of the mass of Q. For the zero measure both sides are 0. For an infinite measure the hypotheses do the work.
- Test with 4,000 finite measures (1 to 11 atoms, masses 10⁻⁴ to 10³, k from −2 to 3, p sometimes above max π): the first bound was not larger in 3,587 cases, the second was smaller in 324, δ = 0 in the others. Largest ratio 0.99979. No violation.
- `tests.lean` applies the theorem to a Dirac measure with D = S.

## 5. `profile_le_components`

Hypotheses as in 4, without D, k, a, p, h; with 0 < r < 1. Conclusion: δ ≤ Σ_i ∫ max(π_i X_i / r − A, 0) dQ + d(r, M).

The component integrals are integrable. The proof does this in the first step (`hsng`, lines 394 to 403): 0 ≤ max(π_i X_i / r − A, 0) ≤ L/r, and L is integrable. So no component can be read as 0. The same measures as in 4: largest ratio 0.974, no violation.

## 6. The Gaussian cross moment

- `crossMass_eq_pairs`: W = Σ over ordered pairs i ≠ j of (π_i x_i)(π_j x_j), for all real π and x.
- `shiftRatios v z i` = exp(⟨v_i, z⟩ − ‖v_i‖²/2).
- `gramWeight π v (i,j) (k,l)` = π_i π_j π_k π_l exp(⟨v_i,v_j⟩ + ⟨v_i,v_k⟩ + ⟨v_i,v_l⟩ + ⟨v_j,v_k⟩ + ⟨v_j,v_l⟩ + ⟨v_k,v_l⟩). These are the six pairs of the four positions, each once. This is right: ‖v_i+v_j+v_k+v_l‖²/2 minus the four halves of squared norms is the sum of the six inner products.
- `gramCrossMoment` = the sum over i ≠ j and k ≠ l (both orders of each pair are counted; i = k and so on is allowed). This matches the square of W.
- `gaussian_crossMoment`: for real π of any sign and any shifts in a finite dimensional E, W² is integrable under `stdGaussian E` and its integral is `gramCrossMoment π v`.

`stdGaussian E` is the Mathlib measure: the law of Σ g_i b_i with independent g_i ~ N(0,1) and an orthonormal basis b. This is N(0, I).

My test (`gauss.py`): 40 cases in dimension 1 and 40 in dimension 2, 1 to 4 shifts, half with coefficients of mixed sign. Largest relative error of the closed form against quadrature: 6.3·10⁻¹³. Monte Carlo with 4 million draws agrees within 1.5 standard errors in four cases (two with a negative coefficient).

## 7. The hockey-stick link

- `hockeyStick ε P Q` = sup_S (P S − e^ε Q S). The first argument is the mixture, the second is N(0, I). So the theorem is about mixture against noise.
- This is the source's "forward" divergence, δ_fwd, with P the mixture (its Eq. 1). The library calls it the removal side (`RandomShift.lean`). The file uses both words correctly. The source itself does not use the word "removal".
- `weightedShifts π v` = Σ π_i · law(v_i + Z), Z ~ N(0, I). This is Σ π_i N(v_i, I). `weightedShifts_density` needs only π_i > 0 (not sum 1).
- `hockeyStick_weightedShifts` is right for every real ε. The supremum is reached at {L > e^ε}. For negative ε the value is at least 1 − e^ε > 0. My quadrature test includes A < 1 and agrees with the integral of (P − A Q)₊ to 10⁻¹⁰.
- `hockeyStick_weightedShifts_le` gives U with the Gram sum, for every real ε and 0 < r < 1.
- `tests.lean` applies both at ε = −3.

## 8. The forward estimator

`forwardSample` = (L − A)₊ / Σ π_i exp(a⟨v_i,z⟩ − a²‖v_i‖²/2) = (L − A)₊ / (dR/dQ), R = Σ π_i N(a v_i, I).

By hand: x_i^a = exp(a⟨v_i,z⟩ − a‖v_i‖²/2). So the term i of dR/dQ is x_i^a · exp(−a(a−1)‖v_i‖²/2) ≥ x_i^a · e^(−K a(a−1)/2). Right.

`forwardSample_sq_le` integrates Y² against `weightedShifts π (a • v)`, which is R. So the left side is E_R Y². My quadrature writes R as a sum of normal densities and gives the same number as ∫ g²/D dQ (relative error below 10⁻⁹). Largest ratio of E_R Y² to the bound: 0.988.

The source (HTML page): R is the uniform mixture of N(α c_i, σ²I), and Y = (1 − e^ε Q/P)₊ · P/R. Since (1 − A/L)₊ · L/D = (L − A)₊/D, this is **the estimator and the proposal of the source**, with v_i = c_i/σ, a = α. The file is more general in the weights (the source allows this in its footnote 1) and in a (the source takes the minimiser α*). The docstring does not say this: Replacement 3.

## 9. The module docstring

All sentences under "Bounds" and "Proof" agree with the theorems. No sentence there says more than Lean proves. The problems are only those in the table at the top.

| Statement about a paper | Result |
|---|---|
| 2611.17596v1: title; only v1 (12 November 2026) | confirmed |
| Lemma 1: the bound B on the range | confirmed; B = e^k β with K = κ |
| Section 4: estimator, count from the range | confirmed |
| Section 7.1: variance at most Bδ | confirmed |
| E_R Y² ≤ Bδ and the present rate | confirmed at the end of Section 7.2, not in Lemma 1 |
| The question at the end of Section 7.2 | confirmed: a provable bound on E_R Y² is left to future work |
| "The support bound stays valid" | confirmed; Lemma 1 agrees with `excess_le_power` |
| 2304.07927: title; Theorem 13 (count from a second moment) | confirmed (v2) |
| Theorem 23: second moment bound, exponential tilting, Poisson subsampled Gaussian | confirmed |
| 2601.21636: title; v3 and v4 exist; Lemma 3.2 (v3) and Lemma 4.2 (v4) | confirmed: Rényi divergence as a sum over tuples of Gram exponentials |

I read these pages through a page tool that restates the text. I did not see the raw pages.

## 10. The table

The table agrees with the referee's report and outputs after rounding. I computed M with dense matrix products (not with the referee's FFT) and wrote my own simulation (`table.py`). "Doc δ" means that I used the δ of the table.

| Row | M (circular) | M (truncated) | Bδ | V | Bδ/V | Count | U/δ | My δ (standard error) | My E_R Y² |
|---|---|---|---|---|---|---|---|---|---|
| 10, 0.44 | 3.560e6 | 2.616e6 | 2.369e−9 | 3.281e−10 | 7.222 | 7.663 | 2.560 | 2.624e−6 (7e−9) | 5.24e−11 |
| 10, 0.57 | 1336.3 | 994.9 | 7.372e−17 | 2.879e−17 | 2.561 | 3.621 | 7.468 | 7.42e−11 (3e−13) | 7.82e−20 |
| 100, 0.40 | 2.556e5 | 2.486e5 | 3.770e−9 | 8.165e−11 | 46.18 | 50.59 | 1.715 | 7.33e−7 (4e−9) | 1.21e−11 |
| 100, 0.49 | 86.16 | 84.03 | 7.907e−15 | 1.276e−16 | 61.99 | 87.79 | 2.387 | 1.00e−10 (1e−12) | 6.49e−19 |
| 1000, 0.35 | 5.036e5 | – | 4.510e−8 | 8.063e−10 | 55.93 | 61.88 | 1.708 | 1.32e−6 (2e−8) | 1.26e−10 |
| 1000, 0.42 | 29.671 | – | 1.045e−12 | 1.724e−15 | 606.1 | 769.4 | 1.426 | 4.50e−10 (1e−11) | 6.65e−17 |
| 7000 (256 bands), 0.40 | 8.418e5 | – | 7.748e−12 | 4.337e−11 | 0.179 | 0.815 | 13.24 | 1.53e−9 (2e−10) | 3.2e−15 (1e−15) |
| 7000 (256 bands), 0.35 | 6.616e9 | – | 1.422e−8 | 2.275e−6 | 0.0063 | 0.815 | 239 | 4.6e−7 (4e−8) | 5.6e−11 (7e−12) |

- Every printed number agrees with mine within rounding or within about 3 standard errors. No number must be removed.
- δ and E_R Y² are simulation estimates. I reproduced all of them within the error. For the 256-band rows the error is large, so only the order of magnitude of E_R Y² is certain.
- d(0, M) at 256 bands and σ = 0.40: 8.31e−9. Confirmed.
- The 256-band column: my own minimisation of the mean squared error, with my own gradient, gives log objective 12.1965122, equal to the referee's value to 10 digits. The lag correlation is 0.8787. The gradient at the end is 2·10⁻⁹. So the referee's column is a good minimiser of this objective. It is still not the output of the source's library.
- The row for 256 bands and σ = 0.35 is supported by the referee's report. The missing U/δ is in the referee's output (238).
- "No gain" at σ = 0.32, 0.27, 0.25: confirmed. Bδ/V = 1.1e−3, 5.4e−7, 4.6e−8.
- "U is about 1.4 to 2.4 times δ" in the rows with count ratio at least 50: confirmed (1.43 to 2.39).
- "Importance medium": as in the referee's report. I agree.
- The circular extension gives an upper bound for the truncated columns, because all entries are nonnegative. My truncated values of M confirm this at 10 and 100 modes.

## 11. Comparison with the brief

All five targets are complete. The file proves more than the brief asks: every real k (the brief: k ≥ 0), arbitrary real coefficients in the Gaussian identity, the exact hockey-stick identity for every real ε, and the theorem for E_R Y² itself. It proves nothing less.

| Docstring requirement | Met? |
|---|---|
| The first bound is known, and the count already has that rate | yes |
| The second bound can be larger than Bδ; 256 bands, 7000 modes, σ = 0.40: no gain | yes |
| "A bound of this kind", partial answer | yes |
| Table marked as not in Lean | yes |
| U is more useful where the gain is large (1.4 to 2.4) | yes |
| Prior art (2304.07927, 2601.21636), not found | yes |
| Modelling table; the reduction is a separate hypothesis | yes |
| Importance medium | yes |

## 12. Prior art

| Item | Status | Depth |
|---|---|---|
| E_R Y² ≤ Bδ | KNOWN (the source, end of Section 7.2) | – |
| (i) The bound V | NOT FOUND | a small useful result; the proof is short. People who work on this accountant could cite it. |
| (ii) The bound U | NOT FOUND as stated; FOLLOWS EASILY | a remark with practical use for few bands |
| (iii) The Gram closed form | KNOWN type (2601.21636, v3 Lemma 3.2, v4 Lemma 4.2) | a remark |

Read or searched on 30 December 2026:
- arXiv search pages, newest first: "privacy accounting" (the 40 newest), "importance sampling differential privacy accounting", "matrix mechanism privacy amplification". Four web searches.
- 2601.21636 v4, second half: the page tool found no split into one component and pairs, and no second moment bound for importance sampling.
- 2502.08202 (Privacy amplification by random allocation): bounds without sampling for independent noise. Its splits use a Poisson term and a remainder, not single components and pairs. I read the first 100,000 characters.
- 2602.17284 (efficient accounting for subsampling and random allocation) and 2609.01944 (negative dependence; the abstract covers matrix mechanisms at integer Rényi orders): abstracts only. Neither abstract states V or U.
- 2610.09651 (closed-form noise calibration for random allocation): abstract only. It uses a chi-square divergence of a Gaussian mixture, which is a second moment of the likelihood ratio, not of the estimator.

Replacement 4 names 2502.08202 and 2602.17284.

## 13. Wording

No "first", "new" or "novel" in the file. No product name, no local path, no person of the project. No sentence says that a paper is wrong.

## Replacements

Each old text occurs exactly once. I applied all five to a copy (`fixed.lean` in my folder). The copy compiles with no output.

### Replacement 1 (settings behind the table)

Old text:

```text
At ε = 10 the four-band rows use the geometric columns and rounded noise multipliers
of Table 1. The 256-band rows use the setting of Section 7.2 with an approximate column.
The inputs δ and E_R Y² are simulation estimates. The four-band bounds use the circular
extension for M. The 256-band row at σ = 0.40 uses the estimated d(0,M) = 8.3e−9.
The count ratio compares the KL count with the second moment rule at threshold δ.
Values below 1 indicate a loss. The last row gives rounded estimates only.
```

New text:

```text
At ε = 10 the four-band rows use the geometric columns and the printed noise multipliers
of Table 1. The 256-band rows use the setting of Section 7.2 with an approximate column.
In each row a minimises B, and h and r are optimised numerically for V and U.
The inputs δ and E_R Y² are simulation estimates for the truncated columns. In the 256-band
rows the relative standard error is about 24 and 12 percent for δ and is larger for E_R Y².
The bounds use the circular extension for M, and U uses the norm 1/σ for each mode.
The 256-band row at σ = 0.40 uses d(0,M) = 8.3e−9.
The count ratio compares the KL count with the second moment rule at threshold δ,
with factor 2 and the same failure probability. Values below 1 indicate a loss.
```

### Replacement 2 (last row of the table)

Old text:

```text
| 256 | 7000 | 0.35 | 4.1e−7 | 1.4e−8 | 2.3e−6 | 4.9e−11 | no gain | no gain | unreported |
```

New text:

```text
| 256 | 7000 | 0.35 | 4.1e−7 | 1.4e−8 | 2.3e−6 | 4.9e−11 | 0.006 | 0.815 | 240 |
```

### Replacement 3 (what the source contains, and which estimator this is)

Old text:

```text
  Lemma 1 and Sections 4, 7.1 and 7.2, already gives E_R Y² ≤ Bδ and its sample count
  already has that rate. V is a bound of the kind requested at the end of Section 7.2,
  a partial answer for the forward proposal. The support bound stays valid.
```

New text:

```text
  has the same forward proposal and estimator (Section 4), with vᵢ = cᵢ/σ and uniform weights.
  Lemma 1 bounds Y by B. The end of Section 7.2 states E_R Y² ≤ Bδ, and the sample count
  of the paper already has that rate. V is a bound of the kind requested there,
  a partial answer for the forward proposal. The support bound of Lemma 1 stays valid.
```

### Replacement 4 (scope of the searches, neighbouring work)

Old text:

```text
* In searches of arXiv, Zenodo, GitHub and the open web on 30 December 2026 we did not
  find V or U as stated. U follows easily by separating a large component from the pair sum.
```

New text:

```text
* For random allocation with independent noise, arXiv 2502.08202 and arXiv 2602.17284 give
  accounting methods without sampling.
* In searches of arXiv, Zenodo and the open web on 30 December 2026 we did not
  find V or U as stated. U follows easily by separating a large component from the pair sum.
```

### Replacement 5 (docstrings for the definitions)

Old text:

```text
def mixValue (π x : ι → ℝ) : ℝ := ∑ i, π i * x i

def mixPower (π x : ι → ℝ) (a : ℝ) : ℝ := ∑ i, π i * x i ^ a

def crossMass (π x : ι → ℝ) : ℝ := mixValue π x ^ 2 - ∑ i, (π i * x i) ^ 2

def mixExcess (π x : ι → ℝ) (A : ℝ) : ℝ := max (mixValue π x - A) 0

def powerCoeff (A a : ℝ) : ℝ := (a - 1) ^ (a - 1) / (a ^ a * A ^ (a - 1))

def splitCoeff (p a h : ℝ) : ℝ := p ^ (a - 1) * h ^ (-max (a - 1) (a / 2))

def crossCost (A h M : ℝ) : ℝ := 27 * M / (256 * A ^ 3 * (1 - h) ^ 2)
```

New text:

```text
/-- The weighted sum L. -/
def mixValue (π x : ι → ℝ) : ℝ := ∑ i, π i * x i

/-- The weighted sum S of real powers. -/
def mixPower (π x : ι → ℝ) (a : ℝ) : ℝ := ∑ i, π i * x i ^ a

/-- The pair sum W, written as a square minus the diagonal. -/
def crossMass (π x : ι → ℝ) : ℝ := mixValue π x ^ 2 - ∑ i, (π i * x i) ^ 2

/-- The excess g of L over A. -/
def mixExcess (π x : ι → ℝ) (A : ℝ) : ℝ := max (mixValue π x - A) 0

/-- The coefficient β, with real powers. -/
def powerCoeff (A a : ℝ) : ℝ := (a - 1) ^ (a - 1) / (a ^ a * A ^ (a - 1))

/-- The coefficient c, with real powers. -/
def splitCoeff (p a h : ℝ) : ℝ := p ^ (a - 1) * h ^ (-max (a - 1) (a / 2))

/-- The cost d(h,M) of the pair sum. -/
def crossCost (A h M : ℝ) : ℝ := 27 * M / (256 * A ^ 3 * (1 - h) ^ 2)
```

## Not checked

- The raw text of the papers (I used a page tool that restates it), and the proofs in the papers.
- The real output of the source's library for the 256-band column.
- The accountants of 2601.21636, 2502.08202 and 2602.17284 were not run against U.
- OpenReview, ePrint, Google Scholar, Zenodo and GitHub were not searched by me.
- The reduction from training to the pair (N(0, I), mixture). The file says that it is outside.
- M for the truncated columns with 1000 and 7000 modes (only the circular upper bound).
