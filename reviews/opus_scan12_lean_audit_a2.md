# Independent audit of the Lean files, round 12, part a2 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Serious | Moderate | Minor |
|---|---|---|---|---|
| `DPLean/Noise/WeightBeforeClip.lean` | **PASS WITH TEXT FIXES** | 0 | 6 | 5 |

All theorems say what their own docstrings say. All problems are in the module docstring.

## 1. Problems and replacement text

**M1 (moderate), lines 17 to 27: "the inequality as printed fails" has no referent.** Proposition 12 prints no inequality. It prints "(ε, δ)-DP". Its proof says that the sensitivity is limited to `C`.
The failure also depends on the reading of the noise. The printed line adds noise to *each* clipped gradient. Then the sum of three records has the noise variance `3σ²`, and `3C/(√3 σ) = √3 C/σ < 2C/σ`.
So with the printed noise line the three-record example does not contradict `(2C/σ)`-GDP. (It does contradict `(C/σ)`-GDP.) For a full batch, `b = 1` and noise per record, my calculation needs `a ≥ 11`.
Replace line 23 by:
> `| inverse class frequencies from the private labels, without noise | with one noise vector for each batch, calibrated to the sensitivity 2 C, the stated guarantee fails for these weights (one full-batch step) |`

Replace "So the step with the noise `N(0, σ²)` is not `(2C/σ)`-GDP (`not_logisticStep_gdp`)." (line 26) by:
> So the step with *one* noise value `N(0, σ²)` for the sum is not `(2C/σ)`-GDP (`not_logisticStep_gdp`). Here `σ` is the standard deviation; the paper writes `σ C`. The printed line adds noise to each clipped gradient. With that noise the three records do not contradict `(2C/σ)`-GDP; a larger data set is necessary (not in Lean).

**M2 (moderate), line 25: the evidence for Algorithm 4 is incomplete.** "It does not say it for Algorithm 4" is right for the algorithm box. But the sentence before Proposition 12 permits re-weighting "by class prevalence", and
Appendix B.2.1 says that weights inverse to the class prevalence are the default in the weighted methods of the paper. A reader needs both facts to see that the third reading is permitted. Replace the first two sentences of line 25 by:
> The paper describes the third choice for its Algorithm 3. For Algorithm 4 it gives no formula. The text before Proposition 12 permits weights by class prevalence, and Appendix B.2.1 names weights inverse to the class prevalence as the default of its weighted methods. The paper does not say if the prevalence is public, released with noise, or computed from the private labels in Algorithm 4.

**M3 (moderate), lines 60, 61, 71 and 95: the text does not say how the normalisation and the feature range change the example.**
- The paper assumes features in `[-R, R]^d`. The example needs `R ≥ 6C`. `C` is a free input, so the example is permitted, but the condition must be named.
- In the unit ball (Appendix B.3, for Algorithm 3) a logistic gradient has a norm of at most 1. With `C ≥ 1` and the weights with the sum 1, `norm_l1Step_sub_le_of_norm_le` gives at most `2 C (n-1)/n`: no violation.
- The lemma is only for the weights with the sum 1. This is a *repaired* normalisation. Appendix B.3 prints `n/n_c`, and Section 4.2.2 prints a still larger weight. For both, the same three records with smaller features give the same change `3 C`.
  Exact fractions: `n/n_c`, features `(2/3, -4/3, 2/3) C`, raw norms at most `(2/3) C`, sums `-3/2 C` and `3/2 C`. Printed formula of Section 4.2.2: features `(4/27, -8/27, 4/27) C`, the same sums.
  So the conclusion does not depend on the normalisation, and a raw norm above `C` is not necessary for the printed weights. The file is stronger if it says this.

Add after line 61:
> This is only for the weights with the sum `1`. For the weights `n/n_c` (Appendix B.3 of the paper) raw norms of at most `(2/3) C` are sufficient: the three records below with the features `(2/3) C, -(4/3) C, (2/3) C` also move the sum by `3 C` (calculated by hand, not in Lean).

Add after line 72:
> The paper assumes features in a known range `[-R, R]`. The example needs `R ≥ 6 C`. If all features have a norm of at most `C`, all raw gradients have a norm of at most `C`, and `norm_l1Step_sub_le_of_norm_le` applies.

**M4 (moderate), line 124: wrong description of a source.** arXiv 2612.01358v1 does not release class counts. It releases the *set of class labels*: a label is released if its count plus truncated geometric noise is above a threshold. The privacy
cost of this release is in its accounting. The referee report has the same error. Replace line 124 by:
> * A paper that uses the private class counts only in a DP release of the set of class labels, and pays for this release: arXiv 2612.01358, version 1.

**M5 (moderate), lines 110 and 111: "the true `δ`" is a lower bound for one pair.** Both the referee's check and mine give lower bounds from one pair and one test. Replace "the true `δ` at a claimed `(1, 1e-5)` is of the order `1e-4` (approximately `6e-5` to `4e-4` in two checks)" by:
> the true `δ` at a claimed `(1, 1e-5)` is at least of the order `1e-4` (lower bounds from approximately `6e-5` to `4e-4` in the checks)

**M6 (moderate), lines 120 to 127: a source is missing.** arXiv 1905.12101 (Bagdasaryan, Poursaeed, Shmatikov) says that oversampling and overweighting cannot be combined directly with DP-SGD, because its sensitivity bounds do not hold for such inputs.
It gives no formula in the passage that I read. It is the closest earlier statement about class weights. Add after line 123:
> * The remark that the sensitivity bounds of DP-SGD are not valid for oversampled or overweighted inputs: arXiv 1905.12101. No formula was found in the passage that was read.

**Minor**
- m1, line 45: the token counts in the Lean sets are real numbers. The maximisers use only `ℓ` and `L`, so the maximum is the same for natural numbers. Replace "All token counts are in `[ℓ, L]`, `0 < ℓ ≤ L`." by "All token counts are real numbers in `[ℓ, L]`, `0 < ℓ ≤ L`. The maximum uses only the counts `ℓ` and `L`, so it is the same for natural numbers if `ℓ` and `L` are natural."
- m2, line 58: the case `a = 1` is not covered by the equality. There the last record of a class changes its label. The exact value is `C (1 + b) = n C`, and the upper bound is `C (2 + b)`. Add: "For `a = 1` the bound is not attained; the exact value is `n C` (not in Lean)."
- m3, line 93: "the proof means one noise vector per batch" is an interpretation; the proof does not say it. Replace by "the proof does not say which; one noise vector per batch is the usual form".
- m4, line 21: the proof of the paper writes the sensitivity `C`, but its adjacency is replace-one. Add: "The proof writes the sensitivity `C`; for replace-one the value is `2 C`."
- m5: seven lines have more than 150 characters (45, 74, 79, 83, 108, 125, 472).

## 2. Lean
- A copy of the file compiles with the strict options and gives no error, warning or `sorry`. 33 main theorems have only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- Two instances are proved in my scratch copy: rule A with one old record, `ℓ = 3`, `L = 7` (value `1 + 7/10`); `isGreatest_l1` for the labels `0,0,1` (value `3`). So the hypotheses are satisfiable.
- `IsGreatest` sets. `isGreatest_add` and `isGreatest_replace`: all gradients, fixed positive weights. Token sets: all counts in `[ℓ, L]`, all gradients. Class sets: fixed label vector and fixed `r`, all gradients, the label of `r` changes. All maximisers are legal.
- `clip` at `0` and an empty index type give no problem. `l1Weight` is `0` if the other class is empty; this is the limit of the formula. `balancedWeight` is `0` for an empty class (junk value), but no record has that class.
- `not_logisticStep_approx` holds for each real `ε`. No hypothesis is equivalent to a conclusion.

## 3. Own calculations
- Class weights, exact fractions, `1 ≤ a ≤ 8`, `0 ≤ b ≤ 8`: l1, balanced and join formulas agree, 208 cases, no mismatch. In the cases without an equality claim, no value is above the bound. With raw norms at most `C`, a label change reaches `2C(n-1)/n` exactly.
- Token rules, natural counts, `n ≤ 4`, `ℓ ≤ 3`, `L ≤ 6`: 225 cases, no mismatch.
- `isGreatest_add` in dimension 2, 150 random weight vectors with local search: the largest ratio to the formula is 0.999999; no value above.
- Three records, `C = 1`. Labels `0,0,1`: weights `1/3, 2/3`, raw `3/2, -3, -3/2`, clipped `1/2, -1, -1`, sum `-3/2`. Labels `0,1,1`: raw `3/2, 3, -3/2`, clipped `1, 1, -1/2`, sum `3/2`. The change is `3`.
- `δ`: own RDP calibration (claimed `(1, 1e-5)`, noise for `2C`, batch 64, 20 epochs), then the binomial laws of the sampling instead of a normal approximation (values rounded to 0.05). Lower bounds from a threshold test on the sum of all steps:

| Data set | raw ≤ C | raw ≤ 2 C | raw `C n/(b+1)` |
|---|---|---|---|
| yeast_me2 | 8.3e-7 | 4.3e-4 | 0.67 |
| abalone_19 | 5.9e-7 | 3.2e-4 | 1.00 |
| mammography | 1.1e-7 | 1.4e-4 | 0.42 |

  The order `1e-4` and the range `0.4` to `1.0` are confirmed. The old minority gradients are `0` in my instance.

## 4. The paper (HTML of version 1, the only version on arXiv)
- Adjacency: same size, one entry differs. Algorithm 4: labels in `{0,1}`, gradient `w_i (ŷ_i - y_i) x_i`, then the clip, then noise with the variance `σ²C²` on each clipped gradient, then the mean over `B`. The example has the same order of weight and clip.
- The weights are not an input of Algorithm 4. Algorithm 3 has `W : D → [0,1]^n`; Section 4.2.2 computes it from the empirical class frequencies. The printed normalisation gives values above 1, as the file says.
- Experiments: 20 epochs, Opacus with recommended parameters. I found no batch size, and `δ = 1e-5` only in one figure caption. The file is right.
- What stays valid is named (public weights, DP release). The file does not say that the paper is wrong or that its experiments are not private. This is fair.
- The proceedings version exists (PMLR 267). I did not read it.

## 5. Earlier work
Three web searches. I found no source for the formulas or the example. The descriptions of 2303.00654 and 2512.03238 agree with their HTML text.

## 6. Not checked
The proceedings PDF; the code of the paper; the simulation of the referee; other pages of 1905.12101; sampled batches with noise per record.
