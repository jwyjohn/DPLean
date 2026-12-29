# Independent audit of a Lean file, round 13, part p2_balance (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict |
|---|---|
| `DPLean/Noise/LoadBalanceRelease.lean` | **PASS WITH TEXT FIXES** |

No theorem is false, vacuous or different from its own words. The problems are in the module docstring.

| # | Lines | Severity | Problem |
|---|---|---|---|
| T1 | 7-10, 18, 50-53 | moderate | The batch load is the mean of the record means. The Switch Transformer loss averages over all tokens of the batch. The two agree only for equal token counts. With unequal counts the bound can fail. |
| T2 | 29-36, 67-69 | moderate | If the gates of a record sum to one, each Jacobian maps the all-ones vector to zero. Then the "largest change" is not reached for any finite number of experts. The docstring says only that realization is outside the results. |
| T3 | 65-73 | moderate | Prior art misses arXiv 2310.03104. Its Theorem 4.2 gives, by a short adaptation, a bound below `3 R` for the same release. |
| T4 | 7-9 | minor | The factor (loss weight times number of experts) of the real loss is not named. It multiplies the sensitivity. |
| T5 | 37-41 | minor | The relation between `clipBalanceSum_le` and `exists_clipBalance_flip` is not stated. |
| T6 | 69-73 | minor | 2402.05526 and 2410.22884 are about inference. RAPTOR also omits the balancing loss, and names the dependence. |
| T7 | 44-46 | minor | `n` is the size of the smaller batch. The privacy parameter depends on `n`. This is not said next to the theorem. |

## Exact replacements

**T1 and T4.** Old (lines 7-10):

> Interpretation (not in Lean). The loss sums the load of each expert times its mean gate.
> The load has no gradient. The separate balancing gradient, on the scale of a sum,
> is the sum of the router Jacobians applied to the mean load. A different loss needs
> its own check. No printed privacy guarantee is tested here.

New:

> Interpretation (not in Lean). The theorems are about an abstract family: linear maps `J i`
> applied to the mean of the load vectors. One loss of this form, for one layer, sums the load
> of each expert times its mean gate. The load has no gradient. The balancing gradient, on the
> scale of a sum, is then the sum of the router Jacobians applied to the mean load. A factor in
> front of the loss, such as the loss weight times the number of experts, multiplies each value.
> The mean gives each record the same weight. A loss that averages over all tokens of the batch
> has this form only if all records have the same number of tokens. With different token counts
> the values below do not apply. A different loss needs its own check. No printed privacy
> guarantee is tested here.

**T2.** Old (lines 67-69):

> The witnesses use free linear maps. Their realization by a trained router, the
> derivative of a particular implementation, sampling and composition are outside
> these results.

New:

> The witnesses use free linear maps. If the gates of each record sum to one, each Jacobian maps
> the all-ones vector to zero. The upper bounds still hold, but for a finite number of experts
> the insertion value is then not attained. The realization by a trained router, the derivative
> of a particular implementation, sampling and composition are outside these results.

**T3 and T6.** Old (lines 69-73, from "The effect of shared routing"):

> The effect of shared routing is known from arXiv 2402.05526 and
> 2410.22884. The dependence across examples in the balancing loss is partly known.
> The DP training study arXiv 2402.07334 omits that loss, and the training guide
> arXiv 2512.03238 discusses the dependence. RAPTOR (arXiv 2609.05770) fixes its
> router. We did not find the sensitivity formulas in the public sources searched.

New:

> The effect of shared routing at inference is known from arXiv 2402.05526 and 2410.22884.
> The dependence across examples in the balancing loss is known. The DP training study
> arXiv 2402.07334 (Section 4.1) omits that loss for this reason. The guide arXiv 2512.03238
> (Section 7.3) advises against it in DP fine-tuning. RAPTOR (arXiv 2609.05770, Section 3.3)
> freezes the router and omits the loss. For losses built from pairwise similarities,
> arXiv 2310.03104 (Theorem 4.2) bounds the sensitivity for one added record. With
> the terms `J i (l j)` as the pairwise gradients, its argument gives a bound below `3 R` for
> the insertion change. So a bound independent of `n` is partly known. We did not find the exact
> values in the public sources searched.

**T5.** Append to the item of `clipBalanceSum_le` (after line 41):

> At this norm the bound of `clipBalanceSum_le` equals `(2n + 1) C`, so the example attains it.
> For larger `R` the trivial bound `(2n + 1) C` is smaller (not in Lean).

**T7.** Old (lines 44-45): "gives `addValue R n / σ` Gaussian differential privacy for `loadAdj n` in both directions". New: "gives `addValue R n / σ` Gaussian differential privacy for `loadAdj n` in both directions, where `n` is the size of the batch without the extra record". Append to the item: "The parameter depends on `n`. The number `R (1 + √2)/σ` covers all `n ≥ 1` (this uniform form is not stated in Lean)."

## 1. Definitions

- `IsLoad x`: nonnegative entries with sum one. This is the full simplex, not a simplex-like set.
- `meanLoad l B`: `(#B)⁻¹ Σ_{i∈B} l i`. It is zero for the empty batch. All theorems that use it as a mean assume a nonempty batch.
- `balanceRelease J l B = (Σ_{i∈B} J i)(meanLoad l B)`, from the older file.
- `loadChanges R n`: all norms of `release(n+1 records) - release(n records)`, over `‖J i‖ ≤ R` and simplex loads.
- `swapChanges`: `B ∪ {b}` against `B ∪ {a}`, with `r = #B` common records. The batch size is `r + 1`.
- `tokenLoadChanges`: the same as `loadChanges`, with loads that are means of `T ≥ 1` token vectors (`1/k` on `k` experts). `T` can differ between records, but each record still has weight one in the batch.
- `clipBalanceSum`: `Σ clip_C(g i + J i m)` with `m` the mean load of the same batch.
- `loadAdj n A B`: one set has `n` elements, and the other is this set plus one new element. So `n` is the size **before** the addition. The sensitivity theorem uses the same `n`.

**Which loss?** The abstract family is "Jacobian applied to the mean load".
- Switch Transformer (arXiv 2101.03961, equations 4 to 6): weight `α`, factor `N`, sum of `f_e P_e`, and `f` has no gradient. The gradient has the form of the file, times `α N`, for equal token counts.
- Squared coefficient of variation of the mean gates `p`: it equals `E Σ p_e² - 1`. Its gradient on the sum scale is `2E Σ_i J_i p`. This has the same form, with the gates as loads, so the upper bounds apply with the factor `2E`. The file does not claim this. My calculation, not in Lean.
- Several layers: each layer has its own simplex. The file covers one layer.

A practitioner may conclude: if each per-record Jacobian is bounded in operator norm, records have equal weight, and the balancing sum is released separately with noise, then the stated noise scale is enough for one step. The Jacobian bound must be enforced, for example by clipping each `J_i`. Ordinary clipping of the task gradient does not give it.

## 2. Main theorems

| Theorem | Plain statement | Vacuous? |
|---|---|---|
| `isGreatest_loadChanges` | `R ≥ 0`, `n ≥ 1`, at least two experts, `V ≠ 0`: the maximum is `R(√(n²+1)+√2 n)/(n+1)`. This is the value of the brief. | no; Lean example gives `√2` for `n = 1`, `V = ℝ` |
| `addValue_lt`, `tendsto_addValue`, `isLUB_loadChanges` | value `< R(1+√2)` for `R > 0`; the limit; the unattained least upper bound over `n ≥ 1` | no |
| `isGreatest_swapChanges` | `a ≠ b`, both outside `B`: the maximum is `R(√2 r + r + 1 + √(r²+1))/(r+1)` | no; Lean example gives `2` for `r = 0` |
| `isGreatest_tokenLoadChanges` | `k ≥ 1`, `2k ≤ E`, `n ≥ 1`: the maximum is `addValue R n/√k` | no; Lean example with `k = 2`, `E = 4` |
| `perpendicular_attainment` | orthogonal `x, y` of norm `q`: maps with norm at most `R` that give `addValue R n · q`. The vectors need not be loads. | no |
| `clipBalanceSum_le` | `C, R ≥ 0`, any `g`, old Jacobians at most `R`: change at most `C + √2 R n/(n+1)` | no |
| `exists_clipBalance_flip` | one common `J` of norm `√2(n+1)C`, one common `g`: each old term goes from `-Cv` to `Cv`, change `(2n+1)C` | no |
| `jointBalance_le` | sum of the two changes at most `C + w(1+√2)R` | no |
| `balanceRelease_gdp` | fixed `J, l`, `n ≥ 1`, `σ > 0`: `addValue R n/σ`-GDP for `loadAdj n` | no; instantiated at `n = 3`, `V = ℝ` |

The file compiles with no output. The eleven theorems use only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `axiom`, `native_decide` or `admit`. All my Lean examples compile.

## 3. My numbers

- **Upper bounds.** 60 000 random cases (2 to 5 experts, output dimension 1 to 3, `n` from 1 to 7, full matrices with norm at most one). The largest ratio change/bound, over insertion and replacement together, is `0.99998`.
- **Insertion.** Optimised search over loads with the best Jacobians, 2 to 4 experts, output dimension 1 and 2, `n = 1, 2, 3, 5, 8`: `1.41421, 1.68817, 1.85123, 2.02835, 2.15289`. Each equals `addValue 1 n` to `1e-9`.
- **Replacement.** 2 and 3 experts, `r = 0, 1, 2, 3, 6`: `2, 2.41421, 2.68817, 2.85123, 3.08115`. Each equals `swapValue 1 r`.
- **Special cases.** A one-dimensional output is nontrivial, and the value is attained there. For a zero output space each change is 0, so the claim fails for `R > 0`; a Lean example confirms this. With one expert the value is `R`, so the two-expert condition is needed. For `n = 0` the change is at most `R`, and `addValue R 0 = R`. So `n ≥ 1` in the Gaussian theorem is not needed mathematically.
- **Tokens.** For `2k ≤ E` the search gives the theorem's value (`k = 1, 2, 3`). For `k ≤ E < 2k` it is smaller. Example `k = 2`, `E = 3`, `n = 1, 2, 4`: `0.96593, 1.09501, 1.21376`, against `1.00000, 1.19371, 1.38310`. The found values agree with `max(1/√k, [n√(2(k-o)) + √(k n² + k + 2 n o)]/(k(n+1)))`, where `o = 2k - E` is the smallest overlap. This is numerical. The file claims nothing in this range, correctly.
- **Clip after adding.** 40 000 random cases respect `min(C + √2 R n/(n+1), (2n+1)C)`. A one-dimensional example attains this minimum for `n = 1, 2, 5, 20` and five values of `R` from far below to far above `√2(n+1)C`. So `clipBalanceSum_le` is attained for `R ≤ √2(n+1)C`, and is not attained above. The two theorems are consistent: they meet at the norm of the flip example.
- **T1.** Pooled token mean, old records with one token, new record with `T` tokens, `R = 1` for the record-mean Jacobians. For `n = 5`: `T = 1` gives `2.028`, `T = 2` gives `2.790`, `T = 1000` gives `8.031`. The value of the file is `2.028`. The supremum for `T → ∞` is at least `√2 n + 1`, so no bound independent of `n` holds.
- **T2.** With `J_i 1 = 0` the search gives the values of `R · max(√(1-1/E), [√2 n + √(n²+1-(n+1)²/E)]/(n+1))`. For `E = 2`: `0.7071` at `n = 1` and `1.9866` at `n = 20`, against `1.4142` and `2.3004`. Reason: only the part orthogonal to the all-ones vector counts, and the cost is convex in the old mean and the new load, so vertices suffice. For fixed `n` the value tends to `addValue R n` when `E` grows.

## 4. The Gaussian statement

The adjacency and the sensitivity theorem agree. The file does not say that the GDP parameter is tight, and no theorem states it. The theorem is for fixed `J, l`. For the extremal `J, l` the mean shift is exactly `addValue R n`, so the parameter cannot be improved uniformly (easy, not in Lean). Under random sampling `n` is not fixed, so the uniform number `R(1+√2)/σ` is the useful one.

## 5. Docstring against theorems

The other sentences agree with the theorems. The proof sketch is right: the weighted squares cancel the inner product, the replacement numerator is affine in each of the three loads, and the simplex diameter is at most `√2`.

## 6. Against the brief

All required and both optional items are proved. More than the brief: the joint bound in Lean, the supremum statement, records with many tokens, and only the old Jacobians bounded in `clipBalanceSum_le`. Nothing is weaker.

## 7. Prior art

| Source (HTML page) | What it says | File's description |
|---|---|---|
| 2402.05526 | expert buffers couple the inputs of a batch, at inference | right, but add "at inference" |
| 2410.22884 | token dropping leaks prompts, at inference | right, but add "at inference" |
| 2402.07334, Sections 4.1 and 5.1 | the balancing loss entangles the samples, so it is removed; no sensitivity bound | right |
| 2512.03238, Section 7.3 | load-balancing losses, capped routing and batch normalisation create dependence; no formula found | right |
| 2609.05770, Section 3.3 | freezes the router and omits the auxiliary loss, because of the dependence | right, but incomplete |
| **2310.03104v2, Theorem 4.2 (missing)** | loss `Σ_i ℓ^(i,n)(Z_i)` of similarity profiles, one record added; sensitivity at most `(G₁ + G₂ + (n-1)L)B` | **add** |

*Adaptation of 2310.03104.* Take `Z_ij = ⟨gate_i, load_j⟩` with no gradient through `load_j`, and `ℓ(z) = mean of z`. Then `B = R`, `G₁ = G₂ = 1` and `L = 1/N` for `N = n + 1` records. The result is `R(2 + n/(n+1)) < 3R`. The paper does not treat this loss, and its page gives no tightness result.

I also opened 2612.10721 (routing privacy at inference). The part that I read has no sensitivity for a load or a balancing loss. Batch normalisation is a known coupling with the same cause.

**Status.** The dependence through the balancing loss: KNOWN. A bound independent of `n`: PARTLY KNOWN (FOLLOWS EASILY from 2310.03104, with a larger constant). The exact insertion, replacement and token values: NOT FOUND. The clipped bound: FOLLOWS EASILY.
**Depth.** A small exact answer. The replacement value is the most careful part. It is not a result that the field would cite alone.

## 8. Not checked

- No trained router and no real implementation was run.
- The paper pages were read with a page-reading tool and text search, not line by line. The end of 2609.05770 and of 2612.10721 was not read.
- The formulas for `J_i 1 = 0` and for `k ≤ E < 2k` are not in Lean. The second one has no proof here.
- The library's Gaussian lemma was used as given.
- The search is not complete.
