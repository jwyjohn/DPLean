# Independent audit of a Lean file, round 13, part p17_splitsum (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. The proof in the audited file was written by a different model (gpt-6.3-astra). The reviewer is a separate instance of the model family that chose the targets and coordinates this work, so this is not a fully external review. The work belongs to round 14; the title and the file name keep the numbering of round 13. The files in `scratch/` (including the reviewer's own check files), the prover's reports and other working files are not in this repository. The findings were applied after the review; the corrected text was not reviewed again. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

| File | Verdict | Problems |
|---|---|---|
| `DPLean/Sampling/CappedSamplerComparison.lean` | **PASS WITH TEXT FIXES** | No statement problem. Three minor text problems (T1 to T3) and one optional addition (T4). |

## Text problems

**T1 (minor), prior work, arXiv 2611.33672v1.** The text gives the binomial count as if the source stated it with the bound `D`. The source calibrates by group privacy with a released bound `D̂`, which can be larger than `D`; the projection itself costs `(ε_p, δ_p)`. The binomial count is a remark of this file.
- Old: `* arXiv 2611.33672v1, Theorem 5.3, projects once and samples retained edges. With a retained degree bound `D`, the comparison count there is binomial with `D` trials and needs no ceiling `K`. We do not compare that method here.`
- New: `* arXiv 2611.33672v1, Theorem 5.3, projects once at a separate privacy cost, releases a degree bound `D'`, samples the retained edges and uses group privacy of size `D'`. Our remark: the sampled count of one node is then dominated by a binomial count with `D'` trials, so no ceiling `K` is needed. We do not compare that method here.`

**T2 (minor), prior work, arXiv 2611.38585v1.** The text does not say that the source protects every node of a general simple graph, and that this file protects only the patient side of a bipartite graph. It also does not say that the tie rule is an addition.
- Old: `The full batch result stands. Sampling before projection and the note ceiling here are extensions outside those experiments.`
- New: `The full batch result stands. The source protects each node of a general graph; this file protects only the patients of a bipartite graph. The fixed tie rule, sampling before projection and the note ceiling are additions of this file.`

**T3 (minor), scalar results.** The text does not name the direction of the curves.
- Old: `The reference distribution in each step is centred Gaussian noise.`
- New: `The reference distribution in each step is centred Gaussian noise. So these are the curves for removal of the patient (mixture against noise). For `ε ≥ 0` they also bound the addition direction (`multigroup_one_direction`).`

**T4 (optional), prior work.** Add: `* arXiv 2506.08347v3 caps node degrees before sampling and scales gradients by node counts in the sampled batch. It gives no comparison of the two samplers of this file.`

## 1. Compile and axioms

- The single-file check gives no output (exit code 0, 21 s). No `sorry`, `admit`, `axiom`, `native_decide`.
- `#print axioms` for 13 theorems (all public theorems of the file): only `propext`, `Classical.choice`, `Quot.sound`.
- There was no compiled module of the file. I compiled a verbatim copy in my folder and imported that copy in the tests.

## 2. Definitions

`hockeyStick ε P Q = sup_S (P S − e^ε Q S)₊`. Let `X ~ Bin(K, q)`.

| Name | Meaning |
|---|---|
| `capE D a m` | `a·min(m, D)` |
| `capP D a m` | `a·D·min(m, 1)` |
| `δE K D a q σ T ε` | `H_ε(E^⊗T ‖ N(0,σ²)^⊗T)`, where `E` is the law of `a·min(X, D) + N(0,σ²)` |
| `δP D a p σ T ε` | the same with the shift `a·D·Bern(p)` |
| `capTail K D q` | `Pr[X ≥ D]` |
| `keptMean K D q` | `E[min(X, D)]` |
| `signs b`, `radius U C` | sign vector; `C·max_b ‖U(signs b)‖`. The sup is over a finite nonempty set, so there is no junk value |
| `byPatient pt p₀` | all notes of `p₀` |
| `noteAgg`, `patientAgg` | `U` applied to the coordinate-wise signed greedy sums, on the sampled notes, or on all notes of the sampled patients. Weights can depend on the history of outputs |
| `Protects A hF q σ T ε δ` | both directions of `(ε, δ)` for the T-step adaptive transcript, with the group `A` against without it |
| `Reaches F A k s` | there is a measurability proof such that, for every rate ≤ 1, `σ ≠ 0`, `T` and real `ε`, both divergences are equal to those of the scalar product pair |
| `starWeights K E x` | the constant vector `x` for each note, step and history |

- Both profiles are the REMOVE direction (mixture against noise). They are not a maximum by definition. For `ε ≥ 0` the add direction is not larger; `multigroup_one_direction` uses this.
- The T-step profile is the hockey-stick value of the T-fold PRODUCT pair. It is not a per-step value.
- `D = 0`: both shifts are zero. `T = 0`: both curves are those of equal point masses. No main scalar theorem includes these cases.
- The scan sorts by decreasing weight, then by identifier. Each sign has fresh capacities. This agrees with Algorithms 2 and 3 of the source. The single hospital has capacity `card ι`, so it never binds.

## 3. Theorems

Common scalar hypotheses (H): naturals `2 ≤ D ≤ K`, `T ≥ 1`; reals `a > 0`, `0 < q < 1`, `0 < p < 1`; `σ ≠ 0`. Let `r = capTail K D q`.

| Theorem | Statement | Check |
|---|---|---|
| `patient_le_iff` | (H): `δP ≤ δE` at every `ε ≥ 0` iff `p ≤ r` | correct |
| `eventually_patient_gt` | (H), `r < p`: there is `ε₀` with `δE < δP` for all `ε > ε₀` | correct; `ε₀` is not explicit |
| `matched_rate_gt` | `2 ≤ D ≤ K`, `0 < q < 1`, `p·D = keptMean`: `r < p` | correct. `p < 1` then follows, because `keptMean < D` |
| `largest_rate` | (H) without `p`: `r` is the greatest `p` in `(0,1)` with `δP ≤ δE` at every `ε ≥ 0` | correct; includes attainment |
| `one_crossing` | (H) with `T = 1`, `p = q`, `r < q`: there is `s > 0` with equality at `s`, `δP < δE` on `[0, s)`, `δE < δP` on `(s, ∞)` | correct; this makes `s` unique on `[0, ∞)` |
| `accepted_trim` | the capacity `min(count on S, D)` gives the same accepted set as `D`, on each `R ⊆ S` | correct |
| `signed_cap` | weights at most `C` in absolute value: removal of a patient changes the signed sum by at most `min(count, D)·C`, not twice this | correct |
| `cube_bound`, `decoded_bound` | the change after `U` is at most `radius U C · min(count, D)` | correct |
| `note_private` | `C ≥ 0`, `abs w ≤ C`, at most `K` notes of `p₀`, `hF`, `q ∈ [0,1]`, `σ ≠ 0`, `ε ≥ 0`, every `T`: `Protects` with `δE K D (radius U C)` | correct |
| `patient_private` | the same with no limit on the number of notes, finite `P`: `Protects` with `δP D (radius U C)` | correct |
| `star_reached` | `D ≤ K`, `C > 0`, `radius U C > 0`: one vector `x` in the box attains both scalar pairs on the star | correct |

**Excluded cases.** The hypotheses are sufficient, not all are necessary.
- `D = 1`: both samplers are Bernoulli shifts of size `a`. The criterion is still true, but the matched rate is EQUAL to `r` (Lean `example`). So `matched_rate_gt` needs `D ≥ 2`.
- `D > K`: `r = 0`. No positive rate is admissible, and `r` is not in `(0,1)`, so `largest_rate` fails.
- `p = 1`: P is the full shift, and it is strictly worse for `q < 1`. `q = 1`: `r = 1`. `q = 0`: `r = 0`. These are degenerate.

**`hF`.** It says that `h ↦ F t h S` is measurable for each `t` and `S`. It is a hypothesis, and the docstring says so. It holds for weights that do not depend on the history (Lean `example`). For weights that are measurable in the history it also holds by a hand argument: there are finitely many orders and sign patterns, and on each of these measurable cells the accepted set is constant. So `hF` does not hide the conclusion.

**Vacuity.** These Lean `example`s compile:
- `K = 5`, `D = 2`, `q = 1/2`: `r = 13/16`, `keptMean = 57/32`. `patient_le_iff` at `T = 7`: true at `p = 13/16`, false at `p = 7/8`. `largest_rate` gives `13/16`. The matched rate `57/64` gives the eventual strict order.
- `K = 3`, `D = 2`, `q = 1/4`: `r = 5/32`, and `one_crossing` applies.
- Identity decoder on two coordinates, `C = 1`: `radius = √2`, and `star_reached` applies.
- `note_private` and `patient_private` for 5 notes, 3 patients, 4 clinicians and any fixed weights in the box.

## 4. Numbers (own programs)

- `r < keptMean/D < 1`: 396 exact rational cases (`K ≤ 12`, 6 rates), 0 violations.
- Criterion, `T = 1`: 8 sets `(K, D, q, a)` and 5 rates each (`r/2`, `0.99r`, `r`, `(1+r)/2`, matched), `ε` in `[0, 30]`, step 0.1. 40 of 40 cases agree.
- Criterion, `T = 2` (integration), ratio `δP/δE`:

| K, D, q, a | rate | ε=0 | 2 | 6 | 12 |
|---|---|---|---|---|---|
| 3, 2, 1/4, 1 | r | 0.471 | 0.403 | 0.359 | 0.609 |
| 3, 2, 1/4, 1 | matched | 1.020 | 1.689 | 5.590 | 42.35 |
| 5, 2, 1/2, 1 | r | 0.928 | 0.883 | 0.869 | 0.938 |
| 5, 2, 1/2, 1 | matched | 0.993 | 1.011 | 1.131 | 1.402 |
| 5, 3, 0.3, 0.5 | r | 0.369 | 0.131 | 0.072 | 0.213 |
| 5, 3, 0.3, 0.5 | matched | 1.007 | 1.772 | 17.05 | 1014 |

- Crossing for `K = 3`, `D = 2`, `q = 1/4`, `a = σ = 1`: `ε = 1.6172443335`, `δ = 0.0510256503`. The docstring is correct. A second method (convolution on a grid) gives `5.1026e-2` for both curves at this level. For three sets with `r < q` a scan finds exactly one sign change, from below.
- Long run: `K = 10`, `D = 2`, `q = 0.01`, `a/σ = 0.5`, `T = 1000`, where `r = 0.00427 < q`. At `ε = 3`: P `9.2e-10`, E `8.8e-2`. At `ε = 8`: E `2.7e-5`, P below the error of my program (about `1e-12`). No crossing appears above that level. This supports the sentence about a negligible `δ`.
- Projection: 60 000 random signed bipartite graphs with ties, random `U`: 0 violations of `decoded_bound`; the largest ratio is 1.

## 5. Module docstring

Each theorem sentence agrees with its theorem. The required points are present:
- equal rates give equal expected work, not equal utility;
- at equal mean kept counts P is strictly worse at large `ε`, for each `T ≥ 1`;
- the crossing can be at a negligible `δ`, and the criterion alone cannot select a sampler;
- the full batch result of the source stands;
- not in Lean: frame conversion, adaptive measurability, utility, uniqueness of the crossing for several steps.

No software product is named. There is no "first", "new" or "novel". Problems: T1 to T3 above.

## 6. Brief and referee

- All three targets of the brief are complete, including the optional ones (one crossing, attainment). `largest_rate` is more than the brief asks.
- The brief also permits a table of the smallest `K` with `r ≥ q`; the file omits it. This is acceptable.
- My results agree with the referee report, which I read last. The report names 2506.08347v3; the file does not (T4).

## 7. Prior art

I read the pages through a tool that gives a paraphrase, so the wording is second hand.

| Source | What it has | Docstring |
|---|---|---|
| 2611.38585v1 | Theorems 4, 5, 6; Algorithms 1 to 3; node privacy, full batch; Section IV says that the projection proof does not yet include subsampling; no tie rule | correct, incomplete (T2) |
| 2401.10294v2 | Theorem 3.1: binomial mixture pair for T rounds; Lemma 2.9: dominated random norm; no cap | correct |
| 2407.07737v1 | Conjecture 1 and Lemma 1 (integer orders above 1), equal rates, limit before sampling; no threshold rate | correct |
| 2611.33672v1 | Theorem 5.3: project once, sample retained edges, group size `D̂` | imprecise (T1) |
| 2611.37840v1 | Theorems 4.3 (upper) and 4.4 (lower): Bernoulli plus binomial counts, degree bound as an assumption | correct |
| 2506.08347v3 | degree cap before sampling, scaling by counts in the batch | missing (T4) |

Status: exact curve PARTLY KNOWN / FOLLOWS EASILY. Criterion `p ≤ r` with a cap after sampling: NOT FOUND in three web searches. Depth: a small exact answer. The docstring says the same.

## 8. Not checked

- The last parts of 2407.07737v1, 2611.37840v1 and 2506.08347v3 (after 100 000 characters). No citation index was searched.
- `hF` for adaptive weights is a hand argument, not Lean.
- Numerical tests of the criterion for `T > 2` on both sides of the threshold (Lean proves it for every `T`).
- I read the statements, not the proofs, of the imported library theorems.
