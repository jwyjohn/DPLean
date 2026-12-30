# Referee check of round 13: hidden zeroth-order direction (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

## 0. Summary

| Question | Verdict |
|---|---|
| "Hidden = public iff `|k/2 - εσ²/k| ≤ m`" | **CORRECT and exact**, one step, one direction, Gaussian direction, any `d ≥ 1`, padded (zero) replacement. It needs one hypothesis that must be printed in the statement: the clipped coefficients may depend on the direction (they do: they are finite differences). |
| Same claim for coefficients that are constants independent of `u` | **FALSE**: then hiding is always strictly better. |
| Strictness outside the interval | **CORRECT**. I give a second proof, with an explicit positive gap and without compactness. |
| Direction uniform on a sphere: no gain at all | **CORRECT**. The same holds for a Rademacher direction. |
| Prior art | Threshold: **NOT FOUND**. The general question ("can hidden directions amplify noisy methods?") is **KNOWN as a printed open question** (arXiv 2507.05610v2), with a positive multi-step answer in 2506.00158v3. The "if" half **FOLLOWS EASILY** from the Gaussian test. |
| Importance | **Low to medium** (the scout says medium). The result is a clean one-page fact. At the dimension of a language model the gain is zero in practice, inside and outside the interval. |

Order of reading: source first, then my derivation (`expectation_before_note.md`), then the note, then its script. My own derivation gave the same interval before I opened the note. The task message had already shown me the claim, so this is not a blind derivation.

## 1. The source as printed (arXiv 2612.28713v1, HTML)

- Algorithm 1. Batch: uniform, without replacement, fixed size `b`. Layers: a uniform `m`-subset, mask `P_t`. Directions: `u = P_t w`, `w ~ N(0, I_d)`, `K` of them.
- Symmetric finite differences with radius `λ`. The `K`-vector of a record is clipped to norm `C`. Noise `N(0, σ_m² C² I_K)` is added to the sum. Then `ĝ = (1/b) ∑ Y_k u_k`, adaptive moments, and the model step. The output is `θ_T`.
- Adjacency: "padded add/remove", one record.
- Theorem 1: for data-independent `m`, `C > 0` and `1 ≤ b ≤ n`, the algorithm is `(ε, δ)`-DP if `σ_m ≥ √(T/2) (√(log(1/δ)+ε) + √log(1/δ)) / ε`.
- Hidden or public direction: the text does not say. It says that the generation of directions is independent of the data and has no privacy cost, and that all steps after the noisy coefficients are post-processing. That argument is valid for both observers.
- The accounting is in Appendix A.4, which is not in the HTML page. I did not read it.

**Is anything printed tested?** No. Theorem 1 is a sufficient condition. It makes no claim that it is optimal, and no claim about a gain from a hidden direction. The formula is the standard Rényi conversion for `T` Gaussian steps (I re-derived it). The candidate is an extension, not a test of the paper. The note says this correctly.

## 2. The exact statement

**Setting.** `d ≥ 1`, `σ > 0`, `ε ≥ 0`, `k ≥ 1`, `m ≥ 0`. One step, one direction `U ~ N(0, I_d)`, clip 1. The common rows give `b(U)` with `|b| ≤ m`. The patient's `k` rows give `s(U)` with `|s| ≤ k`; if the patient is absent they give `0`. `b, s` are measurable and otherwise free. The hidden observer sees `Y = (b(U) + s(U)·1[present] + σZ) U`. The public observer sees `(U, Y)`. The profile takes both orders and the supremum over `b, s`.
Write `G_ε(μ) = Φ(μ/2 - ε/μ) - e^ε Φ(-μ/2 - ε/μ)`.

**Theorem.** The public profile is `G_ε(k/σ)`. The hidden profile is equal to it if and only if `|k/2 - εσ²/k| ≤ m`. Otherwise it is strictly smaller.

Hypotheses and their role:

1. **Dependence on `U`.** A symmetric finite difference is an odd function of `U`. So `s(U) = k·sgn(U_1)` is allowed, and `Y = (b₀ + k + σZ)·(sgn(U_1) U)`. The sign of `Y_1` shows the sign of the scalar. Thus the sign symmetry of `U` gives no protection. A linear loss with a steep slope and clipping already gives this coefficient in the limit. The loss `sgn(w_1)` attains it.
   If the coefficients were constants, only `|A|·|U|` would be visible (`A` the noisy scalar). The positive set of `p - e^ε q` is a half-line, never a symmetric set, so the loss would be strict for all `m`. Column "constants" in Section 3 shows this. For finite differences this model is not the correct one.
2. **Dimension.** The threshold does not contain `d`. The size of the gain depends strongly on `d` (Section 4).
3. **Law of the direction.** Only the radius matters. My extension: let the direction be isotropic with radius of essential range `[r₁, r₂]`, and `T = |k/2 - εσ²/k|`. Then hidden = public iff `T ≤ m` or `r₂/r₁ ≤ (T+m)/(T-m)`. Sphere and Rademacher: ratio 1, always equal. Gaussian: ratio `∞`, the scout's interval.
   "If": the common sum may depend on the radius, so it can move the best cut to `τ/r` for one fixed `τ`. "Only if": the proof of Section 6.2 with two radii near `r₁` and `r₂`. I checked "if" in full, "only if" as a sketch and numerically (critical ratio 2 for `T = 1.5, m = 0.5`: gap 0 at 1.9, `1.5e-6` at 2.1, `1.9e-3` at 4).
4. **Range of the common sum.** Real values in `[-m, m]` are needed. They are possible for one direction, because a row may have a coefficient of magnitude below 1.
5. **Adjacency.** For general replacement (`-k` to `+k`, shift `2k`) the interval is `εσ²/(2k) ≤ m`. At `ε = 0` it always holds, also with `m = 0`. The scout's interval is for zero replacement only. For zero replacement the binding order is absent against present; the other order needs `k/2 + εσ²/k ≤ m`, which is stronger.
6. **Supremum or maximum.** With the measurable loss `sgn(w_1)` the value is attained inside the interval. With smooth or linear losses it is a supremum.
7. **Several directions, layers, steps.** The theorem does not cover them. For `K ≥ 2` a coefficient sees only its own direction, and the vector clip then forces extra conditions; for integer values of the needed common sum the "if" half extends, the rest is open. The mask with fewer layers than all is also outside the statement.

**The scout's proof.** I checked each step: the cut positions, the reduction to two components `U` and `rU` with mass `r^d/(1+r^d)`, the change of variable, the compactness argument, the smooth approximation, and the invertible optimizer map (it needs the stabilizer `ζ > 0`). I found no error. The statement should say "coefficients may depend on `U`"; now it is only implied by "all bounded measurable losses".

## 3. Numbers rebuilt (own programs)

`profile_check.py`: best half-line test with the best common sum for each radius (4000 radii), and a general alternating search over all events on a line and all coefficient functions (12 starts, 40 radii). The general search never went above the half-line value at the same radii. This is numerical support, not a proof, that the half-line value is the exact hidden profile. Each hidden value is a lower bound for the hidden profile, up to rounding.

`k = 3, σ = 2`; for `m = 1` the interval is `ε ∈ [0.375, 1.875]` (agrees with the note).

| m | ε | public | hidden d=1 | d=2 | d=8 | d=100 | constants, d=8 |
|---|---|---|---|---|---|---|---|
| 1 | 0 | 0.546745 | 0.533985 | 0.542650 | 0.546739 | equal to 1e-15 | 0.476838 |
| 1 | 0.375 | 0.460620 | 0.460620 | 0.460620 | 0.460620 | 0.460620 | 0.382299 |
| 1 | 1 | 0.320392 | 0.320392 | 0.320392 | 0.320392 | 0.320392 | 0.233452 |
| 1 | 1.875 | 0.160188 | 0.160188 | 0.160188 | 0.160188 | 0.160188 | 0.083995 |
| 1 | 2.2 | 0.116550 | 0.109597 | 0.114814 | 0.116548 | equal to 1e-15 | 0.051107 |
| 1 | 3 | 0.045800 | 0.030207 | 0.038380 | 0.045368 | equal to 1e-15 | 0.011092 |
| 0 | 0 | 0.546745 | 0.461376 | 0.500252 | 0.537166 | 0.546100 | 0.364814 |
| 0 | 1 | 0.320392 | 0.318409 | 0.318974 | 0.320227 | 0.320381 | 0.139808 |
| 0 | 3 | 0.045800 | 0.012249 | 0.019482 | 0.034714 | 0.044743 | 0.003249 |

"Equal to 1e-15" is a numerical statement. By the theorem the gap is positive, but it is below floating point precision.

- Scout's 0.320392 (sign event, ε = 1): reproduced by closed form. Direct simulation of `Y` with 4 million samples (1.2 million for `d = 50`) in `d = 1, 2, 8, 50` agrees (all |z| < 1.2). An earlier run with one million samples had one deviation of 3.6 standard errors; the larger run with new seeds did not show it.
- Scout's 0.319876 (slope 1000): the fine value is **0.319874**. The scout's grid step is too coarse for the last digit. No effect.
- General replacement `k = 3, m = 1, σ = 2`: gap 0 at `ε = 1.5` and positive at `ε = 1.6` (critical value 1.5). Here I tested the cut at zero only.

## 4. What a practitioner learns

**Does hiding the direction justify less noise? No, at the dimension of a language model.** Smallest noise for `k = 1, δ = 10⁻⁵`, one release. "Saving" is an upper bound for the possible saving, because the hidden value is a lower bound (numerical).

| ε | public σ | common rows needed `m*` | saving, m=0: d=1 | d=100 | d=10⁴ | d=10⁶ | saving, m=1, d=100 |
|---|---|---|---|---|---|---|---|
| 0.5 | 7.0318 | 24.22 | 25.7% | 2.5% | 0.030% | < 0.001% | 0.90% |
| 1 | 3.7306 | 13.42 | 25.3% | 2.7% | 0.032% | < 0.001% | 0.36% |
| 2 | 1.9938 | 7.45 | 24.5% | 2.9% | 0.035% | < 0.001% | 0.04% |
| 4 | 1.0812 | 4.18 | 23.2% | 3.0% | 0.037% | < 0.001% | 0.000% |
| 8 | 0.6002 | 2.38 | 21.1% | 3.1% | 0.039% | < 0.001% | 0.000% |

- For `k` rows of one patient, σ and `m*` both scale with `k`. An ordinary batch (32 or more rows, `k = 1`) is inside the interval for `ε ≥ 0.5` in this single-release calibration. With the σ of the source's formula at `T = 1`, `δ = 10⁻⁵`: `m* = 46.5, 23.5, 12.0, 4.3` for `ε = 0.5, 1, 2, 6`.
- Outside the interval the gain still disappears with `d`, because `|U|/√d → 1`. Elementary bound for `d ≥ 3` and every `m ≥ 0`: public minus hidden profile `≤ (1+e^ε) T² / (√(2πe) σ² (d-2))`, with `T = |k/2 - εσ²/k|`. It is not sharp at `δ = 10⁻⁵`; the table is.
- So the threshold is not the important practical fact. The concentration of the radius is. The note does not say this, and it should.
- Many steps: the threshold at the total `ε` says nothing directly. If the observer sees every update, a similar limit argument suggests that the gain also disappears for fixed `T` and `d → ∞`. I did not write this proof. For an observer of `θ_T` only, nothing is shown.
- The worst case uses losses that depend on one coordinate. Nothing is said about trained models.

## 5. Prior art

| Source | What it has | Relation |
|---|---|---|
| 2507.05610v2 (inherent privacy of zeroth-order descent) | No privacy without added noise. Its closing questions ask if zeroth-order estimators can amplify additive noisy methods. | **The question is posed there.** The note cites the paper but does not say this. |
| 2506.00158v3 (hidden states, ICML 2026) | Upper bounds with scalar noise on hidden directions; says that it answers the question positively for the hidden-state setting. | Multi-step upper bounds. I saw no one-step threshold and no lower bound. |
| 2601.21719v1 (LoRA and random projections), Theorem 5, Corollary 1 | `M(V + noise)` with a hidden Wishart `M`; a gain for small rank. | Closest mechanism (noise, then hidden projection). The gain comes from a small projected difference. Here clipping fixes the difference at `k`, so that gain is absent. **The note does not cite it.** |
| 2611.01373 | Privacy from the randomness of a ball-uniform estimator. | Abstract and search extract only. The HTML page gave 404. |
| 2401.04343v3 | Scalar noise for zeroth-order training; the proof releases the scalar. | No remark on a hidden direction found in the part that I read. |

- pith.science page for the source: empty. No work that cites the source was found. No Lean or Zenodo record was found.
- **Verdict: NOT FOUND** for the threshold. The "if" half FOLLOWS EASILY. Collision risk: low to medium, because the open question is public and the proof is short.

**In this library.** No statement on this mechanism. Related, and not named in the note: `DPLean/Noise/SecretSketch.lean` (hidden Gaussian sketch, final-model observer; its reports already use a Gaussian scale mixture) and `DPLean/Selection/GaussianWinnerSup.lean` (the common counts are chosen so that a sign event is the best Gaussian test, and a uniform strict gap). The proof idea is therefore already present in the second file.

## 6. Lean targets

**Ranking.** (1) `hidden_eq_public`, sufficiency. (2) `hidden_lt_public`, strictness. (3) the bound in `d`, which is the useful fact for practice. (4) the radius-ratio version: leave out. I put the whole group in the low-to-medium class. If there is a choice, do (1) and (3) and state (2) only if time permits.

### 6.1 Sufficiency (minimum deliverable)

*Statement.* `d ≥ 1`, `σ > 0`, `k > 0`, `m ≥ 0`, `ε ≥ 0`, `|k/2 - εσ²/k| ≤ m`. Let `b₀ = εσ²/k - k/2`, `e(u) = sgn(u_1)`. Let `P₀, P₁` be the laws of `(b₀ e(U) + σZ) U` and `((b₀ + k) e(U) + σZ) U`. Then the hockey-stick divergence of `P₀` from `P₁` at `e^ε` is `G_ε(k/σ)`. For all measurable `|b| ≤ m`, `|s| ≤ k`, both orders are at most this value.

*Proof.*
1. Upper bound. For fixed `u` the output is a measurable function of `N(b, σ²)` or `N(b+s, σ²)`. The divergence is at most `G_ε(|s|/σ) ≤ G_ε(k/σ)`. Average over `u`.
2. `|b₀| ≤ m` by the hypothesis.
3. Test `E = {y : y_1 < 0}`. For `u_1 ≠ 0` (probability one), `y_1 = (c e(u) + σz) u_1` with `c = b₀` or `b₀ + k`. It is negative iff `c + σ e(u) z < 0`. Because `e(u) z` is standard normal for fixed `u`, the probability is `Φ(-c/σ)`.
4. `-b₀/σ = k/(2σ) - εσ/k` and `-(b₀+k)/σ = -k/(2σ) - εσ/k`. So `P₀(E) - e^ε P₁(E) = G_ε(k/σ)`.

*Lemmas.* `deltaGauss_exact`, `gaussProfile_eq_Phi`, `cutGain_best`, `gaussProfile_lt`, `hockeyStick_bind_le`, `hockeyStick_le_iff`, `apply_le_hockeyStick`, `gaussianReal_real_Ioi`. My guess of the length: 150 to 300 lines.

### 6.2 Strictness

*Statement.* The same setting, with `a := |k/2 - εσ²/k| - m > 0`. There is `κ' > 0`, dependent only on `d, k, m, σ, ε`, such that for all measurable `|b| ≤ m`, `|s| ≤ k`, both orders and every Borel set `E`, the gain of `E` is at most `G_ε(k/σ) - κ'`.

*Proof.*
1. For fixed `(b, s)` with `s ≠ 0`, let `F` be the first density minus `e^ε` times the second. Then `F(x) = p(x)(1 - e^{±s(x-c)/σ²})`, with `p` the first density and `c = b + s/2 ∓ εσ²/s` (upper signs: absent first; lower signs: present first). So `F` changes sign only at `c`, and `|F(x)| ≥ p(x)(1 - e^{-|s||x-c|/σ²})`.
2. For `|s| = k`: `a ≤ |c| ≤ A := k/2 + εσ²/k + m`. For `|s| ≥ k/2` the derivative of `c` in `s` is at most `Λ = 1/2 + 4εσ²/k²`. Put `ρ = min(k/2, a/(2Λ))`. For `k - ρ ≤ |s| ≤ k`: `a/2 ≤ |c| ≤ 2A`.
3. Let `r = a/(16A) < 1`, `I = (a/4, 3a/8)`. Fix `u`. Let `E_u = {x : xu ∈ E}`. The gain at `u` is `∫_{E_u} F₁ = G_ε(|s₁|/σ) - ∫_{E_u △ {F₁>0}} |F₁|`. The gain at `ru` is `∫_{E_u} F₂(x/r)/r dx`, with the same formula for its loss.
4. If `|s₁|` or `|s₂|` is below `k - ρ`, the sum of the two gains is at most `2G_ε(k/σ) - η`, with `η = G_ε(k/σ) - G_ε((k-ρ)/σ) > 0`.
5. Otherwise the cut of `F₁` is outside `(-a/2, a/2)`: `F₁` has one sign on `I ∪ (-I)`. The cut of `x ↦ F₂(x/r)` has magnitude at most `2Ar = a/8`: it has opposite signs on `I` and `-I`. So on `I` or on `-I` the two functions have opposite signs. At each point there, `E_u` is wrong for one of them. The sum of the losses is at least `κ = (a/8)·min{φ_σ(a+m+k)(1-e^{-ka/(16σ²)}), φ_σ(a/r+m+k)(1-e^{-ka/(16rσ²)})/r} > 0`.
6. Let `γ` be the law of `U` and `γ_r` the law of `rU`. The density of `γ_r` is at most `r^{-d}` times that of `γ`. So `γ ≥ q(γ + γ_r)` with `q = r^d/(1+r^d)`. The gain of `E` is `q ∫ (gain(u) + gain(ru)) dγ` plus the integral over the remaining positive measure of mass `1 - 2q`. Hence it is at most `G_ε(k/σ) - q·min(κ, η)`.

This needs no compactness and no continuity in the parameters. The constant is useless as a number (for example `6e-42` against the numerical gap `0.085` at `k=3, σ=2, m=0, ε=0, d=1`). Related lemma: `hockeyStick_bind_lt_of_conflict` (countable coin; here the coin is `{1, r}` for each `u`). My guess: 400 to 700 lines. Main work: the scaled Gaussian measure in `ℝ^d`, step 6.

### 6.3 The gain disappears with the dimension

*Statement.* `d ≥ 3`, `σ, k > 0`, `ε ≥ 0`, `m = 0` (so also every `m`), `T = k/2 - εσ²/k`. With `P₀, P₁` the laws of `σZ U` and `(k e(U) + σZ) U`, one event has the gain at least `G_ε(k/σ) - (1+e^ε) T² / (√(2πe) σ² (d-2))`.

*Proof.*
1. The oriented norm `sgn(y_1)|y|` is `(c + σZ')|U|`, with `Z'` standard normal and independent of `|U|`. Use the event `sgn(y_1)|y| < T√d`.
2. For radius `R` its gain is `h(T√d/R)`, with `h(z) = Φ(z/σ) - e^ε Φ((z-k)/σ)`, `h(T) = G_ε(k/σ)`, `h'(T) = 0`, `|h''| ≤ (1+e^ε)/(σ²√(2πe))`. Taylor: the loss is at most `|h''|_max (z-T)²/2`.
3. `E(√d/R - 1)² = d/(d-2) - 2√d E(1/R) + 1 ≤ d/(d-2) - 1 = 2/(d-2)`, by `E R^{-2} = 1/(d-2)` and Jensen `E(1/R) ≥ 1/E R ≥ 1/√d`.

Checked against the numbers: bound `6.4e-5` and actual `1.05e-5` (`ε=1, d=100, m=0`); bound `4.5e-2` and actual `9.6e-3` (`ε=0, d=8`). The inverse chi-square moment is the main Lean cost.

## 7. Recommended text for the claim

"One step, one Gaussian direction, coefficients that may depend on the direction, `k` patient rows replaced by zeros and `m` common rows: hiding the direction leaves the worst-case Gaussian profile at `ε` unchanged iff `|k/2 - εσ²/k| ≤ m`. Outside the interval the gain is strict, but it is at most of order `1/d`." Do not call it a test of the source's Theorem 1.

## 8. Not read or not checked

- Appendix A.4 of the source (not in the HTML). HTML of 2611.01373 (404) and 2605.24042 (404).
- 2506.00158v3 and 2601.21719v1: read through the page tool's extracts and text searches, not line by line. Complete citation lists: not available to me. OpenReview, Google Scholar, Semantic Scholar: not read.
- Optimality of the half-line test for the hidden profile: numerical only. The radius-ratio "only if" half: sketch plus numbers.
- `K ≥ 2` directions, partial layer masks, several steps, subsampling: no claim.
- Sections 1 and 2 of the scout's note were displayed when I printed the file. I did not check them. No Lean code was compiled.

Files in `scratch/night13/opus_s13_hiddendir/`: `expectation_before_note.md`, `profile_check.py` (`prof0.txt`, `prof1.txt`), `calib.py` (`calib.txt`), `extra.py` (`extra.txt`), `mc2.py` (`mc2.txt`), `gapconst.py` (`gapconst.txt`).
