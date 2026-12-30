# Referee check of round 13: record and patient guarantees in one audit, all records follow one coin (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Candidate: `scan13_own_open4.md`, Section 2. My programs: `scratch/night13/opus_s13_recpatient/` (`lp_own.py`, `t1.py` to `t8.py`).
Order of work: I derived the two-patient values, ran my programs for claims 1 to 3 and found the cut bound of Section 5 before I read Section 2 of the note.
I opened the web sources in the same step as the note, so the rule "sources first" was not kept for the printed statements.

Notation: `E = e^{ε_R}`, `H = e^{ε_P}`, `h = H/(1+H)`. `J` is the joint ceiling. `R_n` is the ceiling with the record guarantee alone. `R_0 = 1`.

| Claim | Correct? | Prior art |
| :--- | :--- | :--- |
| 1. Linear program with `C(n+k,k)` variables | Yes | LP method known; this program NOT FOUND |
| 2. Two patients, two records | Yes for `1 ≤ E ≤ 3`. Extended here to all `E ≥ 1` | One-patient value KNOWN; joint value NOT FOUND |
| 3. Six patients at 5% | Yes, all three fractions rebuilt | NOT FOUND |
| 4. Proposition B.8 is not contradicted | Yes | - |
| Lower endpoint `L_k` for all `n, k` | Yes | The constant is KNOWN (missed by the note); its use for `n` patients NOT FOUND |

## 1. The linear program

**Reduction.** A guess is a post-processing of the release, so the channel can output the guess vector. Average the channel over slot permutations inside each patient, over patient permutations, and over flips of
one patient's block together with the guessed bit. These maps preserve both guarantees, the normalisation and the objective. The orbit of a pair (input, guess) is the histogram of the distances
`d_i ∈ {0..k}` between patient `i`'s block and the guessed full block. So `C(n+k,k)` variables suffice. The feasible set is compact, so the optimum is attained.

**Check.** I solved the program over all channels without symmetry (`2^{kn}` inputs, `2^n` outputs) for `(n,k)` = (1,2), (1,3), (2,2), (2,3), (3,2), at 11 parameter pairs.
It agrees with the histogram program to nine digits, for joint, record-only and patient-only.

**Partial inputs matter.** With only full and empty blocks, and with the factor `min(H, E^k)`, the value is the patient-only value `h^n` in all tests. The partial rows give the whole gain. Example: `n=1, k=2`.
The half-present input must have guess probability 1/2 after symmetrisation, so each endpoint error is at least `1/(2E)` on average. The ceiling is `1 - 1/(2E)`, below `E²/(1+E²)`.

## 2. Two patients, two records

Let `c = 1 - 1/(2E)`. My closed form, for all `E ≥ 1`, `H ≥ 1`:

    J = min( h², h·c, R_2 ),   R_2 = E(2E-1)/(2(E²+1)) if E ≤ 3,   R_2 = 1 - 3/(4E) if E ≥ 3.

* Patient alone: `h²`. Record alone: `R_2`. This is more than `c²` for `E > 1`, so independent patients are not optimal.
* `J < min(h², R_2)` exactly when `2E-1 < H < min(E², 4E-3)`. For `E ≤ 3` the minimum is `E²`, as claimed. **For `E > 3` the upper end is `4E-3`**, which is below `E²`.
* Numerical check: 2340 pairs, `1 ≤ E ≤ 7.25`, `1 ≤ H ≤ 30.7`, no disagreement (tolerance 1e-8).

**Upper bound.** Fix a guess and flip patient 1. The patient guarantee gives P(both right) ≤ H·P(1 wrong, 2 right). So P(both right) ≤ `h`·P(2 right) ≤ `h·c`.
`R_2` is an upper bound because `J` has one more constraint. Section 6, T3 gives the short proof of `R_2`.

**Attainment for `2E-1 ≤ H ≤ min(E², 4E-3)`.** Put `y = c/(1+H)`, `z = 1/(2E) - y`. Histogram values:
`f(0,0) = Hy, f(0,2) = y, f(2,2) = z, f(0,1) = Ey, f(1,2) = Ez, f(1,1) = 1/4`.
Rows: `Hy+2y+z = 1`, `2Ey+2Ez = 1`, `4/4 = 1`. The inequalities reduce to four facts: `H ≤ E²`; `y ≤ Hz` (equivalent to `H ≥ 2E-1`); `y ≥ 1/(4E)` (equivalent to `H ≤ 4E-3`), which gives `z ≤ y`;
and `y ≤ (2E-1)/(4E²)`, which gives `y ≤ 1/4` and `z ≥ 1/(4E²)`. I also checked the witness with exact fractions at 531 pairs (`t8.py`).
For `H ≤ 2E-1` a product of one-patient channels `(h, 1/2, 1-h)` attains `h²`. For `E ≥ 3`, `H ≥ 4E-3` the witness `f(0,0) = 1-3/(4E)`, `1/(4E)` for `(0,2),(2,2)`, `1/4` otherwise attains `R_2`.

The note's formula and its witness for `E ≤ 3` agree with this. The note does not treat `E > 3`.

## 3. Six patients at 5%

Own program, exact fractions, primal and dual values equal, all inequalities checked in fractions:

| Guarantee | Value | Decimal |
| :--- | :--- | :--- |
| both, `E=5/4, H=31/20` | 7388168/148904765 | 0.0496167 |
| record alone | 125000/2482447 | 0.0503535 |
| patient alone | 887503681/17596287801 | 0.0504370 |

The note's script gives the same fractions. **A much simpler certificate exists:** `h^5·c = (31/51)^5·(3/5) = 28629151/575042085 = 0.0497862 < 1/20`. The 28-variable dual is not needed for the rejection.

## 4. Proposition B.8 of arXiv 2605.21938v1

In my words: if a mechanism is `(α, ε)`-RDP and a map between data sets is `2^c`-stable, and `α ≥ 2^{c+1}`, then the composition is `(α/2^c, 3^c ε)`-RDP. It is quoted from earlier work of Mironov.
The paper uses it to allow data sets that differ by several canaries. I read no numerical use of it.
Test with Bernoulli 1/4, 1/2, 3/4: record moment of order 4 is `4 + 4/27 = 112/27`; endpoint moment of order 2 is `7/3`. With `c=1, α=4`: bound `3·(1/3)·log(112/27) = 1.423`, true value `log(7/3) = 0.847`.
It holds. Nothing printed is contradicted. The proposition is an upper conversion only.

## 5. What the note does not have: one simple bound for all `n` and `k`

Let `c_k(E) = 1 - E^{-m}/2` for `k = 2m`, and `c_k(E) = 1 - E^{-m}/(1+E)` for `k = 2m+1`. This is the exact one-patient record ceiling (checked for `k ≤ 7`).

**Cut bound.** `J_n ≤ h^{n-s} · R_s(E)` for each `0 ≤ s ≤ n`. The case `s = 1` is `J_n ≤ h^{n-1} · c_k(E)`.

**Consequence for all `n, k`.** `J_n = h^n` if and only if `H ≤ L_k`, with `L_{2m} = 2E^m - 1` and `L_{2m+1} = (1+E)E^m - 1`.
If `H ≤ L_k`, a product of one-patient channels attains `h^n`. If `H > L_k`, then `c_k < h` and the cut bound is strictly smaller. The note has the same endpoint with a longer argument (equality forces the product).
The upper endpoint `U` in the note is only a definition by compactness. It is correct, and it is `E^k` only in part of the range: `n=2, k=4, E=3/2` gives a last strict value near 4.67, below `E^4 = 5.06`.

**Is there a closed form for general `n`, `k = 2`?** Not a minimum over these cuts. In random tests (150 pairs each) the minimum over `s` was exact in all cases for `n = 2`, `k = 2,3,4,5`.
It failed in 51 of 150 cases for `n=3, k=2` (worst relative gap 2.2%) and in 72 of 150 for `n=6, k=2` (4.2%). `R_n` alone changes its form with `E`:
for `n=3` the values are 375/1681 at `E=5/4`, 15/47 at `3/2`, 8/17 at `2`, 40/53 at `4`. I found no root equation. I do not claim that none exists.

## Questions that decide the value

**Is the pair realistic?** Partly.
* `H ≥ E^k` adds nothing. The interval lies inside `H < E^k`, and `L_k < E^k` for `E > 1`, `k ≥ 2`. The effect is real: group privacy is not tight for this success measure. Under the record guarantee alone the balanced accuracy for one patient is `c_k`, with odds `L_k ≈ 2E^{k/2}`, not `E^k`.
* A pair with `H < E^k` comes from a direct patient accountant. For example arXiv 2407.07737 gives a direct user-level accountant for example-level sampling; the example-level case is group size 1. It does not print the two values side by side in the text that I read.
* DP-SGD accountants give `(ε, δ)` or trade-off curves. This result is for **pure** guarantees on both units. Pure pairs occur for Laplace, exponential or vote mechanisms. This is the main limit on the use.
* If both accountants describe the same known mechanism, its own trade-off curve is better than the pair. The pair helps when the auditor has only the two stated numbers.
* The upper bounds hold also if the patient guarantee compares only full blocks with empty blocks.

**How large is the gain?** Small. Smallest `ε_P` that is not rejected at 5% after all `n` guesses are correct. `ε_R` is at the most favourable value, just above the point where the record guarantee alone is rejected:

| `n, k` | `ε_R` | patient alone | with record guarantee | gain |
| :--- | :--- | :--- | :--- | :--- |
| 5, 2 | 0.100 | 0.198 | 0.200 | 0.002 |
| 6, 2 | 0.222 | 0.435 | 0.443 | 0.009 |
| 8, 2 | 0.408 | 0.789 | 0.815 | 0.026 |
| 10, 2 | 0.546 | 1.052 | 1.092 | 0.040 |
| 6, 4 | 0.111 | 0.435 | 0.444 | 0.010 |

The gain falls to zero as `H = L_k` reaches the patient-only threshold. For `n = 10, k = 2` this is `ε_R` near 0.66. For `n ≤ 4` no rejection at 5% is possible (`2^{-4} > 0.05`).

**What does a rejection mean?** It rejects the pair. It says something about `ε_P` alone only if the record guarantee is proved separately for the same release, on the full record domain, with the same background data.
If the patient guarantee was derived from the record guarantee, there is no second piece of evidence. This is the caution of `JointPatientHospitalAudit.lean`.

**Depth.** A small exact answer. The cut bound is a few lines. The surprising part is only that inputs which the audit never draws change its ceiling.

## Prior art

* **arXiv 2608.27782v1 (August 2026), Lemma 4.4: KNOWN for one patient.** It gives the largest advantage for `k` copies under pure `ε`-DP: `1 - e^{-kε/2}` for even `k`, `1 - 2e^{-(k-1)ε/2}/(e^ε+1)` for odd `k`, attained by a noisy count.
  With `accuracy = (1 + advantage)/2` this is exactly `c_k`, so `L_k` is known. The note does not cite it. The paper is already in this library's README for another result. I found no treatment there of many secrets or of two guarantees.
* **arXiv 1905.02383, Theorem 2.14: KNOWN.** The trade-off curve for groups of size `k` is `1 - (1-f)^{∘k}`, and it is stated to be tight in general. For pure DP it gives `c_k` at the balanced point.
* arXiv 2310.20486v1, Theorem 1: optimal extension of binary outputs on a graph, as a minimum over boundary vertices. It covers one patient. It has only two outputs.
* arXiv 2609.13499v1: an audit of user-level privacy for Private Evolution. Each user has up to 64 records. One unit only; it names one-run audits as future work. It has no theorem that overlaps with the claim.
* arXiv 2606.10481v1: canaries with repetition, no conversion formula. arXiv 2305.08846 and the later one-run works: one unit.
* The joint optimum for `n ≥ 2` with partial inputs: **NOT FOUND.** I searched for user and record guarantees together, group privacy in one-run audits, repeated canaries, and metric privacy with products.
  My web searches returned nothing from November or December 2026. I did not scan the listings of those months myself; the note says that it filtered them by title. Collision risk: medium, because each step is short.

## 6. Ranking for Lean

**T1 (recommended, minimum deliverable). The cut bound for all `n ≥ 1`, `k ≥ 1`.**
Inputs `x : ι → Fin k → Bool`, probability laws `M x` on any measurable space, `G : Ω → ι → Bool` with measurable fibres, `ε_R, ε_P` real. Hypotheses:
(R) for all `x, i, j, S`: `(M x) S ≤ E · (M (x with slot (i,j) flipped)) S`; (P) for all `x, i, b, S`: `(M x) S ≤ H · (M (x with block i := b)) S`.
Conclusion: `2^{-n} Σ_u (M (full u)) {G = u} ≤ (H/(1+H))^{n-1} · c_k(E)`. Proof:
1. For `S ⊆ ι` let `a(S)` be the mean over `u` of `M(full u){G = u on S}`. For `i ∈ S` let `b` be the same with `G_i ≠ u_i` and `G = u` on `S \ {i}`. Then `a(S) + b = a(S \ {i})`.
2. The map `u ↦ u` with bit `i` flipped is a bijection, and (P) gives `a(S) ≤ H·b`. So `a(S) ≤ h · a(S \ {i})`. Induction gives `a(ι) ≤ h^{n-1} a({i})`.
3. Fix the other patients. Let `q(t)` be the probability of `G_i = true` with the first `t` slots of patient `i` present. (R) gives `q(t) ≤ E q(t±1)` and `1-q(t) ≤ E(1-q(t±1))`.
4. `k = 2m`: `q(0) + 1 - q(k) ≥ E^{-m}(q(m) + 1 - q(m)) = E^{-m}`.
5. `k = 2m+1`: put `u = q(m)`, `v = 1 - q(m+1)`. Then `1-v ≤ Eu` and `1-u ≤ Ev`, so `u + v ≥ 2/(1+E)`, and `q(0) + 1 - q(k) ≥ E^{-m}(u+v)`.
6. The mean accuracy is `1 - (q(0) + 1 - q(k))/2 ≤ c_k`.
No symmetrisation and no linear program. Estimate 150 to 250 lines. Helpful: `SecretDP`, `auditPower`, `guessProb` in `OneRun.lean`; the flip argument in `JointPatientHospitalAudit.lean`; `UserSecretDP` in `UserLevel.lean`.

**T2. Equality with the patient-only ceiling if and only if `H ≤ L_k`** (`E, H ≥ 1`). One direction is T1. For the other, use the product of the channels with guess probability `s_t` that mix a fair coin with
`s_t = E^t/(1+L_k)` up to the middle and its reflection. Estimate 200 to 300 lines more; the ratio checks on the path are the main work.

**T3. Two patients, two records, all `E ≥ 1`, `H ≥ 1`:** the greatest value is `min(h², h(1-1/(2E)), R_2(E))`, and it is below both single ceilings if and only if `2E-1 < H < min(E², 4E-3)`.
Upper bound: T1, plus `R_2`. For `R_2` use the six histogram values with `4f11 = 1`, `2f01+2f12 = 1`, `f00+2f02+f22 = 1`, and `f02 ≥ f01/E`, `f02 ≥ f12/E`, `f22 ≥ f12/E`.
(a) `2f02 ≥ 2f01/E` gives `f00 ≤ 1 - (1/2+f01)/E`; with `f00 ≤ E·f01` this gives `f00 ≤ E(2E-1)/(2(E²+1))`.
(b) `2f02 ≥ (3/2)f01/E + (1/2)f12/E` gives `f00 ≤ 1 - 3/(4E)`. Both hold for all `E ≥ 1`; (a) is the smaller one exactly for `1 ≤ E ≤ 3`. So `R_2` is the minimum of the two.
Attainment: the witnesses of Section 2. The symmetrisation to histograms is the cost. Estimate 350 to 500 lines.

**T4. The 5% example.** Upper bound from T1: `28629151/575042085 < 1/20`. Patient alone: `(31/51)^6 > 1/20` from `oneRun_audit_attained`. Record alone above 1/20 needs a channel: the 28 exact values are printed by `t7.py`. Without it, state only the comparison with the patient guarantee.

**Minimum deliverable:** T1 with the corollary `J_n < h^n` for `H > L_k`, and the number `28629151/575042085`. The docstring must cite arXiv 2608.27782 Lemma 4.4 and arXiv 1905.02383 Theorem 2.14 for `c_k`,
and must say that the guarantees are pure, that the gain is small, and that a rejection concerns the pair.

## Not checked

Approximate guarantees; abstentions and allowed errors (the note's program for them); planning values for `n > 10` by my own program (an attempt for `n = 15` was stopped); the note's listing scans, OpenAlex and Zenodo queries;
the last parts of the long HTML pages; the IWCIT 2024 paper that the note names; Lean compilation (forbidden by the task).
