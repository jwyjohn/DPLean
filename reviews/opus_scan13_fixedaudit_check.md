# Referee check of round 13: one-run audit with a fixed number of included patients (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Working folder: `scratch/night13/opus_s13_fixedaudit/`. Order kept: own derivation (`derivation_before_note.md`), own linear programs, source pages, then the scout's note and script.

## 1. Verdicts

| Claim | Verdict | Prior art |
|---|---|---|
| Exact maximum `D_v = min{1, B + δ B(1-B)/c_v}` | **Correct and exact**, fixed `r` and `v`, all `ε ≥ 0`, `0 ≤ δ ≤ 1`, `1 ≤ h < n`, `1 ≤ r ≤ n`, `max(0,h+r-n) < v ≤ min(h,r)` | Tilt for `δ = 0`: ordinary Fisher noncentral hypergeometric law. Boundary term: same method as `OneRun.lean`. Fixed-size formula: NOT FOUND |
| Attaining mechanism | Correct | same method as `oneRun_audit_attained` |
| Design rule, `h` near `n/2` | Correct only for perfect guesses with `r = h` as the criterion | elementary; NOT FOUND in print |
| Design rule, one record for each candidate | Arithmetic correct; **misleading as advice** (section 5) | elementary |
| Theorem 9 of 2410.22235v1 needs independent secrets | Correct, but it is the printed hypothesis (uniform on a product space). Not an error of the paper | copies as one unit: already the reason for `UserLevel.lean` |
| Importance "high" | **Too high. Medium at most** | |

## 2. Printed statements (HTML pages, read through a page tool that summarises; not word by word)

- **2305.08846**, Algorithm 1, Theorem 5.2, Corollary 5.4: independent fair inclusion, add/remove adjacency; `(ε,δ)`-DP for one bit; at most `r` guesses; tail bound with `Bin(r, e^ε/(1+e^ε))` plus a `δ` term.
  **Appendix A**: a fixed-size design exists there: `2m` examples in `m` pairs, one of each pair is included, independent bits, DP for replacement. Footnote 5: add/remove `(ε,δ)` gives replacement `(2ε,(1+e^ε)δ)`. No formula for a uniform `h`-subset. The scout's note does not mention this appendix; it is the natural comparison.
- **2410.22235v1**: Definition 1, one record added or removed; Definition 8, a secret of arbitrary distribution; Theorem 9, the secret is uniform on `[k]^m`, at most `c'` guesses. Uniform on the product means independent. The word "independent" is not in the statement.
- **2606.10481v1**: 6,000 canaries, random split into 3,000 and 3,000, add/remove, bootstrap interval for `μ`; no theorem for the split. So the design is used in practice.
- **2605.27292v3** and **2509.08704v1**: independent fair bits. No fixed-size theorem.

## 3. Correctness

**Own derivation.** It gives `B + δ · h(n-h)/(v(n-h-r+v)) · B(1-B)/P(v)`. This is the scout's formula, because `q_v/c_v = h(n-h)/(v(n-h-r+v))`.

**Own programs.**
- Full LP over all channels `S → G`, no symmetry assumption, `n ≤ 5`, all `h, r, v`, `E ∈ {1,2,5}`, `δ ∈ {0, 1/50, 1/5}`: 630 cases, largest difference `1e-14` (floating point). Four cases with `n = 6` agree.
- Exact fractions, `n ≤ 14`: 21,840 cases of the primal mechanism (normalisation, both directions, value) and of the dual certificate.
- Exact fractions, `n ≤ 12`: 3,003 cases of the certificate used in section 7.
- The scout's script then reproduced its own numbers (2,970 cases). The note gives the path `pate6/audit.py`; the file that I ran is `own_open3/part_b/audit.py`.

**The scout's proof, step by step.** Averaging over permutations: correct. Count `C(h-1,i-1)C(n-h-1,r-i)`: correct. Telescoping coefficient `B_max(i,v) - B_i B_v`: correct. Its ratio to `c_i` is largest at `i = v`: correct. `c_{i+1}/c_i = E(h-i)(r-i)/(i(n-h-r+i))` decreases, `q_i/c_i` decreases, `q_{i-1}/c_i` increases, so `B_i/c_i` decreases and `(1-B_i)/c_i` increases, term by term. No gap.

**Points that a statement must fix.**
1. *Both directions.* Exchange is a symmetric relation. The upper bound uses only one direction. The attaining law has nondecreasing likelihood, so the other direction holds.
2. *Output-dependent set of fixed size.* Covered.
3. *At most `r` guesses.* Covered: fill the set up to `r`; `J` does not go down.
4. *Output-dependent size, thresholds `v(r)` fixed before the audit.* For `δ = 0` the bound holds conditional on each output, so `P[J ≥ v(|G|)] ≤ max_r B_r`. For `δ > 0` the budget `δ` is shared by the sizes, so `P[J ≥ v(|G|)] ≤ max_r B_r + δ max_r (B_r(1-B_r)/c_r)`. This is a valid bound, not always exact: `n=4, h=2, v(1)=1, v(2)=2, E=2, δ=1/20` has LP value `0.7` and bound `0.70128`. The value for a single fixed `r` is not enough when `δ > 0`. The scout leaves this case open.
5. *Larger data domain.* The formula treats a channel on `h`-subsets of the candidates. The attaining channel extends to all data sets of the same size: complete the candidate part to `h` elements uniformly at random and average. A coupling of the completions keeps exchange DP. So the maximum does not change.
6. The mechanism that attains `D_v` depends on `v`. It is a channel, not a training algorithm.

## 4. Practical numbers (`δ = 10⁻⁶`, level 5 %)

Adjacency must be the same in a comparison. For an **exchange** claim the independent-bit design with `n` candidates is the pair design (`n/2` bits). For an **add/remove** claim it is `n` fair bits, and the fixed design certifies only half of its exchange value.

Smallest rejecting `J`, 100 candidates, `h = 50`, exchange `ε` (51 means that no result rejects):

| `ε` | `r=10` fixed / pairs | `r=20` | `r=30` | `r=50` |
|---|---|---|---|---|
| 0 | 8 / 9 | 14 / 15 | 20 / 20 | 30 / 32 |
| 1 | 10 / 10 | 18 / 19 | 25 / 27 | 36 / 43 |
| 2 | none / none | 20 / none | 28 / 30 | 41 / 49 |
| 4 | none / none | none / none | none / none | 48 / none |

Largest certifiable `ε` (all guesses right, best `r`):

| candidates | exchange: fixed | exchange: pairs | add/remove: fixed (half) | add/remove: `n` fair bits |
|---|---|---|---|---|
| 20 | 2.756 | 1.052 | 1.378 | 1.823 |
| 100 | 6.103 | 2.785 | 3.052 | 3.493 |
| 200 | 7.506 | 3.493 | 3.753 | 4.194 |
| 1000 | 10.737 | 5.114 | 5.369 | 5.809 |

So the ceiling is about twice the ceiling of pairs for an exchange claim, and *lower* than independent bits for an add/remove claim.

The ceiling is not the power. Simulation: scores `N(μ s_i, 1)`, 1,500 runs, best `r` of a grid, mean certified exchange `ε`:

| `n`, `μ` | fixed | pairs |
|---|---|---|
| 100, 1 | 0.84 | 1.00 |
| 100, 2 | 2.34 | 2.12 |
| 100, 3 | 3.83 | 2.54 |
| 1000, 1 | 1.56 | 2.16 |
| 1000, 2 | 3.34 | 3.98 |
| 1000, 3 | 4.95 | 4.81 |

The fixed design wins for a strong signal or few patients. Pairs win for a weak signal. For add/remove claims `n` fair bits were better in all six cases (for `n = 1000, μ = 2`: 3.47 against 1.67).

**A more useful consequence (own finding, not in the scout's note).** What happens if a person includes exactly half of the canaries and uses the usual binomial bound?
- *Exchange `ε` in the binomial:* no violation for `h ≤ n/2`, `r ≤ h`, tail at most 0.1, `n ≤ 60` (grid of `n` and `ε`, no proof). For `h > n/2` it fails.
- *Add/remove `ε` in the binomial, few positive guesses:* it can fail. Exact LP over mechanisms that are `ε`-DP for add/remove on all subsets, `δ = 0`: `n = 40, h = 20, r = v = 10, ε = 1`: nominal 0.0436, true maximum **0.0595**. `n = 100, h = 50, r = v = 10, ε = 1`: nominal 0.0436, true maximum **0.0770** (floating point). For `r = h = n/2` the size was below nominal in the cases with nominal level at most 5 %.
- *Smallest example, by hand:* two candidates, one included, `r = 1`. The mechanism names the included patient with probability `1 - e^{-ε}/2`; for zero or two included patients it names each with probability `1/2`. It is `ε`-DP for add/remove. Its precision is `1 - e^{-ε}/2 > e^ε/(1+e^ε)` for `ε > 0`.
This does not contradict 2305.08846: its corollary needs independent bits. Dependent membership is a known general problem (2005.10881, seen in search results only).

**Copies.** Theorem 9 with five copies of one fair bit: `1/2` on the left, `0` on the right; confirmed. In practice: 50 named patients with `k` records, no privacy loss at all, records counted as independent bits. The nominal 5 % test rejects with probability 0.10 (`k=2`), 0.24 (`k=5`), 0.34 (`k=10`) for independent patient bits, and 0.036, 0.16, 0.27 for fixed `h = r = 50, n = 100`. So the point matters for a person who counts records. The remedy is one line: count patients. The library already has the patient as the unit (`UserLevel.lean`, there with independent bits inside a patient).

## 5. Design rule

- `r = h`, perfect guesses: `δ + (1-δ)/Σ_t C(h,t)C(n-h,t)e^{-εt}` is correct. A search over all `(h,r)` for `n = 10, 11, 20, 30` gives `h = r = n/2` (or the two middle values) as the best.
- It says nothing about power (section 4).
- The comparison `6.103` (`k=1`) against `2.756` (`k=5`) at 100 records changes the number of patients from 100 to 20, and the privacy unit from one record to a bundle. With a fixed number of **patients** the ceiling does not depend on `k`, and more records can only help the attacker. The right rule is: use as many patients as possible, each with all records.

## 6. Prior art

Searched: arXiv and general web (hypergeometric, noncentral hypergeometric, fixed-size, without replacement, substitution or paired canaries, Johnson graph, user-level one-run audits, December 2026 Lean/Zenodo/GitHub). Nothing has the formula. Close sources: 2305.08846 Appendix A (pairs), 2410.22235 (one of `K` for each set, also a fixed size), 2202.12232 (precision bounds), 2511.21804 (substitute adjacency). Collision risk: medium. A specialist gets the `δ = 0` part in a few lines.
Not read: OpenReview, ePrint, Project Euclid, Google Scholar, citation lists. The pith.science page was empty, and the page for 2410.22235v2 gave 404. No complete search of Zenodo or GitHub.

**Importance: medium at most.** For: fixed splits are used, and the threshold is computable. Against: pairs or fair bits already give valid audits; the gain is for exchange claims with strong signals; for add/remove claims the design is worse; the proof is the hypergeometric copy of an existing file. Suggested label: "small exact answer".

## 7. Ranking for Lean

### Target 1 (recommended, medium priority): the exact value
**Data.** `ι` finite, `n = |ι|`; `1 ≤ h < n`; `1 ≤ r ≤ n`; `ε ≥ 0`; `0 ≤ δ`; `max(0,h+r-n) < v ≤ min(h,r)`; `E = e^ε`.
Probability laws `M S` on `Ω` for `S ∈ powersetCard h univ`.
**Hypothesis (DP).** For all such `S`, `i ∈ S`, `l ∉ S`, measurable `A`: `(M S).real A ≤ E (M (insert l (S.erase i))).real A + δ`.
**Auditor.** `G : Ω → Finset ι` with measurable fibres and `|G| ≤ r` almost surely for each `S`.
**Definitions.** `w_j = C(h,j) C(n-h,r-j) E^j`, `P(j) = w_j/Σw`, `B = Σ_{j≥v} P(j)`, `α_j = j(n-h-r+j)`, `β_j = (h-j)(r-j)`.
**Statement.** `C(n,h)⁻¹ Σ_S (M S).real{v ≤ |S ∩ G|} ≤ min(1, B + δ h(n-h) B(1-B)/(α_v P(v)))`, and some `M` with output the guess set attains it.

**Proof.** No permutation group is needed. Let `a = max(0,h+r-n)`, `b = min(h,r)`.
1. Fill `G` up to exactly `r` elements. `J` does not go down.
2. Detailed balance: `α_{j+1} P(j+1) = E β_j P(j)`, from the binomial ratios.
3. For `a ≤ j < b` put `H(j) = (1-B) P(>j)/(α_{j+1}P(j+1))` if `j ≥ v-1`, and `H(j) = B P(≤j)/(E β_j P(j))` if `j ≤ v-1`. The two agree at `v-1` by step 2. Put `H = 0` elsewhere.
4. Stein equation: `α_j H(j-1) - E β_j H(j) = 1{j ≥ v} - B` for `a ≤ j ≤ b`. Use step 2; also `α_a = 0` or `a = 0`, and `β_b = 0`.
5. `0 ≤ H(j) ≤ H(v-1) = B(1-B)/(α_v P(v))`. Above `v-1`: `P(i+1)/P(i)` decreases and `α` increases, so `P(>j)/(α_{j+1}P(j+1))` decreases term by term. Below: `P(j-t)/P(j)` increases in `j` and `β_j` decreases.
6. For each `S`, `i ∈ S`, `l ∉ S` use DP with the test function `f(G) = 1{i ∈ G, l ∉ G} H(|S ∩ G| - 1)`, which has values in `[0, H(v-1)]`. Sum over `S, i, l`.
   Left: for overlap `j` there are `α_j` pairs, which gives `α_J H(J-1)`.
   Right: exchange the names of `S` and `S' = S - i + l`. Then `i ∈ G \ S'`, `l ∈ S' \ G`, `|S ∩ G| - 1 = |S' ∩ G|`, with `β_j` pairs for overlap `j`. This gives `E β_J H(J)`.
   So `mean[α_J H(J-1) - E β_J H(J)] ≤ h(n-h) δ H(v-1)`. Step 4 gives the bound.
7. Attainment: `x_j = E^j/Σw`, `t = min(1, δ h(n-h) B/(α_v P(v)))`, and `M S {G} = x_j (1 - t + t 1{j ≥ v}/B)` with `j = |S ∩ G|`. This is nondecreasing in `j`. The only positive excess is at `v`, in total `C(h-1,v-1)C(n-h-1,r-v) t x_v/B = t α_v P(v)/(h(n-h)B) ≤ δ`. The tail is `B + t(1-B)`.

**Minimum deliverable.** The upper bound (steps 1 to 6) and attainment for `δ = 0`. Then attainment for `δ > 0`, and the corollary for an output-dependent size (section 3, point 4).
**Library.** `OneRun.lean`: `oneRun_audit_upper` and `oneRun_audit_attained` as models; private lemmas `dp_function`, `stein_solution`, `stein_lower_step`, `stein_upper_step`, `stein_step`, `exists_worst_weights`, `real_sum_dirac` (use `open private`, as `TradeoffAuditExact.lean` does). Mathlib: `Finset.card_powersetCard`, `Nat.succ_mul_choose_eq`, `Nat.choose_succ_right_eq`. Main risk: natural subtraction in `n-h-r+j`; write it as `n - |S ∪ G|`. The scout's 700 to 1,100 lines is plausible; I did not test it.

### Target 2 (short, more useful for readers): fixed inclusion is not covered by the binomial bound
**Statement.** For `ε > 0` there is a mechanism on `Finset (Fin 2)`, `ε`-DP for add/remove of one element, with one guess in each run, such that for a uniform one-element subset `P[guess correct] = 1 - e^{-ε}/2 > e^ε/(1+e^ε)`.
**Proof.** The table is in section 4. With `E ≥ 1` the inequalities are `1 - 1/(2E) ≤ E/2` (from `E + 1/E ≥ 2`), `1/2 ≤ E(1 - 1/(2E))`, `1/2 ≤ E · 1/(2E)`, `1/(2E) ≤ E/2`. The strict inequality is `2E > 1 + E`.
**Minimum deliverable.** This theorem alone; put it in the file of Target 1. It makes the gap in precision explicit. The failure at the 5 % level is numerical only.

### Target 3 (not recommended as a separate file): copies of one bit
A constant release and `k` copies of one fair bit: `P[all k correct] = 1/2`. A remark in a docstring is enough.
