# Referee check of round 13: joint patient and hospital audit in one run (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Working folder: `scratch/night13/opus_s13_jointaudit/` (`derivation.md`, `lp.py`, `formula.py`, `run1.py` to `run7.py`).
Order kept: source page, own derivation, own programs for claims 1, 3 and 4, then the scout's note and scripts. Claim 2 was tested after I read its formula.

## 0. Summary

| Claim | Verdict | Prior art |
|---|---|---|
| (1) ceiling, all `r` guesses correct | CORRECT (proved by hand, and checked with linear programs) | `δ = 0`: KNOWN in essence (Alvim et al. argument). `δ > 0`: NOT FOUND, medium-easy |
| (2) general threshold | The formula is CORRECT. The upper bound proof is correct. The attainment proof has ONE GAP, which I repaired | NOT FOUND |
| (3) comparison with the single tests | CORRECT | Patient-only value is already in the library. Hospital-only value is standard. The "iff" FOLLOWS EASILY from (1) |
| (4) numbers | All rebuilt | - |
| (5) copies and guesses that disagree | CORRECT as stated | FOLLOWS EASILY; the warning on copies is known in substance |

Importance: MEDIUM at most, not "high". The joint test adds something only in a narrow window of `η` (Section 5), and only if somebody supplies a pure hospital guarantee that is independently trusted.

## 1. The printed source

arXiv 2410.22235v1 (HTML, read through a page tool that reports the content; I did not see the raw page).
- Algorithms 1 and 2: `u` is uniform on `[k]^m`; the auditor sees the output and gives a vector in `([k] ∪ {⊥})^m`; the counts are the correct guesses and the guesses.
- Theorem 9: `M` is `f`-DP for the change of one secret, at most `c'` guesses with probability one, `p_i` is the probability of exactly `i` correct. For each `T ⊆ [c']`:
  `Σ_{i∈T} (i/m) p_i ≤ f̄( (1/(k−1)) Σ_{i∈T} ((c'−i+1)/m) p_{i−1} )`, `f̄ = 1 − f`.
- For `(ε, δ)`, `f̄(x) = E x + δ`. After multiplication by `m`, `δ` is multiplied by `m`, the number of canaries (here `n`), not by the number of guesses. This agrees with `D = nδ/r`.
- No optimality claim, no group privacy, no second guarantee.

## 2. The reduction (verified by hand)

Merge outputs with the same guess: an output is `(S, v)` with `|S| = r`. Let `q_j` be the average probability of one particular error pattern of weight `j`.
Averaging over the inputs, the patterns and the outputs gives exactly these conditions:
- (N) `Σ_j C(r,j) q_j = 1`;
- (H) `q_i ≤ H q_j` for all `i, j`;
- (P) `Σ_{j<r} C(r−1,j) [ (q_j − E q_{j+1})_+ + (q_{j+1} − E q_j)_+ ] ≤ D`.

(P) is the sum over all inputs and all patients of the hockey-stick divergences. Convexity of the positive part allows the average.
Conversely, let `q` satisfy the three conditions. Choose `S` uniformly, independent of the bits, and flip the true bits on `S` by a pattern with law `q`. Each pair of adjacent inputs then has hockey-stick divergence `(r/n)·LHS(P) ≤ δ`.
So the reduction is an equality. It holds for `r < n` and for sets `S` that depend on the output. "At most `r` guesses" with a threshold on correct guesses reduces to exactly `r` by padding.

Numerical test: linear program over ALL channels `K(S,v | b)`, no symmetry, `(n,r) ∈ {(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(4,2)}`, every `t`, 10 settings (also `δ = 0`, `H < E`, no hospital constraint): 120 cases, largest difference `6e-15`.

## 3. Claims

### Claim 1. Correct
Hypotheses: `ε, η, δ ≥ 0`, `1 ≤ r ≤ n`, independent fair bits, hospital guarantee pure and for the replacement of the whole vector by any other vector. It is a maximum, not only a supremum.
An equivalent form without a root, which I propose for the statement:

`x* = min_{0≤h≤r} (1 + D·A_h) / (1 + A_h + B_h/H)`, `A_h = Σ_{i=1}^h C(r,i) E^{−i}`, `B_h = Σ_{i=h+1}^r C(r,i)`.

Checked against the root on 20000 random parameters (difference `3e-16`), and the root against the symmetric program on 1500 random parameters with `r ≤ 9` (`1e-15`).

**Trap.** The pointwise bound `q_i ≥ (x − D)/E^i` is FALSE for some feasible laws. Example `r = 3, E = 4, D = 0.05`, no hospital constraint: `q = (0.5224, 0.1306, 0.0264, 0.0066)` satisfies (N) and (P), but `(q_0 − D)/16 = 0.0295 > 0.0264`.
Only the partial sums weighted with `C(r,i)` satisfy the bound. The scout's proof uses weighted sums, so it is correct. The sentence "`c ≥ (x−D)/E`" is about the scout's auxiliary `c`, not about `q_1`. A Lean proof must not use the pointwise version.

### Claim 2. Formula correct; one gap in the attainment proof
Checked by hand:
- `b ≤ Ec + D/C(r−1,t)`; the replacement of `c` by `max(c,a)`;
- both ratio arguments: `C(r,j−d)/C(r−1,j)` is nondecreasing in `j`, and `C(r,j+1+d)/C(r−1,j)` is nonincreasing in `j`;
- hence `S ≤ F` and `1 − S ≥ G`.

**The gap.** For `F + G < 1` the note increases `c` up to `Ha` and says that `2^r H a ≥ 1` gives equality. This is false: at `c = Ha` the patterns with more than `t+1` errors have the values `max(a, E^{t+1−i}Ha)`, not `Ha`.
Example `r = 3, t = 0, E = 2, H = 4, a = 1/32, δ = 0`: at `c = Ha` the total is `0.71875 < 1`.
**Repair.** At `c = b = Ha`, continue: replace each `q_i` by `max(q_i, s)` and increase `s` from `a` to `Ha`. The edge conditions stay true, because `max(E q_{i+1}, s) ≤ E max(q_{i+1}, s)`. The success mass stays `F`. At `s = Ha` the total is `2^r H a ≥ 1`. So the total equals 1 for some `s`, by continuity. The rest of the argument is correct.

Numerical test: the formula against the symmetric program, 1500 random cases, `r ≤ 9`, all `t`: largest difference `8e-16`. The case `n = r = 4, t = 1, E = 2, H = 5, δ = 1/50` gives `1609/2850 = 0.564561` with the full program too; the single values are `137/225` and `25/36`.
"Three variables" is right if the objective is counted (`a`, `c`, value).

### Claim 3. Correct
Proof: let `φ` be the left side in claim 1. Replace each maximum by its second entry, or by its first entry. The two new functions are at most `φ`, strictly increasing, and have the roots `p` (before the cap at 1) and `h`.
- `φ(p) = 1` iff `p/H ≤ (p−D)/E^i` for all `i ≥ 1`. The case `i = r` is the strongest.
- `φ(h) = 1` iff `(h−D)/E^i ≤ h/H` for all `i ≥ 1`. The case `i = 1` is the strongest.
- If `D ≥ 1`, then `p = 1`, the first condition is false, and the joint value is below 1 because `H` is finite.

Test: 1500 random parameters, both equivalences, no mismatch.

### Claim 4. All numbers rebuilt
- `0.0585371`, `10/137 = 0.0729927`, `0.0487275`. By hand with `h = 3`: `(1 + 13.125·10⁻⁵)/20.525 = 160021/3284000`.
- The smallest `ε` that is not rejected jointly at 5 per cent, for `H = 10`: `0.7129`. With patient privacy alone: `0.6270`.
- 16 records, `δ = 1e-5`: `1.58025, 0.78911, 0`. With `δ = 0`: `1.58032, 0.78918, 0`.

Wording: the joint test rejects the CONJUNCTION "(ε, δ) for patients and η for the hospital". It does not say which part is false.

### Claim 5. Correct
- Four patients with two copies each, constant model: `1/16`; the independent formula gives `1/256`. This is elementary. Steinke et al. need independent inclusion bits, so it is a misuse of the theorem.
- Guesses that disagree: I solved the full program for 2 patients with 2 records each, all guess vectors in `{0,1,⊥}^4`, 4 settings, guess caps 2 to 4, all thresholds. It agrees with the scout's layout program (`2e-16`). For `E = 3`, threshold 3: `3/4`, against `9/16` if both records of a patient must agree.
- So the restriction "one guess per patient" is a real hypothesis of claims 1 and 2 for thresholds on RECORDS. It is not needed for "all correct".

## 4. Prior art

Library:
- `auditBound_all`, `oneRun_audit_upper`, `oneRun_audit_attained`: exactly the patient-only value. Its docstring already warns that the value is different for a mechanism that protects the full vector.
- `auditLaw_mem_auditRegion`: exactly condition (P), in the direction that is needed for the upper bound.
- L11 to L14 (`OverlappingUnits`, `GridMean`, `GridTwoRows`, `GridTwoThree`, `BoxTwoTwoTwo`): several units at once, but PURE guarantees and fixed small grids for the tails. `grid_tail4_le` and `box_all_le` are the analogues of claim 1 at `δ = 0`. The case "one hospital, any `n`, `δ > 0`" is not there. It is not a direct corollary of a library theorem, because the hospital lower bound on each error class is missing.

Literature:
- `δ = 0`, claim 1: the value is `1/Σ_i C(r,i) e^{−min(iε, η)}`. Alvim et al. (arXiv 1109.6761, Theorem 4.1) print `1/Σ_d n_d e^{−εd}` for the graph distance and prove that it is attained. The same argument works for the distance `min(iε, η)`. So `δ = 0` is KNOWN in essence.
- Hospital only: `H/(H + 2^r − 1)` is the standard value for one secret with `2^r` equally likely values.
- 2305.08846, 2410.22235: one unit only.
- 2503.07199v4 (first part read): one privacy level; no group guarantee.
- 2507.08158v1 (first part read): reconstruction of several records with an additive `nδ` term; no group guarantee.
- 2605.21938v1, Appendix B.4: converts a record guarantee into a group guarantee (Rényi). It does not use two guarantees jointly.
- 2612.14300v1: several strata with a Bonferroni split, not two guarantees. 2609.37344 and 2509.08704 (abstracts only): no group guarantee mentioned.
- Searches for user-level canaries, correlated canaries, joint guarantees, metric privacy, Zenodo and pith.science, up to December 2026: NOT FOUND for `δ > 0`. The pith.science page for the source gave no content.

Collision risk: low for the exact statement. A specialist who asks the question can derive claim 1 in one day.

## 5. Importance

**When does the hospital guarantee help?** My calculation at 5 per cent. The entry is the smallest `ε` that is not rejected.

| patients, errors allowed | hospital alone rejects for `η` below | patient test alone | joint, `η` = that limit +0.1 | +0.5 | +1 | +2 | +4 |
|---|---|---|---|---|---|---|---|
| 10, 1 | 1.58 | 0.430 | 0.715 | 0.480 | 0.446 | 0.430 | 0.430 |
| 20, 3 | 3.71 | 0.647 | 1.224 | 0.807 | 0.726 | 0.665 | 0.648 |
| 30, 5 | 5.78 | 0.759 | 1.439 | 0.975 | 0.875 | 0.797 | 0.764 |
| 50, 12 | 5.84 | 0.577 | 1.149 | 0.762 | 0.682 | 0.612 | 0.582 |

(`δ = 0`.) The gain is large only within about 0.5 of the `η` at which the hospital-only test rejects by itself. After 2 units it is small.

**What must be true for a statement on the patient parameter?**
1. `η` must be a PROVED, trusted, pure guarantee for the replacement of all audited bits of the hospital, for the same release, with the same background data.
2. It must not come from the patient guarantee by group privacy. For `δ = 0` group privacy gives `H = E^n ≥ E^r`, and claim 3 then says that the joint test equals the patient test.
3. The patient guarantee is the one in doubt. Note that `η` already implies patient-level `(η, 0)`. So the open question must be a claim `ε < η`.

**Would a practitioner use it?** For a model trained on the data of ONE hospital: rarely. A small pure `η` for the replacement of the hospital's audited patients means that the release hardly depends on them. Typical training uses Gaussian noise, which has no pure guarantee.
It is more natural with many hospitals and hospital-level noise, but there the guarantee is approximate too.

**An extension that removes the "pure" hypothesis (`n = r`, new here).** If the hospital guarantee is `(η, δ_H)`, then `P[all correct]` is at most the root of
`x + Σ_{i≥1} C(n,i)·max{0, (x − δ_H)/H, (x − δ)/E^i} = 1`.
Proof: for a fixed pattern `e ≠ 0`, compare the event "the guess equals `b`" at the inputs `b` and `b ⊕ e`, and average over `b`. This gives `x ≤ H·q(e) + δ_H`. Then use the weighted sums as in claim 1.
Full linear programs for `n = 2, 3`: the bound was never exceeded (82 cases), and it was attained in all 22 cases that I printed. I have no proof of attainment. For the example with `δ_H = 10⁻³` the value is `0.04904`, still below 5 per cent.
This version matters more for practice than claim 2.

**Depth.** A small exact answer. The only idea beyond Theorem 9 is the exchange argument for the weights. Do not call it a new audit method.

**Honest wording.** "For one run with `n` independent patient bits, we compute the exact largest probability of `r` correct guesses when a patient-level `(ε, δ)` guarantee and a pure hospital-level `η` guarantee both hold. The pure case follows from a known distance argument. The joint value is below both single values exactly when neither of two explicit conditions holds. A rejection refutes the pair of guarantees; it concerns `ε` only if `η` is known independently."

## 6. Lean ranking

1. **Claim 1 with claim 3, `r ≤ n` (recommended; I agree that this is a good minimum deliverable).** About 400 to 700 lines (my estimate).
2. The extension with `(η, δ_H)`, upper bound only, `n = r`. About 100 further lines if the weighted-sum lemma of target 1 is stated in general form.
3. Claim 2 (general `t`). About 600 to 1000 further lines. Low value for the cost. Not recommended now.
4. Claim 5: a remark in the documentation only.

### Target 1: statement
Let `ι` be a finite type, `n = card ι`, `1 ≤ r ≤ n`, `ε, δ, η ≥ 0`, `D = nδ/r`. Define
`HospitalSecretDP η M := ∀ u u' S, MeasurableSet S → (M u).real S ≤ exp η * (M u').real S`,
`φ x = x + Σ_{i∈Icc 1 r} C(r,i)·max (x/exp η) ((x − D)/exp ε^i)`.
- (a) `∃! x, x ∈ [0,1] ∧ φ x = 1`; call it `jointCeil`.
- (b) Upper bound. `M : (ι → Bool) → Measure Ω` probability laws, `SecretDP ε δ M`, `HospitalSecretDP η M`, `G` with measurable fibres and at most `r` guesses almost surely. Then `auditPower M G r ≤ jointCeil`.
- (c) Attained by a mechanism with values in `ι → Option Bool` that has both guarantees and makes `r` guesses.
- (d) With `p = min 1 (D + (1−D)(E/(1+E))^r)` and `h = H/(H+2^r−1)`: `jointCeil = p ↔ E^r p ≤ H(p−D)`; `jointCeil = h ↔ H(h−D) ≤ E h`; otherwise `jointCeil < min p h`.
- (e) Example: `160021/3284000 < 1/20 < min p h` for `n = r = 7`, `E = 2`, `H = 10`, `δ = 10⁻⁵`.

### Target 1: proof
**Step 0.** `φ` is continuous and strictly increasing. `φ 0 = 0`, because `D ≥ 0`. `φ 1 ≥ 1`. This gives (a).

**Step 1 (law).** Reduce to exactly `r` guesses: remove the null set, then pad (`exists_extension`). Let `m_i` be the probability of exactly `i` errors, `m_i = auditLaw M G (r−i)`, and `x = m_0`. Then `Σ_{i≤r} m_i = 1`.

**Step 2 (patients).** Use `auditLaw_mem_auditRegion` with the curve `d ε' = if ε' = ε then δ else 1`. `CurveDP d M` holds, because `(ε', 1)`-DP is trivial for probability laws. At `ε`, with `K = 2` and `j = r−1−i`:
`Σ_{i<r} ((r−i)m_i − E(i+1)m_{i+1})_+ ≤ nδ`.
Put `q_i = m_i/C(r,i)` and `g_i = (q_i − E q_{i+1})_+`. Since `(r−i)C(r,i) = (i+1)C(r,i+1) = r·C(r−1,i)`, this is `Σ_{i<r} C(r−1,i) g_i ≤ D`.

**Step 3 (hospital).** `q_i ≥ x/H`. Fix a guess vector `g` with `r` guesses, an input `u` that agrees with `g` on its set `S`, and `T ⊆ S` with `|T| = i`. Then `P_u(g) ≤ H·P_{u⊕T}(g)`. For fixed `g` and `T`, `u ↦ u⊕T` is a bijection from the inputs with no error to the inputs with error set `T`. Sum over `u`, over the `C(r,i)` sets `T`, and over `g`: `C(r,i)·x ≤ H·m_i`.

**Step 4 (weighted sums).** From `q_{i+1} ≥ (q_i − g_i)/E`, by induction: `q_i ≥ x/E^i − Σ_{j<i} g_j E^{j−i}`. For `0 ≤ h ≤ r`, sum with the weights `C(r,i)`, `1 ≤ i ≤ h`. The coefficient of `g_j` is `Σ_{s=1}^{h−j} C(r,j+s)E^{−s}`. It is at most `C(r−1,j)·A_h`, by the inequality
`C(r,j+s) ≤ C(r−1,j)·C(r,s)` for `s ≥ 1`.
Proof of the inequality: `(j+s)C(r,j+s) = r·C(r−1,j+s−1)`; `C(r−1,j+s−1) ≤ C(r−1,j+s−1)·C(j+s−1,j) = C(r−1,j)·C(r−1−j,s−1) ≤ C(r−1,j)·C(r−1,s−1)`; `r·C(r−1,s−1) = s·C(r,s)`. So `(j+s)C(r,j+s) ≤ s·C(r−1,j)C(r,s)`, and `s ≤ j+s`.
With step 2: `Σ_{i=1}^h C(r,i) q_i ≥ (x − D)·A_h`.

**Step 5 (cut).** If `x ≤ D`, take `h = 0`. If `x > D`, the sequence `(x−D)/E^i` is nonincreasing; let `h` be the number of `i ∈ [1,r]` with `(x−D)/E^i ≥ x/H`. These are the first `h` indices. Use step 4 up to `h` and step 3 after `h`: `1 = Σ C(r,i)q_i ≥ φ x`. So `x ≤ jointCeil`.

**Step 6 (attainment).** Let `x = jointCeil`, `q_0 = x`, `q_i = max(x/H, (x−D)/E^i)`. Then:
- `Σ C(r,i) q_i = 1`, and `x/H ≤ q_i ≤ x`, so all ratios are at most `H`;
- `q` is nonincreasing; `q_0 − E q_1 ≤ D`; `q_i ≤ E q_{i+1}` for `i ≥ 1`.

Define `w u g = q_{err(u,g)}/C(n,r)` if `g` has `r` guesses, else 0. The row sums are 1. The hospital guarantee holds for each `g`, so for each event. For patient `i`, only the vectors with `i ∈ S`, `g_i = u_i` and no error can have `w u g > E·w u^{(i)} g`. There are `C(n−1,r−1)` of them, each with excess at most `D/C(n,r)`. The total is `(r/n)·D = δ`.

**Step 7 (d).** As in Section 3, claim 3.

### Hypotheses that must stay visible
Uniform independent bits; one bit for each patient; `η` pure and for ANY replacement of the vector; `r` fixed in advance; the auditor's own randomness independent of the mechanism.

### Minimum deliverable
(a), (b), (d) for all `r ≤ n`, and (c) for `r = n`, with (e).

### Library lemmas that help
`auditLaw_mem_auditRegion`, `CurveDP`, `auditLaw`, `auditPower_eq_score` (private), `SecretDP`, `oneRun_audit_upper` (pattern for the null set), `exists_extension` (private, copy it), `real_sum_dirac` (private), the construction in `oneRun_audit_attained` and `exists_weights` (private), `auditBound_all` for `p`; Mathlib `Nat.choose_mul`, `Nat.succ_mul_choose_eq`, `Nat.choose_le_choose`.
Do not try to obtain (c) from `exists_mechanism_of_monotone`: its conclusion does not give the pointwise weights, so the hospital guarantee cannot be read off.

## 7. Not read or not checked
- No PDF was opened. The web pages were read through a tool that summarises; for long pages (2503.07199v4, 2507.08158v1) only the first 100000 characters.
- Not read: 2501.17750, 2612.15603, 2612.02551, 2511.14084, the full text of 2509.08704 and 2609.37344, most of the 36 listed citing papers, Google Scholar, OpenReview. Searches cannot exclude an unindexed note.
- The full program was run only for `n ≤ 4` (for `n = 4`: `r = 2` with all `t`, and one case `r = 4, t = 1`). Larger `r` rests on the hand proof and on the symmetric program.
- The scout's scripts were read but not run. Sections 2 and 3 of the scout's note are outside this task.
- No Lean code was written. The line counts are estimates.
