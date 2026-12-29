# Referee check of round 13: two small additions: token-weighted load balancing, and the optimal pure parameter of a repaired speculative decoder (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 14; the file name keeps the prefix of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan14.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

| Item | Correct? | Prior art | Depth | Recommendation |
|---|---|---|---|---|
| A. Token-weighted load balancing, both formulas | **Correct** (proved below, checked numerically) | dependence KNOWN; formula NOT FOUND; FOLLOWS EASILY | a remark | docstring remark and text update; a short Lean lemma is optional; no new file |
| B. Least pure parameter of view B of the repair, at least four symbols | **Correct** (upper bound proved; lower bound proved as a limit) | algorithm KNOWN; parameter NOT FOUND outside the library; the library already has the hand argument | a small exact answer | **short addition to `SpeculativeDecoding.lean`** |

Two corrections to how the claims can be read:
- **A.** Formula 1 is not a generalisation of T4. T4 releases the *sum* of the maps, formula 1 the *mean*. Only formula 2 reduces to T4 (section A.3).
- **B.** With two or three symbols the least parameter is strictly smaller in all my runs. For three symbols it is not simply the product of the two pointwise factors (section B.4).

**Order of work.** I wrote my derivations and expectations in `scratch/night13/opus_s13_small/expectation.txt` before I opened the scout's note. One expectation of mine was wrong (three symbols in item B), and my program refuted it. The task message already contained both formulas, so this was not a blind check. The library's audit g5, section 5.3, was read as the task asks; it contains the argument of item B.

Scripts: `a_check.py`, `a_extra.py`, `b_check.py`, `b_small.py`. Lean test file: `Up.lean` (all in my folder).

---

## Item A

### A.1 Derivation

Let `U`, `W` be the mean maps of the common and the added tokens. Let `x`, `y` be their mean loads. The new release is `(bU + aW)(bx + ay)` and the old release is `Ux`. Since `1 - b² = a(1 + b)`,

`change = a · [ U(b y - (1 + b) x) + W(b x + a y) ]`.

1. **Upper bound for fixed loads.** `U` and `W` have norm at most `R` and see only the part orthogonal to the all-ones vector (projection `P`). So the change is at most `aR(‖P(by - (1+b)x)‖ + ‖P(bx + ay)‖)`.
2. **Attained for fixed loads.** Rank-one maps send both directions to one unit vector. A nonzero output space is needed.
3. **Vertices.** The bound is jointly convex in `(x, y)`. Each mean load is in the convex hull of the vectors `1_S/k`, `|S| = k`. So a pair of vertices is worst, and all tokens of a block can use the same vertex.
4. **Values.** At vertices `‖Px‖² = ‖Py‖² = q` and `‖x - y‖² = h_o`. Hence `‖P(by-(1+b)x)‖² = q + b(1+b)h_o` and `‖P(bx+ay)‖² = q - ab h_o`.

This is formula 1. For the sum of record maps the change is `N·U(a(y - x)) + W(bx + ay)`. This gives formula 2 in the same way. For `k = E` both values are 0.

### A.2 Numbers

- `E = 4, k = 2, a = 1/2, R = 1`: overlaps 0, 1, 2 give `0.5`, `0.5720614`, `0.5`. The claimed numbers are right.
- All `2 ≤ E ≤ 6`, `1 ≤ k ≤ E`, five pairs `(m, r)`: direct token simulation over all vertex pairs with best-response maps agrees with formula 1 to `2.2e-16`.
- 150 random token batches for each of these 100 cases (random maps or best-response maps): no violation.
- Random mixtures in the convex hull, five parameter sets: the largest value found never exceeds the formula.
- Formula 2, four sets of unequal token counts: agreement to `2.2e-16`.

### A.3 Is it the model of T4? Does it reduce to T4?

| | T4 (`isGreatest_loadChanges`) | Formula 1 | Formula 2 |
|---|---|---|---|
| Maps | **sum**, one map per record | **mean**, one map per token | **sum**, one map per record |
| Meaning of `R` | per record | per token | per record |
| All-ones vector | not killed | killed | killed |
| Loads | full simplex, or `1/k` on `k` experts | `1/k` on `k` experts | same |
| Load average | equal record weights | equal token weights | equal token weights |

- **Formula 2 with `N = n`, `a = 1/(n+1)`, `k = 1`, and `q` replaced by `1`** (maps that need not kill the all-ones vector) is exactly `addValue 1 n`. Check for `n = 1, 2, 5, 20`: `1.41421, 1.68817, 2.02835, 2.30044`.
- With `q = 1 - 1/E` it gives the finite-expert values of the T4 audit: `0.7071` for `E = 2, n = 1` and `1.9866` for `E = 2, n = 20`.
- With `q = 1`, `N = 5`, `a = 1000/1005` it gives `8.0309`. This is the numerical example in the docstring (`8.03`).
- **Formula 1 does not reduce to T4.** For equal counts, `(n + 1)` times formula 1 is `2.287, 2.539, 2.863, 3.125` for `n = 1, 2, 5, 20` (`E = 1000`), not the T4 values. The reason: the divisor of the maps also changes when tokens are added.

So the text must not say "T4 with token counts" for formula 1. For the loss of arXiv 2101.03961 (both factors averaged over the tokens of the batch) formula 1 is the natural model.

### A.4 Simpler statements than the scout's

These are hand arguments and numerical checks, except where noted.

- **Which overlap is worst.** The bracket is concave in `h`. Its real maximiser is `h* = 2q/(a(2 - a))`. So if `2k ≤ E` and `a(2 - a) ≤ 1 - k/E`, overlap zero is worst. For a small patient share no maximum over `o` is needed. (`a_extra.py`: 15 522 parameter sets, no failure.)
- **A closed safe bound for every `E`, `k` and overlap:** `change ≤ 2R √(q a/(2 - a))`. Proof: with weights `a` and `2 - a` the inner products cancel, `a‖by-(1+b)x‖² + (2-a)‖bx+ay‖² = (2-a)‖x‖² + a‖y‖² ≤ 2q`; then Cauchy–Schwarz. It is attained for some parameters (`E = 8, k = 2, a = 1/2`: both sides `0.7071`). The vector inequality compiles in Lean (`meanBound` in `Up.lean`).
- **A bound linear in the patient's share:** `change ≤ (1 + √5) a R/√k`. For small `a` this is better than the previous bound, which has order `√a`.

### A.5 Is "arbitrary maps of norm at most `R`" realistic?

- **As an upper bound: only with extra work.** For a softmax router with only the router matrix trained, the per-token map is `f ↦ (diag P - P Pᵀ) f ⊗ z`. It kills the all-ones vector, and its norm is at most `‖z‖/2`. So a public bound on the router input `z` gives `R`. If earlier layers are also trained, there is no automatic bound. Clipping the task gradient does not give one.
- **As an exact value: usually not.** Real maps depend on the same gates that choose the experts. I optimised over softmax gates whose top `k` experts are the used ones, with aligned inputs, one token against one token, `R = 1`. This is a numerical lower estimate for the real maximum.

| `E, k, a` | softmax router | free maps |
|---|---|---|
| 2, 1, 0.5 | 0.7071 | 0.7071 |
| 4, 1, 0.5 | 0.8099 | 1.0000 |
| 4, 2, 0.5 | 0.3150 | 0.5721 |

- One patient's tokens must not affect the map or the load of another patient's token (no shared context window, no expert capacity limit).
- The value depends on the share `a`, which is private. A noise scale needs a public upper bound on `a`.

### A.6 Prior art

- arXiv 2101.03961, equations (4) to (6): both factors are token averages; the hard load has no gradient.
- arXiv 2402.07334, equation (1) and section 4.1: the same loss, and it is removed because it couples the samples. No sensitivity bound was reported on the page that I read. Its unit is one record.
- arXiv 2609.05770 and 2512.03238: seen only as search results here; the T4 audit read them.
- Searches for an exact token-weighted value (arXiv, and one query that names Zenodo, GitHub and pith.science): NOT FOUND. Low collision risk.

**Status.** KNOWN: the dependence. FOLLOWS EASILY: both formulas. NOT FOUND: the formulas as printed statements.

### A.7 Assessment

The scout's proof is right. "Medium importance" is too high. The known practice is to drop this loss, and the map bound is an added assumption. A file of 300 to 550 lines is not justified.

The T4 document lists the unequal token counts as an open question (section 6). So the text should be updated. Suggested docstring remark for `LoadBalanceRelease.lean`:

> Different token counts (hand argument, not in Lean). Let the new record have the share `a` of all tokens, `b = 1 - a`. Each token uses `k` of `E` experts, and the maps send the all-ones vector to zero. Put `q = 1/k - 1/E` and `h_o = 2 (k - o)/k²` for an overlap `o` of the experts. For the **mean** of the token maps applied to the mean load, the largest change is `a R max_o (√(q + b (1 + b) h_o) + √(q - a b h_o))`. It is at most `2 R √(q a/(2 - a))`. For the **sum** of `N + 1` record maps it is `R max_o (N a √h_o + √(q - a b h_o))`. The second value has no bound that is independent of `N`. Here `R` bounds one token map in the first case and one record map in the second case.

---

## Item B

### B.1 The likelihood ratio from the Lean definitions

`repairDraftView β p q = runLaw q (β · acceptProb p q) (repairReplace β p q)`. With `m_p = min(p, q)` and `N_p = 1 - β Σ m_p = 1 - β + β·gap p q`:

- accepted `x`: `β m_p(x)`;
- rejected `x`, output `y`: `(q - β m_p)(x) · (p - β m_p)(y) / N_p`.

So the ratio for a rejected run is

`[(q - βm_p)(x)/(q - βm_{p'})(x)] · [(p - βm_p)(y)/(p' - βm_{p'})(y)] · [N_{p'}/N_p]`.

### B.2 Upper bound: proved

Let `t = (E-1)/(E+1) = tanh(ε₀/2)`.
1. First factor at most `(E-β)/(E(1-β))` (`draft_factor_le`).
2. Second factor at most `(E-β)/(1-β)` (`residual_le`).
3. `N_{p'} - N_p = β(gap p' q - gap p q) ≤ β·gap p' p ≤ βt`, and `N_p ≥ 1 - β`. So the third factor is at most `1 + βt/(1-β)`.
4. An accepted run has ratio at most `E`. This is at most the product, because `E - β ≥ E(1 - β)`.

The product is the claimed factor `F`. Step 3 compiles in Lean (`gap_tri` and `normaliser` in `Up.lean`).

### B.3 Lower bound: proved as a limit

For the claimed family, `Σ min(p, q) = 1 - ht` and `Σ min(p', q) = 1 - (1-h)t`. Both pointwise factors are attained exactly for each `h`. The ratio at (draft 1, output 2) is

`(E-β)²/(E(1-β)²) · (1 - β + βt(1-h)) / (1 - β + βth)`,

and it tends to `F` as `h ↓ 0`. All four masses of each law are positive for `0 < h < 1`.

`log F` is the *least* admissible parameter, because the inequality passes to the limit. For `E > 1` and `0 < β < 1` no triple attains the ratio `F`: equality needs `N_p = 1 - β`, so `p = q`, and then the second factor is at most `E < (E-β)/(1-β)`. For `β = 0` or `E = 1` it is attained.

| `E` | `β` | family, `h = 1e-6` | `F` | `log F` (new) | `repairDraftView_le` (log) |
|---|---|---|---|---|---|
| `e^0.1` | 0.5 | 1.391742 | 1.391742 | **0.330556** | 0.372708 |
| 2 | 0.5 | 5.999997 | 6 | 1.791759 | 1.909543 |
| `e` | 0.5 | 10.587192 | 10.587200 | 2.359646 | 2.469640 |
| `e` | 0.9 | 627.4742 | 627.4773 | 6.441708 | 6.701431 |
| 8 | 0.3 | 20.166655 | 20.166667 | 3.004031 | 3.034803 |

**Search for a larger ratio.** SLSQP with random starts on 4, 5 and 6 symbols, for `x ≠ y` and `x = y`: nothing exceeds `log F`; the best values are up to `0.12` below it, because the supremum is at the boundary. 60 000 random triples on 2 to 6 symbols: no violation.

**Gain.** For small `ε₀` the new parameter is about `ε₀(2 + 3β)/(2(1 - β))`, the current one about `ε₀(2 + 4β)/(2(1 - β))`. So the gain is at most one sixth in this limit. In the table it is between 1 and 12 per cent.

### B.4 Two or three symbols (numerical, not proved)

| `E` | `β` | 2 symbols | 3 symbols | `log[(E-β)²/(E(1-β)²)]` | `log F` |
|---|---|---|---|---|---|
| `e^0.1` | 0.5 | 0.233055 | 0.2812 | 0.281806 | 0.330556 |
| 2 | 0.5 | 1.225520 | 1.5014 | 1.504077 | 1.791759 |
| `e` | 0.5 | 1.657168 | 1.9704 | 1.979760 | 2.359646 |
| `e` | 0.9 | 4.000611 | **4.972919** | 4.800954 | 6.441708 |
| 8 | 0.3 | 2.555367 | **2.797025** | 2.716349 | 3.004031 |
| 1.5 | 0.8 | 1.548543 | 2.0862 | 2.100061 | 2.687847 |

- **Two symbols.** The best triple found is `p = (1, E)/(E+1)`, `p' = (E, 1)/(E+1)`, `q = (u, 1-u)` with an interior `u`. The search and this one-parameter family agree to six digits. The value is larger than the view A parameter. The reason: in the repair the output after a rejection can equal the rejected draft, so the draft is new information.
- **Three symbols.** Two families compete. One attains both pointwise factors with a normaliser ratio that tends to 1. The other has `p₁ = 1/(E+1)`, `p'₁ = E/(E+1)`, a small second symbol and an interior `q₁`. The larger one matches the search (within `0.014`, where the first family wins and is only approached). I have no closed form and no proof.
- In all runs both values are strictly below `log F`. So "at least four symbols" is needed for the exact value. The upper bound holds for each vocabulary.

### B.5 Prior art

| Source | What I read | Relevance |
|---|---|---|
| arXiv 2211.17192, Algorithm 1 and Appendix A.5 (version 2 abstract page; text through ar5iv) | accept with `min(1, p/q)`, replace from the normalised `(p-q)₊`; the lenient rule permits a changed output law | algorithm KNOWN; no privacy |
| arXiv 2405.19261 | lossy rule with `(1-α)q` and residual `(p/β' - q)₊` | a different rule; no privacy (first part of the page only) |
| arXiv 2608.24411 | proxy law; its `β` is the acceptance mass, not a damping factor | different; no privacy |
| arXiv 2610.10929 | attack on speed; no privacy bound (first part of the page only) | different |
| arXiv 2108.00965 | rejection samplers: the released runtime has no finite pure parameter unless acceptance rates agree | related idea; no result for visible rejected proposals in the part read |

Three searches for a pure parameter of a view with a rejected draft: NOT FOUND. Inside the library the formula is already a hand argument (docstring, "Limits"; audit g5, section 5.3; the document of rounds 11 and 12). So the addition gives a machine check. It is not a new claim of this round.

**Status.** Algorithm: KNOWN. The three-factor argument: FOLLOWS EASILY once the repair is defined. The exact parameter: NOT FOUND in outside sources. Collision risk: low.

### B.6 Assessment

Worth a short addition. View A of the repair already has an exact theorem (`isLeast_repairCost`). View B is the reason for the repair, and it has only a non-optimal bound. The addition makes the two parallel. The practical effect is small.

---

## Ranking and Lean targets

### Target 1 (recommended): `isLeast_repairDraftCost`, in `DPLean/Prediction/SpeculativeDecoding.lean`

```lean
/-- The least pure parameter of view B of the repair. -/
noncomputable def repairDraftCost (β ε₀ : ℝ) : ℝ :=
  Real.log ((Real.exp ε₀ - β) ^ 2 / (Real.exp ε₀ * (1 - β) ^ 2) * (1 + β * Real.tanh (ε₀ / 2) / (1 - β)))

theorem repairDraftView_le_sharp {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hp : IsFinLaw p) (hp' : IsFinLaw p') (hq : IsFinLaw q) (h : RatioAdj ε₀ p p') (z : Ω ⊕ Ω × Ω) :
    repairDraftView β p q z ≤ Real.exp (repairDraftCost β ε₀) * repairDraftView β p' q z

theorem isLeast_repairDraftCost (hΩ : 4 ≤ Fintype.card Ω) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β) (hβ1 : β < 1) :
    IsLeast {κ : ℝ | ∀ p p' q : Ω → ℝ, IsFinLaw p → IsFinLaw p' → IsFinLaw q → RatioAdj ε₀ p p' →
      ∀ z, repairDraftView β p q z ≤ Real.exp κ * repairDraftView β p' q z} (repairDraftCost β ε₀)
```

**Hypotheses.** `ε₀ ≥ 0`; `0 ≤ β < 1`; laws on a finite type, zeros permitted; the same `q` on both sides; four symbols only for the lower bound.

**Proof of the upper bound.** Let `E = e^ε₀`, `k = (E-β)/(E(1-β))`, `s = 1 + βt/(1-β)`.
1. `gap a c ≤ gap a b + gap b c`, from `(u + v)₊ ≤ u₊ + v₊` at each symbol.
2. By `sum_min`, `1 - β Σ min(p, q) = 1 - β + β·gap p q`, and the same for `p'`.
3. By step 1 and `gap_le_tanh` for `(p', p)`: `gap p' q ≤ t + gap p q`.
4. `s(1 - β + β·gap p q) ≥ 1 - β + β·gap p q + βt`, because `(βt/(1-β))·β·gap p q ≥ 0`. With step 3: `N_{p'} ≤ s N_p`.
5. Rejected run: multiply `draft_factor_le`, `residual_le` and step 4 as in `repairDraftView_le`, with `s` in place of the last `k`. The constant is `k·((E-β)/(1-β))·s = F`.
6. Accepted run: `min(p, q) ≤ E·min(p', q)`, and `E ≤ (E-β)/(1-β) ≤ F` by `factor_le`, `k ≥ 1`, `s ≥ 1`.

**Proof of the lower bound.** Let `κ` be in the set, `K = e^κ`, `0 < h < 1`.
1. Take an embedding `f : Fin 4 ↪ Ω`. Extend by zero: `P = ![h, E h, 1-h, E(1-h)]/(E+1)`, `P' = ![E h, h, E(1-h), 1-h]/(E+1)`, `Q = ![E h, h, 1-h, E(1-h)]/(E+1)`.
2. They are laws. Each pair of masses is `(a, E a)` or `(E a, a)` with `a > 0`, so `RatioAdj` holds.
3. `Σ min(P, Q) = 1 - ht` and `Σ min(P', Q) = 1 - (1-h)t`.
4. Apply the inequality to `.inr (f 0, f 1)`. Use `repairDraftView_inr`. Multiply by `(E+1)²/h²` and by the positive normalisers:
   `(E-β)²(1 - β + βt(1-h)) ≤ K·E(1-β)²·(1 - β + βth)`.
5. Both sides are continuous in `h`. Let `h ↓ 0`: `(E-β)²(1 - β + βt) ≤ K·E(1-β)²(1-β)`. This is `F ≤ K`, so `log F ≤ κ` (`Real.log_le_iff_le_exp`).

**Checked in Lean.** Steps 1 to 4 of the upper bound (`gap_tri`, `normaliser`) and step 5 of the lower bound (`limitStep`) compile in `scratch/night13/opus_s13_small/Up.lean`. They use only `propext`, `Classical.choice`, `Quot.sound`. The full theorems were not written.

**Library lemmas.** Public: `repairDraftView_inl`, `repairDraftView_inr`, `sum_min`, `gap_nonneg`, `gap_le_tanh`, `tanh_half`, `RatioAdj.symm`. Private in the same file, so the addition must be in this file: `draft_factor_le`, `residual_le`, `factor_le`, `norm_pos`, `sum_min_mem`, `isFinLaw_ext`, `ratioAdj_ext`, `gap_ext`, `ext_apply`. With `sum_min` the extension needs only `gap_ext`, not a new lemma for `min`. Pattern for the four symbols: `exists_draftView_ge_three`. Pattern for `IsLeast`: `isLeast_repairCost`.

**Minimum deliverable.** `repairDraftView_le_sharp`. **Size.** About 100 to 160 lines. The bookkeeping of the four symbols is the main work.

**Text to change after the proof.** In the docstring: the item `repairDraftView_le` under "A repair", the last sentence of "Numbers" (`0.3727` becomes `0.3306`, exact), and the item in "Limits". Add: "For two or three tokens the least parameter is smaller (numerical)." Also lines 561 and 565 of the document of rounds 11 and 12. The old theorem can stay as a corollary or be replaced.

### Target 2 (optional): a safe bound for the mean release

Statement, for an inner product space `V`, `0 < a ≤ 1`, `‖x‖² ≤ q`, `‖y‖² ≤ q`:

`(a (‖(1-a)•y - (2-a)•x‖ + ‖(1-a)•x + a•y‖))² (2 - a) ≤ 4 q a`.

Hypotheses: only these. Here `x`, `y` are the centred mean loads, and `q = 1/k - 1/E` (or `q = 1 - 1/E` for arbitrary simplex loads).

Proof: expand the squares; the inner products cancel in `a‖·‖² + (2-a)‖·‖² = (2-a)‖x‖² + a‖y‖² ≤ 2q`; then `a(2-a)(u+w)² ≤ 2(a u² + (2-a) w²)` from `(a u - (2-a) w)² ≥ 0`. This compiles (`meanBound`). With the operator norm bound it gives `change ≤ 2R√(q a/(2-a))`. Minimum deliverable: this lemma plus the decomposition of A.1, about 60 to 100 lines. Helpers: `load_center`, `tokenShare_facts`, `load_rank_one`.

The exact maximum over the overlap needs vertex convexity and a realisation of each overlap. I do not recommend it.

## Not checked

- No trained router and no real decoder was run.
- For two and three symbols: numerical values only.
- The full Lean theorems of target 1 were not written; no `lake build` was run.
- The Leviathan text was read through ar5iv, not through the arXiv HTML page of version 2.
- Pages 2405.19261, 2610.10929, 2101.03961 and 2108.00965 were read only in their first part, through a page-reading tool.
- Zenodo, GitHub and pith.science were covered only by one general web query for item A, and not separately for item B.
