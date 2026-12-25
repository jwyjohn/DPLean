# Independent audit of the Lean files, round 11, part e1 (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Files: `DPLean/DataPipeline/NoisyMaxScores.lean` (sha1 `6f202c01`), `DPLean/DataPipeline/NearDuplicateRemoval.lean` (sha1 `24ef69db`).
Papers read (arXiv HTML): 2603.00811v1 (Sections 3.1, 4, 5, Appendix D.1), 2403.13041v4 (Sections 3, 4, 5.1, Appendices C.1, C.4, D).
My scripts and Lean tests: `scratch/night11/audit_e1/` (`nm2.py`, `nd.py`, `nd2.py`, `tail_nm.lean`, `tail_nd.lean`, `NM_all.lean`, `ND_all.lean`).

## 1. Verdict table

| File | Verdict | Problems |
|---|---|---|
| `NoisyMaxScores.lean` | PASS WITH TEXT FIXES | N1 moderate (l. 16-17), N2 moderate (l. 17-20), N3 minor (l. 48-50, 360, 531), N4 minor (l. 94) |
| `NearDuplicateRemoval.lean` | PASS WITH TEXT FIXES | R1 moderate (l. 17-27, table l. 74-89), R2 moderate (l. 48-49, 89, 704-705), R3 moderate (l. 24-25), R4 minor (l. 80), R5 minor (l. 1712), R6 minor (l. 103), R7 minor (l. 45-47) |

No serious problem. No false theorem and no vacuous theorem was found.
Both files compile without output. 40 main theorems use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `admit`.

## 2. Answers to the special questions

**(a) Proposition 6, divisor.** The paper does not settle it. Proposition 6 says "minimum standard deviation". Appendix C.4 says "sample variances". No formula for the variance is
given. The example holds for both divisors:

| Divisor | s | change | printed bound |
|---|---|---|---|
| n | 0.6 | 0.016547 | 0.012593 |
| n - 1 | 0.600300 | 0.016539 | 0.012577 |

I proved the version with n - 1 in Lean (`audit_scaling_n_sub_one`, same bounds 0.0162 and 0.0126). The other parameters agree with the paper: one record replaced, records in the unit
ball, `n = 1000` is the size of the data set, the minimum is over the two data sets, the changed value is that of a common record.

**(b) Replace one.** The bound `M` for the common part `S` is NOT needed. The theorem is true with `M` for the two data sets only. This is the hypothesis of the paper (maximum over `L`).
Reason: let `B` be a good cluster of `S` with more than `M` points. All its good centres are at a distance in `(η, 3η]` from `z₁`, because otherwise `S + z₁` has a good cluster with
more than `M` points. So no point of `B` is in a good cluster of `S + z₁`, and all points of `B` are kept. The same is true for `z₂`. So no point of `B` changes between the two data sets.
Proof in Lean: `audit_replace_without_hM` in `tail_nd.lean` (standard axioms; it needs `z₁ ∉ S`, `z₂ ∉ S`). Brute force: 1,736,450 cases, 71,898 of them with a larger cluster in the
common part, no violation.
The example with 8 changes satisfies the hypothesis as printed. `L` has the two data sets `S + 0` and `S + 200`. The largest good cluster of each has 3 points, so the printed value is 6. The common
part also has 3, so the reading does not matter. One condition is not in the file: the space of the paper is the unit ball (R1).

**(c) Points in no good cluster.** Yes, the paper keeps them. Places:
- Section 5.1, "Deduplication": points with pairwise distances of at least `η` around `x`; without `x` the removal "leaves the dataset unchanged".
- Appendix C.1, Case I: points in no good cluster are not removed. Case II: when the cluster is no longer good, the point `x` is not removed.
- Appendix C.1, quantization: a point in no good cluster stays unchanged.
The definition in Section 4.1 alone can be read in a different way (only centres stay). For this literal reading the line example has 2 changes (printed 3), so it does not fail. But the printed
values fail there too: `S = {-20, 20}`, `η = 10`, new point `0`: 2 changes, printed 1. Replace one with the shift by 200: 4 changes, printed 2 (checked by script).

**(d) Noisy maximum, adjacency and "infinitely many targets".** The paper adds or removes "a single target sample" and gives no other condition. So a target with almost the same similarities is
permitted, also a second copy of an image. The assumption is harmless:
- `T` is a type of records. Two records can have the same embedding. A record with an identifier gives an infinite type. For a finite `T`, `not_indist_of_alike` covers copies.
- At the printed noise scale the assumption is not necessary at all. I proved in Lean (`audit_all_targets`, `tail_nm.lean`) for EACH pair `S`, `S + b` with `n` old targets, similarities in a window of the width `w`, and each
  real `u`: `δ ≥ 1 - (1 + e^ε) / (m g²)` with `g = Φ(u)^n (1 - Φ(u + w/σ))`. For cosines `w = 2`. With the printed `σ`, `m = 12.8` million and `n = 100` the numerical values are `δ ≥ 0.98` (ε = 0.1), `0.97` (0.5), `0.93` (1),
  `0.49` (2). So the printed guarantee fails there for all target sets, not only for a worst case. For ε = 5 and 10 this bound is empty.

**(e) "Parameters of the experiments".** Each number occurs in the paper, but not together.
- `12.8M` samples: Section 4 (rounded value). Correct.
- `100` targets: Section 4.3 and Figures 23 to 34, end-to-end attacks WITHOUT noise.
- `δ = 10⁻⁵` and `ε ∈ {0.1, 0.5, 1, 2, 5, 10}`: Appendix D.1.3. `ε = 2` is a value of this grid. The experiment with noise in Figure 8 has `1000` targets. The text does not give a size for Tables 4 and 5.
- For `n = 1000` and `m = 12.8` million, `poolBound` is negative for each `ε ≥ 0` (for example `-3.85` at `ε = 2`). So the file says nothing about that size. Numerically (normal approximation of the exact Gamma pair, equal
  similarities) `δ` is `0.92, 0.91, 0.88, 0.82, 0.55, 0.11` for the six values of `ε`. So the claim fails there too, but this is not in Lean.

## 3. `NoisyMaxScores.lean`: text problems

**N1 (moderate, l. 16-17).** The sentence suggests that 100 targets and the noise are in one experiment. Also the limit for 1000 targets is not disclosed. Replace "The pool size, the number `100` and `δ = 10⁻⁵`
are parameters of the experiments of the paper, and `ε = 2` is in the range `0.1` to `10` of the paper." by:

> The pool size, `ε = 2` and `δ = 10⁻⁵` are parameters of the experiments of the paper with noise. The number `100` is a target size of its experiments without noise (Section 4.3). Its Figure 8, with noise, has `1000` targets.
> For `1000` targets the bound `poolBound` of this file is negative, so the file has no statement for that size. Numerical (not in Lean): for `1000` against `1001` targets with equal similarities and `ε = 2`, `δ` is approximately `0.82`.

Add to "Limits": "The pool bound uses Chebyshev's inequality. It is empty if `(1 + e^ε) e² (n+1)² ≥ m`."

**N2 (moderate, l. 17-20).** The text is correct, but it says less than what is true. A reader can think that the failure needs unusual data. Best repair: add the theorem `audit_all_targets` (about 90 lines with `audit_pool_gap`; it compiles
on top of the file). Then replace "The file does not say that the data of the experiments have this property." by:

> For the printed noise scale this choice is not necessary: `<name>` gives a bound for each target set and each added target. Numerical (not in Lean): for `100` against `101` targets, `12,800,000` pool images and the printed `σ`, this bound is `0.49` for `ε = 2`
> and `0.93` for `ε = 1`.

If the theorem is not added, no change is necessary.

**N3 (minor, l. 48-50, 360, 531).** `S` is a part of `S'`. So "at most `s_x`" for `S` and "at least `s_x`" for `S'` mean that all old targets have exactly the similarity `s_x`. Say it. Replacement for l. 49-50:

> There, all old targets have the similarity `s_x` to `x`, and the added target has a similarity of at least `s_x`.

Add to both theorem docstrings: "So the targets of `S` have exactly the similarity `s` (`s x`)."

**N4 (minor, l. 94).** Add to the row "The set of possible targets is infinite": "A target is a record, so two targets can be copies of one image. The paper has no condition for the added target."

Checked and correct:
- Equations (31), (32), the sensitivity 2, "adding or removing a single target sample", the observer of all scores (Table 1). The text adds noise "to each similarity"; the index of the noise is `t`. Both readings are in the file.
- `noisyMax` (junk value only for the empty set, not used), `freshScores`, `sharedScores`, `AddTarget`, `Indist` (direction `Q ≤ e^ε P + δ`), `DP` on a symmetric relation, `printedSigma` (positive for the parameters).
- `e^(-10)/4 = 1.135e-5 > 1e-5`; `poolBound 12800000 100 2 = 0.9506`; `poolBound 12800000 1 10 = 0.9491`.
- `oneScore_dp`: `n` targets, replace one, similarities in `[-1, 1]`. The text says that this is not the adjacency of the paper.
- `shared_delta_lower`, `shared_replace_one`, `shared_cosine`: hypotheses are satisfiable (`shared_cosine` is an instance).

## 4. `NearDuplicateRemoval.lean`: text problems

**R1 (moderate, l. 17-27 and the table).** Section 4 of the paper takes the closed Euclidean unit ball as the space. The examples use `η = 10` and points up to `229`. The file does not mention the difference. The conclusion stays: the rule does not change if
all numbers are divided by the same constant. Add after l. 27:

> The paper takes records in the closed Euclidean unit ball. The rule does not change if all points and `η` are divided by the same number, so the two examples on the line are also examples in `[-1, 1]` (divide by `300`; not in Lean).

Add a row to the table: "| The space is a metric or normed space | the paper takes the Euclidean unit ball. A star set and the point `0` are in the ball of the radius `3 η`, so in the unit ball for `η ≤ 1/3` (not in Lean) |".
Better: add the short lemma `audit_star_in_ball` of `tail_nd.lean`; then delete "(not in Lean)" in the row.

**R2 (moderate, l. 48-49, 89, 704-705).** The hypothesis `hM : ClustersLE S η M` of `card_changed_replace_dedup_le` is not necessary, and the paper does not have it (`S` has one record less and need not be in `L`). Row 89 "as the maximum over `L`" is
then not correct for this theorem. Best repair: use `audit_replace_without_hM` (it compiles on top of the file) and replace "Here `M` also bounds the good clusters of the common part." by "`M` bounds the good clusters of the two data sets only, as in
the paper." If the theorem stays as it is, replace the sentence by:

> Here `M` also bounds the good clusters of the common part. The paper does not have this condition, and it is not necessary (not in Lean).

**R3 (moderate, l. 24-25).** `sup_printed_lt` is for the sup norm. The paper has the Euclidean norm. So for `M = 2` the file has no theorem about the printed value in the space of the paper. The true statement is easy: `audit_euclidean_printed_lt` in `tail_nd.lean`
(`d ≥ 2`, `M ≥ 2`, `0 < η ≤ 1/3`, all points in the Euclidean unit ball, printed value `M`, exactly `2 d (M - 1)` changes). Add it, or write in l. 25: "The paper has the Euclidean norm; for this norm see `euclidean_mem_changeCounts`."

**R4 (minor, l. 80).** Give the place and the other reading. Replacement for the second cell:

> the definition does not say this. It follows from the example in Section 5.1 and from the proof in Appendix C.1 (Cases I and II). If only the centres stay, the printed value of footnote 5 fails for `S = {-20, 20}`, `η = 10` and the new point `0`: 2 changes, printed 1 (not in Lean)

**R5 (minor, l. 1712).** Replace "The divisor of the variance is `n` here." by:

> The divisor of the variance is `n` here. The paper does not give the divisor. With `n - 1` the change is `0.01654` and the printed bound is `0.01258`, so the conclusion is the same (numerical, not in Lean).

**R6 (minor, l. 103).** Section 5.1 of 2403.13041 itself has a star example: a new point within `η` of `n` points, and the sensitivity is `n`. Add:

> Section 5.1 of arXiv 2403.13041 also has a star: all points are within `η` of the new point. There the new cluster is large, and the example agrees with footnote 5.

**R7 (minor, l. 45-47).** For `M = 1` the bound `N max(M - 1, 2)` is `2 N`, but no record changes. Add: "For `M = 1` nothing changes, and the bound is not sharp (not in Lean)."

Checked and correct:
- Version and date (v4, 21 June 2024), Proposition 3, footnote 5, the closed balls, "good" by equality of the two balls, `d_H` on the common part, adjacency (replace one; footnote: add or remove).
- `line_add_one`: 4 against 3; `line_replace_one`: 8 against 6 (own script; each cluster has exactly one good centre, so there is no choice).
- The remark about the printed proof: Appendix C.1 looks only at the points within `η` of the new point. Correct.
- "No processing order": the paper removes in reverse order of the cluster size; good clusters are equal or disjoint (`IsGoodCluster.eq_of_mem`).
- "The paper has no experiment with the removal of duplicates": correct (the experiments are for PCA on synthetic data).
- `IsGreatest` statements: the sets `changeCounts` are not empty, `M ≥ 1`, and `z ∉ S`. The two packing bounds are correct.
- `BoundedAdj` is symmetric. `real_training_gdp_iff` is for equal vectors, as the text says.
- Theorem 17 defines `p` as the sensitivity itself. So Theorem 17 fails only if the printed value of Proposition 3 is used for `p`. The file is correct here ("It is not affected if the parameter is a correct bound"). The verdict table of the referee report
  ("Theorem 17 FALSE as printed") is too strong; do not copy it.

## 5. Text rules and search

No names of research notes, no local paths, no "first", "new result", "novel", "wrong" in the two files. Prior-art lines agree with the referee report.
Search on 25 December 2026 (three web searches, the arXiv abstract pages): no erratum, no comment and no newer version for the two papers; 2603.00811 has only v1 ("Accepted at ICLR26"). No earlier source for the main statements was found.
I confirmed in the HTML of 2309.05610v2 the hub-and-spoke pattern and the sentence about 256 examples. The abstract of 2304.05890 confirms the relation to induced stars. For the value of a noisy maximum with Laplace noise, 1805.10277 and 2008.07485 are the
correct sources (seen in search results only).

## 6. Not checked

OpenReview pages, PMLR and ICLR versions, code of the papers, lists of citing papers. The numbers for 1000 targets are normal approximations. The values of `Φ` in Section 2 (d) are numerical. I did not check the proofs in
`DPLean/Core` or `DPLean/OneDirection`; I read only the definitions that the two files use. I did not test `lake build` (forbidden) or the import in the root file.
