# Referee check of round 12: mixture of experts and loaders (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_moe_check.txt` (E1 to E4). Note under review: `scan12_batch_architecture.md`, Sections 2 to 4.
My scripts: `scratch/night12/opus_s12_moe/`. I did not run or copy a script of the scout.
**Order of reading.** I queried the source papers before I opened the note. The question file already contained the claims, so I was not blind to them. I derived the recursion of E1 before I opened the note.
**How I read the web pages.** Through a fetch tool that answers questions about the HTML text. So "read" below means "the tool extracted it", not a line-by-line reading.

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Closest source | Collision risk |
|---|---|---|---|---|---|
| **E1**, upper bound `C·min(2n+1, (2kT+1)^M)` | **FULLY PROVED** (2.2), for each priority rule in which the key of a request depends only on its own record | see next rows | formula NOT FOUND; effect KNOWN | 2402.05526 (Feb 2024); 2512.03238 (Dec 2025) | medium |
| **E1**, "exact, for at least 3k experts and n large" | **PROVED WITH A CHANGE**. The constant `2kT+1` is right (not `kT+1`). True for `n ≥ a_M + 2(a_{M-1}+1)` with a suitable capacity. "Exact for all n" is **false** for `E = 3k` | attained by finite data | NOT FOUND | – | medium |
| **E1 (new, mine)**: with `κ = T` and `E ≥ 2k(a_{M-1}+1)` experts the value is exact for **every** `n` | **FULLY PROVED** (2.3); 400 cases checked | attained | NOT FOUND | – | medium |
| **E2**, worst case without repair is `2n+1` | **PROVED WITH A CHANGE**: needs raw router Jacobians of size at least `√2(n+1)C`. With Jacobians of norm at most `R` the value is at most `C + √2·R·n/(n+1)` | attained | effect KNOWN | 2402.07334; 2609.05770; 2512.03238 | medium |
| **E2**, repair, `C'(√(n²+1)+√2 n)/(n+1)` | **FULLY PROVED** (3.2) | attained for each n; the limit `(1+√2)C'` is not attained | NOT FOUND | 2402.07334 leaves a per-sample loss to future work | medium |
| **E3**, token budget `(1+⌈L/ℓ⌉)C` | **FULLY PROVED** (4) | attained if `W` is a multiple of `ℓ` and `W ≥ L` | FOLLOWS EASILY | – | medium |
| **E3**, sorted batches `√(4(m-1)+1)/σ` | **FULLY PROVED** for a fixed batch size with a last batch that is not full | attained | FOLLOWS EASILY | – | medium |
| **E4**, cross term and factor `√2` | **FULLY PROVED** (5) | the factor is attained by free gradients; for a softmax head see 5 | FOLLOWS EASILY | 2609.40335v1, Eq. 11 to 13 (30 Sep 2026) | medium |

No printed privacy statement fails in this area. All four claims are about implementations.

## 2. E1: expert capacity

### 2.1 Model and hypotheses
- Neighbours: add/remove of one record. Observer: the clipped sum (plus noise) of one step. Capacity `κ`, `k`, `E`, `T`, `M`, `C` are public and equal in both data sets.
- A record has at most `T` tokens. In each layer a token asks `k` different experts. An expert serves the first `κ` requests in a strict total order.
- **Key hypothesis.** The key of a request depends only on its own record (position, choice rank, router score). Adding a record keeps the relative order of the old ones.
- The requests in layer `m+1`, and the final gradient, depend only on the record and on its own served/dropped bits in layers `1..m`. No other coupling (no BatchNorm, no batch loss).
- `n` = number of old records. Set `a_0 = 0`, `a_{m} = (2kT+1)a_{m-1} + kT`. Then `2a_m + 1 = (2kT+1)^m`.

**What "priority order" is in real code** (main branches, seen 25 December 2026):

| Code | Order | Scope of the capacity |
|---|---|---|
| Hugging Face `modeling_switch_transformers.py`, lines 106 to 109 and 191 | position, `cumsum` over `dim=-2` | **per sequence**. No coupling: sensitivity exactly `C` |
| Google `vmoe/moe.py`, lines 230 to 240, 568 to 585 | all first choices, then all second choices; optional sort by router score | group of tokens; capacity computed from the number of tokens |
| `mesh_tensorflow/transformer/moe.py`, lines 391, 1405, 1617, 1634 | position in the group; first choices before second choices | group of tokens; capacity computed from the group size |

- Hugging Face: issue 48293 (25 Aug 2026) and PR 48421 (merged 21 Sep 2026) restored the count per sequence. This agrees with the note. I did not check the version numbers of the note.
- 2402.05526 describes "position, first choices first". 2410.22884 uses expert-choice routing (each expert takes its top `κ` tokens).
- All these orders satisfy the key hypothesis. For expert-choice routing put `k := E` in the bound: each token is a candidate at each expert.
- **The hypothesis "κ is fixed" is not automatic.** If `κ` is computed from the real batch, one more record changes `κ`. For `κ' = κ + Δ` the same proof gives `a_m ≤ a_{m-1} + (2a_{m-1}+1)kT + EΔ`.
  If the batch is padded to its longest record and `κ` follows the padded size, `EΔ` can be of order `n`. A rule for the user: make `κ` a public constant, or count per record.

### 2.2 Upper bound: complete proof
**Window lemma.** `U`, `X`, `X'` are finite sets of requests at one expert, `U` disjoint from `X` and `X'`. A strict total order is given on `U ∪ X` and on `U ∪ X'`, with the same order on `U`. Expert serves the first `κ`.
Then the number of `u ∈ U` that are served in exactly one of the two cases is at most `|X| + |X'|` (even at most the maximum).
1. Let `r(u)` be the number of elements of `U` before `u`. The map `r` is injective on `U`.
2. `u` is served with `X` iff `r(u) + #{x ∈ X before u} < κ`.
3. Served with `X'` but not with `X`: then `r(u) < κ` and `r(u) + |X| ≥ κ`. So `r(u) ∈ [κ-|X|, κ)`. At most `|X|` such `u`.
4. By symmetry at most `|X'|` in the other direction. This gives the sum. (Both served sets are initial segments of `U`, so only one direction occurs. This gives the maximum.) ∎

**Theorem.** After `m` layers at most `a_m` old records are affected (their bits or requests differ).
1. Induction. Let `A` be the affected old records before layer `m`, `|A| = a`. All other old records send the same requests with the same keys.
2. At expert `e`: `U_e` = requests of old records outside `A`; `X_e` = requests of `A` in `D`; `X'_e` = requests of `A` and of the new record in `D'`.
3. `Σ_e |X_e| ≤ akT` and `Σ_e |X'_e| ≤ (a+1)kT`. The lemma gives at most `(2a+1)kT` changed requests, so at most that many newly affected records.
4. So `a_m ≤ a + (2a+1)kT`. ∎

**Sensitivity.** An unaffected record has the same gradient. An affected one changes the sum by at most `2C`, the new one by at most `C`. So the change is at most `C(2·min(n,a_M)+1) = C·min(2n+1,(2kT+1)^M)`. ∎

**Replace-one** (`n` records in total, one replaced; it counts as affected from the start): `a_0 = 1` without a new record, so at most `min(n,(2kT+1)^M)` records change, and the bound is `2C·min(n,(2kT+1)^M)`. Proof only; I did not test it.

### 2.3 Attainment
**Why the factor is `2kT+1`.** An affected old record leaves `kT` places (a dropped request moves up) and takes `kT` other places (a served request falls out). A new record only takes places.

**Theorem (mine).** Let `κ = T` and `E ≥ 2k(a_{M-1}+1)`. For every `n ≥ 0` there are routers, states and gradients with change exactly `C·min(2n+1,(2kT+1)^M)`.
1. Every record has `T` tokens. Order: new record, then old records `0,1,…,n-1`. Write `B = a_{M-1}`. Take disjoint blocks of `k` experts: `P_j, Q_j` for `j < B`, and `N`, `R`. This is `2k(B+1)` experts.
2. Before layer `m` the affected old records are `0..a-1`, with `a = a_{m-1} ≤ B` (if `a_{m-1} ≥ n` all are affected and we stop).
3. In layer `m`, affected record `j` sends all `T` tokens to `P_j` in `D` and to `Q_j` in `D'`. The new record sends all tokens to `N`.
4. List the critical experts (`P_j`, `Q_j`, `N`; `(2a+1)k` of them), each repeated `T` times. This list has `(2a+1)kT` entries. The `i`-th record after the affected ones sends its first token to entry `i` and to `k-1` experts of `R`. All its other tokens, and all later records, use only `R`.
5. At `P_j`: in `D` the record `j` fills all `T` places, so the later requests are dropped. In `D'` nobody is before them, and there are at most `T`, so they are served. At `Q_j` and `N` the reverse holds.
6. The load of `R` is the same in `D` and `D'`. So exactly the records of the list are newly affected: `min(n, a + (2a+1)kT) = min(n, a_m)`.
7. Gradients: an affected record has the clipped gradient `+Cv` in `D` and `-Cv` in `D'` (`v` a unit vector). The new one has `-Cv`. Unaffected ones have 0. The change is `C(2·min(n,a_M)+1)`. ∎

Script `construct_all_n.py`: 400 cases (`k ≤ 3`, `T ≤ 5`, `M ≤ 4`, every `n` from 0 to `a_M+2`), 0 failures.

**With only 3k experts** (`construct3k.py`): fillers first, `κ = (a_{M-1}+1)T`, `n = a_M + 2(a_{M-1}+1)`. The value is attained in all 14 parameter sets tested, for example `(k,T,M) = (2,2,3), (3,4,2), (8,2,2), (1,128,1)`. For larger `n`, more records that ask only the third block change nothing. This confirms the claim of the note for large `n`.

### 2.4 Exhaustive search, and where the formula of the note is not exact
`exhaust_capacity.py`: all routings, all lengths, all positions of the new record, all capacities; `E ≤ 4`, `k ≤ 2`, `T ≤ 2`, `M ≤ 3`, `n ≤ 6`. The upper bound was never exceeded.
`fullcover.cpp`: exact dynamic program for `k = 1`, `M = 2`, position order, all capacities up to `nT`. Question: can all `n` old records be affected?

| E | T | a_2 | all n records can be affected for | consequence |
|---|---|---|---|---|
| 2 | 1 | 4 | n ≤ 3 | at n = 4 the exact value is `7C`, not `9C` |
| 3 | 1 | 4 | n ≤ 4 | formula exact |
| 2 | 2 | 12 | n ≤ 8 | not exact for n = 9 to 12 |
| **3** | 2 | 12 | n ≤ 11 | **at n = 12 the exact value is at most `23C`, not `25C`** |

- So for `E = 3k` the formula `min(2n+1, …)` is only an upper bound near `n = a_M`. The words "n large" of the note are necessary. For `n = 13` a hill climb reaches 12 (`twolayer.py`).
- The note says that for `T = 128`, `k = 1`, two layers reach `2n+1` for every `n ≤ 33 024`. This is true with my construction (`κ = 128`, 258 experts). It is not proved for few experts, and the analogue `T = 2, E = 3, n = 12` fails.
- **Few experts.** With pure position order a changed record changes the load of the experts by at most `2bT`, `b = min(k, E-k)`. So `a_m ≤ (2bT+1)a_{m-1} + kT`, which is smaller for `E < 2k`. For `E = k` nobody can be rerouted and only `T` records change. The exhaustive search agrees (`E = k = 2`, `T = 1`: 1 record in each layer).
  With the order "first choices first" or with score order this refinement **fails**: `E = 3`, `k = 2`, `T = 1`, `a = 2` gives 7 and 8 new records, against `2bTa+kT = 6`. The bound `(2a+1)kT = 10` holds.
- **Fixed capacity.** Each expert changes at most `κ` requests, so also `a_m ≤ a_{m-1} + Eκ`. The worst case needs a capacity that grows with the cascade.
- Open: the exact value for `k < E < 3k` and `M ≥ 3` with one capacity for all layers.

### 2.5 How strong is the effect in practice?
- **Smallest violation.** One old record, one token, one layer, `κ = 1`: the change is `3C` instead of `C`. The raw gradients need norm `C` and must point in opposite directions when the token is dropped.
- The worst case is far from a typical run. The note reports a movement of `0.99 C` in a small random network. I did not reproduce this number.
- Limit of the model: if all records start with the same token, the first token has the same first-layer route in each record. The state functions are then not arbitrary for that token.

### 2.6 Papers
- **2402.07334v1** (11 Feb 2024). DP-SGD, top-1 router, `google/switch-base-8` in the Hugging Face implementation, balancing loss removed, gates trained. The text states no capacity and no dropping. With a capacity per sequence there is no violation. **Nothing against it.**
- **RAPTOR, 2609.05770v1** (4 Sep 2026). Frozen router, one owner expert per record and layer, add/remove, no balancing loss, public denominator `B/E`. The tool found no word on capacity or dropping. If a batch-level capacity were active, the lemma on parallel composition would need the hypothesis "no capacity". I did not read its code.
- **2512.03238** (v1 Dec 2025; v2 9 Jul 2026). The section on inter-example dependencies (read in v1) names balancing losses, capped routing and BatchNorm. It recommends uncapped routing. It gives no number.
- **2402.05526v1** and **2410.22884v1** (30 Oct 2024): credit for the leak through capacity. The first one says that the effect goes on to later layers. Neither gives a bound on the number of affected records or mentions DP.

**A practitioner's rule.** Count the capacity per record, or do not use a capacity. Then the sensitivity is exactly `C`. To cover the worst case of a batch-level capacity by more noise costs a factor of at least `2kT+1` (for `n ≥ kT` and enough experts).

## 3. E2: load-balancing loss

### 3.1 Without repair
Per-record gradient `g_i + J_i m`, where `m` is the mean load vector of the batch. Then clip. If the new load vector differs from `m`, then `m' ≠ m`. Choose `w` with `w·m = -C`, `w·m' = C`, `J_i = v wᵀ`. Each old record flips, so `2n+1` is attained.
- Size needed: `‖m'-m‖ ≤ √2/(n+1)`, so `‖J_i‖ ≥ √2(n+1)C`. This grows with the batch.
- With `‖J_i‖ ≤ R` each old gradient moves by at most `√2R/(n+1)` (clip is 1-Lipschitz). The total is at most `C + √2 R n/(n+1)`. So moderate Jacobians give a moderate loss. The note does not say this.

### 3.2 The repair: complete proof
Hypotheses: add/remove; `n ≥ 1` old records; load vector `ℓ_i` in the simplex of `ℝ^E`, `E ≥ 2`; `ℓ_i` and `J_i` depend only on record `i`; `‖J_i‖_F ≤ C'` (operator norm is enough); release of `S = (Σ_i J_i)·mean(ℓ)`.
1. `m' - m = (ℓ-m)/(n+1)` and `m' = (nm+ℓ)/(n+1)`, with `ℓ` the new load vector.
2. `S' - S = Σ_old J_i(m'-m) + J_new m'`. So the norm is at most `C'(n‖ℓ-m‖ + ‖nm+ℓ‖)/(n+1)`.
3. For `m, ℓ` in the simplex: `‖ℓ-m‖² ≤ 2 - 2t` with `t = ⟨m,ℓ⟩ ∈ [0,1]`, and `‖nm+ℓ‖² ≤ n²+1+2nt`.
4. `h(t) = n√(2-2t) + √(n²+1+2nt)` is concave. `h'(0) = -n/√2 + n/√(n²+1) ≤ 0` for `n ≥ 1`. So `h(t) ≤ h(0) = √2 n + √(n²+1)`.
5. Attained: `m = e_1` (all old loads), `ℓ = e_2`, `J_i = C' v uᵀ` with `u = (e_2-e_1)/√2`, `J_new = C' v wᵀ` with `w = m'/‖m'‖`. ∎
6. Below `(1+√2)C'`: `√(n²+1) < n+1` and `√2 n < √2(n+1)`.

Step 4 without calculus: `√(2-2t) ≤ √2(1-t/2)` and `√(n²+1+2nt) ≤ √(n²+1) + nt/√(n²+1)`. The coefficient of `t` in the sum is `n(1/√(n²+1) - 1/√2) ≤ 0`.
Script `rest.py`: search and explicit instance agree with the formula for `n = 1, 2, 5, 50, 1000` (2.411802 for `n = 1000`).

Remarks.
- Replace-one with `n` records: `C'(√2(n-1) + n + √((n-1)²+1))/n`, below `(2+√2)C'`. Proof idea: convexity, so the maximum is at vertices. Search agrees for `n = 1, 2, 3, 10, 100` (`e2_repl.py`).
- If each token asks `k` experts with weight `1/k` and `E ≥ 2k`, the add/remove value is smaller by the factor `1/√k`.
- This is an extra release next to the clipped task gradient. With loss weight `λ` the joint sensitivity is at most `C + λ(1+√2)C'`.
- The repair is valid for the balancing loss `Σ_e (load of e)(mean gate of e)`, where the load has no gradient. For another loss check the form first.

## 4. E3: loaders (short check)
**Token budget**, take records in a fixed order until the first overflow of `W`; lengths in `[ℓ,L]`, `W ≥ L`; add/remove.
1. New record of length `s` taken, `r ≥ 1` old ones pushed out. All taken old records had total `≤ W`. The first one that is pushed out does not fit now, so the total up to and including it is `> W-s`. So the last `r-1` have total `< s ≤ L`. This gives `(r-1)ℓ < L`, that is `r ≤ ⌈L/ℓ⌉`.
2. New record not taken: it stops the loader. The old records after it have total length `< s`, so at most `⌈L/ℓ⌉-1` of them. The new one does not count.
3. Attained: `W = jℓ ≥ L`, all old lengths `ℓ`, new length `L` in front. Old records left: `⌊(W-L)/ℓ⌋ = j - ⌈L/ℓ⌉`. ∎

Exhaustive check for `(ℓ,L)` = (1,1), (1,2), (1,3), (2,3), (2,5), (3,7), `W ≤ 15`: maximum `1+⌈L/ℓ⌉`. For a few small `W` it is one less, for example `(3,7)`, `W = 7, 8`. The rule "skip a record that does not fit and continue" gave the same maximum. I did not prove that case.

**Sorted batches.** Fixed batch size, one epoch, each batch released with noise `σC`. The new record enters batch 1. Each of the `m-1` first batches gives one record to the next: change `2C` if neighbours at the borders have opposite gradients. The last batch only gains one: `C`. The product Gaussian gives `√(4(m-1)+1)/σ`. If the last batch is full, a new batch appears and the number of batches is itself visible.

## 5. E4: tied embedding (short check)
- `G_in = Σ_t e_{x_t} δ_tᵀ`, `G_out = Σ_s P_s h_sᵀ`. So `⟨G_in,G_out⟩ = Σ_{t,s} P_s[x_t] ⟨δ_t,h_s⟩`. One line of algebra. Numeric error 0 in my test. Cost `T²d`, no `V×d` matrix.
- `‖G_in+G_out‖² ≤ 2(‖G_in‖²+‖G_out‖²)`, with equality iff `G_in = G_out`. For a softmax head with finite logits all rows of `G_out` are nonzero in general. So equality needs a record that contains the whole vocabulary. Otherwise `√2` is only an upper bound.
- **No printed privacy statement depends on it.** 2609.40335v1 has no theorem on the norm. Its ghost-clipping runs are on untied weights, and its tied runs use normal clipping or the corrected norm (my reading of its tables).
- The paper says that no method is known without materialising the gradients. The formula answers this. pith.science has a machine review. It calls that sentence an unverified negative and does not give the formula.

## 6. Numbers of the note
- Reproduced: `257 C` for one layer with `T = 128`; `33 024`; `2.4118`; the capacity formula for large `n`; the loader values.
- Not checked: `moe_real.py` (63 %, 0.99 C); capacity factors 1.01 to 1.24; the ratio 0.987 to 1.013 of E4; the statements on Opacus, fastDP and TF Privacy.

## 7. Ranking for Lean

| Rank | Target | Importance | Collision | Length |
|---|---|---|---|---|
| 1 | E1: window lemma, recursion, sensitivity bound, and one attained case | medium | medium | upper bound short (about 150 to 250 lines, my estimate); general attainment longer |
| 2 | E2 repair, exact value | medium | medium | short |
| 3 | E3 token budget | low to medium | medium | short |
| 4 | E4 | low | medium | very short; a remark only |

`DPLean/Core/Capacity.lean` is about privacy budgets, not about experts. A search of `DPLean/` found no file on expert routing.

### Target 1: statement and plan
**Definitions.** `Rec` finite type of old records. New record: `none : Option Rec`. A request is (record, token `< T`, expert). For a finite set `S` of requests at one expert with an injective key into a linear order: `served κ S r := #{x ∈ S | key x < key r} < κ`.
**(a) Window lemma.** As in 2.2, with bound `|X| + |X'|`. Keys of `U` agree in both cases. Proof: steps 1 to 4 of 2.2. In step 3 use the injective map `r` into `Finset.Ico (κ-|X|) κ`.
**(b) Layer step.** `|newly affected| ≤ (2a+1)kT`. Sum over experts; each record sends at most `kT` requests.
**(c) Recursion.** `2a_m + 1 ≤ (2kT+1)^m` by induction: `2(a+(2a+1)kT)+1 = (2a+1)(2kT+1)`.
**(d) Sensitivity.** `‖Σ' - Σ‖ ≤ C·min(2n+1,(2kT+1)^M)`.
**(e) Attainment.** Minimum: `M = 1`, `k = 1`, `κ = T`, one expert, `n = T` old records of one token, value `(2T+1)C`. Next: `M = 2`, `k = 1`, `T = 1`, `κ = 1`, `E = 4`, `n = 4`, value `9C`, by `decide`. Full: 2.3.
**(f) Repair.** If the served bits of a record depend only on the record, the sensitivity is `C`.
**Minimum deliverable:** (a) to (d), (f), and the two small cases of (e).
**Lemmas:** `Finset.card_le_card_of_injOn`, `Nat.card_Ico`, `Finset.sum_comm`, `Finset.card_biUnion_le`; in the library `norm_clip_le` and `norm_clip_sub_clip_le_two` (`Core/Sensitivity.lean`).

### Target 2: statement
As in 3.2, hypotheses included. Take `J_i` as continuous linear maps with `‖J_i‖ ≤ C'` (operator norm). Proof: steps 1 to 3, the version of step 4 without calculus, and the instance of step 5. Lemmas: `ContinuousLinearMap.le_opNorm`, `Real.sqrt_le_sqrt`.
Minimum deliverable: the upper bound `(1+√2)C'` and the exact value at `n = 1`, which is `√2 C'`.

## 8. Limits
- No PDF was read. Not read: OpenReview, eprint, Kong and Muñoz Medina (NeurIPS 2023), Ponomareva et al. 2023 (Section 5.5.1), the code of RAPTOR, Megatron and other training frameworks.
- Prior-art search: four web queries on the topic (one of them for Zenodo and Lean). No arXiv API, no citation graph. "NOT FOUND" has this limit.
- Library code was read on public pages, not run.
