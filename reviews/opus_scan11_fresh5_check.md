# Referee check of round 11: fresh5 (Claude Opus 5.6, 24 December 2026)

> Note for this repository: this is the text of the review; in some reports a remark about local working files is shortened. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan11.md`; its claim names differ from the theorem names of the final document `docs/数据处理、误差反馈、模型合并与推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan11_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts (all mine): `scratch/night11/opus_s11_fresh5/` (`r1_enum.py`, `r1_weaker.py`, `r1_numbers.py`, `r1_last.py`, `two_level.py`, `s1.py`, `s1_paper.py`, `m1.py`, outputs in `*.out`).

**Departure from the rules.** I read the scout's note before the source papers, because both were given at the start. The proofs below are my own, but the order (a) of the rules was not kept. The plain text of two arXiv HTML pages was for a short time in temporary files; I deleted both.

**A mistake of mine.** I replaced two small helper scripts in a shared temporary folder without a check for existing files. The files are outside the project and are not used for the results.

## 0. Verdict table

| Claim | Correctness | Prior art | Closest source, date | Collision risk |
|---|---|---|---|---|
| **R1a.** One list: the reversed ranking is the worst neighbour for every f-divergence (equivariant law, decreasing in transposition) | FULLY PROVED (Sec. 1.2). Attained | Mathematics: FOLLOWS EASILY from the composition theorem of Hollander, Proschan, Sethuraman (1977). Privacy statement: NOT FOUND | HPS, Ann. Statist. 5(4), 1977 [not read]; arXiv 2610.37682v3, 18 Dec 2026 | medium to high |
| **R1b.** `N` lists, all may change: exact curve = product of `N` reversal pairs | FULLY PROVED for fixed `(m_k, B_k, η_k)` (Sec. 1.4). Attained | NOT FOUND; the source leaves it open | 2610.37682v3, App. A.3 | medium to high |
| **R1c.** "Mallows" is in the class | TRUE for Kendall, footrule, Spearman. **FALSE for Hamming and Cayley** (Sec. 1.5) | Kendall: classical | | low |
| **S1a.** l2 sensitivity at most `√Δ₀` | FULLY PROVED for the text reading. **FALSE for Algorithm 8 as printed**: there the sensitivity is not bounded (Sec. 2.3) | NOT FOUND. Zenodo 24894216 calls the worst case open | Zenodo 24894216, 6 Dec 2026 | medium to high |
| **S1b.** Ratio of the supremum to `√Δ₀` tends to 1 | FULLY PROVED. I prove more: the supremum is above `√Δ₀ - √2`. Not known if attained | NOT FOUND | same | medium to high |
| **S1c.** `δ(3) ≥ 0.635` for `Δ₀ = 50` | Reproduced (0.6350; full database 0.633). ONLY NUMERIC | Size: NOT FOUND | same | medium |
| **S1, failure of the value 1** | Correct | **KNOWN** | arXiv 2603.22363, 23 Mar 2026; corrigendum JPC 16(1), 30 Apr 2026 | |
| **M1.** `c·coth(c)` is sharp in the limit; a fixed place gives `(c/2)coth(c/2)` | FULLY PROVED for the two values. I did not re-derive the printed upper bound (enumeration: no violation). Limit only, not attained | Fixed place: FOLLOWS EASILY from the b-min-separation theorem of Kalinin and Lampert (2024) | arXiv 2601.22334v2, Theorem 1 | low |

**Corrections to the note.** (1) S1a needs the text reading. (2) "Mallows" needs a distance. (3) The column "l2 distance reached at the cutoff of the paper" is not the largest distance (Sec. 2.4). (4) The comparison `70 → 32.4` is against the printed bound. Known tools already give 40. (5) For `Δ₀ = 2` the example gives exactly 1, so it shows no failure there. It starts at `Δ₀ = 3` (1.146).

## 1. R1: the reversed ranking

### 1.1 Source

arXiv 2610.37682v3 (18 December 2026, NeurIPS 2026) [read: Sec. 4.1, 4.3, 7, App. A, statements of B.1, B.2, Theorem 5.1]. The law is `Q(z|φ) ∝ exp(η Σ_{i∈z} (B + 1/2 - φ(i)))` on subsets of size `B`, `η = ε/max(B, m-B)`. Definition 4.1: neighbours differ by moving one item. Definition A.1: one list, any two rankings. Definition A.3: one user, any two profiles. App. A.3 prints `ε_user ≤ N(m-1)ε` and says "We leave a tight user-level analysis as future work." Prompts and candidate sets are public. No printed statement fails here.

### 1.2 The theorem, with the weakest hypotheses that I found

*Notation.* `σ(i)` is the place of item `i`. `σ∘(i j)` is `σ` with the items `i, j` exchanged. `rev∘σ` is the reversed ranking.

> **Theorem R (one list).** Let `(O, μ)` be a σ-finite measure space (finite set with counting measure is the main case). For each ranking `σ` of `m` items let `p_σ ≥ 0` be a density. Assume that for each pair `i ≠ j` there is a measurable bijection `t = t_ij` of `O` that preserves `μ`, such that almost everywhere:
> (E) `p_{σ∘(i j)} = p_σ ∘ t` for all `σ`;
> (C) `(p_σ - p_σ∘t)·(p_σ' - p_σ'∘t) ≥ 0` for all `σ, σ'` that both place `i` before `j`.
> Let `h(p,q)` be submodular on `[0,∞)²`: `h(p₁,q₁) + h(p₂,q₂) ≤ h(p₁,q₂) + h(p₂,q₁)` if `p₁ ≥ p₂`, `q₁ ≥ q₂`, and let the integrals exist. Then for all `σ, σ'`: `∫ h(p_σ, p_σ') dμ ≤ ∫ h(p_σ, p_{rev∘σ}) dμ`.

*Lemma 1 (each f-divergence is of this form).* Let `f` be convex on `[0,∞)` and `h(p,q) = q f(p/q)`, with `h(p,0) = p·lim f(x)/x` and `h(0,0) = 0`. Then `h` is submodular.
*Proof.* `h` is positively homogeneous and convex, so it is subadditive. Put `x = (p₁,q₂)`, `y = (p₂,q₁)`, `Δ = p₁q₁ - p₂q₂`. If `Δ = 0`, then `p₁ = p₂` or `q₁ = q₂`, and both sides are equal. If `Δ > 0`, put `α = q₁(p₁-p₂)/Δ`, `β = p₁(q₁-q₂)/Δ`. Then `1-α = p₂(q₁-q₂)/Δ` and `1-β = q₂(p₁-p₂)/Δ`, so `α, β ∈ [0,1]`. Also `(p₁,q₁) = αx + βy` and `(p₂,q₂) = (1-α)x + (1-β)y`. So `h(p₁,q₁) ≤ αh(x) + βh(y)` and `h(p₂,q₂) ≤ (1-α)h(x) + (1-β)h(y)`. Add. ∎
For the hockey stick `(p - cq)₊`, `c ≥ 0`, this is elementary: `p₁-cq₁` and `p₂-cq₂` lie between `p₂-cq₁` and `p₁-cq₂` and have the same sum.

*Lemma 2 (one swap).* Let `σ, σ'` both place `i` before `j`, `σ'' = σ'∘(i j)`. Then `∫h(p_σ,p_σ') ≤ ∫h(p_σ,p_σ'')`.
*Proof.* Write `p = p_σ`, `q = p_σ'`. By (E) twice, `q∘t∘t = q`. As `t` preserves `μ`:
`2∫h(p,q) = ∫[h(p,q) + h(p∘t,q∘t)]` and `2∫h(p,q∘t) = ∫[h(p,q∘t) + h(p∘t,q)]`.
By (C), at each point `p ≥ p∘t` and `q ≥ q∘t`, or both inequalities are reversed. In both cases submodularity gives the pointwise inequality. ∎

*Lemma 3 (potential).* Let `Φ(σ') = Σ_i σ(i)σ'(i)`. If `σ, σ'` both place `i` before `j`, then `Φ(σ'∘(i j)) = Φ(σ') - (σ(j)-σ(i))(σ'(j)-σ'(i)) < Φ(σ')`. ∎

*Proof of Theorem R.* `Φ` has natural values. While `σ'` agrees with `σ` on some pair, swap this pair. The integral does not decrease (Lemma 2) and `Φ` decreases (Lemma 3), so this stops. At the end, `σ(i) < σ(j)` implies `σ'(i) > σ'(j)`. So `σ'∘σ⁻¹` is strictly decreasing on `{0,…,m-1}`, that is, `σ' = rev∘σ`. ∎

The scout's argument with "the fewest agreeing pairs" is correct, but it needs a separate proof that the number of agreeing pairs decreases. The potential avoids it.

**What the proof gives in addition.**
- *Order.* Lemma 2 says that no f-divergence from `σ` decreases along the strong Bruhat order from `σ`. Checked for `m = 3, 4, 5`.
- *Both directions.* `c ≥ 0` is any number, so `ε ∈ ℝ`. The relabelling that sends `σ` to `rev∘σ` also sends `rev∘σ` to `σ`. So the reversal pair has the same curve in both directions, and the curve does not depend on `σ`.
- *Item-level neighbours (Definition 4.1).* From the move "item `a` down to place `b`" a chain of swaps of agreeing pairs leads to "top item to the bottom": first extend the move to the bottom, then swap the items `a-1` and `a`, and so on. So the worst downward move is top to bottom, and the worst upward move is the same pair in the other direction. For the subset release this pair has only two values of the loss, `η(m-B)` and `-ηB`. For `m = 2B` it is exactly randomized response with `ε`. So at item level the known optimal composition of `ε`-DP is already exact for `m = 2B`, and there is no gain.

### 1.3 Which hypotheses are needed

- **No group action on `O` is needed.** One bijection for each pair of items is enough. (E) for transpositions gives equivariance of the family of laws.
- **(C) is the exact condition for one orbit.** If `p₁ > p₂` and `q₁ < q₂` on an orbit, take `c` between `p₂/q₂` and `p₁/q₁`. Then the swap strictly decreases the hockey stick on this orbit. So (C) cannot be weakened orbit by orbit. It is equivalent to the scout's (ii).
- **Swaps of neighbouring items only are not enough.** Smallest example, `m = 3`: put the best item at a uniform place and keep the order of the others. This law is equivariant. For `σ = 123` the outputs are `123, 213, 231`. Total variation: to the reversal `321` it is 1/3, to `132` it is 1. This law satisfies (C) for items at neighbouring places of the *output*. If (C) is asked only for items that are neighbours in the secret ranking, `m = 3` has no counterexample in 1500 random laws, but `m = 4` has (uniform law on 10 rankings: 0.8 against 0.6).
- **Equivariance is needed.** With a public prior, `Q(z|φ) ∝ exp(b(z) + ηU(φ,z))`, another ranking can be worse (excess 0.41 for `m = 3`, `B = 1`). So the theorem does not cover a release that also uses public scores of the answers.
- **Decreasing in transposition is sufficient, not necessary.** A second sufficient condition: (E) and "`p_σ` and `p_{rev∘σ}` are oppositely ordered on `O`". Then the reversal is the worst among all rearrangements (classical rearrangement argument). It holds for the linear subset release and for Mallows with Kendall or Spearman distance, because there `p_{rev∘σ} = const/p_σ`. Mallows with the Ulam distance violates (C) for `m = 4`, but the reversal is still the worst for `m = 3,…,6` (enumeration only).
- **Ties in the secret.** Let the secret be a rating vector `x ∈ ℝ^m`, and let neighbours have the same multiset of ratings. The same proof works with `Φ(y) = Σ x_i y_i`. The worst neighbour is the oppositely sorted vector. Two vectors with *different* multisets are not covered.
- **Reflection groups.** The proof uses only `⟨x, s_α y⟩ = ⟨x,y⟩ - 2⟨α,x⟩⟨α,y⟩/|α|²`. So it holds for each finite reflection group; signs `{±1}^d` (all labels flipped) and signed rankings are examples.

### 1.4 `N` lists

> **Theorem R_N.** Let list `k` have `m_k` items and a law that satisfies (E), (C). Fix the laws in advance and release the lists independently. Then for all profiles and each `c ≥ 0`, `H_c(⊗P_k ‖ ⊗Q_k) ≤ H_c(⊗P_k ‖ ⊗P_k^rev)`. Equality holds for the profile with all lists reversed.

*Proof.* Show for all `A, C ≥ 0`, by induction on `N`, that `Σ_o (A∏P_k(o_k) - C∏Q_k(o_k))₊` does not decrease when all `Q_k` become `P_k^rev`. For each value `o₁` of the first output use the induction hypothesis with `A' = A·P₁(o₁)`, `C' = C·Q₁(o₁)`. Exchange the sums. For fixed other outputs, `(p,q) ↦ (A''p - C''q)₊` is submodular. Use Theorem R for list 1. ∎

*Adaptive lists.* If the prompts depend on earlier outputs but `(m_k, B_k, η_k)` are fixed, each step is dominated by the same reversal pair, so the product still dominates (`dominates_adaptiveRun` in `DPLean/OneDirection/Dominate.lean`). If `(m_k, B_k, η_k)` depend on earlier outputs, this proof does not apply. I do not claim a result there. `N` must be public.

**Closed form for the paper's mechanism.** Let `q = e^{-η}` and `K = N·B(m-B)`. Let `Σ_j a_j q^j` be the `N`-th power of the Gaussian binomial `[m choose B]_q`. Then
`δ_N(ε) = Σ_{j=0}^{K} a_j (q^j - e^ε q^{K-j})₊ / [m choose B]_q^N`.
Reason: the loss is `η(B(m-B) - 2r)`, where `r + B(B+1)/2` is the rank sum of the released items. For Mallows with Kendall distance replace the binomial by `[m]_q!` and `B(m-B)` by `m(m-1)/2`. The largest loss is `ηN·B(m-B) = N·min(B,m-B)·ε`.

### 1.5 Tests

`r1_enum.py` compares all `m!` neighbours with the reversal, at all break points of the hockey stick in `c`, so the test is exact up to rounding. `m = 3, 4, 5`:

| Law | (C) holds | Largest excess over the reversal |
|---|---|---|
| Mallows: Kendall, footrule, Spearman | yes | ≤ 5·10⁻¹⁶ |
| Plackett–Luce, ordered top-`B`, all `B`, random weights | yes | ≤ 5·10⁻¹⁶ |
| Subset release: linear, random decreasing weights, two-level | yes | ≤ 5·10⁻¹⁶ |
| Mallows: **Hamming** | no | **up to 0.66** |
| Mallows: **Cayley** | no | **up to 0.44** |
| Mallows: Ulam | no for `m ≥ 4` | ≤ 5·10⁻¹⁶ (also `m = 6`) |

Also tested: a product of two lists (all 36 neighbours), three rating vectors with ties, item-level moves. No violation.

*Proof of (C) for the class.* Let `i` be before `j` in `φ`. **Subset release:** if `i ∈ z`, `j ∉ z`, the ratio `Q(z)/Q(tz)` is `exp(w(φ(i)) - w(φ(j))) ≥ 1`; the normalizer does not depend on `φ`. **Plackett–Luce:** exchange `i` (weight `a`) and `j` (weight `b ≤ a`). The numerator is the same, and each denominator between the two places changes from `R+b` to `R+a`. **Mallows with `Σψ(|o(i)-φ(i)|)`, `ψ` convex and increasing:** two-term rearrangement. **Noisy scores with log-concave noise (Laplace, Gaussian):** the density ratio is at least 1 because log-concave means TP2; the ranking of the noisy scores inherits (C).

### 1.6 Numbers

`m = 8`, `B = 4`, item-level `ε = 1`, `δ = 10⁻⁵`, by the closed form:

| `N` | printed `N(m-1)ε` | pure value | optimal composition of the pure value (known tools) | exact |
|---|---|---|---|---|
| 1 | 7 | 4 | 4.000 | 4.000 |
| 10 | 70 | 40 | 40.000 | 32.435 |
| 100 | 700 | 400 | 400.000 | 206.914 |

The note's 4.00, 32.4 and 206.9 are correct. For small budgets the gain against known tools is larger:

| item `ε` | `N` | printed | known tools | exact |
|---|---|---|---|---|
| 0.05 | 10 | 3.5 | 2.00 | 1.00 |
| 0.05 | 100 | 35 | 9.75 | 3.69 |
| 0.1 | 100 | 70 | 23.2 | 8.34 |
| 0.2 | 100 | 140 | 59.0 | 19.9 |

Utilities for user budget 3, `N = 5`: 2.049, 2.114 and 2.176 are reproduced. The last one belongs to the law with two levels on "overlap at least 3". The law `exp(h·overlap)` gives 2.124. The note should say which one it means. `m = 8`, `B = 4` is the setting of Figure 2 of the paper; I did not find the list sizes of its training experiments.

### 1.7 Prior art

- **Classical core.** HPS (1977) define functions decreasing in transposition and prove that compositions keep the property. [Abstract and secondary sources only; Project Euclid gave an empty page.] R1a follows in three steps. (1) `Σ(p-cq)₊ = Σp - Σmin(p,cq)`. (2) `min(p,cq) = ∫₀^∞ 1{p>s}1{cq>s} ds`, and both indicators are decreasing in transposition. (3) By the composition theorem `Σ_o min(p_φ, c p_φ')` is decreasing in transposition in `(φ,φ')`, so it is smallest for opposite orders. A README text must credit this.
- Krieger and Rosenbaum (Combin. Probab. Comput. 3(3), 1994) [abstract] compare expectations of arrangement increasing functions. They report that a similar comparison fails in another partial order. This fits Sec. 1.3.
- Privacy literature: arXiv 2301.00841 (Mallows, one item moves) [abstract]; Hay, Elagina, Miklau 2017 and arXiv 2112.14652 [search results]: reversal as largest Kendall distance, pure DP. arXiv listing queries: "Mallows" with "differential privacy" gives 1 paper, "Plackett-Luce" with "privacy" 1, "dominating pair" with "privacy" 3, "ranking" with "hockey-stick" 2. None has R1.
- Verdict: the privacy statement and the closed form are **NOT FOUND**. Do not claim a new inequality.

**Rule for a practitioner.** If one annotator gives `N` ranked lists, compute the budget from the reversal pair with the closed form. Do not use `N(m-1)ε`. The rule does not hold for Hamming or Cayley noise or with public prior scores.

## 2. S1: size of the sensitivity of the l1-descent policy

### 2.1 Sources and credit

- arXiv 2002.09745v2 [read: Sec. 1, 3, 4.2, 5, 6.2 in part]. Neighbours: one user more or less, order given by a hash. Proposition 5.1 claims l2 contraction.
- The failure of Proposition 5.1 is **known**: arXiv 2603.22363, App. A (value 1.032, 3 items, 8 users) [read], and the corrigendum. It also names, without a value, the repair by the true sensitivity (App. B) [read].
- Corrigendum, JPC 16(1), 30 April 2026 [landing page read; its text exists only as PDF, **not read**]. The abstract says that Proposition 5.1 and Algorithm 8 are affected. It gives no value and no upper bound. A search excerpt says that no correction was found. **A person must read the PDF before publication.**
- Zenodo 24894216 [HTML report read]: "the true worst-case sensitivity is open."

### 2.2 Text reading: theorem and proof

*Step.* `H ≤ Γ`, user set `W`, gaps `g_u = Γ - H_u`. If `Σ_W g_u² ≤ 1`, all items of `W` go to `Γ`. If not, `λ > 0` is the number with `Σ_W min(g_u,λ)² = 1`, and `H_u` increases by `min(g_u,λ)`.

> **Theorem S.** For each `Δ₀ ≥ 1`, each `Γ > 0`, each order and each pair of neighbours: `‖H₁-H₂‖₂ ≤ ‖H₁-H₂‖₁ ≤ √Δ₀`, and `‖H₁-H₂‖₂² ≤ Γ√Δ₀`. For each `Δ₀ ≥ 2` and `Γ = Δ₀ + 1/√2` there are neighbours with `‖H₁-H₂‖₂ ≥ √Δ₀ - √2(1 - 1/Δ₀) > √Δ₀ - √2`.

*Upper bound.* Let `H₁ ≥ H₂`, so `0 ≤ g₁ ≤ g₂`. Let `a, b` be the two changes.
- *Both fill.* The difference on `W` becomes 0.
- *Run 2 does not fill.* Then `Σb² = 1` and `Σa² ≤ 1`. Write `a = min(g₁,λ₁)` with `λ₁ = ∞` if run 1 fills. Then `λ₁ ≥ λ₂`, because `g₁ ≤ g₂`. The new difference is `(g₂-λ₂)₊ - (g₁-λ₁)₊ ≥ 0`, so the order is kept. For each `u`: `a_u² - b_u² ≥ 2λ₂(a_u - b_u)`, that is `(a_u-b_u)(a_u+b_u-2λ₂) ≥ 0`. If `a_u > b_u`, then `b_u = λ₂` (otherwise `b_u = g₂,u ≥ g₁,u ≥ a_u`), and both factors are positive. If `a_u < b_u ≤ λ₂`, both factors are negative. Sum: `0 ≥ Σa²-Σb² ≥ 2λ₂(Σa-Σb)`, so `Σa ≤ Σb`, and the l1 distance does not increase.
- *Run 1 does not fill but run 2 fills* is impossible, because `g₁ ≤ g₂`.

The extra user changes at most `Δ₀` items with l2 norm at most 1, so the l1 distance starts at most at `√Δ₀` (Cauchy–Schwarz). Last, `‖d‖₂² ≤ ‖d‖_∞‖d‖₁` and `‖d‖_∞ ≤ Γ`. ∎

*Lower bound.* Put `d = 1/√Δ₀`. Users in this order: for each `j = 1,…,Δ₀-1`, `Δ₀` users with the set `{j}`; the extra user `{0,…,Δ₀-1}`; users `{0,j}` for `j = 1,…,Δ₀-1`.
1. Before the extra user, `H[j] = Δ₀`, gap `1/√2`. (Each single user raises by 1, since the gap before is at least `1 + 1/√2`.)
2. The extra user has `λ = d`, since `1/√2 ≥ d`.
3. Run 2, user `{0,j}`: `λ = 1/√2`. Item `j` reaches `Γ`, item 0 rises by `1/√2`.
4. Run 1, user `{0,j}`: the gap of `j` is `1/√2 - d`, `λ₁ = √(1-(1/√2-d)²) ∈ [1/√2, 1]`. Item `j` reaches `Γ`, item 0 rises by `λ₁`. Item 0 has room: its gap is at least `Γ - d - (Δ₀-2) ≥ 2`.
5. At the end only item 0 differs, by `d + (Δ₀-1)(λ₁ - 1/√2)`.
6. `λ₁ ≥ 1/√2 + d - √2d²`, because `1-(1/√2-d)² - (1/√2+d-√2d²)² = 2d³(√2-d) ≥ 0`.
7. So the difference is at least `d + (Δ₀-1)(d-√2d²) = √Δ₀ - √2(1-1/Δ₀)`. ∎

So the supremum over databases and cutoffs is in `(√Δ₀ - √2, √Δ₀]`. This replaces "ratio tends to 1". I do not know if `√Δ₀` is attained for `Δ₀ ≥ 2`.

### 2.3 Printed Algorithm 8: the bound is false

As printed, the first branch (`‖G‖₂ ≤ 1`) leaves `H` **unchanged**. Algorithm 4 has the same line. The text, Algorithm 6 and the formula in the proof of Proposition 5.1 say that the items go to `Γ`, so this is probably a misprint. But S1a fails for it. One run can stop while the other rises, the order `H₁ ≥ H₂` is lost, and each differing item can start a new block of differing items.

Example (`s1.py`): `Δ₀ = 4`, `Γ = 5.55`. All fresh items get the gap 0.55 from five single users. Three gaps have `3·0.55² = 0.9075 ≤ 1` (stop). Four have `1.21 > 1` (rise by 0.5). A user with one differing item and three fresh items makes three new items that differ by 0.5. After depth 0, 1, …, 5 the l2 distance is 0.86, 1.28, 2.16, 3.69, 6.38, 11.03. The pattern repeats: a new item has the gap 0.05 in one run and 0.55 in the other, `0.05² + 0.9075 ≤ 1 < 1.21`, so it again makes three new items that differ by 0.5. Depth `t` has `2·3^t` such items. **So for the printed pseudocode the sensitivity is infinite.** With the text reading the same database gives 0.922.

The scout's sentence "the database is the same under both readings" is correct for the example of (b) and for the attack on the paper's parameters (I get equal values). It is not correct for part (a). A Lean statement must define the step by the text reading and say so.

### 2.4 Parameters of the paper

`ε = 3`, `δ = e⁻¹⁰`, `α = 5`: `σ = 1.3328`. For `Δ₀ = 50`: `ρ = 6.686`, `Γ = 13.350`.

| `Δ₀` | largest l2 that I reach at this cutoff | the note | best `δ(3)` from one item | the note |
|---|---|---|---|---|
| 10 | 2.236 | 2.24 | 0.0848 | 0.085 |
| 50 | **4.684** | 4.27 | 0.6350 | 0.635 |
| 100 | **5.959** | 5.53 | 0.8604 | 0.860 |
| 300 | **8.418** | 7.60 | 0.9825 | 0.982 |

- The event for `Δ₀ = 50` is "item 0 is not released", probability 0.747 without the extra user and 0.0056 with this user. Second method: `Φ(-ε/μ+μ/2) - e^εΦ(-ε/μ-μ/2)` with `μ = 4.27/σ` also gives 0.635.
- Full database from an empty histogram, `Δ₀ = 50`, 628 users: distance 4.264, `δ(3) ≥ 0.633`, for both readings.
- The note's distances belong to the database that is best for `δ`, not to the largest distance.
- These are worst cases over data and order. I made no statement for a random order, and I did not test the public code.

### 2.5 Meaning

Plain counts with at most `Δ₀` items for each user have l2 sensitivity `√Δ₀` and add 1 to each item. The l1-descent policy adds at most 1 to each item. So it gives no item more weight than plain counts. Its honest noise is at least `1 - √(2/Δ₀)` times the noise of plain counts, if one value must hold for all cutoffs (at most 20 % less for `Δ₀ = 50`). Only the spill-over term of the threshold is better, by at most 1. **Rule: use l2-descent (Algorithm 7) or the weighted Gaussian; do not repair l1-descent by more noise.**

The note did not know which policy arXiv 2603.14016v1 uses as "Policy Gaussian". It sets `α = 3`, which is the value of the 2020 paper for l2-descent. So it is probably the unaffected policy (my inference).

Prior art for the size: arXiv listing ("set union" with "differentially private": 7 papers, titles read), two web searches, Zenodo report. **NOT FOUND.**

## 3. M1: noisy momentum (short)

Source: arXiv 2612.22609v1, Theorem 4 and Corollary 1 [read]. One record is replaced; the batch sequence is fixed and does not depend on the data; each record is used once in each epoch; all noisy momenta are visible. `β = e^{-c/J}`.

For a record at the steps `S`, constant noise `s` and `T = EJ`: `μ²s²/Δ² = (1-β)/(1+β) · Σ_{u,v∈S} (β^{|u-v|} - β^{2T-u-v})`, and `(1-β)/(1+β) = tanh(c/2J) ≤ c/(2J)`. (Direct recursion agrees to 2·10⁻¹⁵.)
- *Fixed place in each epoch:* `|u-v|` is a multiple of `J`, so `Σ_{u,v} ≤ E·coth(c/2)` and `μ² ≤ (Δ²E/(Js²))·(c/2)coth(c/2)` for all `J, E`.
- *Last batch, then first batch, alternating:* for `J, E → ∞` the double sum divided by `E` tends to `2coth(c)`. This gives `c·coth(c)`, so the printed bound is sharp in the limit.
- The quotient is `coth(c/2)/(2coth(c))`: 0.943, 0.633, 0.507 for `c = 0.5, 2, 5`. It goes from 1 (small `c`) to 1/2 (large `c`).
- For `J = E = 200`, `c = 2`: alternating 0.9946 of the bound, fixed place 0.632. The note's numbers are correct.
- Enumeration of all placements for 7 shapes and 5 values of `c`: no violation (largest ratio 0.76).

Prior art: the released momentum is a matrix mechanism with a decreasing Toeplitz matrix. The known theorem for a minimum separation `b` (Kalinin and Lampert 2024, restated in arXiv 2601.22334v2, Theorem 1 [statement read]) says that equal spacing `b` is the worst case. With `b = J` this gives the fixed-place value. **Rule: use the same data-independent batch order in each epoch.** Importance low.

## 4. Targets for Lean, ranked

1. **R1 (Theorems R and R_N).** Short proof, exact, attained, one rule for annotator-level budgets. Credit HPS 1977. About 200 to 300 lines.
2. **S1 (Theorem S).** High importance for the release of vocabularies from patient notes; the failure must be credited. About 350 lines. First a person reads the corrigendum PDF.
3. **M1, fixed place only.** About 100 lines. Optional.

### 4.1 R1 in Lean

```lean
variable {m : ℕ} {O : Type*} [Fintype O]

/-- One swap map of the outputs for each pair of items; no group action on `O` is assumed. -/
structure SwapCoherent (M : Equiv.Perm (Fin m) → O → ℝ) (t : Fin m → Fin m → Equiv.Perm O) : Prop where
  equi : ∀ i j σ o, M (σ * Equiv.swap i j) o = M σ (t i j o)
  coh  : ∀ i j σ σ' o, σ i < σ j → σ' i < σ' j →
    0 ≤ (M σ o - M σ (t i j o)) * (M σ' o - M σ' (t i j o))

def Submod (h : ℝ → ℝ → ℝ) : Prop :=
  ∀ p₁ p₂ q₁ q₂, p₂ ≤ p₁ → q₂ ≤ q₁ → h p₁ q₁ + h p₂ q₂ ≤ h p₁ q₂ + h p₂ q₁

theorem sum_le_reversal (hM : SwapCoherent M t) (hh : Submod h) (σ σ') :
    ∑ o, h (M σ o) (M σ' o) ≤ ∑ o, h (M σ o) (M (Fin.revPerm * σ) o)

theorem isGreatest_hockey (hM : SwapCoherent M t) (hc : 0 ≤ c) (σ) :
    IsGreatest (Set.range fun σ' => ∑ o, max (M σ o - c * M σ' o) 0)
      (∑ o, max (M σ o - c * M (Fin.revPerm * σ) o) 0)
```

Steps:
1. `Submod fun p q => max (A*p - C*q) 0` for `0 ≤ A`, `0 ≤ C`: `max` cases, `mul_le_mul_of_nonneg_left`, `linarith`.
2. `M σ (t i j (t i j o)) = M σ o`: `equi` twice and `swap * swap = 1`.
3. Lemma 2: write each side as half of a sum over `o` and `t i j o` (`Equiv.sum_comp`), then `Finset.sum_le_sum`. `mul_nonneg_iff` splits `coh` into two cases; use `hh` in each.
4. Lemma 3 by the same doubling: `2(Φ σ' - Φ (σ' * swap i j)) = ∑ k, (σ k - σ (swap i j k)) * (σ' k - σ' (swap i j k))`. All terms are ≥ 0 and the term `k = i` is > 0 (`Finset.sum_pos'`).
5. Strong induction on `Φ`. In the last case `σ' * σ⁻¹` is `StrictAnti` on `Fin m`; compose with `Fin.rev` and use that a strictly monotone bijection of `Fin m` is the identity.
6. `N` lists: `O = ∀ k : Fin N, O k`, induction with `Fin.consEquiv` and the constants `A, C` of Sec. 1.4. Adaptive lists: `dominates_adaptiveRun` in `DPLean/OneDirection/Dominate.lean`.
7. Instance: `O = {z : Finset (Fin m) // z.card = B}`, weight `∏ i ∈ z, w (σ i)` with `w > 0` antitone. The normalizer does not depend on `σ` (`z ↦ z.map σ`). Concrete corollary for `w r = q^r`: the largest ratio `M σ z / M (rev * σ) z` is `q^(-(B*(m-B)))`, attained at the true top-`B` set.
8. Negative example with `decide`-size sums: the three-item law of Sec. 1.3 (1/3 against 1).

### 4.2 S1 in Lean

```lean
/-- Text reading: fill if the gaps fit in the budget; otherwise raise by `min gap lam`. -/
inductive Descent (Γ : ℝ) (W : Finset U) (H H' : U → ℝ) : Prop
  | fill (h : ∑ u ∈ W, (Γ - H u)^2 ≤ 1) (e : ∀ u, H' u = if u ∈ W then Γ else H u)
  | raise (lam : ℝ) (hl : 0 < lam) (hn : 1 < ∑ u ∈ W, (Γ - H u)^2)
      (h : ∑ u ∈ W, (min (Γ - H u) lam)^2 = 1)
      (e : ∀ u, H' u = if u ∈ W then H u + min (Γ - H u) lam else H u)

theorem descent_l1 (h₁ : Descent Γ W H₁ H₁') (h₂ : Descent Γ W H₂ H₂')
    (hle : ∀ u, H₂ u ≤ H₁ u) (hΓ : ∀ u, H₁ u ≤ Γ) :
    (∀ u, H₂' u ≤ H₁' u) ∧ (∀ u, H₁' u ≤ Γ) ∧ ∑ u, (H₁' u - H₂' u) ≤ ∑ u, (H₁ u - H₂ u)
```

Then: (i) for a list of users with one extra user, `∑ u, |H₁ u - H₂ u| ≤ √Δ₀` (`Finset.inner_mul_le_norm_mul_norm` or `sq_sum_le_card_mul_sum_sq`); (ii) for `U = Fin Δ₀`, `Γ = Δ₀ + 1/√2`, the run of Sec. 2.2 gives `√Δ₀ - √2 < H₁ 0 - H₂ 0`. For (ii) prove the state after `k` users of the last group: run 1 has `H 0 = d + kλ₁`, run 2 has `H 0 = k/√2`, items `1..k` are at `Γ`. The key step of (i) is `nlinarith` on `(a-b)*(a+b-2*lam) ≥ 0`.

### 4.3 M1 in Lean

For `0 < c`, `0 < J`, `β = exp(-c/J)`, place `p < J`, `x 0 = 0`, `x (t+1) = β x t + (1-β) 1{t % J = p}`: `∑ t < E*J, x (t+1)^2 ≤ (E/J) * (c/2) * (cosh (c/2) / sinh (c/2))`. Steps: `x` as a sum over earlier uses, exchange of sums, geometric series, `tanh y ≤ y`.

## 5. Not read, not checked

- PDF only, not opened: corrigendum JPC 1053; proceedings versions of 2002.09745 and 2610.37682.
- Not reachable or not tried because of access rules: Project Euclid (HPS 1977: empty page), OpenReview, ePrint. pith.science answered without content for 2610.37682 and 2612.22609.
- Known only from abstracts or search results: HPS 1977, Marshall–Olkin–Arnold, Krieger–Rosenbaum 1994, Critchlow–Fligner–Verducci 1991, Hay et al. 2017, arXiv 2301.00841, 2112.14652.
- Not checked: citation lists of the sources; the public code of the 2020 paper; the utilities of the note other than budget 3, `N = 5`; Sections 4 to 8 of the note; the printed proof of Corollary 1 of 2612.22609.
- S1c is numeric. The Ulam statement is enumeration for `m ≤ 6`.

## 6. Summary

| Claim | Correctness | Prior art | Collision |
|---|---|---|---|
| R1, one list | fully proved, attained | follows easily from Hollander–Proschan–Sethuraman 1977; privacy statement not found | medium to high |
| R1, `N` lists | fully proved for laws fixed in advance, attained | not found; left open in 2610.37682v3 | medium to high |
| S1, size | fully proved for the text reading; false for the printed pseudocode | size not found; failure known | medium to high |
| S1, `δ(3) ≥ 0.635` | reproduced, numeric | not found | medium |
| M1 | two values proved; printed upper bound only enumerated | fixed place follows easily from Kalinin–Lampert 2024 | low |

**R1.** The proof needs one bijection of the outputs for each pair of items and a sign condition on each orbit. No group action on the outputs is needed. Each swap of an agreeing pair increases every f-divergence, and `Σσ(i)σ'(i)` decreases. "Mallows" must mean Kendall, footrule or Spearman: for Hamming and Cayley another ranking is worse (by up to 0.66). Public prior scores also break the claim. New closed form with Gaussian binomials. The numbers 4.00, 32.4 and 206.9 are correct, but known tools already give 40 in place of 70 for 10 lists.

**S1.** Better statement: the supremum is in `(√Δ₀ - √2, √Δ₀]`. As printed, Algorithm 8 leaves the histogram unchanged when all gaps fit, and then the sensitivity is infinite. So the Lean definition must use the text reading. The note's l2 distances at the paper's cutoff are not the largest ones (I reach 4.68, not 4.27, for `Δ₀ = 50`).

**M1.** Correct, low importance.

**Best targets:** R1 first (200 to 300 lines), then S1 (about 350 lines). M1 is optional.

**Not read:** the PDF of the corrigendum (a person must read it before S1 is published), Hollander–Proschan–Sethuraman 1977 itself, OpenReview, ePrint, citation lists.
