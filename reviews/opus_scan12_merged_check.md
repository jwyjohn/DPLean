# Referee check of round 12: merged local models, convex case (Claude Opus 5.6, 25 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that also wrote the proofs. It is not a review by a different model. The scouting notes and question files that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan12.md`; its claim names differ from the theorem names of the final document `docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan12_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper or reads the code of a public program, the comparison is the reviewer's reading; a person should compare it with the source before any outside use. This repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Question file: `reviews/prompt_scan12_merged_check.txt` (M0 to M5). Note under review: `research_notes/DP LLM 训练近期顶会论文调研/scan12_own_open.md`, Section 1.
My scripts: `scratch/night12/opus_s12_merged/`. I did not run or open a script of the scout.
**Order of reading.** Library file, then the source papers, then my own derivation of M0 to M3 and of the counterexample (Section 3), then the note.
The papers were read through a fetch tool that gives extracts, not the full text. Formulas quoted below come from these extracts. Section 9 lists what was not read.

## 1. Verdict table

| Claim | Correctness | Attained? | Prior art | Closest source | Collision risk |
|---|---|---|---|---|---|
| **M0** hidden chain | **FULLY PROVED** (Section 2) | Sharp for scalar `c, v, L` (duality, checked numerically) | **PARTLY KNOWN**, close to FOLLOWS EASILY | 1808.06651 Thm 22 (Aug 2018; Rényi form, noise differs by step); 2403.00278 Lemma 3.2, Thm C.3 (Mar 2024; GDP form, one `σ`) | medium |
| **M1**, statement with the hypothesis "the step maps are nonexpansive" | **FULLY PROVED** | `N = 1` or `T = 1`: yes. Otherwise least upper bound (non-attainment: library argument, not re-proved) | **FOLLOWS EASILY** | the same two | medium |
| **M1, the reading "convex losses, stable steps"** (ranked table and "What a practitioner does") | **FALSE for `d ≥ 2`** with per-record clipping (Section 3). True for `d = 1` and for scalar-link losses, if the total smoothness times the step is at most 2 | – | counterexample NOT FOUND; related fact KNOWN (2006.06783, Thm 5.3) | 2006.06783 (2020); 2407.05237 (2024) | low to medium |
| **M1c (new, mine)**: convex `β`-smooth losses: the clipped step is `2/√(4-β)`-Lipschitz, sharp. So the exact value is M4 with this `L` | **FULLY PROVED** for the upper bound; lower bound proved on paper, for fields that may depend on the step | least upper bound | NOT FOUND | 2407.05237, Prop. 2.1 (constant `√2·L_λ`) | low to medium |
| **M2** different hospitals | **FULLY PROVED** (needs `s_i > 0`, `ω_i > 0`) | least upper bound | FOLLOWS EASILY from M0 | as M1 | low |
| **M3** one patient, `h` hospitals | **FULLY PROVED** (needs `h ≤ N`) | least upper bound | FOLLOWS EASILY from M0 | as M1 | low |
| **M4** `L`-Lipschitz steps | **FULLY PROVED**, also the choice of `m` | least upper bound | `N = 1`, `L < 1` KNOWN (2403.00278 Thm 4.2); rest NOT FOUND, FOLLOWS EASILY by Cauchy–Schwarz | 2403.00278, Lemma C.6 | low |
| **M5(i)** Poisson, nonexpansive | **FULLY PROVED** as an upper bound. **Often worse than M5(ii)**, also for `N = 1` | exact for `T = 1` | NOT FOUND | library `adaptive_budget_mixture_le` | low |
| **M5(ii)** Poisson, no assumption | Upper bound **FULLY PROVED**. "Least bound for `d ≥ 2`" **not proved** (sketch only) | open | FOLLOWS EASILY | library `Allocation/Adaptive.lean` | medium |

**The main message.** The theorem M1 is right. Its headline is not. Convex losses, small steps and per-record clipping do **not** give a nonexpansive step in dimension 2 or more.
Real clipped data then exceed `T/(σ√(T+N-1))`. The repair is one short lemma (Section 4) and M4.

**Answer to the open problem of the library** ("exact worst case for convex losses with stable steps"): it depends on the word "stable".

| Class for the records of hospital `i₀` (step 1, clip 1, `d ≥ 2`) | Least valid `σ²μ²` |
|---|---|
| the clipped step is nonexpansive | `T²/(T+N-1)` |
| convex losses, total smoothness `Σ_g β_g ≤ β ≤ 2` | M4 with `L = 2/√(4-β)` |
| convex losses, total clipped gradient 1-Lipschitz (literally `convexData_lipschitz`) | M4 with `L = 2`; for `N = 2` this **is** the general value `(T-1)+1/N` |
| convex losses, no smoothness limit | the general value `(T-1)+1/N` |

Rows 2 to 4 permit fields that depend on the step, as the library does. For `d = 1` rows 1 and 2 have the same value.

## 2. M0 and M1: the proof

### 2.1 Check of each step of M0

Setting: `v_t > 0`, maps measurable, `X_0 = X'_0`, `‖φ'_t(x) - φ_t(x)‖ ≤ c_t` for all `x`, `φ_t` is `L_t`-Lipschitz, `a_t ≥ 0`, `D_{t+1} = L_t D_t + c_t - a_t ≥ 0`, `D_0 = D_T = 0`.

1. *Path.* `X̃_{t+1} = φ_t(X̃_t) + clip_{a_t}(d_t) + ζ_t` with `d_t = φ'_t(X'_t) - φ_t(X̃_t)`, driven by the noise of `X'`. Correct.
2. *Distance.* `Δ_{t+1} = X'_{t+1} - X̃_{t+1} = d_t - clip_{a_t}(d_t)`, norm `max(‖d_t‖ - a_t, 0)`. And `‖d_t‖ ≤ ‖φ'_t(X'_t) - φ_t(X'_t)‖ + ‖φ_t(X'_t) - φ_t(X̃_t)‖ ≤ c_t + L_t‖Δ_t‖`. Induction gives `‖Δ_t‖ ≤ D_t`. Correct. It uses `L_t ≥ 0`.
3. *Measurability.* `X'_t = X̃_t + Δ_t`. So `Δ_{t+1} = R_t(X̃_t, Δ_t)`, a measurable function of the pair. `Δ_t` is a function of `X̃_0, …, X̃_{t-1}`. Correct. There is no use of the noise itself.
4. *Which laws are compared.* The path law of `X̃` (drift `φ_t(x_t) + m_t(history)`, `‖m_t‖ ≤ a_t`) and the path law of `X` (drift `φ_t(x_t)`), the same noise variances. This is adaptive composition of Gaussian steps with parameters `a_t/√v_t`. Correct.
5. *Last state.* `D_T = 0` gives `X̃_T = X'_T` for each noise. So the last coordinates have the laws of `X_T` and `X'_T`.
6. *Both orders.* The Gaussian trade-off curve is symmetric. One interpolation gives both orders.
7. *Which chain is Lipschitz.* Only `φ` (one of the two). Theorem 3.3 of 2403.00278 asks for both. For the application: the hospital **without or with** the changed record, the free choice.

My test: 3000 random chains in `d = 2`, nonlinear `φ_t`, discontinuous state-dependent `φ'_t`, `L ∈ {1, 1.3}`. The largest `‖X̃_T - X'_T‖` is `6·10⁻¹⁶` (`m0_m3_m5.py`).

### 2.2 M1

*Reduction.* The final model of another hospital is `(x - G(x)) + ξ_{T-1}` with `x` its state before the last step. The two parts are independent, and all is independent of hospital `i₀`.
The release is `X_T + U`, the last noise of the chain has the variance `σ² + (N-1)σ² = Nσ²`, and `U` has the same law in both runs. Correct. The other hospitals can be arbitrary.

*Certificate.* `κ = T/(T+N-1) ≤ 1`, `a_t = κ` for `t < T-1`, `a_{T-1} = κN`. `D_t = t(1-κ) ≥ 0`. `D_T = (T-1)(1-κ) + 1 - κN = T - κ(T+N-1) = 0`. `Σ a_t²/v_t = κ²(T-1+N)/σ² = T²/((T+N-1)σ²)`. Correct.

*Lower bound.* `convexData_not_gdp`. I checked by hand that its step maps are nonexpansive: hospital `i₀` has `x` and `x + e`; the others have `x - r·clip₁(x/r) = x - clip_r(x)`, and `I - P` is nonexpansive for a metric projection `P`. So the example is in the class.

*Search for worse data in the class.* `d = 1`, `T, N ∈ {(2,2), (3,2), (3,4)}`, `ε ∈ {0, 0.5, 1.5}`, free piecewise linear 1-Lipschitz maps, free state-dependent shifts, both orders, exact grid integration, local search from 3 starts: largest value divided by the bound is between `0.9984` and `0.99999`. No violation.

*Neighbouring relation.* Add/remove or zero-out: `c = 1`. Replacement: `c = 2`, so the value is `2T/(σ√(T+N-1))`, also exact (gradients `e` and `-e`).
*Observer.* Only the sum (or average) after `T` steps. `N, T, σ`, clip norm, step size, start: public. Full batch. `R` rounds from the released model: `√R·μ` by composition.

### 2.3 Is M1 a special case of a published theorem?

Almost. Theorem 22 of 1808.06651 permits a different noise law and different maps in each step. With Gaussian noises it gives `D_α ≤ (α/2) Σ a_t²/v_t` under the same condition on the partial sums. Put `v_{T-1} = Nσ²` and the
certificate above: the Rényi version of M1 follows in three lines. The GDP version follows from `T` uses of the one-step Lemma 3.2 of 2403.00278, each with its own `σ`; their Theorem C.3 as printed has one `σ`.
The formula and the application to merged hospitals: NOT FOUND. Honest label: **FOLLOWS EASILY from a published method; the exact value in the merged setting is new to our search**.

Others: 2408.15621 (v3, 13 May 2026) adds noise once per round after `K` local steps, so it does not cover M1. 2510.19934 has local noisy steps and shifted interpolation, for random walks; it does not treat a released sum of local models.
2407.19286 and 2604.20985: no convexity and no shifted interpolation in the parts that the tool read.

## 3. The hypothesis of M1: a counterexample with a convex loss

### 3.1 One loss, two points, rational numbers

`f(x₁,x₂) = ¼(x₁+x₂)² + x₁`. It is convex and 1-smooth (Hessian `½[[1,1],[1,1]]`, eigenvalues 0 and 1). Clip norm 1, step 1.
* `p = (0,0)`: `∇f = (1,0)`, clipped `(1,0)`, image `(-1, 0)`.
* `q = (6,0)`: `∇f = (4,3)`, clipped `(4/5, 3/5)`, image `(26/5, -3/5)`.
* Distance of the images squared: `(31/5)² + (3/5)² = 194/5 = 38.8 > 36 = ‖q - p‖²`.

Also `⟨clip∇f(q) - clip∇f(p), q - p⟩ = -6/5 < 0`. The clipped gradient is not monotone. So the step is expansive **for each step size `η > 0`**. A smaller step does not repair this.

*Where it comes from.* For `‖∇f‖ > 1` the derivative of the clipped gradient is `‖∇f‖⁻¹ (I - uuᵀ)A`, with `u` the gradient direction and `A` the Hessian. In `d = 2` this is `v(Av)ᵀ/‖∇f‖` with `v ⟂ u`. Its symmetric part has a negative eigenvalue unless `Av` is parallel to `v`.

*Practical cases.*
* Safe: `ℓ(⟨a,x⟩)`, `ℓ` convex (binary logistic, linear regression): the clipped gradient is `ψ(⟨a,x⟩)a` with `ψ` monotone. Known as Huberization (2006.06783, Lemma 5.1). Total smoothness times step must be `≤ 2`, also in `d = 1`.
* **Not safe:** the same loss plus a linear term or plus weight decay **inside** the clipping (the example above is a scalar link plus a linear term). Put weight decay outside the clipping.
* **Not safe: softmax regression with 3 or more classes**, that is, training only the classification head. My search finds an expansion of `1.0166` for `η = 2`, `C = 1`, feature norm 1, and `1.0035` for `η = 1`, `C = 0.5` (`lip_clip.py`).
  2006.06783, Theorem 5.3, shows for this model that the clipped field is not the gradient of any function. According to the extract, it does not discuss expansion.

### 3.2 Real data that exceed the M1 value

Hospital `i₀` has `2r` records with the losses `±c⟨u,x⟩ + (c/4r) xᵀAx`, `A ⪰ 0`, `u = (1,0)`, `c > 1`. All are convex quadratics. The large parts cancel. The total clipped gradient tends to `(I-uuᵀ)A x` for `r → ∞`.
With `v = (0,1)` and `w = Av = (t,s)` the step tends to the linear map `M = I - v wᵀ`. The added record has the loss `-⟨e,x⟩`. The other hospitals have pull records.
For `T = 2` the limit is a Gaussian shift with `σ²μ² = (Me+e')ᵀ(MMᵀ+N I)⁻¹(Me+e')`.

Simulation with all hospitals, all records and real clipping (`mc.py`, `4·10⁶` runs, `σ = 1`, `N = 10`, `T = 2`; `δ` of a fixed linear test):

| Data | `δ(0)` simulated | M1 bound | `δ(1)` simulated | M1 bound |
|---|---|---|---|---|
| total smoothness ≈ 1, one steady added loss | 0.2486 ± 0.0001 | 0.2370 | 0.0248 ± 0.0001 | 0.0194 |
| total smoothness ≈ 1, added field depends on the step | 0.2507 ± 0.0003 | 0.2370 | 0.0255 ± 0.0003 | 0.0194 |
| steep convex quadratics, steady added loss | 0.3814 ± 0.0001 | 0.2370 | 0.1243 ± 0.0003 | 0.0194 |

*Small violations* (`small.py`): with **10 records** in hospital `i₀` and 8 in each other hospital, raw gradients of size about 1.5, total smoothness 1.5: `δ(0) = 0.2484 ± 0.0006 > 0.2370`. With steep losses and the same counts: `0.2887`.
For `N = 2` the 40-record steep set does not exceed the bound (0.374 against 0.436); 200 records do (0.4401 ± 0.0003 against 0.4363). These are not optimised counts.

*Steep convex losses reach the general value.* Take `M = I - vwᵀ` with `w = -Ku + small` in the last step, added gradient `u` in all steps. The second coordinate shows `K` times the state before the last step. For `K → ∞` the parameter tends to `(T-1) + 1/N`. For `T = 2` all fields are steady.

*The literal class of `convexData_lipschitz`.* "`gradSum` is 1-Lipschitz" gives only `L ≤ 2` for the step. In `d ≥ 2` this is reached in the limit: `diag(1,-1) = ½(pqᵀ + qpᵀ)` with `p = (1,1)`, `q = (1,-1)`, and each `v wᵀ` with `v·w > 0` is a limit of convex records as above.
My finite check gives a total gradient with norm 0.99 and a step with Lipschitz constant 1.97. So for `N = 2` the convex class of the library file has the general value, not the lower value.

## 4. The repair (new): the exact Lipschitz constant of a clipped convex step

**Lemma C.** `H` a real inner product space, `0 ≤ β < 4`, `C ≥ 0`. Let `g : H → H` satisfy `‖g x - g y‖² ≤ β⟨x-y, g x - g y⟩` (true for the gradient of a convex `β`-smooth loss, by Baillon–Haddad). Then `x ↦ x - clip_C(g x)` is `2/√(4-β)`-Lipschitz.

*Proof.* Put `z = x-y`, `q = g x - g y`, `p = clip_C(g x) - clip_C(g y)`.
1. Projection is firmly nonexpansive: `‖p‖² ≤ ⟨p,q⟩`.
2. `‖q - (β/2)z‖² = ‖q‖² - β⟨z,q⟩ + (β²/4)‖z‖² ≤ (β²/4)‖z‖²`. So `⟨p,q⟩ ≤ (β/2)⟨p,z⟩ + (β/2)‖p‖‖z‖`.
3. With 1 (and `β > 0`): `⟨p,z⟩ ≥ (2/β)‖p‖² - ‖p‖‖z‖`.
4. `‖z-p‖² = ‖z‖² - 2⟨p,z⟩ + ‖p‖² ≤ ‖z‖² + 2‖p‖‖z‖ - (4/β - 1)‖p‖²`.
5. `2ab - k b² ≤ a²/k` with `k = (4-β)/β > 0`: `‖z-p‖² ≤ ‖z‖²(1 + β/(4-β)) = ‖z‖²·4/(4-β)`. For `β = 0`: `q = 0`, `p = 0`. ∎

**Corollary (many records, step `η`).** Records `g_i` with constants `β_i > 0` and `β = η Σβ_i < 4`. Then `x ↦ x - η Σ clip_C(g_i x)` is `2/√(4-β)`-Lipschitz.
*Proof.* With `λ_i = ηβ_i/β` (sum 1): the map is `Σ λ_i (x - (η/λ_i) clip_C(g_i x))`, and `(η/λ_i) clip_C(g_i x) = clip_{Cη/λ_i}((η/λ_i) g_i x)`. The scaled field has the constant `(η/λ_i)β_i = β`. Average the `N` bounds. ∎

*Sharp* for `d ≥ 2`, `0 < β ≤ 2`: `w = (t,s)` with `s = β/(4-β)`, `t² = s(β-s)`, `A = wwᵀ/s` (norm `β`), and gradients of norm slightly above `C`. The largest singular value of `I - vwᵀ` is `2/√(4-β)`. A search over convex quadratics in `d = 2` gives
`1.03278, 1.06901, 1.15470, 1.26491, 1.41421` for `β = ¼, ½, 1, 3/2, 2`; the formula gives `1.03280, 1.06904, 1.15470, 1.26491, 1.41421`. No value is above it. `d = 3` finds nothing larger.
*For `d = 1` the constant is `max(1, β-1)`.*

**Theorem M1c.** `N ≥ 1`, `T ≥ 1`, `σ > 0`. All records of hospital `i₀` in one of the two data sets have convex smooth losses with `η Σβ_i ≤ β`, `0 ≤ β ≤ 2`. Then the release is GDP with the M4 value for `L = 2/√(4-β)`. For `d ≥ 2` no smaller number is valid, if the fields may depend on the step.
*Lower bound.* The M4 example needs factors `ℓ_t ∈ [1, L]`. Use `M_t` with largest singular value `ℓ_t` (choose `β_t ≤ β`), and rotate it so that its top right singular vector is the top left singular vector of the step before. The added record pushes along this moving direction.
Read out the last direction: the shift is `Σ w_t` and the variance is `Σ w_t² v_t`, the same as in dimension one. Numerically this chain equals the certificate value for `T ≤ 8`, `N ∈ {1,2,5,20}`, `β ∈ {0.3, 1, 2}` (relative gap `2·10⁻¹³`, `chain.py`).
*Open:* one steady added loss. For `T = 2`, `N = 10`, `β = 1` my steady example gives `0.4037`; the exact value with step-dependent fields is `0.4097`; M1 gives `0.3636`.

Values of `σμ` (`values.py`):

| `T`, `N` | scalar-link (M1) | convex, `β = 0.1` | convex, `β = 1` | convex, `β = 2` | no assumption |
|---|---|---|---|---|---|
| 5, 10 | 1.336 | 1.358 | 1.576 | 1.785 | 2.025 |
| 20, 10 | 3.714 | 3.839 | 4.175 | 4.264 | 4.370 |
| 20, 100 | 1.833 | 2.025 | 3.558 | 3.968 | 4.360 |

## 5. M2 and M3

**M2: correct.** Scale the chain of hospital `i` by `ω_i`: `c = ω_iη_iC_i`, `v_t = ω_i²s_i²`, last variance `ω_i²s_i² + V`, `V = Σ_{j≠i} ω_j²s_j²`. `a_t = κv_t`, `κ = T_ic/(T_iω_i²s_i² + V)`. `a_t ≤ c` for `t < T_i-1`, because `T_iω_i²s_i² ≤ T_iω_i²s_i² + V`.
Lower bound: pull records with `r η_j clip_{C_j}(x/(rη_j)) = x` for `‖x‖ ≤ rη_jC_j`. Hypotheses to add: `s_i > 0`, `ω_i > 0`, `T_j ≥ 1`; `s_i` is the noise on the model, after the step size. The parameter of the whole release is `max_i μ_i`.
The formula without an assumption is also correct (reveal the state of hospital `i` before the last step; `copyData` for the lower bound).

**M3: correct.** Hidden steps live in `E^h`: shift `√h`, noise `σ²`. The last map `E^h → E` (a sum) is `√h`-Lipschitz, shift `h`, noise `Nσ²`. `a_t = √h·α`, `α = hT/(h(T-1)+N)`, last `αN`. `α ≤ 1` if and only if `h ≤ N`.
The sum is `α²(h(T-1)+N) = h²T²/(h(T-1)+N)`. Checked for all `h ≤ 5`, `N ≤ 8`, `T ≤ 6`. All `h` affected hospitals must satisfy the hypothesis.

## 6. M4

**Correct.** I add the missing argument that `m` exists. `κ_1 = 1/N ≤ 1`. For `L > 1`: `κ_{m+1}L^m > 1 ⟺ S_{m+1}L^m > Σ_{m+1} ⟺ S_mL^m > Σ_m ⟺ κ_mL^m > 1`. So the largest `m ≤ T` with `κ_mL^{m-1} ≤ 1` works.
Certificates: in the last block `g_t = 1 - κ_mL^{T-1-t} ≥ 1 - κ_mL^{m-1} ≥ 0`, and `D_T = S_m - κ_mΣ_m = 0`. The case `L ≤ 1` of the note is also right (`N S_T ≥ Σ_T` because `L^{2k} ≤ L^k`).
My own quadratic program agrees with the closed form for 300 random `(T, N, L)` (relative error `4·10⁻¹⁴`).
*Remark.* For all smooth losses, also nonconvex, clipping gives `L ≤ 1 + ηΣβ_i`. For convex losses use `2/√(4-β)`; it is much smaller for small `β` (`1 + β/8` against `1 + β`).

## 7. M5

**(i) Correct as an upper bound.** Scenario `S`, `K = |S|`, `κ = K/(K+N-1)`. If `T-1 ∈ S`: `D_T = (K-1)(1-κ) + 1 - κN = 0`. If not: `D_{T-1} = K(1-κ) = κ(N-1)`, which is paid in the last step. Its cost `κ²(K + (N-1)²/N)` is at most `K²/(K+N-1)`.
The base run has no added record and does not depend on `S`, so `adaptive_budget_mixture_le` applies. The step maps must be nonexpansive for **each** batch of the other records.
**But the bound can be worse than (ii).** It puts all participations in one direction. Values of `δ(1)`:

| `T, N, q, σ` | (i) nonexpansive | (ii) no assumption | linear example |
|---|---|---|---|
| 20, 1, 0.05, 0.5 | 0.366 | **0.119** | 0.018 |
| 20, 10, 0.05, 0.5 | **0.053** | 0.113 | 0.0070 |
| 20, 10, 0.05, 1 | 0.00145 | **0.00104** | 5.9e-6 |
| 20, 100, 0.05, 1 | **1.4e-14** | 0.00104 | 1.5e-16 |
| 5, 10, 0.2, 1 | **0.0011** | 0.017 | 0.00039 |

(ii) is a Monte Carlo value (`4·10⁵` samples), one order. A user must take the **minimum** of (i) and (ii). The note does not say this.
**(ii) Upper bound correct:** reveal the state before the last step, then compose `T-1` sampled Gaussian steps with `σ` and one with `√Nσ`. "Least bound for `d ≥ 2`" is a sketch: the random batch count changes the copied signal, and one extra coordinate must hold all steps. I did not prove or refute it.

## 8. Ranking for Lean, and complete statements

| Rank | Target | Importance | Collision | Length (my estimate) |
|---|---|---|---|---|
| 1 | **A**: M0 + Lemma C + the bound for merged models, with the counterexample 3.1 | high: a correct rule for convex heads and adapters; warns against a false rule | low to medium | 300 to 450 lines |
| 2 | **B**: M1 as an "if and only if" for nonexpansive steps | medium | medium | +80 lines after A |
| 3 | **C**: M3 (patient in `h` hospitals), then M2 | high for hospitals | low | 100 to 150 lines each |
| 4 | **D**: M4 closed form | medium | low | 150 lines |
| 5 | **E**: convex data exceed the M1 value (Section 3.2) | medium | low | 200+ lines; needs a limit lemma for convergence, not only for eventual equality |
| 6 | M5(i) | low to medium | low | 150 lines |

**Do not publish M1 with the words "convex losses, stable steps".** Say "nonexpansive clipped steps", and give Lemma C next to it.

### Target A

**A1 (hidden chain).** `E` finite-dimensional Euclidean. `φ φ' : ℕ → E → E` measurable for each `t`; `v : ℕ → ℝ` (standard deviations) `> 0`; `c, a, D, L : ℕ → ℝ`, `a t ≥ 0`, `L t ≥ 0`; `∀ t x, ‖φ' t x - φ t x‖ ≤ c t`; `∀ t x y, ‖φ t x - φ t y‖ ≤ L t * ‖x - y‖`; `D 0 = 0`, `D (t+1) = L t * D t + c t - a t`, `0 ≤ D t` for `t ≤ T`, `D T = 0`.
Let `chain φ t` be the law of the state: `chain φ 0 = dirac 0`, `chain φ (t+1) = ((chain φ t).prod (isoGaussian E (v t))).map (fun p => φ t p.1 + p.2)`.
Then `Indist (Curve.gdp √(∑ t<T, (a t / v t)^2)) (chain φ T) (chain φ' T)`, and the same with the two laws exchanged.

*Proof that avoids path spaces, `meanRun` and the rescaling.* Work on pairs `(x, δ) ∈ E × E`.
1. `d t (x,δ) = φ' t (x+δ) - φ t x`, `s t = clip (a t) ∘ d t`, `R t = d t - s t`. All are measurable.
2. Law `P t` on `E × E`: start `(0,0)`, step `(x,δ) ↦ (φ t x + z, R t (x,δ))`. Law `Q t`: step `(x,δ) ↦ (φ t x + s t (x,δ) + z, R t (x,δ))`, with `z ~ isoGaussian E (v t)`.
3. The first marginal of `P t` is `chain φ t` (the second coordinate has no effect on it). Induction.
4. The image of `Q t` under `(x,δ) ↦ x+δ` is `chain φ' t`: `φ t x + s + z + d - s = φ' t (x+δ) + z`. Induction.
5. `Q t`-almost surely `‖δ‖ ≤ D t`: `norm_sub_clip` and `‖d‖ ≤ c t + L t‖δ‖`. Induction. So `δ = 0` a.s. at `T`, and the first marginal of `Q T` is `chain φ' T`.
6. `P t` and `Q t` are `√(∑_{i<t}(a i/v i)²)`-GDP close: induction with a variant of `gdp_step`. The variant needs (a) a centre distance `≤ a` in place of `1` (parameter `a/s`), and (b) an output that keeps `R a`:
   for fixed `a` the output is the image of `F a + z` under the fixed map `y ↦ (y, R a)`, so data processing gives (b) inside `Kernel` composition. The proof of `gdp_step` (`gdp_composes … .bind`, `ShiftNoise.ofGDP`) stays the same.
7. Data processing with `Prod.fst`, then 3 and 5. For the other order use the symmetry of the Gaussian curve, or run step 6 with `P` and `Q` exchanged.

**A2 (Lemma C and corollary).** As in Section 4, with the cocoercive inequality as the hypothesis on the record. New definition: `Cocoercive β g := ∀ x y, ‖g x - g y‖^2 ≤ β * ⟪x - y, g x - g y⟫`.
Give two instances: `g x = A x + b` for symmetric `0 ≤ A ≤ β`, and `g x = ψ(⟪a,x⟫) • a` with `ψ` monotone and `k`-Lipschitz (`β = k‖a‖²`). I did not find Baillon–Haddad by a text search in the local Mathlib folder, so do not depend on it.
Firm nonexpansiveness of `clip`: `isMetricProjection_clip` with `IsMetricProjection.inner_le_zero` for both points; add the two inequalities (the private `sq_add_sq_le` has the same content).
Second lemma for scalar links: `clip_C (ψ(⟪a,x⟫)•a) = ψ'(⟪a,x⟫)•a`, `ψ'` = `ψ` cut at `±C/‖a‖`, monotone and `k`-Lipschitz; so the clipped sum is cocoercive with `Σβ_i`, and `Σβ_i ≤ 2` gives `L = 1`:
`‖z-q‖² = ‖z‖² - 2⟨z,q⟩ + ‖q‖² ≤ ‖z‖²`.

**A3 (merged models).** Setting of `mergedSum`, `T ≥ 1`, `σ > 0`, `D, D'` adjacent at `i₀`. If the maps `x ↦ x - gradSum (D i₀) t x` are `L`-Lipschitz for `t < T` (or the same for `D'`), then for each certificate `(a, D)` with `c = 1`, `L_t = L`:
the released sums are GDP close with `√(∑_{t<T-1} a_t² + a_{T-1}²/N)/σ`.
*Proof.* `mergedSum_succ` splits off the last noise `σ√N`. Apply the pair argument of A1 to the state of `i₀` for the first `T-1` steps (`stepsLaw_succ`), add the other hospitals by `pi_gdp_one_factor`, then the last step.
Simplest form: carry `(x, δ, y)`, `y` the states of the other hospitals. The last centre is `x - G(x) + Σ_j(y_j - G_j(y_j))`.
*Closed forms.* `L = 1`: `T/(σ√(T+N-1))` (`convexParam`). `T = 2`, all `1 ≤ L ≤ N`: `σ²μ² = (L+1)²/(L²+N)`, with `a_0 = (L²+L)/(L²+N)`, `a_1 = N(L+1)/(L²+N)`; `a_0 ≤ 1` if and only if `L ≤ N`.

**A4 (warning).** The statement of 3.1: `f` is convex, its gradient is cocoercive with `β = 1`, and the clipped step increases the distance between `(0,0)` and `(6,0)`. Finite rational computation; `√(4²+3²) = 5` is the only root.

*Minimum deliverable:* A1, A3 with `L = 1`, A2 for scalar links, A4. Then Lemma C with `T = 2`.

### Target B

For `d ≥ 1`, `N, T ≥ 1`, `σ > 0`, `μ₀ ≥ 0`: `μ₀` is valid for all adjacent pairs whose step maps at the changed hospital are nonexpansive for one of the two data sets, if and only if `convexParam N T σ ≤ μ₀`.
`→`: `convexData_not_gdp`, and the new lemma that the steps of `convexData` are nonexpansive (`gradSum_unitPart`, `gradSum_replicate`, firm nonexpansiveness of `clip`). `←`: A3 with `L = 1` and monotonicity of the curve in `μ`.

### Target C

M3: A1 with the hidden state in `EuclideanSpace`-type product `E^h`, `a_t = √h α`; last step as in A3 with the sum map. The variant of `gdp_step` in A1 has a general state space, so no embedding of `E` in `E^h` is necessary. The proof is Section 5 plus steps 1 to 7.
Release the hidden product chain with isotropic noise on `E^h`; the shift bound is `‖(clip…)_i‖ ≤ α` for each `i`, so `√h α` in the product norm. Interpolate each hospital alone (`D_t = t(1-α)` each); the last shift is at most `h(T-1)(1-α) + h = αN`.

### Rules for a practitioner

1. Several local steps before a merge: do not divide the noise cost of all steps by `N` (already in the library).
2. Binary logistic or linear regression heads, full batch, `ηΣβ_i ≤ 2`, weight decay outside the clipping: use `T/(σ√(T+N-1))`.
3. Other convex smooth losses, for example a softmax head: use M4 with `L = 2/√(4-ηΣβ_i)`. **Do not use rule 2.**
4. Nonconvex training, for example LoRA adapters: use `√((T-1)+1/N)/σ`, or M4 with `L = 1 + ηΣβ_i` if a true global bound for the smoothness exists. Usually none is known.
5. Poisson sampling: take the minimum of M5(i) and M5(ii). M5(i) also needs rule 2 for each batch.

## 9. What I did not read or check

* Papers were read by extracts of a fetch tool. 2403.00278: both parts of the page. 1808.06651, 2407.05237, 2006.06783, 2407.19286, 2408.15621, 2604.20985, 2510.19934: only the first 100000 characters. So "NOT FOUND" for these means "not in the part that was read".
* Not read: OpenReview, eprint, Google Scholar, Project Euclid, any PDF. The web searches for a public comment, a pith.science review, a library issue or a recent Lean or Zenodo work gave no hit; I did not open those sites directly.
* Not checked: the least-bound claim of M5(ii); the exact value for steady fields with `T ≥ 3` in rows 2 to 4 of the second table; non-attainment for `N, T ≥ 2`; the scout's scripts and numbers.
* The lower bounds of Sections 3.2 and 4 are paper proofs plus simulation. The passage `r → ∞` uses pointwise convergence of the release for fixed noise and lower semicontinuity of the hockey-stick divergence. Nothing here is in Lean.
