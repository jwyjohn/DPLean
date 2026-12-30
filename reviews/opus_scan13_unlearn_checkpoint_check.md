# Referee check of round 13: ambiguous checkpoints and overlapping adapters for patient withdrawals (Claude Opus 5.6, 30 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Scope: Sections 2 and 3 of `scan13_unlearn1.md`. Programs: `scratch/night13/opus_s13_unlearn_checkpoint/`. No program of the scout was used or opened.
All web pages were read through a page tool that answers questions about the page with a small model. So the printed statements below are paraphrases from that tool, not my own reading of the raw page.

## 0. Main results

1. Both sources exist and say what the scout says. No printed guarantee is challenged, by the scout or by me.
2. Section 2 is correct inside its stated range. I checked the proof by hand, by a density test on 300 pairs, and by linear programs over all release laws.
3. The Gaussian noise in Section 2 is the scout's addition. The source uses a point mass for the retrained model.
4. With the source's own point masses a stronger and much shorter fact holds: for its Example 1, every release law needs **δ ≥ 1, for every ε**. The source prints δ ≥ 25/B, and B ≥ 100 there, so its bound is at most 1/4. This is my derivation. It is elementary. It is the best Lean target.
5. Section 3 is correct, but the exact constant buys little. A union bound over the ten patients gives 1.88285e-5. The exact value is 1.75504e-5 (7 % less).
6. The sharp case of Section 3 has **disjoint** supports. Overlap only lowers the loss. "A sharp profile for overlapping sets" must not be read as "overlap costs more".

## 1. Section 2: the source, written down before the note was opened

arXiv 2612.40003v1, "Retain-Forget Limits and Tradeoffs in Machine Unlearning with Partial Information", Cheng, Shomorony, Zhao, submitted 23 December 2026, cs.LG. It exists.

* **Setting.** The unlearner sees outputs of fixed observation functions of the data set D (old weights, forget set, Hessian, a part of the retained data). Every D' with the same observations is feasible. k = size of the forget set.
* **Main measures.** Two minimax risks: excess loss on the retained data, and squared prediction gap to the retrained model on the forget set. These are not privacy measures.
* **Certified removal, eq. (16).** For every feasible D and every event S: Q(S) ≤ e^ε P_D(S) + δ and P_D(S) ≤ e^ε Q(S) + δ. It is two-sided. Q is one law for all feasible D. P_D is the law of retraining, in general any law.
* **Proposition 3.** Least squares; P_D is the point mass at the retrained model; B bounds the squared prediction gap for every feasible D, every model in the class and every forget sample. Then forget risk ≤ δkB. For Example 1: δ ≥ 25/B.
* **Example 1.** n ≥ 162k; one ReLU neuron, w in R²; c in [−1,0] ∪ [1,3]. Forget inputs have first coordinate 2. Only the labels of a middle block of k retained samples depend on c.
* **Theorem 1.** Same fitted model (0,1), same forget set, same Hessian there, same first n−2k samples. Retrained model (0,1) for c in [−1,0] (by a minimum-norm tie rule, footnote 4), and (c+2, 1) for c in [1,3]. Two-point prior on c = −1 and c = 3: retain risk ≥ (23/8)k, forget risk ≥ 25k.
* **Conclusion of the source.** An impossibility: an ambiguity floor of order k. Remedies: side information (retained samples, checkpoints), multi-objective optimisation. No Gaussian release, no best δ, no chaining between two feasible data sets, no adapters.

## 2. Section 2: the check

### 2.1 The setting

Here Φ, φ are the standard normal CDF and density, and G(e,u) = Φ(u/2 − e/u) − exp(e) Φ(−u/2 − e/u). This is `deltaGauss e u` of the library.

* "One law for all feasible data" and "two-sided" are the source's notions. Fair.
* Unit variance is the scout's abstraction: retraining is followed by Gaussian noise of standard deviation σ, and the axis is divided by σ. This is a usual reference in certified unlearning, but it is not in this source.
* The interval is also an abstraction. The feasible first coordinates are {0} ∪ [3,5], not [0,5]. This does no harm: the lower bound uses only the endpoints 0 and 5, and the density works for the whole interval. So the value is exact for every set of means that contains both endpoints.
* The scout says openly that the comparison was changed. Correct reporting.

### 2.2 The proof: correct

**Lower bound.** For each event S: P_a(S) ≤ E L(S) + δ ≤ E(E P_{−a}(S) + δ) + δ = E² P_{−a}(S) + (1+E)δ. The supremum over S of P_a(S) − E² P_{−a}(S) is G(2e, 2a). So δ ≥ G(2e,2a)/(1+E) = D. This holds for every e ≥ 0, a > 0 and every law L. It needs no side condition.

**The density.** t = e/a, u(x) = φ(max(|x|−a, 0)), v(x) = φ(|x|+a), λ = (U₀−1)/(U₀−L₀) (take any λ in [0,1] if L₀ = U₀ = 1):
* |x| ≤ t: w = λu/E + (1−λ)Ev;  |x| > t: w = (u + Ev)/(1+E).

Checks:
* u is the upper envelope and v the lower envelope of all φ(x−m), |m| ≤ a.
* e ≥ a² gives t ≥ a, and u ≤ E²v on |x| ≤ t. So u ≤ Ew and w ≤ Ev in the centre. No mean has any excess there, in either direction.
* On x > t: u − Ew = w − Ev = (u − E²v)/(1+E). The integral is D. The other two excesses are negative.
* Masses: ∫u = 1 + 2aφ(0), ∫v = 2Φ(−a). The tail change adds −2D/E or +2D. So the two choices have masses L₀ and U₀. The two side conditions are exactly "mass one is reachable by this family".
* **Interior means.** Correct. For 0 ≤ m < m' ≤ a reflect about c = (m+m')/2. For x < c: |x| ≤ 2c − x, so w(x) ≥ w(2c−x), and φ(x−m) ≥ φ(x−m'). Then min(b,z) + min(c',z') ≥ min(c',z) + min(b,z') for b ≥ c', z ≥ z'. So ∫min(φ_m, Ew) and ∫min(w, Eφ_m) decrease in m, and both losses increase in |m|. The step uses only that w is even and nonincreasing in |x|.

**Numerical test (`density.py`).** 300 random pairs (e,a), 21 means each: mass error 4e-8, no increase of w on x > 0, largest value of (loss − D) = 2.7e-10 (grid error).

### 2.3 The numbers, and the attempt to refute

e = 3, a = 0.75 (`formula.py`, 30 digits): D = 7.90610e-6; L₀ = 0.07958, U₀ = 9.10388. Midpoint Gaussian with variance 1: 2.252890e-5. Same as the note.
**Best variance:** the optimum is variance 1 to about nine digits, value 2.252890e-5. So the comparison is fair for centred Gaussian noise.

Linear programs over all release laws on a grid (`lp.py`, `lp2.py`, `lp3.py`). Discretisation can only lower the optimum, so a program value above a formula refutes that formula.

| e, a | e ≥ a² | U₀ | D | ½ − EΦ(−a) | program, 2 means | program, 9 or 13 means |
|---|---|---|---|---|---|---|
| 1, 0.5 | yes | 1.689 | 0.005627 | <0 | 0.005627 | 0.005627 |
| 1, 1 | yes | 1.041 | 0.089261 | 0.068730 | 0.089261 | 0.089261 |
| 2, 1.4 | yes | 1.279 | 0.043028 | <0 | 0.043028 | 0.043028 |
| 0.05, 0.2 | yes | 1.001 | 0.058199 | 0.057688 | 0.058199 | 0.058199 |
| 3, 1.9 | no | 1.203 | 0.024869 | <0 | 0.024869 | 0.024869 |
| 5, 2.5 | no | 1.851 | 0.00412697 | <0 | 0.00412697 | **0.00414454** |
| 8, 3.3 | no | 2.883 | 0.000255958 | <0 | 0.000255958 | **0.000267794** |
| 1, 2 | no | 0.601 | 0.238634 | 0.438159 | 0.438159 | 0.438159 |
| 3, 3 | no | 0.146 | 0.045741 | 0.472887 | 0.472887 | 0.472887 |
| 1, 4 | no | 0.538 | 0.268896 | 0.499914 | 0.499914 | **0.584127** |

* **No failure inside the stated range.**
* **Two of the three conditions look redundant.** On a grid of 80,000 pairs (a from 0.02 to 4, e from 0.01 to 8), e ≥ a² always came with L₀ ≤ 1 and U₀ ≥ 1. On the line e = a² itself, 2,000 values of a up to 6 gave no violation. This is numerical evidence, not a proof. If proved, the theorem has the single condition e ≥ a².
* **e ≥ a² cannot simply be dropped.** At (5, 2.5) and (8, 3.3) both mass conditions hold, but the optimum for the interval is above D. The two-mean value is still D there.
* **U₀ ≥ 1 has a meaning.** It is the same as D ≥ ½ − EΦ(−a). That second lower bound holds for every law: 1 − E∫min(p_a, p_{−a}) ≤ 2δ. When U₀ < 1 the two-mean optimum in all tested cases is max{D, ½ − EΦ(−a)} (observed, not proved). For the interval this also holds at moderate a. It fails for long intervals, where many separated means force δ towards 1.

### 2.4 Prior art

Searched: common law close to a Gaussian family, hockey-stick radius or centre, E_γ minimax, private sampling, robust testing, certified removal with unknown retained data, AI-written work of December 2026.
* The lower bound is the group-privacy chain plus the Balle–Wang profile: **known technique**.
* arXiv 2410.22699 (minimax private sampling): clipping formulas for pure ε only, and an output law that depends on the input law. Not this.
* arXiv 2610.10519 (forget-only unlearning): a packing lower bound with one forget set and many retraining targets, in Rényi form, ε of order log N. Same idea as "many targets, one release". It must be cited. No best δ, no Gaussian optimum.
* arXiv 2510.16629: retrain equivalence as a squared prediction gap. Not this.
* The exact density for the interval: **NOT FOUND**.

### 2.5 Value

* The gain is not only at tiny δ, but it grows as δ falls. Factor 1.42 at e = a = 1 (0.0893 against 0.1269), 2.85 at e = 3, a = 0.75.
* In hospital terms the gain is small. For a = 0.75 and δ = 10⁻⁵: ε = 2.960 instead of 3.147 (6 % less). For the range 0 to 5 at e = 3, δ = 10⁻⁵: noise σ = 3.290 instead of 3.476 (5.4 % less).
* The example is not usable as a model: the noise is 3.3 on a weight that lies between 0 and 5.
* An interval of one scalar with a known noise level is far from real adapters. Nobody gives the hospital the interval.
* Importance: **small to medium**. The message "a checkpoint does not determine the retrained model, and this has a price in δ" is good. The exact density is a nice small answer.

### 2.6 The stronger fact under the source's own definition (my derivation)

Let the retrained models be point masses at distinct points, as in Proposition 3. One law L must satisfy L(S) ≤ e^ε 1[w ∈ S] + δ for each target w. Take S = complement of {w}: L({w}) ≥ 1 − δ. Add over N targets: N(1−δ) ≤ 1.
* **N targets: δ ≥ 1 − 1/N, for every ε.** The uniform law on the N targets attains it for ε ≥ 0, two-sided. The program `atoms.py` gives the same values for N = 2, 3, 5, 20 and e = 0, 1, 3, 8.
* **Infinitely many targets: δ ≥ 1.** Example 1 has the targets (c+2, 1) for all c in [1,3]. So no release from this information has a certificate with δ < 1, at any ε.
* Comparison with the print: B must cover the gap between (0,1) and (5,1) on a forget input with first coordinate 2. This gap is 10, so B ≥ 100 and 25/B ≤ 1/4.
* The printed bound is right; it is only weaker. A fair reader will add: with point masses even full information allows only exact retraining for δ < 1, so noise in the reference is needed. That is the reason for Section 2.
* Prior art: elementary; the packing idea is in 2610.10519 in Rényi form. I did not find this sentence for Example 1. Status **PARTLY KNOWN**. Collision risk medium (the authors can add it in one line).

## 3. Section 3: the source

arXiv 2611.03445v1, "Error Accumulation in Second-Order Sequential Machine Unlearning", Shang, Zou, Zhu, Maleki, 2 November 2026, stat.ML. It exists. I took only the number from the note, and read the paper's main part before the note. I read Theorem C.1 in the same step as the note.

* Definition 2.1 is two-sided (ε, δ). Definition 2.3 compares the joint law of all T releases with the joint law of retrained releases.
* Theorem 3.4 (three Newton–CG steps; published states only): fixed ε in (0,1], δ in (0,1/2], σ = 2√(2T log(1/δ))/(εn), n large enough, data in a good event of probability 1 − o(1).
* Theorem C.1: centres m_k(h) may depend on the history h, with ‖m_k(h) − b_k‖ ≤ τ at **every** history; then both inequalities hold if v/2 + √(2v log(1/δ)) ≤ ε, v = Tτ²/σ².
* The deletion order is fixed. Adaptive requests are future work. The scout says the same.

## 4. Section 3: the check

**Claim.** Two releases (X, I, Y). X = b + σ₁Z has the same law in both worlds. The request I depends on X. The update has an extra shift f_I(X) with ‖f_i(x)‖ ≤ c‖(x−b) on S_i‖, |S_i| ≤ k, d ≥ nk. The worst loss over supports, policies and shifts is E G(e, ρ max_{i≤n} W_i), ρ = cσ₁/σ₂, W_i independent chi with k degrees of freedom. It is a statement about a model of the scout, not a counterexample to a printed claim. Rule 3 does not apply.

**Proof: correct.** (X, I) has the same law in both worlds, so the loss is the mean of the conditional Gaussian losses. This holds in both directions. G increases in its second argument. The Harris inequality gives P(all ‖Z_{S_i}‖ ≤ z) ≥ ∏P(W_i ≤ z) for overlapping supports. Disjoint supports with f_i(x) = c(x−b) on S_i attain the value.

**Numbers (`sec3.py`, `sec3b.py`).**

| quantity | note | mine |
|---|---|---|
| k=4, e=1, ρ=0.08, one fixed patient | 1.88285e-6 | 1.882846e-6 |
| same, choice among 10 | 1.75504e-5 | 1.755045e-5 |
| largest ρ for δ = 10⁻⁵, n = 1 and 10 | 0.092106, 0.076530 | 0.092106, 0.076530 |
| k=2, n=3, e=1, ρ=0.35, disjoint | 0.037675 | 0.037675 |
| union bound, n = 10 | not given | 1.882846e-5; ρ ≤ 0.076195 |

Simulation of the whole experiment (X, I, Y), 2 million runs: disjoint supports 0.03772 ± 0.00009 and, in a second estimate, 0.03787 ± 0.00029. A chain of overlapping supports gives 0.0301. Overlap lowers the loss.

**Doubts.**
* The name must change: the maximum is at disjoint supports.
* The union bound E G(max) ≤ Σ_i E G(ρW_i) needs no Harris inequality and holds for overlapping supports. It loses 7 % in δ and 0.4 % in ρ. The exact form has little practical value.
* Under the source's own cap (uniform τ at every history), a request chosen from X costs **nothing** more for the same cap: the comparison is made at a common history. The cost here comes only from a cap that grows with the published noise. This must be said.
* The equal law of the first release in both worlds is a strong assumption.
* A meaning for the hospital: at δ = 10⁻⁵, ρ = 0.08, ε grows from 0.850 (fixed patient) to 1.051 (a choice among ten).

**Prior art.** Adaptive requests are known: 2106.04378 (Gupta et al. 2021) and 2210.08911 (Chourasia and Shah) make this point, and 2610.11628 (October 2026) covers requests chosen from earlier noisy releases, with bounds that hold for all deletion sets at once. 2610.17993 treats independent requests (abstract only). The exact mean profile with the chi maximum: **NOT FOUND**. The parts (conditioning, Harris, the Gaussian profile) are known. Importance small to medium.

## 5. Verdicts

| Claim | Correct | Status | Importance | Collision risk |
|---|---|---|---|---|
| Source 2612.40003v1 as described | yes | – | – | – |
| S2 lower bound D for every law, every e ≥ 0 | yes | KNOWN technique | medium | low |
| S2 exact minimum for the interval, in the stated range | yes | NOT FOUND | small to medium | low |
| S2 "factor 2.8 against midpoint Gaussian" | yes, also for the best variance | – | small (5 to 6 % in ε or noise) | – |
| My addition: N point targets force δ ≥ 1 − 1/N; Example 1 forces δ ≥ 1 | yes | PARTLY KNOWN | medium to high | medium |
| Source 2611.03445v1 as described | yes | – | – | – |
| S3 exact profile E G(e, ρ max W_i) | yes; sharp for disjoint supports | NOT FOUND (parts known) | small to medium | medium |
| "Adaptive choice costs more" as a general fact | only when the cap depends on the noise | KNOWN theme | medium | high |

## 6. Lean targets, in order

### Target 1 (recommended): one release cannot serve many retrained models

Hypotheses: Ω a measurable space with measurable singletons; L a probability measure on Ω; ε real; δ in ℝ≥0∞; T a set of targets; for each w in T, `Indist (Curve.approx ε δ) (Measure.dirac w) L` (this is L(S) ≤ e^ε·1[w∈S] + δ).
* (a) If T is a finite set with N ≥ 1 elements: 1 − 1/N ≤ δ.
* (b) If T is infinite: 1 ≤ δ.
* (c) For ε ≥ 0 and N ≥ 1 the uniform law on T satisfies `SymIndist` with δ = 1 − 1/N for each target.
* (d) Application: T = {(c+2, 1) : 1 ≤ c ≤ 3} in ℝ × ℝ. Then 1 ≤ δ.

Proof: S = {w}ᶜ gives L({w}ᶜ) ≤ δ, so 1 ≤ L{w} + δ. Sum over N disjoint singletons: N ≤ 1 + Nδ. For (b) use every N. For (c): if w ∉ S, then L(S) ≤ 1 − 1/N = δ, and the other inequality is trivial. If w ∈ S, then L(S) ≤ 1 ≤ e^ε; and L(S) ≥ 1/N gives 1 ≤ L(S) + δ ≤ e^ε L(S) + δ.
Minimum deliverable: (a), (b), (d). About 60 to 120 lines; (c) about 60 more. Helpful: `indist_approx_iff`, `Indist`, `SymIndist` in `Core/Indist.lean`.
Optional: prove that Example 1 has these retrained models. About 300 to 600 lines (the ReLU minimiser is the work). Without this, say that the target set is taken from the printed Theorem 1.

### Target 2 (recommended with target 1): the Gaussian version

**2a, lower bound.** a > 0, e ≥ 0, L any measure on ℝ, δ in ℝ≥0∞. If `Indist (approx e δ) (gaussianReal (-a) 1) L` and `Indist (approx e δ) L (gaussianReal a 1)`, then `deltaGauss (2*e) (2*a) ≤ (ofReal (exp e) + 1) * δ`.
Proof: `Indist.trans`, `Curve.approx_mul_approx`, then the map x ↦ −x − a with `Indist.map` (it sends N(−a,1) to N(0,1) and N(a,1) to N(−2a,1)), then `deltaGauss_exact` with μ = 2a. About 40 to 80 lines. Only two of the four inequalities are used.

**2b, attainment.** a > 0, e ≥ a², L₀ ≤ 1 ≤ U₀, w as in 2.2. Then w is a probability density, and `SymIndist (approx e D)` holds between L and N(m,1) for m = a and m = −a. Steps: the centre inequalities; the tail identity; the tail integral by `deltaGauss_exact` or `cutGain_best` (`Selection/GaussianWinnerSup.lean`); the two masses. About 400 to 600 lines.
**2c, interior means.** The reflection step for an even nonincreasing w. About 150 to 250 lines more.
Total for 2a to 2c: 600 to 950 lines. The scout's 900 to 1,200 is a little high but possible.
Minimum deliverable: 2a alone, next to target 1. Do 2b and 2c only if an exact answer is wanted. Possible gain: prove that e ≥ a² implies the two mass conditions.

### Target 3 (low priority): a withdrawal chosen from the published noise

Statement: X has any law μ; I = π(X) measurable in Fin n; kernels Y | x = N(b_i, σ₂²I) and N(b_i + f_i(x), σ₂²I), i = π(x); f_i measurable. Then for e ≥ 0 the loss of (X, I, Y), in each direction, is at most ∫ deltaGauss e (‖f_{π(x)}(x)‖/σ₂) dμ (value 0 at shift 0), and so at most Σ_i ∫ deltaGauss e (‖f_i(x)‖/σ₂) dμ.
Proof: `isoGaussian_approx_iff` at each x; integrate the event inequality; the selected term is at most the sum. About 200 to 350 lines. Helpful: `hockeyStick_bind_le` (`OneDirection/SampledStep.lean`) (it has one constant δ for all x; a version with an integral of δ(x) must be proved), `hockeyStick_le_iff` (`OneDirection/RandomShift.lean`).
This minimum deliverable covers overlap and avoids the Harris inequality. The exact version needs Harris on product measures and a measurable best event for each x: 850 to 1,200 lines, as the scout says. Not worth it now.

## 7. Not checked

* Raw text of the papers: I used a page tool that paraphrases. The last ~1,000 characters of 2611.03445v1 were not read. I did not re-derive the source theorems (Example 1 minimisers, 23/8, 25, the Newton–CG theorems).
* No proof of: "e ≥ a² implies L₀ ≤ 1 ≤ U₀"; the value outside the stated range; the max formula for U₀ < 1.
* 2610.17993: abstract only. 2603.03172, 2106.04378 and 2210.08911: not opened (search summaries only for the last two). The later parts of 2610.11628, 2610.10519 and 2410.22699 were not read.
* Google Scholar, OpenReview, ePrint, Project Euclid: not checked. Zenodo, GitHub, pith.science and personal pages: only through general web search, not opened directly.
* No Lean was run. Line counts are estimates. Lemma names were seen in the files; I did not test that they fit together.
* Sections 1 and 4 of the note.

## 8. Order of work

Section 2: source first, then the note (but the task message already named the claim). Section 3: the main part of the source first; Theorem C.1 was fetched together with the note.
