# Referee check of round 13: two adaptive Gaussian comparisons on one validation set at patient level (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The work belongs to round 15; the title and the file name keep the numbering of round 13. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan15.md`; the claim names of the review differ from the theorem names of the final text (section 3.17 of `README.md`). Claims that are not in the final text were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use. Where the review reads the code of a public program, that is the reviewer's reading of the source pages (the program was not run); this repository makes no statement about a named program.

Model: claude-opus-5-6, independent instance, review-only.

Order of work: my derivation and expectation (`scratch/night13/opus_s13_duels/expectation.txt`) came first, then my programs and the source pages, then the scout's note. A last look at 1909.13830 (Lemma 6.4) and at 2602.15815 was in the same step as the opening of the note. My scripts: `chk.py`, `chk2.py`, `chk3.py`, `chk4.py`. I read `duels.py` but did not run it. I read the web pages through a tool that summarises HTML, so the source statements below are paraphrases, not checked word for word.

## Verdict

| Claim | Correct? | Hypotheses needed | Prior art | Depth | Recommendation |
| --- | --- | --- | --- | --- | --- |
| A. One round = the pairs (p(x), q(x)), x in I, and their mirrors | Yes, as the set of worst pairs. Weaker pairs also exist, and they are processed versions of these | 0 < k < N, z > 0, real utilities, all utility tables allowed | FOLLOWS EASILY; K = 2 of `panelValues_isGreatest` for the profile | remark | part of the file |
| B. Adaptive profile = max over x of D + D | Yes | as A; fresh noise in each round; the challenger pair may depend on the first winner; ε ≥ 0 | recursion KNOWN; Gaussian formula NOT FOUND, FOLLOWS EASILY | small exact answer | Lean file, low priority |
| C. Strict gap at ε = 0 | Yes, for all 0 < k < N, z > 0 | as B | phenomenon KNOWN (two rounds of bounded-range mechanisms); this case NOT FOUND | small exact answer | same file; I give a much shorter proof |
| D. Equality for ε ≥ L = log(p(−C)/q(−C)) | Yes, but L is not the smallest such value | as B | analogue KNOWN | remark | same file |
| E. No single neighbouring pair attains the profile at every ε ≥ 0 | Yes, if "pair" means one strategy with one pair of data sets. An abstract dominating pair does exist | as B | FOLLOWS EASILY | remark | same file, optional |

**Overall:** the claim is correct. It is a small exact answer, not a result that people would cite. In practice the gap in ε at δ = 1e-5 is at most about 1e-4. Recommendation: a short Lean file only if there is spare capacity; otherwise a remark.

## 1. Correctness

### 1.1 One round
The difference of the two noisy means is (R + d)/N + noise of standard deviation √2·z/N. R in [−(N−k), N−k] comes from the shared rows, d in [−k, k] from the patient. Divide by √2·z/N:
- lead x = R/(√2 z), so |x| ≤ C = (N−k)/(√2 z);
- patient part a in [−s/2, s/2] with s = 2k/(√2 z) = √2·k/z. **The units are right.**

So the winner has the laws Φ(x+a) and Φ(x+a′), with |a|, |a′| ≤ s/2. Real utilities reach every such triple (x, a, a′). Votes in {0,1} reach only a grid.

The family is therefore larger than the pairs of the claim. The extreme pairs are enough (1.3). The mirrored pair at x is the pair at −x with the two names exchanged.

### 1.2 Second round
For weights u, v > 0 the best event is empty (0), full (u − v) or one winner.
- For "A wins", uΦ(y+a) − vΦ(y+a′) increases in a and decreases in a′. The extremes give g(y) = u p(y) − v q(y).
- "B wins" gives the same values at −y.
- g′(y) = uφ(y+s/2) − vφ(y−s/2) has the sign of log(u/v) − s·y. So g increases, then decreases, and the maximiser on I is clip_I(log(u/v)/s). **The formula for D is right.**
- Without the bound C the third term always beats 0 and u − v. With clipping it can lose, so all three terms are needed.
- Both signs are available. The adjacency is one fixed replacement of the k rows, but a row can have any utility for each candidate, so the patient can favour either candidate in round two.

### 1.3 First round
D(u, v) is a supremum of linear functions, so it is convex and positively homogeneous. Let G(P, Q) = D(P, wQ) + D(1−P, w(1−Q)).
- G is convex in P for fixed Q and in Q for fixed P.
- G ≥ D(1, w) = G(Q, Q) by subadditivity. So G is smallest at P = Q and grows away from it.
- Hence a = s/2, a′ = −s/2 (or the mirror) is best. This gives max over x of D(p, wq) + D(1−p, w(1−q)). The maximum exists by continuity on I.

The family is closed under exchange of the two data sets, so both directions give the same profile.

### 1.4 The fixed profile
Both pairs are chosen before the first release. The profile is the largest hockey-stick value of the product over (x, y) in I². It reduces to one common lead:
F(w) = max over x in I of max{0, p − wq, p² − wq², 1 − q² − w(1 − p²)}.
I first computed it without this reduction (grid over (x, y), all events). The reduction agreed to 3e-16 on 150 random cases.

### 1.5 Strict gap at ε = 0, short proof
At w = 1 the two terms p² − q² and 1 − q² − (1 − p²) are equal, and p(t) − q(t) ≤ p(0) − q(0) = p(0)² − q(0)². So F(1) = p(t)² − q(t)² for some t in I. Two cases:
- **t < C.** Use root t, pair t after "A", pair −C after "B", events "A, A" and "B, A". The value is F(1) + (1−p(t))p(−C) − (1−q(t))q(−C). The extra term is positive because (1−p(t))/(1−q(t)) = q(−t)/p(−t) > q(−C)/p(−C), since p/q strictly decreases.
- **t = C.** Write P = p(C), Q = q(C). Root 0 with pairs C and −C gives (p(0)−q(0))(P+Q−1) + P − Q. This minus (P² − Q²) is (P+Q−1)·[(p(0)−q(0)) − (P−Q)] > 0, because P + Q > 1 and p − q has its strict maximum at 0.

This avoids the derivative argument of the note. Both margins were positive on 300 random parameter sets.

The gap is strict but can be extremely small. When C is small it is of third order in C (relative gap 1.8e-9 in one random case).

### 1.6 Equality for large ε
After an unfavoured first winner the ratio of weights is below 1/w. If w ≥ e^L, no second pair makes that branch positive. So only the favoured branch counts, and a fixed pair (x, y) attains it. **Correct.** L is not sharp: for (20, 5, 10), L = 1.1146, but the gap already closes at ε ≈ 0.7007. A weaker sufficient condition from the same argument is ε ≥ L + log(q(C)/p(C)) = 0.9224.

### 1.7 No single pair
The largest likelihood ratio of two rounds is e^{2L}. It occurs only with root −C and pair −C after the favoured winner (up to names). A strategy that attains the profile just below 2L must have this form. At ε = 0:
- the first branch gives at most p − q, because p + q < 1 at −C, so p² − q² < p − q;
- the total is then an "or" event of the fixed strategy (−C, y), so it is at most F(1), which is below the adaptive value.

**Correct.**

### 1.8 Numbers (own programs)

(N, k, z) = (20, 5, 10): s = 0.707107, C = 1.060660.

| ε | adaptive δ | fixed δ | gap |
| --- | --- | --- | --- |
| 0 | 0.354729 | 0.333747 | 2.1e-2 |
| 0.5 | 0.204024 | 0.192318 | 1.2e-2 |
| 0.7 | 0.147402 | 0.147347 | 5.4e-5 |
| 0.8 | 0.127649 | 0.127649 | 0 |
| 1.0 | 0.093790 | 0.093790 | 0 |

- 30-digit arithmetic for ε = 0: 0.35472888739 and 0.33374709209 (common lead 0.50979).
- General search over all nine numbers (x, a, a′ at the root and in both branches) and all 16 events: the same maxima to 1e-14 at ε = 0, 0.5, 1. An earlier Nelder-Mead search stopped lower, at 0.35308 for ε = 0; it never exceeded the formula.
- Integer votes, all 3751 pairs at each node: 0.354672 and 0.333695 at ε = 0. Votes are slightly weaker because of the grid.

### 1.9 An addition: the running champion (numerical, not proved)
In practice the first winner usually plays again. For (20, 5, 10) at ε = 0, 0.5, 1:
- champion against a challenger that **depends on the winner**: the same maximum as the full adaptive class (0.354729 at ε = 0);
- champion against **one challenger planned in advance**: the same maximum as the fixed class (0.333747 at ε = 0).

At ε = 0 the first point has a direct construction: root lead 0, both first candidates with shared mean 1, challengers with shared mean 1 − a/C, a = min(C, log(p(0)/q(0))/s). So the cost comes from choosing a new challenger after seeing the winner, not from keeping the champion. This is the most useful sentence for a practitioner. The second point needs a proof before anyone states it.

## 2. What the sources do

- **2610.06236v1** (DP-ES). Six candidates in each of three rounds. Each score is a mean over a fresh batch of 10 from 200 records, with Gaussian noise of standard deviation z/b. The unit is one record. Accounting: Rényi DP for up to 18 subsampled Gaussian scores, treated as if the noisy scores were visible. Selection is post-processing and only the final prompt is released. It has no duels, no full-set scoring and no patient unit. **It motivates adaptivity but is not this mechanism.**
- **2511.13502v1**. One noisy vote over labels for one query. Independent Gaussian noise on each count; the label is released. The unit is one exemplar. No composition over rounds was found in the parts that I read. I could not read the proof of Lemma III.1 in Appendix D. The page of v4 describes the vote in Algorithm 3, with noise calibrated at sensitivity √2; I did not read its last third.
- I found **no paper that uses "two adaptive Gaussian duels, only the winners released"**. The setting is natural, but it is the project's own.

## 3. Prior art

**KNOWN**
- 1909.13830 (Dong, Durfee, Rogers): the exact adaptive value by the same recursion over a family of binary pairs. Theorem 4 has a strict gap for small ε and equality for ε at least (k−1) times the one-round parameter. **Lemma 6.4 treats two rounds**: the gap is strict for |ε| below half the one-round parameter, because the best second parameter differs after the two outcomes. This is the same mechanism as here. It is the nearest source and must be cited as such.
- 2602.15815 and 2602.06756: adaptive composition is not free in f-DP when the trade-off functions are not totally ordered; they contain the general recursion and conditions for filters.
- 2402.06137, Theorem 8: with d = 2 and queries in [0, 1] it gives the one-round pure parameter, which equals L here.
- Decentralised detection (parallel against tandem sensors) has the same shape. I saw only the abstract of the 2019 thesis that the note names.

**FOLLOWS EASILY**: claims A, B, D, E from the recursion and the monotone likelihood ratio.

**NOT FOUND**: the Gaussian bounded-panel formula, the strict gap for all 0 < k < N, and the statement about champions. Collision risk: medium.

**This library.**
- `panelValues_isGreatest` (file present) with K = 2, σ = z/N gives the one-round profile, not the two-round one. The profile alone does not give the family of pairs.
- `adaptive_vote_moment_le` gives a Rényi upper bound for adaptive winners.
- `AdaptiveTruncation.lean` gives exact values only above T·ε₀ for classes that lose an outcome completely. It does not apply, because here every outcome has positive probability.
- No file has this result.

## 4. Importance

A person who selects checkpoints on patient data should know that fixed-schedule accounting is slightly too optimistic when the next challenger depends on the last winner. The error is about 6 to 7 per cent of δ at ε = 0 (5 per cent for very small noise), and it almost disappears at the budgets that people use. The simple safe method, two-score Gaussian accounting with parameter √2·s, already covers adaptivity and costs only about 5 per cent more ε in the first three rows below.

| (N, k, z) | δ at ε = 0, adaptive / fixed | ε at δ = 1e-5, adaptive / fixed | same, both scores released |
| --- | --- | --- | --- |
| (1000, 5, 10) | 0.35473 / 0.33375 | 4.168734 / 4.168698 | 4.3772 |
| (1000, 5, 20) | 0.18208 / 0.17080 | 1.893220 / 1.893147 | 1.9931 |
| (1000, 5, 50) | 0.07338 / 0.06877 | 0.686818 / 0.686723 | 0.7255 |
| (1000, 1, 5) | 0.14613 / 0.13702 | 1.475857 / 1.475775 | 1.5550 |
| (200, 5, 100) | 0.03673 / 0.03442 | 0.258444 / 0.258444 | 0.3407 |

The gap is **not** confined to ε near 0 when C is large: for (1000, 5, 20) it is still 7.8 per cent of δ at ε = 0.5 and 3.9 per cent at ε = 1, but 0.6 per cent at ε = 1.5. At δ = 1e-5 it is negligible in every case that I computed.

## 5. Comparison with the scout's note (Section 2)

- Statement, formulas and numbers: **no contradiction**. I reproduce 0.354729, 0.333747, 0.204024, 0.192318, the closed form A(1) = 2[r p(a) − (1−r) q(a)] + 1 − 2r (to 4e-16) and the reduced fixed formula. I did not rebuild the six-voter numbers 0.640663 and 0.598887.
- The strict-gap proof of the note is longer (derivative at the root with fixed branches). I checked its steps by hand and found no error. It also proves that the best root is exactly 0, which my short proof does not.
- The note says that the gain can vanish at practical budgets, but gives no such numbers. The table above does.
- The note cites Theorem 4 and Section 6 of 1909.13830, but does not say that its two-round Lemma 6.4 is the direct analogue. That lowers the novelty.
- The note does not say that L is not sharp, and it does not treat the running champion.
- "Importance: medium" is too high. I would say low to medium.

## 6. Lean plan

Ranking: (1) theorem 1 with theorem 2; (2) theorem 3; (3) theorem 4; (4) the row model. One file, for example `DPLean/Selection/TwoDuels.lean`. `Phi`, `phi` are in `DPLean/OneDirection/Probit.lean`.

**Definitions** (s, C, w real)
```
def pUp (s x : ℝ) := Phi (x + s/2)
def pDn (s x : ℝ) := Phi (x - s/2)
def leaf (s C u v : ℝ) := max (max 0 (u - v))
  (u * pUp s (max (-C) (min C (Real.log (u/v) / s))) - v * pDn s (max (-C) (min C (Real.log (u/v) / s))))
def duelPairs (s C) : Set (ℝ × ℝ) :=
  {c | ∃ x ∈ Icc (-C) C, ∃ a ∈ Icc (-(s/2)) (s/2), ∃ b ∈ Icc (-(s/2)) (s/2), c = (Phi (x+a), Phi (x+b))}
def bit (t : ℝ) (i : Bool) := if i then t else 1 - t
def adaptiveDuels (s C w) : Set ℝ := {g | ∃ r ∈ duelPairs s C, ∃ c : Bool → ℝ × ℝ, (∀ i, c i ∈ duelPairs s C) ∧
  ∃ E : Finset (Bool × Bool), g = ∑ e ∈ E, (bit r.1 e.1 * bit (c e.1).1 e.2 - w * (bit r.2 e.1 * bit (c e.1).2 e.2))}
def fixedDuels (s C w) : the same set with c constant
def rootVal (s C w x) := leaf s C (pUp s x) (w * pDn s x) + leaf s C (1 - pUp s x) (w * (1 - pDn s x))
```

**Theorems** (0 < s, 0 < C)
1. `adaptiveDuels_isGreatest` (0 < w): `IsGreatest (adaptiveDuels s C w) (sSup (rootVal s C w '' Icc (-C) C))`, and the supremum is attained.
2. `fixed_lt_adaptive`: `∃ g ∈ adaptiveDuels s C 1, ∀ f ∈ fixedDuels s C 1, f < g`.
3. `adaptive_eq_fixed` (Phi(−C+s/2)/Phi(−C−s/2) ≤ w): `∀ g ∈ adaptiveDuels s C w, ∃ f ∈ fixedDuels s C w, g ≤ f`.
4. `no_single_strategy`: no choice of (r, c) attains the greatest value for every w ≥ 1.

**Proof in steps**
1. *Leaf.* For u, v > 0 and any pair in `duelPairs`, each of the four events of one bit is at most `leaf`. Empty and full are clear. For one winner use monotonicity of Phi in a and b, then g′ has the sign of log(u/v) − s·y, so g is monotone on each side of the clipped point. "B wins" is "A wins" at −y (`Phi_neg`). Attainment: take the maximising event.
2. *Root.* `leaf` is a maximum of linear functions of (u, v), hence convex and homogeneous. For fixed Q, G is convex in P and G(P,Q) ≥ G(Q,Q). So G(P₂,Q) ≥ G(P₁,Q) for Q ≤ P₁ ≤ P₂. The same holds in Q. Exchange names if a < b.
3. *Existence.* `rootVal` is continuous on a compact interval. To avoid the continuity of the clip, write `leaf` as the maximum of g over the compact set I and use attainment on I × I × I.
4. *Fixed value at w = 1.* The likelihood ratio of two fixed bits increases in each bit. So the useful events are empty, full, one bit, AND, OR. AND: `prod_Phi_shift_le` with T = 2 gives a common t; also show that t lies between x and y (monotonicity of Phi). OR is AND after x ↦ −x. One bit: p − q ≤ p(0) − q(0) = p(0)² − q(0)². The maximum over t in I exists.
5. *Strict gap.* Section 1.5. It needs p/q strictly decreasing (φ/Φ strictly decreasing), p − q strictly smaller at C than at 0 (derivative φ(x+s/2) − φ(x−s/2) < 0 for x > 0), and P + Q > 1 (`Phi_neg`).
6. *Large ε.* Section 1.6.
7. *No single strategy.* Section 1.7. Take w slightly below e^{2L}: only the transcript with ratio e^{2L} gives a positive value.

**Row model (optional).** Rows in [0,1], `blockScores` and `winProb` with K = 2 and σ = z/N. Needed: `winProb σ n 0 = Phi ((n 0 - n 1)/(√2 σ))`. I did not find this lemma in the library. `gaussianReal_conv_gaussianReal` gives it. Realise a lead x by constant shared rows (1/2 ± x/(2C)) and the patient by 0/1 rows.

**Helpful lemmas:** `Phi_neg`, `Phi_strictMono`, `continuous_Phi`, `hasDerivAt_Phi`, `Phi_pos`, `Phi_lt_one` (`Probit.lean`); `prod_Phi_shift_le`, `strictMono_add_ratio`, `phi_mul_lt_Phi_sq` (`StoppingTimeOnly.lean`); `blockScores`, `panelValues_isGreatest` (`GaussianWinnerAllScores.lean`); `winProb` (`GaussianVote.lean`).

**Minimum deliverable:** theorems 1 and 2 for `duelPairs`, with the docstring stating the row model and citing 1909.13830, Theorem 4 and Lemma 6.4. Main cost: step 2 and the event cases of step 4. The strict gap itself is short.

**Wording for the docstring:** "small exact answer; the gap between adaptive and fixed composition is known for bounded-range mechanisms". Do not claim that the source papers use this mechanism or that their accounting fails.

## 7. Not read or not checked
- The proof of Lemma III.1 (Appendix D) in 2511.13502v1; the last third of v4.
- The last parts of 2602.15815v2 and 2602.06756v1; the full proof of Theorem 4 in 1909.13830.
- The 2019 thesis (abstract through a search result only); 2402.06701 (search result only); no citation list of 1909.13830; no OpenReview, ePrint or Google Scholar. One search aimed at Zenodo and GitHub gave nothing relevant. I did not open pith.science or any personal page.
- No Lean was run. The champion statement in 1.9 is numerical for one parameter set.
