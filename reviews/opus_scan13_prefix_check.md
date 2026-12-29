# Referee check of round 13: patient-level privacy of noisy thresholded prefix counts (Claude Opus 5.6, 29 December 2026)

> Note for this repository: this is the original text of the review. It is an independent review by a separate instance of the model family that chose the targets and coordinates this work. The candidates under review came from a search by a different model (gpt-6.3-astra); the Lean proofs were written later by that model. The scouting notes and brief files that the review names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. A short list of the claims is `reviews/claims_scan13.md`; the claim names of the review differ from the theorem names of the final document `docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md`. Claims that are not in the final document were not used, and this repository makes no statement about them. Where a later report `reviews/opus_scan13_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: claude-opus-5-6, independent instance, review-only.

Scripts (own code): `scratch/night13/opus_s13_prefix/` (`search.py`, `finite.py`, `mp.py`, `extra.py`; `printed.md` has the statements).
Order of reading: both source papers were read as HTML first. The task message had already given the claim. The scout's script was read but not reused.

## 1. Verdicts

| Part | Correctness | Prior art |
|---|---|---|
| A. Theorem 2 of 2612.23651v1 (account level) | stands (re-derived) | KNOWN (Gaussian sparse histogram) |
| B. Formula, removal of `h` whole accounts (`L=k`) | FULLY PROVED (paper proof checked by hand, not in Lean) | `h=1`: KNOWN. `h>1`: FOLLOWS EASILY |
| C. Formula, one patient in `h` refilled accounts (`L=2k`) | FULLY PROVED under the modelling choices of Section 3 | whole curve NOT FOUND; as a result it FOLLOWS EASILY |
| D. "Least valid delta for all background counts" | correct as a supremum. Often not attained (Section 5) | - |
| E. The numbers 5.95e-7 and 1.33e-4 | reproduced by two methods | - |
| F. "No finite threshold at sigma=8 meets 1e-6 for that patient" | correct | FOLLOWS EASILY (plain Gaussian calibration) |

Depth: a remark with a small exact answer. It is not a result that the field would cite for its mathematics. The useful sentence is the modelling one: deletion inside capped accounts has sensitivity `h*sqrt(2k)`, not `sqrt(k)`.

## 2. What the paper does

2612.23651v1, Algorithm 2 (DP-Prefix-User), for one epoch:
- For each account, collect the block prefixes of all its queries that are not in the shared cache `S`. Keep the `min(k,|P|)` shortest ones.
- `c(p)` is the number of accounts that kept `p`. An account counts once for each prefix.
- Only prefixes in the union (count at least 1) get noise `N(0,sigma^2)`.
- Release the pairs (prefix, noisy count) with noisy count `> tau`.

Theorem 1 (query level). Neighbours: add or remove one query. Hypotheses: (i) the Gaussian mechanism with l2 sensitivity `sqrt(k)` is `(eps, delta_G)`-DP; (ii) `Pr[1+N(0,sigma^2) > tau] <= 1-(1-delta_tau)^(1/k)`. Conclusion: `(eps, delta_G+delta_tau)`-DP.
Theorem 2 (user level). Same `sigma`, `tau`. Neighbours: add or remove ALL queries of one user. Same conclusion for Algorithm 2. The paper omits the proof and refers to Theorem 1.

The paper makes no claim about a person who appears inside several accounts. So the claim of the scout is about a different unit. It does not contradict the paper. The paper does not specify the tie rule among prefixes of equal length.

The account guarantee stands. With `a = q_1^i >= 1-delta_tau` the divergence is at most `1-a+G <= delta_tau+delta_G`, in both directions (Section 6, step 3).

## 3. The two adjacency relations and the modelling choices

Let `K(u,D)` be the set of at most `k` keys that account `u` keeps.
- Whole accounts: `D'` is `D` without all queries of at most `h` accounts. Each key changes by 0 to `h`. The total change is at most `hk`, with one sign. Then `L=k`.
- One patient with refill: `D'` is `D` without all queries about one patient. These queries lie in at most `h` accounts, and `K(u,D')` is computed again. Each affected account loses at most `k` keys and gains at most `k` keys. Losses total at most `hk`, gains total at most `hk`, and each key changes by at most `h`. Then `L=2k`.
- "All background counts": the supremum over all finite data sets, with any number of unaffected accounts on each key and enough different keys.

Is the patient relation natural? Yes for clinical notes: the account is a clinician and the protected person is the patient. Our choices, not the paper's:
1. A public bound `h` on the accounts of one patient. The mechanism does not enforce it.
2. Every query belongs to at most one patient (or all queries that mention the patient are deleted).
3. Fixed epoch membership. The paper defines an epoch by a number of arrivals. Deletion of queries can then move later queries into the epoch. The formula does not cover this.
4. A public and equal cache `S`, one epoch, no eviction and no composition.
5. A fixed tie order, or arrival order. Ties can be avoided: put public one-block parents in `S` and let the reserve prefixes be longer than the patient's.
6. The worst case is strong: the patient fills all `k` places in each of the `h` accounts, and each account has `k` reserves. Without reserves, `L=k`.

The case `L=2k` is the same as replacement of `h` capped sets. So "refill" is the known fact that a cap turns a deletion into a replacement.

## 4. The formula: upper bound

Notation: `q_c = Phi((tau-c)/sigma)`, `B = min(q_1^h, q_h)`, `G_mu(e) = sup_S [P(S)-exp(e)Q(S)]` for `P=N(mu,1)`, `Q=N(0,1)`.
For a pair of data sets let `a` (`b`) be the probability that no key that exists only in `D` (only in `D'`) is released.
`F(a,b,mu) = 1-a+a*G_mu(eps+log(b/a)) = 1 - int min(a p, e^eps b q)`.

I checked each step of the scout's proof by hand.
1. Common keys: the thresholded release is a function of the unthresholded noisy counts. So `F(a,b,||d||/sigma)` is an upper bound. Correct.
2. `log q_c` is concave, so `log(q_c)/c >= log(B)/h` on `1..h`. Hence `a >= B^(u/h)` for exclusive mass `u`. The largest sum of squares for the mass `mh+r` is `mh^2+r^2`. Correct.
3. Rounding `u` to a multiple of `h`. On a chord `mu` is linear in `u`, and `H'/a = lambda*Phi(x)-s*phi(x)`. At a stationary point `lambda = s*phi(x)/Phi(x) > -s*x`, so `x'>0`. The ratio `phi/Phi` decreases, so the point is a strict minimum. The maximum is at an endpoint. Correct. This is the only step with real content.
4. For fixed `t=i+j` the largest `i` is best when `eps >= 0`. My independent proof for the swap `(a,1)` against `(1,a)`, `a=e^-l`: at `eps=0` the two values are equal. The derivative of the difference in `gamma=e^eps` is `a*Phi(-(m-l/mu))-Phi(-(m+l/mu))` with `m=mu/2+eps/mu`. It is `>=0`, because `phi(m+l/mu)/phi(m-l/mu) <= a` and `Phi(-x)/phi(x)` decreases. Correct.

No gap was found. Two details are short in the note: `a` can be the weight of either side in step 3 (allowed, the overlap is symmetric), and step 4 needs `eps>=0`.

Tests with my own programs:
- `search.py`: exhaustive over all exclusive masses `(u,v)`, integer partitions and best sums of squares, both directions, not only multiples of `h`. 24000 random settings with `k<=4`, `h<=5`, `sigma` in 0.22 to 20, `eps` in 0 to 8. Violations: 0.
- `finite.py`: exact divergence of the released vectors with FINITE background counts, by nested quadrature with the atom "not released". Random account sets, `k<=2`, `h<=3`, at most 3 common keys, local search over the background. 8400 evaluations. Largest (found minus claimed): 1.7e-15.
- `extra.py`: for `h=1`, `L=k` the formula equals the printed Lemma 2.7 of 2412.10357v1 in 20000 settings (difference 0).

## 5. The formula: lower bound, attained or not

Data sets: each exclusive block of mass `h` is one key kept by all `h` accounts (if `B=q_h`) or `h` keys kept by one account each (if `B=q_1^h`). Each common block is one key kept by all `h` accounts and by `n` unaffected accounts. Let `n` go to infinity. The value tends to the formula. So the formula is the least valid delta.

Attained or not (this is missing in the note for the general case):
- Maximiser `t=L` (no common key): attained.
- Maximiser `t=L-1` (one common key): attained for finite large `n`. The best test is a half-line, and "not released" lies completely on one side of the cut. Checked: the gap is 0 (rounding) from `n=11` at `sigma=2, tau=12, eps=0.3`.
- If every maximiser has `L-t>=2`: only a supremum. The atom of one key then merges points on both sides of the cut, and this loses a positive amount. Example `k=2,h=1,sigma=3,tau=14,eps=0.5`: gap 2.5e-2 (`n=8`), 1.1e-3 (`n=14`), 3.5e-6 (`n=18`), 4.9e-10 (`n=22`).
- So the value 1.33e-4 (`t=0`, eight common keys) is a supremum that no finite data set attains. The value 5.95e-7 (`t=L`) is attained.

## 6. Numbers

40-digit arithmetic, `eps=4`, `k=4`:

| Unit | sigma, tau | Exact delta | best t | Simple sum bound |
|---|---|---|---|---|
| one account | 8, 42 | 5.9507536e-7 | 4 | 5.9508e-7 |
| three whole accounts | 8, 42 | 2.1761673e-6 | 4 | 2.2202e-6 |
| one patient, one refilled account | 8, 42 | 5.9507536e-7 | 8 | - |
| one patient, three refilled accounts | 8, 42 | 1.3277337e-4 | 0 | 1.3495e-4 |
| one patient, three refilled accounts | 12, 64 | 9.1259488e-7 | 4 | 9.1894e-7 |

A direct integral of the hockey-stick divergence gives 1.3277337e-4 again.
The number 1.33e-4 is only the plain Gaussian profile at `mu=3*sqrt(8)/8`. The threshold and the new formula play no part in it.
Noise floor for `(4, 1e-6)` with `tau` to infinity: `sigma > 2.387` (one account), `7.161` (three accounts), `10.127` (patient with refill).

**The simple bound is within a factor 2.** Let `M = max(1-B^k, G_{h sqrt(L)/sigma}(eps))`. Then `M <= delta* <= (1-B^k)+G_{h sqrt(L)/sigma}(eps) <= 2M`.
Proof of the middle inequality: for each test `S`, `aP(S)-e^eps b Q(S) <= b G+(a-b)^+`. So `F <= 1-min(a,b)+G`, and `a,b >= B^k`.
So the accounting of the paper with the changed sensitivity is already enough in practice. The exact curve gains less than a factor 2 always, and at most 2 percent in the table.

## 7. Prior art

- 2202.01100v1 (Wilkins, Kifer, Zhang, Karrer; JPC 2024), Theorem 5.4: exact curve for one user with at most `C_u` groups, change at most 1 for each group. I read the setting and the restatement in 2412.10357v1, Lemma 2.7, with both directions. This is the claim for `h=1, L=k`. KNOWN. Step 4 shows that the third maximum of Lemma 2.7 is redundant for `eps>=0`.
- 2610.17249v1, Appendix B.3 (unnumbered paragraph): `K` records of one user. Gaussian part: `mu` becomes `K*mu`. Release part: `tau(K)` is the maximum over integer partitions of `K` of `1-prod(1-p_{k_i})`, `p_c = 1-Phi((theta-c)/sigma)`. The paper evaluates it by enumeration. Appendix B.2, Lemma B.1 combines the two parts as a product with `Bern(tau)` against `Bern(0)`. Not there: a cap `k` for each account, parts limited to `h`, the closed form by two extreme partitions, the trade-off between the two parts, changes of both signs.
- Gopi et al. 2020, Theorem 5.1 (as cited in 2610.17249v1; not read again): the same split "new keys" and "common keys", with a sum of two deltas.
- 2603.09167v2: weighted partition selection under Renyi DP. In the part that was read (about 88 percent, through a page summary) there is no exact delta and no refill.
- Closed form: FOLLOWS EASILY from log-concavity. Curve for `h>1` or `L=2k`: NOT FOUND as a printed formula. It follows from the known method with `h`-scaled shifts plus the rounding step 3.
- Searches: Gaussian sparse histogram with replacement, group size and multiplicity; partition selection with group privacy; DP-Prefix with several accounts; contribution bounding with refill; Lean, Zenodo and GitHub in the search terms. No match. pith.science returned "404" for 2612.23651.
- Not read: the PDF-only versions, OpenReview, ePrint, Google Scholar. I did not browse Zenodo or GitHub directly.
- Collision risk: medium. The next version of 2610.17249 could add it in one paragraph.
- In the library: no file on Gaussian sparse histograms or partition selection was found. `Selection/KeywordStability.lean` has the same idea (threshold `2r` when other notes take the free places).

## 8. Targets for Lean, ranked

Advice: set the full formula aside (long proof, less than a factor 2 of gain). If one file is wanted, take T1.

### T1 (recommended, low to medium priority): the refill rule within a factor 2

Data. `sigma>0`, `tau` real, `eps>=0`, `h,k>=1`. Finite disjoint key sets `A` (only in `D`), `A'` (only in `D'`), `C` (both). Integer counts `1<=c_p<=h` on `A` and `A'`, with sum at most `hk` on each. On `C`: positive counts `n_p, n'_p` with `|n_p-n'_p|<=h` and `sum |n_p-n'_p| <= 2hk` (this follows from the cap). The output on a key is `none` if the noisy count is `<=tau`, else the noisy count.
Statement.
(a) For every such pair, `hockeyStick eps M(D) M(D') <= (1-B^k) + gdpProfile eps (h*sqrt(2k)/sigma)`.
(b) If a `delta` is valid for all such pairs, then `1-B^k <= delta` and `gdpProfile eps (h*sqrt(2k)/sigma) <= delta`.
Corollary: `sigma` with `gdpProfile eps (h*sqrt(2k)/sigma) > delta` fails for every threshold.

Proof.
1. `sum d_p^2 <= h*sum|d_p| <= 2k h^2`.
2. `(log Phi)' = phi/Phi` decreases, so `log Phi` is concave. For `1<=c<=h`, `log q_c` is at least the chord between `c=1` and `c=h`. The chord divided by `c` is monotone in `c`, so `log(q_c)/c >= min(log q_1, log(q_h)/h) = log(B)/h`. Multiply over `A`: `a >= B^k`. The same for `A'`: `b >= B^k`.
3. The map "threshold on `C`" is a post-processing, so replace the common part by `P=N(d/sigma,I)`, `Q=N(0,I)`. For an event `E`, let `S` be its part with no release on `A` and `A'`. Then `M(D)(E) <= 1-a+aP(S)` and `M(D')(E) >= bQ(S)`. If `a<=b`: `aP-e^eps bQ <= a(P-e^eps Q) <= G`. If `a>b`: `aP-e^eps bQ = b(P-e^eps Q)+(a-b)P <= G+a-b`. So the difference is at most `1-min(a,b)+G`. Use step 2 and monotonicity of `G` in the shift.
4. For (b), first part: take `C` empty, and take `A` as `k` keys of count `h` or `hk` keys of count 1. The event "something in `A` is released" has probability `1-B^k` under `D` and 0 under `D'`.
5. For (b), second part: take `2k` common keys, `k` with counts `(n+h,n)` and `k` with `(n,n+h)`. Let `E` be the best half-space test for the shift with `|d|=h*sqrt(2k)`, intersected with "all noisy counts above `tau`". The lost probability under `D` is at most `2k*Phi((tau-n)/sigma)`, which tends to 0. `M(D')(E)` is at most the value without the threshold. So `delta >= G - 2k*Phi((tau-n)/sigma)` for each `n`. Let `n` grow.

Library lemmas: `hockeyStick`, `hockeyStick_le_iff` (`OneDirection/RandomShift.lean`), `gdpProfile` (`OneDirection/ImpliedParameter.lean`), `deltaGauss_mono` (`Selection/GaussianAboveThreshold.lean`), `hockeyStick_pi_gaussian_shift` (`Sampling/AveragedNotes.lean`; it needs `eps>=0`, which is enough here), `hasDerivAt_logPhi` (private, `Selection/StoppingTimeOnly.lean`).
Minimum deliverable: (b) second part and its corollary, then (a). The combinatorics of accounts to counts can be a separate lemma. Label: FOLLOWS EASILY.

### T2 (optional): one shared key, `h` whole accounts, exact and attained

All `h` accounts keep the same key, with background `n>=0`. The least delta over `n` and both directions is `max(1-Phi((tau-h)/sigma), gdpProfile eps (h/sigma))`. It is attained.
Proof. `n=0`: the direction `D` to `D'` gives exactly `1-q_h` (the output `none` has probability `q_h<=1<=e^eps` against 1). The other direction gives `(1-e^eps q_h)^+ <= 1-q_h`. `n>=1`: post-processing of one Gaussian with shift `h` gives `<= G`. Equality holds when `n+h/2+sigma^2*eps/h >= tau`, because the best test is a half-line above `tau`.
Short proof, but it has little content alone. Use it as a first lemma of T1.

### T3 (not recommended now): the exact formula for all `h,k,L`

It needs step 3 of Section 4 (stationary points on a chord), step 4, and negative levels of the Gaussian profile. The gain over T1 is less than a factor 2.
