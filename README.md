# DPLean

DPLean 是一个 Lean 4 库。它研究"带差分隐私的大语言模型训练"。库里的每一条定理都有机器检查的证明。

> **English summary.** DPLean is a Lean 4 + Mathlib library of machine-checked proofs about differentially private (DP) training of language models. Its focus is on privacy units that overlap (record, user or patient, annotator, hospital). It has 340 files and 11917 named theorems and lemmas, no `sorry`, and no axioms beyond the three standard axioms of Lean. Main contents: (0) answers to open statements in recent papers: a proof of Conjecture 12 of Lebeda, Regehr, Kamath and Steinke (arXiv:2405.20769; for the Poisson-subsampled Gaussian mechanism the remove direction dominates the add direction for every ε ≥ 0; **correction of 23 December 2026: an earlier public Lean proof exists**, in the [SOTA project of Continuable Intelligence](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy), dated 5 December 2026, and it uses the same tool, Ehrhard's inequality; our proof is independent but not the first), an extension to arbitrary random shifts, with corresponding worst-case bounds for adaptive, patient-level and multi-group training; a counterexample to the substitution conjecture of the same paper; a proof, for the hockey-stick divergence, of the stronger clone theorem of Feldman, McMillan and Talwar (arXiv:2208.04591) for all position-dependent adaptive ε₀-DP local randomizers, and a counterexample to its parametrised form (**correction of 23 December 2026: an earlier public proof exists**, by D. Stone, [dated 15 December 2026](https://drewstone.github.io/research/shuffling-stronger-clones/); it has the same main idea and a counterexample from the same family; it is not peer reviewed and we saw no formal proof of it; our proof is of 22 December and is checked in Lean); a disproof of Conjecture 9.1 of arXiv:2404.16706; the exact leading constant for each fixed ε₀ ≥ 0, and two-sided bounds for n ≥ 2, for the supremum of one user's mutual information with the shuffled reports over finite alphabets, with the other inputs fixed and all users independently applying the same non-adaptive ε₀-DP local randomizer; tighter accounting for a protected group inside a sampled patient and for fixed batch sizes with zero-out adjacency; **results of 23 December 2026** on random allocation (each example takes part in k uniformly chosen steps out of T) against Poisson sampling at the same rate k/T, for Gaussian noise: in the add direction the allocation has a strictly larger δ for every ε ≥ 0, every σ > 0 and every 1 ≤ k < T in one epoch (this answers a question in arXiv:2412.16802, which arXiv:2609.01944 had settled for small σ), while both directions of its Rényi divergence are at most the remove direction of Poisson sampling for all real orders α ≥ 3/2 and every k, T and number of epochs (also for every strongly Rayleigh sampling scheme), and the exact threshold order is 1 + (T−k)/(2k(T−1)) for every 1 ≤ k ≤ T/2 (3/2 for k = 1; machine-checked for k = 1 and T = 2k; for 2 ≤ k < T/2 the upper bound has a paper proof with an integer certificate, audited but not in Lean); for arbitrary independent noise with one law, the remove-direction comparison holds for all real orders α ≥ 2, and also for 1 < α < 2 if α(α−1)k(T−k)/T ≥ 2 (a part of open problem O5 of arXiv:2609.01944; for k = 1 a Rényi form of the add-direction comparison, for arbitrary noise, was posted one day earlier by Vats, Zenodo 25511848); a counterexample to Conjecture 6.2 of arXiv:2602.09338 on records that belong to several users; and counterexamples to two conjectures about optimal matrix mechanisms with several participations. Apart from Conjecture 12 and the stronger clone theorem, we did not find earlier proofs of these answers, but our literature search is not complete: it missed these two sources at first. (1) machine-checked counterexamples to the "for all ε, δ, T, p, K" statement of Conjecture 1 in the arXiv preprint of Charles et al., *Fine-Tuning Large Language Models with User-Level Differential Privacy* (arXiv:2407.07737v1; the published IEEE SaTML 2025 version does not contain this conjecture), and a sufficient condition for the one-step comparison at a fixed noise multiplier; we have not resolved the comparison in the practical parameter range. (2) A framework with a full proof of the Gaussian-DP composition theorem and its tightness, an exact (if and only if) form of amplification by sampling for the mixture experiment, and group-level DP-SGD bounds for several overlapping groupings. (3) Further theorems; most of them formalise known results or direct corollaries, and this README says which. Added on 23 December 2026 (afternoon): the exact value of the extraction risk under f-DP for an arbitrary prior, list budget and number of copies of the secret (an open question in arXiv:2608.27782; the upper bound is known, the attainment is our part), with a closed form under Gaussian DP; a convex-order comparison for Rényi divergences of Gaussian location mixtures, with corollaries for the batch size, for a fixed number of epochs, for samplers of a user with several records, and for Lemma 1 of arXiv:2407.07737 at real orders; and, for correlated noise with sampling, a three-step example in which adaptive inputs have a larger Rényi divergence of order 2 than every fixed input sequence (the adaptive reduction is stated as open in arXiv:2609.01944), with an order-2 comparison of two participation samplers of arXiv:2610.12712. Added on 23 December 2026 (evening): the exact Gaussian-DP parameter for every nonzero integer shift of a scalar discrete Gaussian mechanism; it is strictly larger than the parameter of the continuous Gaussian mechanism (Awan and Ramasethu, JMLR 2024, had already identified the failure of the value 1/σ for a shift by one). The exact pure-DP parameters of softmax sampling and of permute-and-flip on clipped scores; for V ≥ 3 candidates and 0 < D ≤ R, permute-and-flip is never worse in expected score at equal exact parameters if and only if D/R ≤ 1/2. For one step, ε = 0, K ≥ 2, 0 < p < 1 and δ > 0, the exact interval of δ in which Conjecture 1 of arXiv:2407.07737v1 fails. User-level one-run auditing bounds, which follow from known results, with an exact example: mechanisms that are a product of one channel for each user do not give the worst-case tail probability. Added on 24 December 2026: for an integer vector D with independent discrete Gaussian noise in each coordinate, the GDP parameter is at most √(∑ᵢ μ(abs Dᵢ)²) ≤ Δ₂ · μ*, and the first bound is exact when one coordinate changes; and, for softmax decoding with truncation, the sharp threshold for nucleus (top-p) sampling: for a positive even number of candidates, 0 < b ≤ a and target mass 0 < π ≤ 1, neighbouring score vectors with disjoint nuclei exist if and only if π ≤ e^b/(1+e^b), where b is the scaled change of one score (for top-k with 1 ≤ k ≤ V/2 there is no such safe range; this follows directly from a known observation). Also added on 24 December 2026, all checked by Lean. For positive symmetric integer noise laws whose log-mass second difference does not decrease away from the centre, the cells of Gaussian quantiles get strictly shorter away from the centre, and the central window gives the exact GDP parameter for every nonzero integer shift (discrete Laplace and discrete Gaussian are instances; for discrete Laplace the value follows directly from known results). For an odd number of candidates (at least three), the sharp threshold for disjoint nuclei under the stated score bounds, with ties ordered freely. For at least two candidates, the exact worst-case pure-DP parameters of softmax sampling and of permute-and-flip over all vote histograms with n votes of which one person changes at most m. For pure user-level one-run auditing with two users, the exact largest tail probability for every common number of canaries k, every level and every ε ≥ 0; for k = 2, closed forms of the recursion bound and the cases in which it is exact; and five exact maxima for a 2 × 2 grid with a user guarantee ε₁ and a hospital guarantee ε₂ when 0 ≤ ε₁ ≤ ε₂ ≤ 2ε₁ (the hospital guarantee leaves the two middle tail maxima unchanged whenever ε₂ ≥ ε₁). The fixed-epochs comparison of removal moments for every real batch ratio r ≥ 1 with rq ≤ 1, with a form for two integer step counts. For every fixed real order α > 1, jointly constant sampling rates and noise multipliers are the unique minimiser of ∑ σ_t²/q_t² under a fixed number of steps, a fixed sum of rates and a bound on the sum of the one-step removal divergences. For aligned unit contributions and independent Gaussian noise, the circular participation sampler has no larger order-3 removal moment than the nested sampler when 1 ≤ K and 2K ≤ M. Added in the night of 24 December 2026, all checked by Lean (eighteen theorems; the document is docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md). One-run auditing: the approximate-DP bound of arXiv:2305.08846 as printed fails for two explicit low-threshold parameter sets and is valid for ternary guesses whenever the reference binomial tail is at most e^ε/(1+e^ε), with an exact criterion for failure; a user-level approximate-DP bound for the number of successful users, exact in three families (partly known); the exact upper tail for any number of users with two canaries each when the level is at least U + 2; the exact two-sided tail; for two privacy units on a K × L grid, the exact critical hospital budget below which the largest mean decreases, a redundancy criterion for two users, and closed forms for the 2 × 3 grid; nine closed forms for a 2 × 2 × 2 box with patient, hospital and annotator guarantees. Truncated decoding: the worst-case profile of nucleus sampling above the failure threshold (an upper bound for each vocabulary, and the least upper bound over all finite vocabularies when a ≥ 2b), with a floor (1−π)/π that does not vanish as the score sensitivity tends to 0; three regimes for min-p sampling. Private prediction by mixing: a Rényi constraint at one fixed order around a public law gives no uniform bound between neighbouring outputs; the inequality of Theorem 5.1 of arXiv:2403.15638 (case without subsampling) as printed fails for one rational parameter set, a two-order condition repairs it, and the default subsampled configuration is not refuted; two counterexamples for arXiv:2507.04531 under the deletion reading, with two valid repairs. Two-level sampling (hospital, then patient) against flat sampling: at hospital level the two (ε, δ) curves cross exactly once on ε ≥ 0, while the removal-direction Rényi and KL divergences are always larger for two-level sampling; at patient level the exact supremum over all hospital sizes and all clipped gradients is h·δ_u(ε), strictly above the flat worst case for ε > 0 (partly known); the inequality of Theorem 4.1 of arXiv:2205.01556v1 as printed fails for one parameter set; two counterexamples to Theorem 2 of arXiv:2509.25906v2 with the count probability that the theorem defines, one of which also refutes v1 under the participating-client-sum reading of its aggregation rule. Vector discrete Gaussian: the composition bound is not exact when two or more coordinates change, the constant Δ·μ* is never attained for Δ > 1, and for integer Δ and σ ≥ Δ√(1 + ln Δ/9) the least GDP parameter valid for the whole integer sensitivity ball is the one-dimensional μ(Δ). The five "fails as printed" statements are theorems about Lean definitions; that the definitions match the papers was checked by a second model, not by Lean, and a person should compare them with the papers before any outside use. Added later in the night of 24 December 2026, all checked by Lean (twenty-nine theorems in twenty-eight files; the document is docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md). One-run auditing against a whole privacy curve: a ceiling on the power of every valid audit; the family of inequalities of Theorem 9 of arXiv:2410.22235 gives the exact maximum for continuous symmetric trade-off functions (partly known); the infimum over ε of the pairwise bounds is valid but not always exact. Decoding: a closed upper bound for the profile of top-k truncation for V/2 < k ≤ V, sharp at a fixed ratio k/V for a wide box, and the full profile of min-p truncation in a stated range; the exact supremum of δ for T adaptively truncated tokens at large ε; the least uniform cost 2kb of releasing one of k noisily selected candidates by a second softmax. Three inference mechanisms: the one-token bound of Theorem B.3 of arXiv:2501.19287v1 as printed fails for explicit parameters and no universal constant can replace 4 (no violation of the reported total budgets was found); for limited-domain voting with one moved vote, the Gumbel scale 1/ε of the public code gives no per-token guarantee in stated instances, and the scale 2/ε with a calibrated null score is sufficient; for a patient with r documents the least safe keyword threshold is 2r. Multi-step two-level sampling: for one hospital with a schedule that is independent of the data and the noise, the exact patient-level supremum is an average of ordinary DP-SGD curves over the participation count (partly known); the server guarantee of Equation (8) of arXiv:2401.16251v3 as printed fails for one parameter set under independent client selection; the hospital-level order in total variation reverses between 1 and 100 steps, and for two steps the two curves can cross at least three times. Users across silos and patients with many records: clipping a whole silo update gives user sensitivity 2C, so the printed inequality for the baseline ULDP-NAIVE of arXiv:2308.12210v3 fails for a family of parameters (partly known); as the number of records K grows with rate m/K the privacy curve converges while the removal-direction Rényi divergence of each order above 1 diverges; the curves for K and K + 1 records cross exactly once. Integer noise: for l2 sensitivity 2 the worst integer shift in dimension up to three is a coordinate axis, for every σ; a sum of n ≥ 2 discrete Gaussians is strictly less private than one discrete Gaussian of the same variance, with an exact parameter for large noise; Theorem 1 of arXiv:2102.06387v4, read without a lower limit on σ/γ, fails for one parameter set with very small noise; Theorem 1 of cpSGD (arXiv:1805.10559) as printed fails for two parameter sets, with an exact criterion (partly known). Label privacy: the printed pure label-DP constant of Theorem 3 of arXiv:2505.18407 holds when the feature distance at every prompt is at most 1 and the estimate is the maximum-likelihood estimate in the ball, and fails for explicit parameters under three weaker readings; exact curves for annotator, patient and joint units when randomized response on labels is followed by a GDP training step; the released minimiser of label-only objective perturbation has exactly the label privacy curve of a Gaussian mechanism. Gaussian mechanism: with an attained sensitivity, the classical calibration is valid for every δ in (0, 1) exactly when ε ≤ 3.78686…; the per-token guarantee of PeCL (arXiv:2509.12958) as printed fails for stated parameters, and one common noise scale calibrated to the smallest budget repairs it; for the release of the norm of a noisy vector, a local amplification factor holds for all inputs exactly at Rényi orders up to 2; the necessary scale σ ≥ Δ/√(2ε) holds exactly for δ ≤ 1/2 − e^ε Φ(−√(2ε)), so the range of δ printed in Theorem 4 of arXiv:1805.06530 (v1, v2) is too wide for ε above about 0.2163 (a small correction; every counterexample has δ > 0.18295; partly known). The nine groups of "fails as printed" statements of this set are theorems about Lean definitions and depend on stated readings of the papers; a person should compare them with the papers before any outside use. Added as a ninth round on 24 December 2026, all checked by Lean (nine theorems in nine files; the document is docs/两级抽样的分配、标注者的标签、用户级审计与私有选择.md). Two-level sampling with a fixed total rate: at patient level a larger hospital rate is never worse, for every number of steps and every ε ≥ 0, so flat sampling is best; for one aligned hospital pair the order depends on the measure. A fixed against a random number of participations with the same mean: with full record sampling the two patient-level curves cross exactly once (partly known from option pricing). The server guarantee of Equation (8) of arXiv:2401.16251 (v1 to v3), read for the realized divisor of Algorithm 3, fails as printed for three stated parameter sets, all far from the training settings of the paper. One annotator as the privacy unit: the exact minimax risk of a proportion estimate does not depend on the number of labels for ε ≤ log(3 + 2√2); the exact least worst-case expected number of wrong pair labels for the release of a ranking. User-level one-run audits: the exact largest mean score under approximate DP for at most four canaries for each user or for large ε; with three canaries for each user and e^ε = 3, no fixed offset makes the product of the all-correct channels optimal for all numbers of users. Private choice of the number of keywords: the inequality of Theorem A.11 of arXiv:2602.14374v1 as printed fails for stated parameters, and the scale 4/ε, which is already in earlier work, repairs it. Softmax on clipped scores: inside the box a dominating pair for all signs of ε exists exactly for V = 2 and a = b. Added as a tenth round on 24 December 2026, all checked by Lean (fourteen theorems in fourteen files; the document is docs/归属上限与调参、合成文本、联邦训练与文本私有化.md). Units: contribution caps for patients, clinicians and hospitals at the same time, with exact constants for nested ownership and an unbounded family for crossing ownership; the exact change for one clinician when the notes of each patient are averaged. Private tuning with a random number of runs: the exact pure-DP parameter for a patient with many records, and the exact approximate-DP profile for a geometric number of runs (a small saving at common parameters). Tests of printed guarantees, each for a stated version, reading and parameter set: Theorem 3 and Theorem 1 of arXiv:2510.10990v1; an intermediate guarantee in the proof of arXiv:2606.00342 (not its final output); Theorem 1 of arXiv:2507.09990v1; Theorem 4.1 of arXiv:2509.08195v1; Theorem 5.2 of arXiv:2605.08443v1 for one call; Theorem 3 of arXiv:2410.08027v1; Theorem 4.1 of arXiv:2505.05922. These inequalities fail as printed; the examples are constructed and are not attacks on trained models; public machine reviews already questioned three of them, and most repairs follow from known results. The winner of a noisy vote: a saving for a fixed number of candidates and no saving over all numbers of candidates. The exact largest probability of a correct guess of one secret after adaptive private questions; the upper bound of Theorem 1 of arXiv:2612.07555v2 is valid. Added as an eleventh round on 25 December 2026, all checked by Lean (ten theorems in ten files; the document is docs/数据处理、误差反馈、模型合并与推测解码.md). This round has no audit by a different model yet; independent instances of the same model family made the audits. Error feedback for clipped private SGD: a stored gradient can be released late in one step, so the noise condition of Theorem 3.7 of arXiv:2311.14632v2 fails as printed for stated parameters, for fixed-size batches, all iterates visible and a constructed loss, and no absolute constant repairs it; a valid account for independent participation. Merged local models: the least valid Gaussian DP parameter √((T-1)+1/N)/σ if only the merged model of N hospitals with T private local steps is released; Theorem 4.6 of arXiv:2407.19286v2 fails as printed if its auxiliary values are the hidden local states (the objection itself is known, arXiv:2101.11693). Speculative decoding with a public draft model: the exact worst-case leakage of the accept bit and of a rejected draft token, for every ε ≥ 0. Further tests of printed statements, each for a stated version, reading and parameter set: Proposition 3, footnote 5 and Proposition 6 of arXiv:2403.13041v4 (near duplicates, standard scaling); equations (31) and (32) of arXiv:2603.00811v1 (noisy maximum scores); Proposition 4.1 and Algorithm 1 of arXiv:2506.08347v3 (clipping by frequency); Lemma 4.5 of arXiv:2310.03104v2 (a small difference) and Proposition 3.1 of arXiv:2306.08173v2 (contrastive losses). The examples are constructed and are not attacks on trained models. Added as a twelfth round on 25 December 2026, all checked by Lean (thirteen theorems in thirteen files; the document is docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md). Like round eleven, this round has no audit by a different model yet. Most of these theorems are about what training programs do, not about printed guarantees: the exact or worst-case change of the clipped sum if it is rounded to few bits before the noise, if gradients are multiplied by weights that depend on other records before the clip, or if a mixture-of-experts capacity is counted over the batch; a sampling rate 1/⌈N/B⌉ computed from the private size, for which no account that sees only rate, noise and steps is valid at a jump; reward baselines in clipped policy-gradient training; the exact curve when a private judge selects one of n hidden public candidates; a dichotomy in ∑ T_j q_j² for model versions that are published for ever; the exact cost of early stopping when only the stopping time is published; AboveThreshold with Gaussian noise (a budget that grows like √(log T), and no guarantee free of T for unbounded queries). Progress on three open questions of round eleven: the least valid parameter T/(σ√(T+N-1)) of merged local models with nonexpansive clipped steps, with a convex two-dimensional example whose clipped step is expansive; the threshold H = C₂ below which the transcript of error feedback with two clip radii is a function of a DP-SGD run with clip norm C₁+H (batches of a fixed size, one record exchanged); an account for speculative decoding with visible rejected drafts for every number of tokens, and the exact value for two tokens in a range. Three printed statements are tested, each for a stated version and reading, with what stays valid: Proposition 12 of arXiv:2411.05733v1 (class weights from private labels), Theorem 1 of arXiv:2509.08804v1 (true for same-direction queries and at the parameters of its experiments), and again Theorem 3.7 of arXiv:2311.14632v2. Round 13 (29 December 2026; the proofs were written by a second model, gpt-6.3-astra, and each file was audited by independent Claude Opus instances) adds ten small exact answers: for Theorem 1 of arXiv:2509.08804v1 the printed inequality holds at threshold 0 for queries in [0,1] and fails as printed for thresholds above about 0.1623 at very large parameters; the exact privacy profile of a fixed noisy reference; exact sensitivities of a load-balancing term and of a token-budget batch; two size-dependent sampling-rate rules under endless releases (finite against infinite on a worst-case schedule); a remark on the user count printed in Theorem 3.2 of arXiv:2311.03797v1 (one stated reading; Proposition 3.6 of that paper, with a larger constant, is not affected); the patient-level sensitivity of reward whitening over a batch; the exact value for three or more tokens of speculative decoding in a range; and the exact worst case at Rényi order two of selecting two positions at once with product weights (one term of the accounting of arXiv:2612.33609v1, whose bounds stay valid). Round 14 (29 December 2026, the same division of work) adds eight more: the exact privacy profile of the Gaussian noisy arg-max over K candidates when one unit changes every score by at most a bound (a maximum over two-level configurations; the worst family was already printed as an example in arXiv:2605.29388v1, and arXiv:2503.10945v3 lists the general question as open), with a version for means over a validation set; the exact unit-level pure cost, twice the maximum cut of the unit's comparison graph divided by the noise scale, of Laplace objective perturbation for scores from pairwise comparisons when one unit changes its labels (setting of arXiv:2611.13485v1, whose Proposition 1 stays valid); a two-query example for a per-record privacy filter in retrieval with noisy votes (the sentence after Theorem 1 of arXiv:2511.04332v1, one stated reading; Theorem 1 is not affected); the least pure parameter of a damped-acceptance repair of speculative decoding for at least four tokens; the exact sensitivity of successive token-budget batches; an example at the level of the released update for frequency-based clipping (Corollary 4.1 of arXiv:2506.08347v3 at order two, two stated readings; Theorem 4.2 is not affected, and we have no violation at the sampling rate of the experiments); the exact condition under which patient sampling is never worse than note sampling before a degree cap (projection of arXiv:2611.38585v1); and an upper bound for reward whitening with a positive stabiliser. Round 15 (30 December 2026, the same division of work; each result is added when its audit is complete) adds: the exact privacy profile of two Gaussian comparisons on one private validation set when the second pair may depend on the first winner, the exact profile of the fixed schedule, a strict gap between the two at ε = 0 for all positive parameters, equality above an explicit threshold, and the fact that no single choice of comparisons is the worst at every ε (the recursion and the gap for bounded-range mechanisms are in arXiv:1909.13830v2; the size of the gap is small). It also adds a pure group-amplification lemma for a hidden batch of fixed size (the hypergeometric mean of the ratio for each count, a version for a batch that is reused, and a strict gap between fresh and reused batches), with its exact instance for the Gaussian release of the set of the m best candidates; and a two-round example for the choice of the trained low-rank factor by a score that uses the curvature of the private mini-batch (the argument of Theorem 1 and Appendix D of arXiv:2605.05769v1 under one stated reading; the privacy of the gradient updates is not affected), with an accounting rule for a noised curvature vector. A further file gives the exact largest probability that all r guesses are correct in an audit with one run when the same release has a patient-level (ε, δ) guarantee and a pure hospital-level guarantee (a root equation, a closed form, attainment, and the exact conditions under which the joint test is strictly stronger than each single test). A file on a binary teacher vote gives the exact profile, a moment bound and the least pure parameter of the released noisy label, and a numeric example for a data-dependent charge (Section 3.2, equation (2), of arXiv:2605.26802v1 under one stated reading; the data-independent charge stays valid). A file on a federated merge that projects noisy low-rank updates onto a leading direction (rank one) proves that the worst-case patient profile is exactly the Gaussian profile at √(Σ kᵢ²)/σ, so the projection saves nothing in the worst case, and that a noise variance of order 1/K cannot hold with one constant for all K (Theorem 1, equation (18), of arXiv:2608.03267v1 under one stated reading; the guarantee from ordinary local accounting stays valid). A second audit file gives the exact largest success probability of an audit with one run when exactly h of n candidate patients are included (a uniform subset of fixed size, exchange adjacency, every non-trivial threshold, with attainment), and a two-patient example that shows why a bound for independent secrets cannot be used with the add/remove parameter of such a design. A completion of the leaderboard theorem of round 14 gives the exact pure cost of releasing only the centred scores (a balanced cut in place of twice the maximum cut), with the cases in which centring saves nothing, and the cost of the ranking alone as a supremum that no fixed schedule attains. A file on one step of zeroth-order private training proves that hiding the random Gaussian direction leaves the worst-case profile at one ε unchanged exactly when the range of the common sum is at least |k/2 − εσ²/k|, that it is strictly better otherwise, and that the possible gain is at most of order 1/d. A short file gives the exact sensitivity of successive token-budget batches when every batch has the same number of rows. A further file gives the exact, attained ceiling of the joint patient and hospital audit when the test allows a fixed number of wrong guesses. Another file treats a pure record-level and a pure patient-level guarantee at once, when each patient has k records: the record-level guarantee sharpens the audit exactly when e^η exceeds a threshold near 2e^{kε/2}, which is below the group-privacy value e^{kε}. A file on audits that include a uniformly random half of the candidates gives two valid corrections that need no new training run (a conditioning factor 4^h/C(2h,h), and a random matching drawn after training), an exact six-candidate example, and the exact value of full recovery in several hospitals with fixed quotas. A further file shows by exact examples that an audit calculation restricted to error laws that are monotone in the number of errors can give an invalid ceiling when a group-level guarantee has slack, and it bounds an auditor who reports only on some runs. A short file compares two audit designs for perfect guesses: for an exchange claim a uniform split of fixed size is never worse than pairs, and for an add/remove claim independent fair bits have the smallest ceiling among all priors. A file on the certified removal of a patient gives the least slack that one release needs when the retrained model is ambiguous: 1 − 1/N for N deterministic targets, 1 for infinitely many, and an explicit least density for an interval of unit-variance Gaussian targets. A file on accounting for correlated noise bounds the second moment of an importance-sampling estimator of the privacy profile of a Gaussian mixture and bounds the profile itself without sampling; the gain is large for few noise bands and absent for strongly overlapping modes. A second file on removal shows that, when only a residual bound for each step is known, adaptive Gaussian release noise does not beat independent noise: the usable variance caps are exactly those with Σ r_t² ≤ μ²·V. For a private decoder that selects k of m positions in one draw, the order-two selection cost is at most 2·min(k, m−k)·log cosh(t/2), and the least pointwise constant is e^(t·min(k, m−k)). The text below is in simple Chinese.

这份文档用简单的句子。每个句子只说一件事。每个术语只定义一次。读者需要大一的微积分和概率论。读者不需要学过 Lean，也不需要学过差分隐私。

---

## 1. 先读这一节

这个仓库有四类内容。请分开读。

| | 内容 | 我们做了什么，文献里有什么 |
|---|---|---|
| 第一类 | 几个公开猜想和公开问题的答案（第 3 节） | 我们证明了一篇会议论文的猜想 12，并且证明了洗牌模型的"更强的克隆定理"。我们否定了另外几个公开的陈述。**更正（2026 年 12 月 23 日）：猜想 12 和更强的克隆定理都有更早的公开证明，见第 3 节的两个更正。** 对其余的陈述，文献检查没有找到更早的证明或者反例 |
| 第二类 | 一个预印本里的猜想的反例（第 4 节） | 我们证明了一篇预印本的猜想 1 的全称陈述不成立。这次文献检查没有找到这个反例。请注意：这篇论文的正式版本里没有这个猜想 |
| 第三类 | 框架和它的核心定理（第 5 节） | 我们用 Lean 证明了一些已知的定理和它们的推论。5.3 节列出了调研没有找到机器检查证明的结果 |
| 第四类 | 多重分组和后训练的定理（第 6 节） | 大多数是已知结果，或者是已知结果的直接推论。只有几条小的陈述，我们没有在文献里找到 |

全部代码的状态：

- 340 个 Lean 文件，大约 238900 行，11917 条有名字的定理（包括辅助的引理；注释里的词不算）。
- 没有 `sorry`（`sorry` 是 Lean 里"先跳过证明"的记号）。
- 没有额外的公理。每条定理只依赖 Lean 的三条标准公理。第 7 节说明怎样自己检查这两点。

**"没有找到"的意思。** 这份文档多次说"我们没有在文献里找到"。它的意思只是：我们在 2026 年 12 月 21 日到 23 日做的几次检索没有找到。这些检索不完整：它们已经两次漏掉更早的来源（猜想 12 和更强的克隆定理）。所以我们不说"第一个"，也不说"新定理"。

---

## 2. 背景

### 2.1 差分隐私

一个训练算法读一个数据集，然后输出一个模型。算法里有随机性，例如噪声。所以每次运行算法，得到的模型可能不同。这些随机的结果有一个概率分布。我们把它叫算法的**输出分布**。

先选定要保护的数据单位。例如：一个病人的全部记录。取两个数据集 `D` 和 `D′`。`D′` 比 `D` 多一个单位的数据，或者少一个单位的数据。这样的两个数据集叫**相邻**的数据集。算法在 `D` 上的输出分布叫 `P`。算法在 `D′` 上的输出分布叫 `Q`。

设 `ε ≥ 0`，`0 ≤ δ ≤ 1`。算法是 **(ε, δ)-DP** 的，如果对每一对相邻的数据集和每一个事件 `S`，下面两个不等式都成立：

```
Q(S) ≤ e^ε · P(S) + δ
P(S) ≤ e^ε · Q(S) + δ
```

DP 是"差分隐私"的缩写。这两个不等式限制了一个观察者用输出区分 `D` 和 `D′` 的能力。所以观察者很难知道那个单位的数据在不在数据集里。

- ε 和 δ 越小，保护越强。ε 或者 δ 很大的时候，保护很弱。
- `δ = 0` 的情况叫**纯 DP**。
- `ε = 0` 的时候，定义变成："`P` 和 `Q` 在每一个事件上的概率最多相差 δ"。

**高斯 DP**（μ-GDP）是另一种隐私保证。它用一个非负的数 μ 表示保护的程度。它的意思是：区分两个相邻的数据集，不比区分两个正态分布 `N(0, 1)` 和 `N(μ, 1)` 容易。μ 越小，保护越强。

### 2.2 DP-SGD 和噪声

DP-SGD 是最常用的带 DP 的训练算法。这里说的是用独立抽样的 DP-SGD。它的每一步做五件事：

1. **抽样。** 每个样本独立地以概率 `p` 进入这一步的批。`p` 叫**抽样率**。
2. **裁剪。** 算法计算批里每个样本的梯度。如果梯度的长度大于 `C`，算法把它缩短到 `C`。`C` 叫裁剪半径。
3. **求和。** 算法把裁剪以后的梯度加起来。
4. **加噪声。** 算法给这个和的每个坐标加上独立的正态分布的噪声。噪声的标准差是 `σ · C`。`σ` 叫**噪声**的大小。
5. **更新。** 算法用加了噪声的和更新模型。

噪声变大，隐私保证通常变好，但是模型的质量通常变差。所以核心的问题是：

> 给定目标 (ε, δ) 和步数 `T`，够用的噪声最小是多少？

回答这个问题需要两个工具。第一个工具是**组合**：它把 `T` 步的代价合成一个总的代价。第二个工具是**抽样放大**：在一些条件下，随机的抽样本身提供一部分隐私，所以需要的噪声变小。放大的程度取决于抽样的方法和保护的单位。

### 2.3 隐私单位

"要保护的数据单位"是什么？经典的 DP 回答：一条记录。但是在语言模型的训练里，这个回答不够：

- 一个病人有很多条记录。
- 一个标注员标了很多条记录。
- 一个医院有很多个病人。

**隐私单位**是相邻的数据集允许不同的那一部分数据。记录级的 DP 直接限制一条记录的变化造成的影响。一个病人有 `k` 条记录的时候，可以从记录级的保证推出病人级的保证。但是得到的保证弱得多：参数大约变成 `k` 倍。

同一份数据可以同时有几种隐私单位。这些单位可以交叉：一个病人的记录可以由几个标注员标注。DPLean 把一种隐私单位叫一个**分组**。它把几种隐私单位放在一起叫**多重分组**。DPLean 的主要目的是：对每一种隐私单位，分别算出同一个训练算法的隐私代价。

### 2.4 Lean 和"机器检查"

Lean 是一个证明检查器。我们把定义、定理和证明写成代码。Lean 检查证明的每一步。如果 Lean 接受了一个证明，这个证明的每一步就都符合逻辑规则。

纸上的证明容易漏掉条件。例如它可能漏掉一个因子 2，或者漏掉"δ 必须小于 1"。Lean 不允许这样的漏洞。

Lean 不检查一件事：定理的陈述是不是我们想说的那件事。所以请读陈述。陈述比证明短得多。第 9 节说明我们为此做了什么。

---

## 3. 第一类：几个公开猜想的答案

这一节是 2026 年 12 月 22 日和 23 日的结果。完整的说明在六个文档里：

- [docs/随机分配与泊松抽样.md](docs/随机分配与泊松抽样.md)（12 月 23 日的主要结果，见 3.4 节）
- [docs/更多结论与反例.md](docs/更多结论与反例.md)（12 月 23 日的其他结果，见 3.5 节）
- [docs/提取风险与凸序定理.md](docs/提取风险与凸序定理.md)（12 月 23 日下午的结果，见 3.6 节）
- [docs/离散高斯、解码、抽样率与审计.md](docs/离散高斯、解码、抽样率与审计.md)（12 月 23 日晚上的结果，见 3.7 节）
- [docs/单向定理与猜想12.md](docs/单向定理与猜想12.md)
- [docs/洗牌与缓冲区猜想.md](docs/洗牌与缓冲区猜想.md)

"公开猜想"的意思是：一篇论文写出了一个精确的陈述，并且说它没有证明。"公开问题"的意思是：一篇论文提出了一个问题，并且说它没有回答。

| 陈述 | 来源 | 答案 | Lean 定理 |
|---|---|---|---|
| 对泊松抽样的高斯机制，`ε ≥ 0` 时，"删除"方向的隐私曲线不低于"添加"方向 | Lebeda、Regehr、Kamath、Steinke（IEEE SaTML 2025，arXiv 2405.20769），猜想 12 | **成立**。更早的公开证明：SOTA 项目，2026 年 12 月 5 日（见 3.1 节） | `conjecture_twelve_paper` |
| 不放回抽样的组合高斯机制，`ε ≥ 0` 时，"替换"的隐私曲线等于"删除"的隐私曲线 | 同一篇论文，第 8 节末尾，没有编号 | **不成立** | `substitution_conjecture_refuted` |
| 洗牌模型的更强的克隆定理对全部自适应的 `ε₀`-DP 随机化器成立（曲棍球棒散度；随机化器可以依赖位置和历史） | Feldman、McMillan、Talwar（arXiv 2208.04591），定理 3.1；2023 年的勘误把它改成猜想 | **成立**。更早的公开证明：Stone，2026 年 12 月 15 日（见表后面的更正） | `stronger_clone` |
| 上一条的带参数的版本 | 同一篇论文的引理 3.5；Wang 等（arXiv 2304.05007）的定理 4.7 | **不成立**。Stone 的同一篇文章有同一类反例 | `not_parametrised_clone_rr4` |
| 次数是 `O(log n)` 的有理函数可以同时满足两个均方误差的界 `1/n`（用于 BLT 缓冲区机制） | Dvijotham 等（arXiv 2404.16706），猜想 9.1 | **不成立** | `not_blt_conjecture` |
| 固定批次（或者截断抽样的截断分支）和置零相邻：最坏的一步是两对标量配对之一 | Ganesh（arXiv 2508.15089），第 3.2 节末尾，没有编号 | **成立**，读法是"取两对里较大的值"。同一个猜想的另一半（没有紧的占优配对）按通常的定义**不成立** | `zeroOut_pair_worst_case`、`glue_isGreatest` |
| 问题：随机分配（`k = 1`）和同率的泊松抽样。对每个 `σ > 0`、`T > 1`，是否存在 `ε ≥ 0`，使随机分配的 `δ` 严格更大？ | Chua 等（AISTATS 2025，arXiv 2412.16802），附录 D。Che 和 Xu（arXiv 2609.01944）证明了 `σ` 小的情况 | **是**，对每个 `σ > 0` 和每个 `1 ≤ k < T`。在"添加"方向，对**每个** `ε ≥ 0` 都严格更大 | `poisson_lt_uniform_add` |
| 问题：哪些实数阶 `α` 的 Rényi 散度满足"随机分配不超过泊松抽样"？"添加"方向怎样？ | Che 和 Xu（arXiv 2609.01944），公开问题 O5。他们证明了整数阶 `α ≥ 2`，和 `T` 很大时的实数阶 | 独立的高斯噪声、`α ≥ 3/2`：**成立**，`k` 任意，两个方向。`k = 1`：对所有 `σ > 0` 成立，**当且仅当 `α ≥ 3/2`**。`1 ≤ k ≤ T/2`：精确的阶是 `1 + (T−k)/(2k(T−1))`（`2 ≤ k < T/2` 的上界只有纸面证明）。所有负关联的抽样：`α ≥ 2` 时成立；`3/2 ≤ α < 2` 时，我们只证明了一个大的子类（包括强 Rayleigh 的抽样） | `uniform_two_sided`、`order_threshold`、`balanced_order_isLeast`、`negAssoc_renyi_two_sided` |
| 问题：先验不均匀时，满足 `f`-DP 的机制的提取风险的极值是多少？ | Che、Xu、Yuan（arXiv 2608.27782），第 9 节 | 列表长度 `m ≥ 1` 时，极值是 `max Σ π_z · g^k(a_z)`（`0 ≤ a_z ≤ 1`，`Σ a_z ≤ m`）。上界是已知的方法。我们的部分是：对每组可行的 `a`，一个机制对每个秘密和每个出现次数 `k` 同时达到 `g^k(a_z)`；最大值存在。高斯差分隐私时有显式公式 | `upperBounds_ext_eq`、`exists_isGreatest_ext`、`isGreatest_ext_gdp` |
| 问题：抽样加相关噪声时，自适应的输入能不能化成固定的输入？ | Che 和 Xu（arXiv 2609.01944），引理 2.1 后面。他们只处理固定的输入，并且说自适应的情况是公开的 | 一般**不能**（2 阶的 Rényi 矩，删除方向）。有一个 3 步的例子：策略矩阵的符号是混合的，自适应的矩严格大于每一种固定输入的矩。元素都不是负数的策略矩阵不在这个例子的范围里 | `frus_fixed_renyi`、`frus_adapt_not_renyi` |
| 记录属于多个用户时，最小间隔抽样的隐私由"用户单独一个人"的情况控制 | Dong、Ganesh（arXiv 2602.09338 第 2 版），猜想 6.2 | **不成立** | `conjecture_false` |
| 多次参与的矩阵机制：等式约束的最优解在不等式约束下也是最优的 | 专著 arXiv 2506.08201，猜想 4.7 | 一般**不成立**。我们给出它成立的充分必要条件 | `equality_not_optimal`、`equality_lossless_iff` |
| 最小间隔是 `b` 时，带宽是 `b` 的策略是最优的 | Kalinin 等（arXiv 2505.12128），第 4 节 | **不成立** | `banded_not_optimal_four`、`banded_not_optimal_six` |

**更正（2026 年 12 月 23 日）：更强的克隆定理。** 我们以前写"文献检查没有找到更早的证明"。这句话现在不对。D. Stone 在 2026 年 12 月 15 日公开了这个定理的证明（[链接](https://drewstone.github.io/research/shuffling-stronger-clones/)，33 页）。它比我们的第一次提交（12 月 22 日）早一周。它的范围不比我们的小：所有自适应的 `ε₀`-DP 随机化器，任意的可测输出空间，还有后处理核的形式。它的主要想法和我们的相同。它也用 4 元随机响应说明带参数的版本（原引理 3.5、原定理 5.2）不成立。所以**这个定理和这个反例的第一个公开证明都不是我们的**。我们写证明的时候不知道这篇文章：它在作者的个人网页上，不在 arXiv 上，我们 12 月 22 日的文献检查漏掉了它。那个网页说：证明由 AI 代理写出和检查，还没有人类专家检查，也没有同行评审。我们没有在那里看到形式化的证明。我们的版本有 Lean 证明。我们没有检查 Stone 的证明。

### 3.1 猜想 12

**更正（2026 年 12 月 23 日）。** 我们以前写"文献检查没有找到更早的证明"。这句话现在不对。Continuable Intelligence 的 SOTA 项目在 2026 年 12 月 5 日公开了猜想 12 的证明，也有 Lean 代码（[链接](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy)）。它也用 Ehrhard 不等式。它比我们的第一次提交（12 月 22 日）早。所以**猜想 12 的第一个公开证明不是我们的**。我们的证明是独立完成的。我们读了那个项目的说明和 Lean 陈述，没有自己构建它。下面这些内容，我们没有在那个项目里看到：对任意随机位移的一般形式，自适应训练和患者级的形式，隐含 GDP 参数的一般定理。

**问题。** DP 要求两个方向都安全：删除一条记录，和添加一条记录。所以隐私会计要算两个方向，然后取较大的 ε。猜想 12 说：对带泊松抽样的高斯机制，"删除"方向总是较大的那个。

**结果。** 猜想成立。对每个步数、每个抽样率、每个噪声 `σ > 0`、每个 `ε ≥ 0`，它都成立。我们证明了更一般的形式：一边是纯高斯噪声，另一边是同样的噪声加上一个随机向量 `V`。`V` 和噪声独立。`V` 的分布没有任何别的限制。

**证明的方法。** 关键的工具是 Ehrhard 不等式。它是高斯空间里的一个等周型的不等式。我们用它证明一个量是单调的：对每个 ε，找到有同样的 δ 的高斯机制，它的参数叫"隐含的 GDP 参数"。这个量的定义是已知的，它的单调性是新证明的部分。ε 变大时，这个参数不变小。

**用处。**

1. 会计只需要算一个方向。
2. 自适应训练的最坏情况也由同一条"删除"方向的标量曲线控制。患者级的保护和几个分组同时存在的情况也一样（`DPLean/OneDirection/DPSGD.lean`、`PatientSGD.lean`、`ProfileSGD.lean`）。
3. 会计软件报告的一个点 `(ε₀, δ₀)` 可以推出一段隐私曲线。条件是：这个点来自最坏情况的标量配对。

### 3.2 另外两条关于会计的结果

代码在 `DPLean/Nested` 里。说明在 [docs/单向定理与猜想12.md](docs/单向定理与猜想12.md) 的第 6 节和第 7 节。

**受保护的组在一个患者内部。** 训练按患者抽样，但是受保护的单位更小，例如一次就诊。现在的会计方法是：找一对"最坏的"一步的分布，然后把它自己乘 `T` 次。我们证明：当 `T ≥ 2`，`0 < q < 1`，并且组的影响小于最大可能的影响（`0 < c < 2s`）时，不管选哪一对，这个方法都不精确（`nested_product_not_tight`）。用倒推的方法可以得到更小的 `ε`。在测试的设置里，`T = 1000` 时节省的中位数是 15%（数值估计）。

**固定批次大小。** 很多训练程序每一步用固定大小的批次。相邻关系是"把一条记录换成空记录"。Ganesh（arXiv 2508.15089）在第 3.2 节猜想了最坏的情况。我们证明了这个猜想的主要部分（`zeroOut_pair_worst_case`），并且得到一个更小的界（`dominates_fixedBatch_zeroOut`）。例子：抽样率 0.05，噪声 2，1000 步，`δ = 10⁻⁵`。Ganesh 的界是 14.57，找到的最好的已发表的界大约是 12.0，新的界是 6.85，下界是 6.32（数值计算）。一步的证明的方法是已知的。我们也证明：`T ≥ 2` 而且 `0 < B < n` 时，对这个问题，每个占优配对的乘积都严格高估最坏的散度（`fixedBatch_product_not_tight`）。

**一个警告。** 训练用固定批次的时候，不能用泊松抽样的公式计算这种相邻关系的 `ε`。对每个 `ε > 0`，都有一个一步的例子，它的散度大于这个公式的值（`poisson_pair_lt_fixedBatch`）。

### 3.3 洗牌以后的互信息：一个上界和精确的常数

固定别的用户的数据，看一个用户的数据和洗牌后的全部报告之间的互信息。Su、Cheng、Wang（arXiv 2511.15051 和 ePrint 2026/667 的 2026 年 4 月版本）问：它有没有一个上界，对每个用户数 `n` 都成立，并且不依赖随机化器和输入分布？我们证明了一个这样的上界（`mutualInfo_shuffleKernel_le`）。它的主项和四月版 ePrint 的定理 17 相同。它的条件是：全部用户用同一个不自适应的 `ε₀`-DP 本地随机化器；给定全部数据，各条报告相互独立；洗牌用一个独立的均匀随机排列。

这个证明很短，每一步都是已知的。旧的定理也能推出较弱的上界。

然后我们找到了主项的最好的常数。写 `E = e^{ε₀}`。定义 `C* = sinh²(ε₀)/4`（当 `E ≤ 3`）和 `C* = ((E−1)/(1+√(1+E)))²`（当 `E ≥ 3`）。对每个固定的 `ε₀`，最坏的互信息乘 `2n`，当 `n` 趋于无穷时趋于 `C*`（`tendsto_worstInfo`）。对每个 `n ≥ 2` 还有明确的上界和下界，它们的相对误差是 `1/n` 的量级（`worstInfo_mem_Icc`）。"最坏的互信息"是有限输入和输出集合上的上确界。下面的数值在 `n ≥ 4` 时取两个上界（`worstInfo_mem_Icc` 和 `worstInfo_le_chain`）里较小的那个。

- 当 `ε₀ > 0` 时，`C*` 比上面那个上界的常数 `(e^{ε₀/2}−1)²` 小，最多小约 18.5%。
- 当 `ε₀ = 1`、`n = 1000` 时，新的上界和下界只差约 0.6%。
- 当 `ε₀` 大的时候，误差项很大。例如 `ε₀ = 4` 时，`n` 要至少是 18088，新的上界才比旧的上界小。
- 如果整个输入集合只有两个值，最好的常数是 `sinh²(ε₀/2)`。它可以从已有的结果推出。

我们没有在文献里找到 `C*` 的公式。让主项接近上确界的随机化器的结构是已知的。最接近的两个新来源是：Stone 的同一篇文章的定理 24（比较两个输入的曲棍球棒曲线，主项的最好常数）；Shvets 的 [Zenodo 25565067](https://zenodo.org/records/25565067)（2026 年 12 月 23 日；二阶 Rényi 散度的精确最大值；第 3 版是 [25578582](https://zenodo.org/records/25578582)，作者说它的全部定理已用 Lean 4 形式化，我们没有检查那份代码）。它们不讨论互信息，也没有 `C*`。从它们出发，推导可能很短。所以这个结果撞车的风险很高。说明在 [docs/洗牌与缓冲区猜想.md](docs/洗牌与缓冲区猜想.md) 的 1.7 节和 1.8 节。

### 3.4 随机分配和泊松抽样

**问题。** 一轮训练有 `T` 步。**随机分配**的意思是：每条记录独立地、均匀地选 `k` 步，只进入这 `k` 步。**泊松抽样**的意思是：每条记录在每一步独立地抛硬币。实际的训练更像随机分配，隐私会计通常假设泊松抽样。两种方法的抽样率相同时，谁泄露的隐私更多？（把数据打乱、再切成固定大小的批次，是第三种方法。这里的定理不包括它。）

**结果。** 噪声是高斯的，两种方法的抽样率都是 `k/T`。

1. **看 `(ε, δ)`：随机分配可以更差。** 对一轮训练、每个 `σ > 0`、每个 `1 ≤ k < T`、每个 `ε ≥ 0`，在"添加"方向，随机分配的 `δ` 严格更大。
2. **看 Rényi 散度：随机分配不会更差，条件是阶够大。** 对每个实数阶 `α ≥ 3/2`，随机分配的两个方向都不超过泊松抽样的"删除"方向。这对每个 `T`、每个 `k`、每个轮数、每个 `σ > 0` 都成立。
3. **精确的阶是 3/2。** 设 `k = 1`、`T ≥ 2`。第 2 条的比较对所有 `σ > 0` 成立，当且仅当 `α ≥ 3/2`。对一般的 `k`，`1 ≤ k ≤ T/2` 时，精确的阶是 `1 + (T−k)/(2k(T−1))`。固定 `k`、`T` 很大时，它接近 `1 + 1/(2k)`。`k = 1` 和 `T = 2k` 的情况有完整的 Lean 证明。`2 ≤ k < T/2` 时，下界有 Lean 证明；上界有纸面证明和整数证书，经过一次独立的审计，还没有 Lean 证明。
4. **任意的噪声。** 设各步的噪声独立，分布相同。它可以不是高斯的。那么对每个实数阶 `α ≥ 2`，"删除"方向的比较都成立。`k` 大时，更小的阶也可以：条件是 `α(α−1)·k(T−k)/T ≥ 2`。这个条件和噪声无关。
5. **可以计算的上界。** 从 `α ≥ 2` 时的证明方法得到一个 `(ε, δ)` 上界。它只用同率的泊松抽样的曲线。它对患者级、多轮、自适应的训练也成立。

**已知的部分。** Che 和 Xu 证明了：`σ` 足够小时第 1 条在 `ε = 0` 成立；`ε ≥ T·log(1/(1 − k/T))` 时第 1 条成立；整数阶 `α ≥ 2` 时第 2 条的"删除"方向成立；固定 `σ` 和 `α`、`T` 足够大时，分界点是 3/2。Vats（Zenodo 25511848，12 月 21 日，没有同行评审）对 `k = 1` 和任意的噪声证明了：只比较"添加"方向的 Rényi 散度时，随机分配不会更好。它比我们早一天。`α = 2` 的比较在 2010 年就有（Addario-Berry 等，arXiv 0908.3437）。我们的部分是：第 1 条的所有 `σ`、所有 `ε ≥ 0` 和所有 `k`；第 2 条的实数阶和"添加"方向；第 3 条；第 4 条。我们没有找到它们的更早的证明。第 3 条里，`k = 1`、`T → ∞` 的极限 3/2 是已知的，一般的 `k` 的下界用已知的方法也容易得到；重点是上界。

### 3.5 其他的结果

[docs/更多结论与反例.md](docs/更多结论与反例.md) 有十个较小的结果。例子：

- 一条记录属于多个用户（例如会诊记录）时，忽略别的用户会低估泄露（猜想 6.2 的反例）。
- 从一条记录的 Rényi 保证到一个患者的 Rényi 保证：最大的阶和最好的倍数。
- 用高斯噪声投票、只发布赢家时，`ε` 比通常的分析小。例子：`σ = 10`、100 轮、`δ = 10⁻⁵`，从 4.73 降到 3.67（数值计算）。条件是一个人最多增加或者减少一票。
- 本地隐私下发布 `m` 个样本的精确误差（一部分参数）。

### 3.6 提取风险、凸序定理、相关噪声

[docs/提取风险与凸序定理.md](docs/提取风险与凸序定理.md) 是 12 月 23 日下午的结果。代码在 `DPLean/Extraction/`、`DPLean/Sampling/` 和 `DPLean/Correlated/` 里。

**提取风险。** 训练数据里有一个秘密。攻击者查询模型，给出最多 `m` 个候选。秘密在候选里，攻击者就赢。

1. **精确值。** 机制满足曲线 `g` 的差分隐私（添加/删除一条记录；`g` 对应一个对称的 trade-off 函数），秘密的先验是任意的 `π`，列表长度 `m ≥ 1`，秘密出现 `k` 次。攻击者赢的概率的最大值是 `max Σ π_z · g^k(a_z)`，其中 `0 ≤ a_z ≤ 1`，`Σ a_z ≤ m`。最大值可以达到（`exists_isGreatest_ext`）。对每组可行的 `a`，有一个机制对全部秘密和全部 `k` 同时达到 `g^k(a_z)`（`exists_mechanism`）。
2. **高斯差分隐私的显式公式**（`isGreatest_ext_gdp`）。例子：1000 个候选，先验和 `1/排名` 成正比，`m = 10`，`μ = 1`。已知的界是 0.765，精确值是 0.458。
3. **替换邻接。** 一个对任意先验成立的界（`replace_ext_le`）。均匀先验时有另一个条件，它是必要的并且是充分的（`replace_uniform_iff`）；它可以严格地更强。只猜一次、`(ε, δ)`-DP、任意先验时的精确值（`isGreatest_oneGuess`）。

**凸序定理。** DP-SGD 的一步的输出是"位移 + 独立的高斯噪声"。位移是这条记录对输出的贡献。定理说：位移在凸序下越分散，删除方向的 Rényi 散度越大。这对每个实数阶 `α > 1` 和 KL 散度成立（`mixMoment_le_of_convexLE`、`mixEntropy_le_of_convexLE`）。它有四个直接的推论。

1. "噪声 / 抽样率"固定时，批量越大，Rényi 散度越小（`stepMoment_pow_le_of_rate_le`、`stepEntropy_le_of_rate_le`）。
2. 训练轮数固定：批量乘 `r`（正整数），步数除以 `r`，噪声乘 `√r`。各步独立时，Rényi 矩不增加（`stepMoment_pow_fixed_epochs`）。12 月 24 日：对每个实数的比 `r ≥ 1`（`rq ≤ 1`），新的一步的矩不超过原来的一步的矩的 `r` 次幂（`stepMoment_fixed_epochs_real`，在 `DPLean/Sampling/FixedEpochsReal.lean` 里）。两次训练的步数是相容的正整数、步数的比不是整数时，批量大的那次的总的矩不更大（各步独立地重复；`stepMoment_pow_real_epochs`）。
3. 一个用户有 `k` 条贡献相同的记录时，"`k` 条一起抽"是最差的抽样方法（`mixMoment_le_all_together`）。
4. Charles 等人的预印本的引理 1 对每个实数阶 `α > 1` 和 KL 散度成立（`binomial_mixMoment_le`、`binomial_mixEntropy_le`）。

这些次序对 `(ε, δ)` 曲线不成立：一步、`ε = 0` 时次序相反（`stepTV_lt_of_rate_lt`、`stepTV_lt_binomial_mixTV`）。

**抽样率和噪声一起选（12 月 24 日）。** 每一步有自己的抽样率 `q_t` 和噪声 `σ_t`。固定一个实数阶 `α > 1`、步数和抽样率的和；各步的删除方向的 Rényi 散度的和不超过一个正的预算。那么使 `∑_t σ_t²/q_t²` 最小的调度是不变的调度，并且只有它（`constant_schedule_optimal`，在 `DPLean/Sampling/JointSchedule.lean` 里）。裁剪的界固定、每一步除以期望的批量时，这个目标和各步每个坐标的高斯噪声的方差的和成正比。它不是训练的准确度。

**相关噪声和抽样。** DP-FTRL 这一类方法发布 `C·G + Z`；`C` 是策略矩阵。

1. **自适应的输入可以比每一种固定的输入都差。** 3 步，一次参与，`C` 的符号是混合的。每一种固定输入的 2 阶 Rényi 矩不超过 2.754（`frus_fixed_renyi`）。一种自适应的输入的矩约是 2.804（`frus_adapt_moment`、`frus_adapt_not_renyi`）。所以固定输入的矩的最大值可以小于自适应的矩；对固定输入精确的界不一定对自适应的机制成立。这是一个小例子，只有 2 阶。`C` 的元素都不是负数时，已知的结果已经处理了自适应。"自适应比每一种固定的策略好"这个现象不是新的：别人在其他的模型里已经报告过它。我们没有找到相关高斯噪声的例子。
2. **两种参与时间表。** 没有相关噪声、参与的集合不公开、输入是对齐的单位向量时，"环形最小间隔"抽样的删除方向的 2 阶 Rényi 矩不超过"嵌套"抽样的（`pairMoment_circ_le_nested`、`renyiLE_two_circ_of_nested`）。12 月 24 日：`1 ≤ K`、`2K ≤ M` 时 3 阶的矩也是这样（`tripleMoment_circ_le_nested`、`renyiLE_three_circ_of_nested`，在 `DPLean/Correlated/CircularNestedThree.lean` 里）。
3. **两个边界。** 直线上的最小间隔可以比嵌套抽样差（`nested_lt_lin_four`）。带状的策略矩阵下，环形最小间隔可以比嵌套抽样差（`band_nested_lt_circ`）。

**已知的部分。** 提取风险的上界、优化问题的形式、纯 DP 的替换邻接的界、`δ = 0` 的"只猜一次"的公式，都是已知的。凸序定理的整数阶是已知的；实数阶可以从一个已知的变分公式用几行推出，但是我们没有找到有人写出过它。两种参与时间表、环形集合的个数、2 阶矩的公式都是已知的；我们没有找到这个比较。完整的对照在那份文档的第 7 节。

### 3.7 离散高斯、裁剪分数的解码、全部抽样率、用户级审计

[docs/离散高斯、解码、抽样率与审计.md](docs/离散高斯、解码、抽样率与审计.md) 是 12 月 23 日晚上的结果（12 月 24 日加了向量查询、截断、一般的整数噪声、分片投票，和审计的三个定理）。代码在 `DPLean/DiscreteGaussian/`、`DPLean/Lattice/`、`DPLean/Selection/`、`DPLean/Sampling/` 和 `DPLean/Auditing/` 里。每一组都回答一个"精确的值是多少"的问题。

**离散高斯机制。** 这个机制给整数值的答案加整数值的噪声，`P[噪声 = k]` 和 `exp(−k²/(2σ²))` 成正比。它和连续的高斯机制有相同的 zCDP 界（已知）。它的 GDP 参数不是连续的高斯机制的 `1/σ`。下面的定理是对一维的查询说的。

1. **精确的参数。** 两个邻近的数据集的查询值相差 1 时，两个输出分布满足 `μ`-GDP，当且仅当 `μ ≥ μ* = 2Φ⁻¹((1 + p₀)/2)`；`p₀` 是噪声等于 0 的概率（`indist_gdp_dgShift_one_iff`、`symIndist_gdp_dgShift_one_iff`）。
2. **`μ* > 1/σ`，对每个 `σ > 0`**（`lt_dgMuStar`、`not_indist_gdp_inv_sigma`）。所以对 GDP 参数，把离散高斯当作连续高斯是低估隐私损失（zCDP 的界不受影响）。`σ = 1` 时 `μ* = 1.0458`；`σ = 0.5` 时 `σ·μ* = 1.244`；`σ = 5` 时差别不到 0.2%。
3. 证明的关键是：把正态分布的实数轴切成概率等于 `p_j` 的格子，格子的长度从中心向外严格变短（`dgStep_succ_lt`）。
4. **每个整数位移的精确参数。** 查询值相差整数 `n ≥ 1` 时，精确的参数是 `μ(n) = g(⌊n/2⌋) − g(⌊n/2⌋ − n)`，其中 `g(j) = Φ⁻¹(P[噪声 ≤ j])`（`symIndist_gdp_dgShift_iff_dgMuShift`，在 `DPLean/DiscreteGaussian/Shift.lean` 里）。`n ≥ 2` 时 `n/σ < μ(n) < n·μ*`（`mul_lt_dgMuShift`、`dgMuShift_lt_mul`）。
5. **向量查询（12 月 24 日）。** 每个坐标加一个独立的离散高斯噪声，查询值相差整数向量 `D`。这一对分布满足 `μ_vec(D)`-GDP，`μ_vec(D) = √(∑_i μ(|D_i|)²) ≤ ‖D‖₂ · μ*`（`symIndist_gdp_dgVecShift`、`dgMuVec_le`，在 `DPLean/DiscreteGaussian/Vector.lean` 里）。所以 ℓ₂ 敏感度不超过 `Δ` 的整数查询满足 `(Δ · μ*)`-GDP（`symIndist_gdp_dgVecShift_of_norm_le`）。只有一个坐标改变时 `μ_vec(D)` 是精确的（`symIndist_gdp_dgVecShift_single_iff`）；两个或者更多的坐标改变时它只是上界。
6. **一般的整数噪声（12 月 24 日）。** 噪声的质量 `p_k` 是正的、对称的；对数质量的二阶差分在 `j ≥ 0` 时不减少（条件 C）。那么：格子从中心向外严格变短；位移 1 的精确参数是 `2Φ⁻¹((1 + p₀)/2)`；每个不是 0 的整数位移的精确参数是中心的窗口的长度，并且 `μ(n) < n · μ(1)`（`n ≥ 2`）（`latStep_succ_lt`、`symIndist_gdp_latShift_one_iff`、`symIndist_gdp_latShift_iff_latMuShift`，在 `DPLean/Lattice/Criterion.lean` 里）。第 4 条里的下界 `n/σ < μ(n)` 只对离散高斯成立。离散高斯噪声和离散拉普拉斯噪声满足条件 C。离散拉普拉斯噪声（`p_k` 和 `e^{−ε|k|}` 成正比，`ε > 0`）在位移 1 时的精确参数是 `2Φ⁻¹(e^ε/(1 + e^ε))`（`symIndist_gdp_dlap_one_iff`）；这个值等于已知的从 `ε`-DP 到 GDP 的换算，并且可以从已有的结果直接得到。

**裁剪分数的解码。** 解码器从 `V` 个候选里选一个。分数被裁剪到 `[0, R]`，一个人的数据把每个分数最多改变 `D`（`0 ≤ D ≤ R`）。`a = R/τ`，`b = D/τ`，`τ > 0` 是温度。通常的纯 DP 的界是 `2b`。

1. **softmax 抽样的精确参数**是 `ln((1 + (V−1)e^a)/(1 + (V−1)e^{a−2b}))`（`softmax_box_iff`）。`D = R` 时的上界以前已知。
2. **permute-and-flip 的精确参数**在 `2b ≤ a` 时是 `2b`，在 `2b > a` 时是 `2b + ln(1 − (1 − e^{a−2b})^V)`（`pfLaw_box_iff`，`V ≥ 2`）。`D > 0` 时它严格大于 softmax 抽样的精确参数（`boxEps_lt_pfEps`）。
3. **阈值是一半。** 设 `0 < D ≤ R`。让两个机制的精确参数相同（温度不同）。`D/R ≤ 1/2` 时，对每个输入，permute-and-flip 选到的分数在随机序下不小（`sum_pfLaw_le_sum_softmax_of_eps_eq`）。`D/R > 1/2` 时，在"只有一个坏候选"的输入上 softmax 抽样严格更好（`softmax_lt_pfLaw_of_eps_eq_of_half_lt`；条件是 `V ≥ 3`，或者 `V = 2` 并且 `D < R`；`V = 2`、`D = R` 时两个机制在这个输入上的概率相同）。`V ≥ 3` 时，"permute-and-flip 在每个输入上的期望分数都不小"当且仅当 `D/R ≤ 1/2`（`pf_dominates_iff`）。
4. 限制：`a` 和 `b` 固定、候选很多时，精确参数和通常的界 `2b` 几乎相同。softmax 抽样的差是 `ln(1 + (e^{2b} − 1)/(1 + (V−1)e^a))`。这个量小时没有实际的差别；这个量大时，差在大的词表上也可以很大（`V = 50000`、`a = b = 20`：大约 30.82 对 40）。
5. **截断（12 月 24 日）。** 解码器常常先截断再抽样。nucleus（top-`p`）抽样保留总概率不小于 `π` 的最短的一段候选。记 `θ(b) = e^b/(1 + e^b)`。`π > θ(b)` 时，两个邻近的输入保留的集合总有共同的候选（`nucleus_inter_nonempty`）。候选的个数是偶数、`0 < b ≤ a`、`π ≤ θ(b)` 时，有两个邻近的输入，它们保留的集合没有共同的候选（`nucleus_disjoint_of_le`、`exists_disjoint_nuclei_iff`）；这时对每个 `ε` 都有 `δ(ε) = 1`。例子：`π = 0.9` 的阈值是 `b = ln 9 ≈ 2.2`。`1 ≤ k ≤ V/2` 时 top-`k` 没有这样的安全范围（`exists_disjoint_topK`；这是已知的现象的直接推广）。注意："有共同的候选"只排除完全失败；阈值以上我们只有一个很弱的近似差分隐私界（`trunc_profile_le`），纯差分隐私仍然可以不成立。这里 `0 < π ≤ 1`。代码在 `DPLean/Selection/Nucleus.lean` 里。
6. **奇数个候选的 nucleus 阈值（12 月 24 日）。** 设 `V = 2m + 1`，`m ≥ 1`，`0 < b ≤ a`。有两个邻近的输入的 nucleus 不相交（分数相同时的顺序可以任意选），当且仅当 `π ≤ R/(1 + R)`；`R = max(R₁, R₂)`，`R₁ = mTE/(mT + E)`，`R₂ = min(E, mT/(m+1), mE²/(m+1))`，`E = e^b`，`T = e^a`（`exists_disjoint_nuclei_odd_iff`，在 `DPLean/Selection/NucleusOdd.lean` 里）。它不超过偶数时的阈值；两者相等，当且仅当 `b` 和 `a − b` 都不小于 `ln((m+1)/m)`。
7. **分片投票（12 月 24 日）。** `V ≥ 2` 个候选，`n` 个分片各投一票，一个人最多改变 `m` 个分片的票（`0 ≤ m ≤ n`），温度是 `τ > 0`；`a = n/τ`，`b = m/τ`。softmax 抽样的精确的纯 DP 参数是 `b + ln((e^a + V − 1)/(e^{a−b} + e^b + V − 2))`（`softmax_vote_iff`，在 `DPLean/Selection/VoteSoftmax.lean` 里）。它不小于 `b`；`b > 0` 时它严格小于 `2b`；`V ≥ 3`、`b > 0` 时它严格小于第 1 条的公式。例子：`V = 50000`，`n = 100`，`m = 5`，`τ = 10`：通常的界是 1.000，精确值是 0.628。permute-and-flip 的精确参数是一个积分的公式（`pfLaw_vote_iff`，在 `DPLean/Selection/VotePermuteFlip.lean` 里）。这些是对全部票数向量取最坏的情形；`m` 和 `n` 是整数时，达到它们的一对输入的票数是整数。

**全部抽样率下的猜想 1。** 见 4.9 节。

**用户级的隐私审计。** 每个用户有 `k` 个金丝雀，每个金丝雀有一个均匀的秘密位；全部的位互相独立。审计者猜全部的位。机制对"替换一个用户的全部秘密位"是纯的 `ε`-DP。审计的结论要用事先定好的统计量和尾概率的界；一次观察到的平均值不能直接给出 `ε` 的下界。

1. **乘积界。** 对不减、不小于 0 的函数 `h_u`，`E[∏ h_u(用户 u 被猜对的位数)]` 不超过各个用户的"阈值最大值"的乘积，并且有一个机制达到它（`userAudit_prod_le`、`userAudit_prod_attained`）。例子：`k = 4`，`ε = 1`，每个用户被猜对的位数的真实的平均值最多大约是 2.42；把它当作记录级来算，界大约是 2.92。
2. **尾概率。** "总共猜对至少 `v` 位"的概率不超过一个递归的值（`userAudit_tail_le`）。这个界不是精确的。
3. **一个精确的例子。** 两个用户，每人两个金丝雀，`e^ε = 3`，"至少猜对 2 位"：全部机制的最大概率恰好是 `39/44`（`userAudit_tail_two_le`、`userAudit_tail_two_attained`）；两个用户的猜测条件独立（联合概率是两个信道的乘积）的机制最多达到 `87/100`（`indep_tail_two_le`）；递归给出 `89/100`（`auditRec_two`）。所以对尾概率，"各个用户的猜测条件独立"不是最坏的情形。"每个用户的猜测只读自己的秘密位"还不够：用共同的随机种子可以达到 `39/44`。
4. **两个用户时精确的尾概率（12 月 24 日）。** 两个用户，每人 `k` 个金丝雀，每个 `k`、每个 `v`、每个 `ε ≥ 0`：全部机制里"总共猜对至少 `v` 位"的最大概率，等于 `k + 2` 个明确的数里最大的一个；每个数来自一个阈值，并且有一个机制达到它（`twoUserAudit_tail_le`、`twoUserAudit_tail_attained`、`twoUserAudit_tail_isGreatest`，在 `DPLean/Auditing/TwoUsersExact.lean` 里）。第 3 条的 `39/44` 是它的特例。在文档 5.6 节的五个例子里，第 2 条的递归比精确的值大大约 4.2% 到 9.1%。
5. **递归什么时候是精确的（12 月 24 日）。** 两个用户、每人两个金丝雀时，递归有闭式。`v = 1` 和 `v = 4` 时它是精确的；`v = 2` 时它是精确的当且仅当 `ε = 0` 或者 `e^ε = 5`；`v = 3`、`ε > 0` 时它严格更大（`DPLean/Auditing/RecursionTwo.lean`）。
6. **用户和医院两种保证（12 月 24 日）。** 2 个用户 × 2 个医院，每个格子一个金丝雀；用户级 `ε₁`，医院级 `ε₂`，`ε₁ ≤ ε₂ ≤ 2ε₁`。猜对数的平均值和四个尾概率的最大值都有闭式（`grid_mean_le`、`grid_tail1_le`、…、`grid_tail4_le` 和对应的 `…_attained`，在 `DPLean/Auditing/OverlappingUnits.lean` 里）。在这个范围里，只要 `ε₂ < 2ε₁`，医院的保证使平均值、"全部猜对"和"至少猜对 1 位"的最大值严格变小。只要 `ε₂ ≥ ε₁`，它对"至少猜对 2 位"和"至少猜对 3 位"完全没有帮助。

**已知的部分。** 离散高斯：`(1/σ)`-GDP 不成立这件事，Awan 和 Ramasethu（JMLR 2024）已经指出，并且给了 `σ = 1` 的数值；化成"水平"的不等式可以从 Su、Su 和 Wang（arXiv 2410.09296）得到；证明里用到的"倾斜的截断正态分布的三阶中心矩的符号"是已知的。解码：softmax 抽样在 `D = R` 时的上界在 Weggenmann 和 Kerschbaum（arXiv 1805.00904）里；permute-and-flip 在 `2D ≤ R` 时的值实质上在 McKenna 和 Sheldon（arXiv 2010.12603）里。用户级审计：乘积界和递归可以从 Steinke 等人的证明方法和 Delbaen（arXiv 1307.5881）的一个极值结果用短的推导得到。我们没有在文献里找到的部分是：离散高斯的精确参数（每个整数位移）和格子变短；permute-and-flip 在 `R/2 < D < R` 时的值；精确参数相同时的比较和阈值；全部抽样率的比值定理；用户级审计的精确的例子（`39/44`）。

### 3.8 这些结果的级别

- 它们是近期论文里的公开问题。它们不是著名的百年难题。
- 猜想 12、克隆定理和随机分配的定理是正面的结果。它们对实际的隐私会计有直接的用处。
- 随机分配的结果建立在 Che 和 Xu 的论文上。那篇论文很新（2026 年 9 月）。别人也在做同样的问题：2026 年 12 月 21 日就有一篇相关的论文（Vats）。撞车的风险高。
- 猜想 6.2 和两个矩阵机制的猜想的反例里，数值的差别很小。它们说明陈述不对。它们不说明那些方法在实际中不好。
- BLT 的结果接近经典的有理逼近理论的推论。新的部分是它的应用。
- 互信息的第一个上界是已知步骤的短组合。精确的常数用到一个带符号的提升。它的数学工具是标准的。提问的作者说他们会单独发表洗牌 DP 的论文，那篇论文可能包含类似的结果。
- 12 月 23 日晚上的结果（3.7 节）是小而干净的问题的精确答案。离散高斯的结果属于一篇 2026 年 10 月的预印本指出的方向，所以我们估计撞车的风险是中到高。我们估计解码的阈值、比值定理和用户级审计的例子的撞车风险比较低。这些是定性的估计。解码的结果在 `(e^{2b} − 1)/((V−1)e^a)` 很小时没有实际的差别；候选很多、`a` 和 `b` 不大时就是这样。用户级审计的两个界可以从已有的文献用短的推导得到。
- 12 月 23 日下午的结果（3.6 节）的证明都不长。提取风险的上界是已知的方法；我们的部分是"可以达到"。凸序定理离已知的公式只有几步。"自适应比固定差"是一个 3 步的小例子。这几条的撞车风险是中到高。
- 12 月 23 日的复查看了这些来源：SOTA 仓库的全部 184 个问题，另外两个 GitHub 证明仓库，Zenodo 在 12 月的记录，相关论文的新版本。它找到了克隆定理的更早的证明。对别的陈述，它没有找到相同的结果。有几条可以从已有的来源用短的推导得到；各个文档的"已知的部分"写了这一点。
- 猜想 12 和更强的克隆定理都有更早的公开证明（见上面的两个更正）。对其余的陈述，文献检查没有找到更早的答案。但是检查不完整：它已经两次漏掉更早的来源。ePrint 2026/667 的两个版本已经核对，都不包含克隆定理。每个文档都有一节列出已知的部分和没有读到的来源。

### 3.9 审计的精确值、截断解码、固定阶的混合、两级抽样

[docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md](docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md) 是 12 月 24 日的结果：十八个定理，每个在一个单独的 Lean 文件里。代码在 `DPLean/Auditing/`、`DPLean/Selection/`、`DPLean/Prediction/`、`DPLean/Sampling/` 和 `DPLean/DiscreteGaussian/` 里。下面是简短的列表；条件、数值和限制在文档里。

**一次训练的隐私审计（定理 L7 到 L14）。**

1. **一条印出的审计界的有效范围（L7）。** Steinke、Nasr 和 Jagielski（arXiv 2305.08846）的近似 DP 的界，按印出的形式，在两组小阈值的参数下不成立（`61/64 > 19/20`；`1 > 159/160`；`twoMech_dp`、`printedBound_two_lt`、`sixMech_dp`、`printedBound_six_lt`）。对三值猜测，参考的尾概率不超过 `e^ε/(1 + e^ε)` 时它对每个机制成立（`printedBound_valid`）；这包括通常的小的显著性水平。不成立的范围有充分必要条件（`printedBound_fails_iff`）。
2. **用户级、近似 DP（L8）。** "至少 `v` 个成功的用户"的概率的上界；在三个族里（至少猜对一位、全部猜对、严格多数）它是精确的最大值（`userAudit_successes_le` 和三个族的 `…_attained`）。在这三个族以外它可以不是精确的。
3. **任意多个用户，每人两个金丝雀（L9）。** `v ≥ U + 2` 时，`P[W ≥ v]` 的最大值恰好是"每个用户独立"的机制的值（`manyUsersTwo_tail_isGreatest`）。
4. **双侧的审计（L10）。** `max P[W ≥ v 或 W ≤ n − v] = P[B ≥ v]/(P[B > n/2] + ½P[B = n/2])`（`twoSided_audit_isGreatest`）。
5. **两种和三种隐私单位（L11 到 L14）。** `K × L` 网格上（`ε₁ > 0`），医院的保证使平均值的最大值变小，当且仅当 `ε₂ < Kε₁`（一个用户的最大平均值是整数时：`ε₂ < Kε₁/2`）（`grid_mean_strict_iff`）。两个用户、`L` 家医院、`0 < ε₁ ≤ ε₂ < 2ε₁` 时，医院的保证对尾概率"多余"的充分必要条件（`twoRowsSup_eq_iff`）。2 × 3 网格的七个闭式。病人 × 医院 × 标注者的 2 × 2 × 2 盒子的九个闭式（`box_all_le`、`box_mean_le`、…）。

**截断解码（定理 H11、H12）。**

6. **nucleus 截断的曲线（H11）。** `π` 大于失败的阈值时，最坏情形的 `δ(ε)` 有闭式。它对每个词表是上界；`a ≥ 2b` 时它是全部有限词表上的最小上界（`trunc_profile_le_nucleusDelta`、`isLUB_nucleusValues`）。`ε` 大时它停在一个平台上；`b → 0` 时平台趋于 `(1 − π)/π`，不是 0。`π = 0.95` 时这是 `1/19`。
7. **min-p 截断（H12）。** `m = ln(1/p_min) ≥ a` 时没有影响；`m < min(a, b)` 时完全失败；中间的范围、`ε` 大时，最坏的值的最小上界是 `X/(1 + X)`，`X = (V − 1)p_min e^{2b}`（`minP_isLUB`）。

**用混合做私有预测（定理 P1、P2）。**

8. **固定一个阶的 Rényi 约束（P1）。** PMixED（arXiv 2403.15638）的定理 5.1（不做子抽样的情形）的不等式，按印出的形式，在一组有理数的参数下不成立（`115333/4444 > 17/2`；`pmixed_printed_bound_fails`）。对每个阶和每个半径，输出之间的散度没有一致的界（`pmixed_unbounded`）。用两个阶的条件时界成立（`pmixed_two_order_rdp`）。论文的默认配置（Poisson 子抽样）没有被否定。
9. **DP-Fusion（P2）。** arXiv 2507.04531 的算法 1 的保证和定理 4 的公式，按印出的形式，在"删除一个组"的读法下各有一个反例（`not_algorithmGuarantee`、`not_conditionalGuarantee`）。两个修复成立（`close_of_outputRenyi`、`close_fuseKeep`）。

**两级抽样（定理 S1 到 S4）。** 每家医院以概率 `h` 参加，参加的医院里每个病人以概率 `u` 被抽到；比较的对象是"每个病人以概率 `hu` 被抽到"。

10. **医院级的隐私（S1）。** `K ≥ 2`、`0 < h < 1`、`0 < u ≤ 1` 时，两条 `(ε, δ)` 曲线在 `ε ≥ 0` 上恰好交叉一次：`0 ≤ ε < ε*` 时两级抽样更好，`ε > ε*` 时更差（`hospital_unique_crossing`）。在去掉医院的方向上，两级抽样的 Rényi 和 KL 散度总是更大（`hospital_renyi_lt`）；总变差距离下它更好（`hospital_tv_lt`）。
11. **病人级的隐私（S2）。** 对全部医院大小、两个方向和全部范数不超过 1 的梯度取上确界，值恰好是 `h · δ_u(ε)`（`iSup_twoLevelPatientWorst`）；`K ≥ 2`、`0 < h < 1`、`ε > 0` 时，最坏的值严格大于平铺抽样的最坏值 `δ_{hu}(ε)`（`flatPatientDelta_lt_twoLevelPatientWorst`）。
12. **两条印出的界（S3、S4）。** arXiv 2205.01556（第 1 版）的定理 4.1 的不等式，按印出的形式，在一组参数下不成立（`clientFirstPaperDelta_lt_hockeyStick`）；同一篇的定理 5.2 仍然成立。arXiv 2509.25906 第 2 版的定理 2 的保证（`δ'` 是定理里定义的实际的概率）有两个反例（`csb_v2_fails`、`csb_v2_fails_no_empty`）；其中一个在"对参加的客户端求和"的读法下也否定第 1 版（`csb_v1_fails`）。

**向量查询的离散高斯（定理 G8、G9）。**

13. **合成的界是严格的（G8）。** 至少两个坐标改变时，合成的界不是精确的参数（`exists_lt_dgMuVec_symIndist`）；`Δ > 1` 时常数 `Δ · μ*` 永远达不到（`exists_lt_mul_forall_symIndist`）；有一个带奇数坐标的严格的下界（`lt_sq_of_indist_dgVecShift`）。
14. **最坏的方向（G9）。** 整数 `Δ ≥ 1`、`σ ≥ Δ√(1 + ln Δ/9)` 时，对半径 `Δ` 的球里全部整数位移都够用的最小的 GDP 参数是一维的 `μ(Δ)`；恰好是坐标轴方向达到它（`dgWorst_isLeast`、`dgWorst_exists_lt`）。

**怎么读"按印出的形式不成立"。** 第 1、8、9、12 条里有五个这样的结论。每一条的准确的意思是：某个定理的不等式或者保证，按印出的形式，在明确写出的版本和参数下不成立；文档写了哪一部分仍然成立。Lean 证明的是它自己的数学定义。"这些定义和论文一致"不是 Lean 的定理：它由另一个模型（codex）对照论文检查；写 Lean 证明的程序没有读论文。S3 和 S4 在最后一轮审查里逐项对照了论文；S4 的第 1 版依赖一个读法。对外使用以前，仍然需要一个人对照论文的原文。反例是明确的数学上的见证，不是对训练好的模型的攻击。

**已知的部分。** L8 和 S2 是"部分已知"（Mahloujifar 等人，arXiv 2410.22235；arXiv 2205.01556 的第 5 节）。L13、L14 的两个极端的尾概率可以从已知的距离论证得到（Alvim 等人，arXiv 1109.6761）。S1 的总变差的部分是部分已知；G8 的不严格的下界可以从已知的恒等式用短的推导得到。对其余的陈述，文献检查没有找到相同的结论；每一条的最接近的来源在文档的第 6 节。

**这些结果的级别。** 它们是小而干净的问题的精确答案，加上五条明确的反例。它们不是著名的难题。我们估计对实际工作最有用的是：审计界的有效范围（L7）、nucleus 截断的下限（H11）、两级抽样的两个比较（S1、S2）。

### 3.10 整条曲线的审计、解码、多步的两级抽样、整数噪声、标签隐私

[docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md](docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md) 是 12 月 24 日夜里的结果：二十九个定理，在二十八个 Lean 文件里。新的代码在 `DPLean/Auditing/`、`DPLean/Selection/`、`DPLean/Prediction/`、`DPLean/Sampling/`、`DPLean/DiscreteGaussian/`、`DPLean/Noise/`、`DPLean/PostTraining/` 和 `DPLean/Renyi/` 里。下面是简短的列表；条件、数值、读法和限制在文档里。

**一次运行的审计，整条隐私曲线（定理 L15 到 L17）。**

1. **功效的上限（L15）。** 设一个审计对全部 `(ε₀, δ₀)`-DP 的机制在水平 `α` 上有效。它在 `R` 次独立运行时的功效不超过 `min{1, α · max(1, δ_M(ε₀)/δ₀)^R}`（`Audit.power_le`）。一次运行、`0 < α ≤ δ₀` 时，这个上界是最小的（`Audit.power_le_oneRun` 和文档 1.2 节的达到的部分）。
2. **精确的最大值（L16）。** 秘密独立、均匀。对连续、对称的权衡函数，arXiv 2410.22235 定理 9 的一族不等式恰好决定 `P[W ≥ v]` 的最大值，和每个不减的分数的期望的最大值（`audit_curve_isGreatest`、`audit_curve_tail_isGreatest`）。
3. **对 `ε` 取下确界（L17）。** 它总是有效，但是不总是精确：一个例子里是 `29/32` 对 `15/16`（`profile_audit_upper`、`profileBound_not_exact`）。

**截断解码和 top-k（定理 H13 到 H16）。**

4. **top-`k` 和 min-p 的曲线（H13、H15）。** `V/2 < k ≤ V` 时，top-`k` 的隐私曲线有一个闭式的上界（`trunc_profile_le_topKDelta`）；`a ≥ 2b`、`k/V` 固定时它是最小上界（`isLUB_topKValues`）。min-p 在 `V ≥ 2`、`0 < b ≤ m < a` 时，对每个 `ε ≥ 0` 有完整的曲线（`minP_profile_isLUB`）。
5. **`T` 个词（H14）。** nucleus 和 min-p 自适应地生成 `T` 个词：`ε ≥ Tε₀` 时，最坏的 `δ` 的上确界是 `1 − (1 − Λ)^T`（`isLUB_adaptiveNucleus`、`isLUB_adaptiveMinP`）；nucleus 用一个有限的词表达到它（`isGreatest_adaptiveNucleus`）。
6. **选 `k` 个，发布一个（H16）。** 再做一次 softmax 时，对全部词表和盒子的最小的统一上界是 `2kb`（`releaseS_isLUB`）。均匀地发布时，固定的词表和盒子里的精确参数有闭式（`releaseU_box_iff`）；`1 < k < V`、`b > 0` 时它严格小于普通的 softmax。

**推理时的三个机制（定理 P3、H17、H18）。**

7. **乘积解码（P3）。** arXiv 2501.19287 第 1 版定理 B.3 的单词的界，按印出的形式，在明确的参数下不成立（`mozo_printed_bound_fails`）；词表可以变大时，没有通用的常数可以代替 4（`product_no_universal_constant`）。没有找到对论文报告的总预算的违反。
8. **有限域投票（H17）。** 一票移动时，噪声尺度 `1/ε`（公开的代码的读法；论文没有印出尺度）在写明的例子里不给出单个词的保证（50 票，`ε = 1, 2, 5`；`ld_scale_one_not_private`）。尺度 `2/ε` 和校准的空输出的得分是充分的（`ld_repair_private`）；文件没有证明它是最小的。
9. **病人有 `r` 个文档时的关键词（H18）。** `N ≥ 2r` 时，最小的安全的阈值是 `2r`（`stable_threshold_iff`）。

**多步的两级抽样（定理 S5 到 S8）。**

10. **病人级的精确的上确界（S5）。** 一家医院，参加的日程独立于数据、抽样和噪声。上确界是抽样率 `u` 的普通 DP-SGD 的曲线对参加次数的平均（`isLUB_patientValues`）。
11. **一条服务器的保证（S6）。** arXiv 2401.16251 第 3 版公式 (8)，按印出的形式，在一组参数下不成立（`printedServerEps_fails`；独立地选客户端）；每段历史下的本地保证成立时，改正的公式成立（`renyiLE_serverRun`）。
12. **一步的结论不能直接推广（S7、S8）。** 两个例子：医院级的总变差的顺序在 1 步和 100 步之间反过来（`hospital_tv_reversal`）；两步时两条曲线至少交叉三次（`hospitalStepsCurve_three_crossings`）。

**跨机构的用户，和记录很多的病人（定理 S9 到 S11）。**

13. **裁剪整家机构的更新（S9）。** 一个用户的敏感度是 `2C`，不是 `C`；arXiv 2308.12210 第 3 版的基线方法 ULDP-NAIVE 的印出的不等式在一族参数下不成立（`sun_printed_fails`）；对全部训练规则成立的最小的 GDP 参数是 `2√T/σ`（`sun_transcript_isLeast`）。
14. **记录很多（S10、S11）。** 每条记录的抽样率是 `m/K`、`K → ∞` 时，隐私曲线收敛（`tendsto_hockeyStick_recordStep`），但是去掉的方向上每个阶 `α > 1` 的 Rényi 散度发散。`K` 条和 `K + 1` 条记录的曲线恰好交叉一次（`recordCount_unique_crossing`）。

**整数噪声（定理 G10 到 G14）。**

15. **敏感度 2 的最坏方向（G10）。** 一维到三维、每个 `σ > 0`：最坏的位移是坐标轴（`dgWorst_isLeast_two_of_dim_le_three`）。
16. **离散高斯的和（G11、G12）。** `n ≥ 2` 个的和严格比一个方差相同的离散高斯更不私密（`gdp_dgSum_strict_separation`）；噪声够大时有精确的参数（`isLeast_gdp_dgSum_one`）。
17. **两条印出的保证（G13、G14）。** arXiv 2102.06387 第 4 版定理 1，在"`σ/γ` 没有下限"的读法下，在一组噪声非常小的参数下不成立（`not_ddgPrivacyStatement_v4`）。cpSGD（arXiv 1805.10559）定理 1，按印出的形式，在两组参数下不成立（`not_cpSGDTheoremOne`）；有一个精确的充分必要条件（`binomialMech_dp_iff`）。

**标签隐私（定理 Y1 到 Y3）。**

18. **一条印出的标签 DP 的界（Y1）。** arXiv 2505.18407 定理 3：每个提示处的特征距离不超过 1、估计是球里的最大似然估计时，印出的常数**成立**；在三种更弱的读法下各有一个反例（`printed_theorem3_fails`）。
19. **随机响应加高斯隐私（Y2）。** 标注者、病人、两者一起的精确的曲线（`annotatorCurve_isGreatest`、`patientCurve_isGreatest`、`jointCurve_isGreatest`）。
20. **目标扰动（Y3）。** 只保护标签时，发布最小点的精确的 GDP 参数是 `D_I/σ`（`minimiser_gdp_iff`；这是隐私曲线的相等，最小点不一定服从高斯分布）；arXiv 2310.19733 定理 5.2 印出的噪声有效，但不是最小的。

**高斯机制的校准、依赖词的噪声、范数的释放（定理 N1、N2、R1、N3）。**

21. **教科书的校准（N1）。** 敏感度被达到时，公式 `σ = Δ√(2 ln(1.25/δ))/ε` 对 `(0, 1)` 里的全部 `δ` 有效，当且仅当 `ε ≤ E*`，`E* ≈ 3.7869`（`classicalMech_uniform_iff`、`classicalThreshold_enclosure`）。
22. **噪声依赖秘密的词（N2）。** PeCL（arXiv 2509.12958）的每个词的保证，按印出的形式，在写明的参数下不成立（`pecl_not_perTokenDP`）；全部词都用按最小的预算校准的同一个标准差时，保证成立（`pecl_common_scale`）。
23. **范数的释放（R1）。** 维数 `d ≥ 2` 时，局部的放大因子对全部输入给出 Rényi 界，当且仅当阶 `1 < α ≤ 2`（`renyiLE_normLaw_iff`）。
24. **高斯机制的必要噪声（N3）。** "机制满足 `(ε, δ)`-DP 时 `σ ≥ Δ/√(2ε)`"成立，当且仅当 `δ ≤ 1/2 − e^ε·Φ(−√(2ε))`（`necessary_scale_iff`）。arXiv 1805.06530（第 1、2 版）的定理 4 印出的 `δ` 的范围更宽；按印出的形式，它在 `Δ = 1`、`ε = 1`、`δ = 2/5`、`σ = 2/3` 下不成立（`not_printedNecessaryScale`）。这是一个参数范围的小的更正：敏感度被达到、`δ` 在印出的范围里并且 `δ ≤ 0.18295` 时，印出的下界成立（`printed_of_small_delta`）。论文的主要结果不受影响。

**怎么读"按印出的形式不成立"。** 第 7、8、11、13、17、18、22、24 条里有九组这样的结论。每一条的准确的意思和 3.9 节相同：某个定理的不等式或者保证，按印出的形式，在明确写出的版本、读法和参数下不成立；文档的第 0 节有一张表，写明每一条依赖的读法和仍然成立的部分。Lean 证明的是它自己的数学定义；"这些定义和论文一致"由 codex 对照论文检查，不是 Lean 的定理。反例不说明论文的实验结果无效。对外使用以前，需要一个人对照论文的原文。

**已知的部分。** L15、L16、S5、S9、G11、G14、Y2 的一部分、Y3、N1、H17、N3 是"部分已知"。H13 的公式从上一轮的 H11 继承。H14、H18、S10、L17 的有效性可以从已知的结果用短的推导得到。对其余的陈述，文献检查没有找到相同的结论；每一条的最接近的来源在文档的第 9 节。

**这些结果的级别。** 它们是小而干净的问题的精确答案，加上九组明确的反例。它们不是著名的难题。有几个反例的参数离实际的使用很远（G13 的噪声非常小；S8 的 `ε` 在 2500 到 27500 之间；N3 的 `δ` 大于 `0.18`）。我们估计对实际工作最有用的是：记录很多时 Rényi 转换的失败（S10）、多步的病人级的上确界（S5）、整条曲线的审计的精确值（L16）、标签隐私的三条曲线（Y2）、`T` 个词的精确的 `δ`（H14）、教科书的高斯校准的范围（N1）。

### 3.11 两级抽样的分配、标注者的标签、用户级审计、私有的选择

[docs/两级抽样的分配、标注者的标签、用户级审计与私有选择.md](docs/两级抽样的分配、标注者的标签、用户级审计与私有选择.md) 是 12 月 24 日第九轮的结果：九个定理，在九个 Lean 文件里。下面是简短的列表；条件、读法和限制在文档里。

**两级抽样（定理 S12 到 S14）。**

1. **怎样分配抽样率（S12）。** 总的抽样率 `q` 固定，医院的抽样率是 `h`，病人的抽样率是 `q/h`。`h` 越大，病人级的最坏情形越好，对每个步数和每个 `ε ≥ 0`（`patient_split_le`；写明的情形里严格，`patient_split_lt`）。直接抽病人（`h = 1`）最好。对一对固定的医院，顺序依赖用哪个度量（`hospital_split_renyi_lt`、`hospital_split_tv_lt`）。
2. **参加的次数固定还是随机（S13）。** 平均次数相同、记录的抽样率是 1 时，两条病人级的曲线恰好交叉一次（`patientSup_unique_crossing`）。它的数学和期权定价里更早的结果有很大的重叠，所以是"部分已知"。
3. **实际的除数（S14）。** 客户端用实际抽到的记录数做除数时，arXiv 2401.16251（第 1 到 3 版）公式 (8) 的服务器保证，按印出的形式，在写明的读法和三组参数下不成立（`realizedDivisor_printedServerEps_fails`、`realizedDivisor_full_participation_fails`、`realizedDivisor_longBatch_fails`）。这些参数离论文的训练设置很远。

**一个标注者（定理 Y4、Y5）。**

4. **更多的标签（Y4）。** 隐私单位是一个标注者的全部标签。`0 ≤ ε ≤ log(3 + 2√2)` 时，估计比例的最小的最坏误差是 `1/(4cosh²(ε/2))`，和标签的个数无关（`one_annotator_isLeast`）。
5. **发布一个排序（Y5）。** 错误的成对标签的个数的期望的最坏值，有精确的最小值（`rankWorstLoss_isLeast`）；三个回答、`e^ε = 3` 时是 `13/12`。

**用户级审计（定理 L18、L19）。**

6. **近似 DP 下的平均得分（L18）。** 每个用户最多四只金丝雀，或者 `ε` 够大时，最大值是精确的（`isGreatest_userMean_of_le_four`、`isGreatest_userMean_of_large`）。一般的情形是一个猜想。
7. **三只金丝雀（L19）。** `e^ε = 3` 时，没有一个固定的整数 `C`，使"全部猜对"的乘积机制对每个用户数 `U` 和每个 `v ≥ 2U + C` 都最优（`no_fixed_offset_allCorrect`）。它否定我们自己的一个猜想。

**私有的选择（定理 H19、H20）。**

8. **选关键词的个数（H19）。** arXiv 2602.14374 第 1 版定理 A.11 的不等式，按印出的形式，在写明的参数下不成立（`findBestK_printed_scale_fails`）。噪声的尺度是 `4/ε` 时它成立（`findBestK_repair_rdp`）；更早的文献里已经有这个尺度。
9. **裁剪分数的最坏的输入对（H20）。** 盒子里有一对输入对全部 `ε`（正的和负的）都最坏，当且仅当 `V = 2` 并且 `a = b`（`exists_isBoxDominatingPair_iff`）。只看 `ε ≥ 0` 时答案不同（`exists_dominating_of_one_le_three`）。

第 3 条和第 8 条里的"按印出的形式不成立"的意思和 3.9 节相同。反例不说明论文的实验结果无效。对外使用以前，需要一个人对照论文的原文。

**这些结果的级别。** 它们是小而干净的问题的精确答案，加上两组明确的反例。它们不是著名的难题。

### 3.12 归属的上限和调参、合成文本、联邦训练、文本的私有化

[docs/归属上限与调参、合成文本、联邦训练与文本私有化.md](docs/归属上限与调参、合成文本、联邦训练与文本私有化.md) 是 12 月 24 日第十轮的结果：十四个定理，在十四个 Lean 文件里。下面是简短的列表；条件、读法和限制在文档里。

**归属的上限和调参（定理 S15、S16、H21、H22）。** 它们不检验已发表的保证。

1. **病人、医生和医院的上限（S15）。** 每个医生只属于一家医院时，一次贪心的扫描同时满足全部上限，去掉一个人的改变只由上限决定（`NoteTable.nestedCaps_clinician`）。归属交叉时，每个上限都是 1，去掉一个病人也可以使总和的改变达到病历条数的三分之一（`NoteTable.crossing_family`）。
2. **先取平均（S16）。** 每个病人的病历先取平均。去掉一个医生时，最大的改变有精确的整数公式（`avnMeanClip_remove_isGreatest`）。
3. **病人级的调参（H21）。** 训练随机的次数，只公布最好的一次。病人有很多条记录时，参数有精确值（`isLeast_tunedEps`）；它小于两种常用的计算顺序的结果。
4. **调参的整条曲线（H22）。** 基础的机制是 `(ε, δ)`-DP、次数是几何分布时，隐私曲线有精确的公式（`isGreatest_tunedDelta`）。在常见的参数下，和已有的会计相比，节省很小。

**合成文本（定理 Z1 到 Z4）。**

5. **一个秘密的两次发布（Z1）。** arXiv 2510.10990 第 1 版定理 3 的相加的不等式，在猜下标的读法下，按印出的形式不成立（`not_naiveCompositionRule`）。`p = 1/m` 时正确的界是乘积（`secretProtected_adaptComp_reciprocal`）。论文的定理 2 不使用这条定理。
6. **同时发布条数和中心（Z2）。** 同一篇论文的定理 1，在写明的读法和两个构造的例子里，按印出的形式不成立（`not_oneRoundClaim_four`、`not_oneRoundClaim_many`）。两种噪声都乘以 `√2` 就足够（`oneRoundClaim_sqrt_two`）；这个修复来自已知的计算。
7. **精确的数据量（Z3）。** arXiv 2606.00342 的证明里用的一个中间的保证（截断以后的票数）不成立（`printed_one_delta_gt`、`printed_sixteen_fails`）。对定理里的最后的中心，这里没有结论。
8. **只发布赢家（Z4）。** 增加或者删除一票、`K ≥ 2` 个候选时，保护至少和噪声是 `σ/√(1 − 1/K)` 的高斯机制一样好（`winnerDelta_le_of_voteAdj`）。对全部 `K`，最坏情形没有节省（`voteValues_isLUB`）。

**联邦训练和低秩训练（定理 W1 到 W3）。** 公开的机器审查（pith.science）已经对这三条被检验的定理提出过疑问。

9. **很多本地步（W1）。** arXiv 2507.09990 第 1 版定理 1 的噪声除以客户端的个数。用一个常数对全部参数的读法，它按印出的形式不成立（`fedask_no_constant`）。例子的参数离实际很远。
10. **秘密的随机压缩（W2）。** arXiv 2509.08195 第 1 版定理 4.1 对每一组常数，按印出的形式不成立（`not_fedSGMPrivacyClaim`；参数是构造的）。另一条分开的结论：论文报告的 `(1.44, 10⁻⁵)` 对最坏的损失和梯度下降的服务器不成立（`fedSGM_bert_fails`）。它不涉及 Adam 的服务器。
11. **一次加噪声的幂迭代（W3）。** arXiv 2605.08443 第 1 版定理 5.2 的不等式，对一次调用、`ε₀ = 3, 6, 9`，按印出的形式不成立（`PowerDP.delta_rankOne_three` 和同类的定理）。邻近关系是我们的读法。我们不说论文报告的总预算被破坏。

**文本的私有化，和多次提问（定理 X1 到 X3）。**

12. **截断的 Laplace 噪声（X1）。** arXiv 2410.08027 第 1 版定理 3 的不等式，按印出的形式，在论文实验的八组预算下不成立（`truncLap_experiments_fail`；词向量是构造的）。文件给出写明的条件下最小的半宽（`truncLap_corrected_isLeast`）。
13. **按桶抽样（X2）。** arXiv 2505.05922 定理 4.1 的不等式，按印出的形式，在默认的参数下不成立（`cape_default_not_dp`；词向量是构造的）。界加上 `log N` 以后成立（`capeRelease_dp`）。
14. **对一个秘密的多次提问（X3）。** 攻击者自适应地提问 `T` 次以后，猜对的最大概率有精确的递归（`isGreatest_optValue`）。arXiv 2612.07555 第 2 版定理 1 的上界成立（`printed_theorem_one`）；文件说明它在什么条件下不是最紧的（`strict_gap`）。

"按印出的形式不成立"的意思和 3.9 节相同。反例不说明论文的实验结果无效。对外使用以前，需要一个人对照论文的原文。

**这些结果的级别。** 它们是小而干净的问题的精确答案，加上八组明确的反例。它们不是著名的难题。

### 3.13 数据处理、误差反馈、对比学习的损失、模型合并和推测解码

[docs/数据处理、误差反馈、模型合并与推测解码.md](docs/数据处理、误差反馈、模型合并与推测解码.md) 是 12 月 25 日第十一轮的结果：十个定理，在十个 Lean 文件里。下面是简短的列表；条件、读法和限制在文档里。

**这一轮有两次审查。** 12 月 25 日，Claude Opus 5.6 的独立的实例审查了它；它们没有参加证明。12 月 29 日，另一个模型（codex，gpt-6.3-astra）审查了全部十个 Lean 文件和文档。它没有找到错的 Lean 定理；它找到的文字问题（条件、读法、更早的来源）经过核对以后已经改正。

**训练以前的数据处理（定理 Q1、Q2、Q3）。**

1. **去掉近似重复（Q1）。** 一条新的记录可以使很多被去掉的记录回来。arXiv 2403.13041 第 4 版的命题 3 和脚注 5，在写明的读法下按印出的形式不成立（`euclidean_printed_lt`、`line_replace_one`）。论文对去掉的规则有两种写法；主要的定理用“不在好的簇里的记录都留下”的读法。对固定的成员规则，文件给出正确的上界（`card_changed_dedup_le`）和直线上的精确值（`real_isGreatest`）；对局部规则，文件给出一个修复（`dist_le_of_mem_changed`）。
2. **标准化（Q2）。** 同一篇论文的命题 6，在标准化以后不再裁剪的读法下，对 1000 条一维的记录的一个例子不成立（`scaling_change_gt_printed`）。
3. **加噪声的最大分数（Q3）。** arXiv 2603.00811 第 1 版的公式 (31) 和 (32)：读法是：保证讲全部 `12,800,000` 个分数的一次共同的发布，每一对（图片，目标）有新的噪声，可能的目标有无穷多个。论文没有写明保证讲一个分数还是全部分数。在这个读法下，1000 个目标对 1001 个，`0 < ε ≤ 2` 时，印出的保证不成立（`not_dp_cosine_thousand_printed`），更大的噪声也没有帮助（`not_dp_cosine_thousand`）。

**把梯度裁剪到共享的数量上（定理 U1、U2）。**

4. **按出现次数裁剪（U1）。** arXiv 2506.08347 第 3 版的命题 4.1 和算法 1 的注释，在出现次数重新计算的读法下按印出的形式不成立（`not_propositionFourOne`、`not_algorithmOneSensitivity`）。文件给出精确的灵敏度（`maxRule_isGreatest`），和一条对删除有灵敏度 `C` 的规则（`harmonicRule_isGreatest`）。这些定理只讲灵敏度；它们不判断论文最后的隐私保证（推论 4.1）。
5. **对比学习的损失（U2）。** 删除和替换一条记录时，批梯度有精确的灵敏度（`isGreatest_remove`、`isGreatest_replace`）。arXiv 2310.03104 第 2 版的推论 4.3 和引理 4.5 合起来的界稍小（读法：各行的相似度可以不同；批大时差别不到 0.1%，数值）。arXiv 2306.08173 第 2 版的命题 3.1 在一种读法下缺少一个因子 `b`；带 `b` 的公式是已知的。

**误差反馈（定理 U3、U4）。**

6. **存起来，再发布（U3，这一轮的主要结果）。** arXiv 2311.14632 第 2 版的定理 3.7 给出带误差反馈的私有训练的噪声条件。读法是：观察者看见全部模型，批的大小固定，换一条记录。在这个读法下，它按印出的形式，在 `N = 42000`、`B = 1000`、`T = 420`、`ε = 8`、`δ = 8·10⁻⁶` 和一个构造的损失下不成立：`δ(8) ≥ 0.11`（`gpt2_release_ge`）。在同样的读法下，没有一个绝对的常数能代替 32 来修复它（`not_printedGuarantee_const`）。论文的证明用的是另一种读法（每条记录独立参加，加上一条记录）；对那种读法，Lean 里没有结论。
7. **一种正确的计算（U4）。** 加上或者去掉一条记录，并且这条记录的参加和其他记录的批互相独立时，全部输出不比预算的一个高斯混合更坏（`adaptive_budget_mixture_le`、`errorFeedback_account`）。固定大小的批没有包括。

**合并模型、推测解码和排序（定理 V1、V2、V3）。**

8. **合并的本地模型（V1）。** `N` 家医院各走 `T` 个本地步，只发布合并的模型。对全部数据都有效的最小的参数是 `√((T − 1) + 1/N)/σ`（`mergedSum_gdp_iff`、`mergedSum_steady_iff`），不是 `√(T/N)/σ`。arXiv 2407.19286 第 2 版的定理 4.6，在"辅助的值是隐藏的本地状态"的读法下，按印出的形式对全部 `N, T ≥ 2` 不成立（`printedParam_fails`）。反对意见本身已知（arXiv 2101.11693）。
9. **推测解码（V2）。** 大模型的每个词是纯 `ε₀`-DP。旁观者看见一个词和"接受或者拒绝"、词表至少有两个词时，对每个 `ε ≥ 0`，最坏的 `δ` 恰好是 `tanh(ε₀/2)`（`isGreatest_bitView`）。旁观者也看见被拒绝的词，并且词表至少有四个词时，对每个 `ε ≥ 0` 都有精确的公式（`isGreatest_draftView_all`）。小模型必须是公开的，并且不能读私有的提示。
10. **私有的排序（V3）。** arXiv 2610.37682 第 3 版的印出的界是有效的；文件给出精确的参数。"反转"的结论容易由一个已知的重排定理得到（arXiv 1512.03232）。

"按印出的形式不成立"的意思和 3.9 节相同。例子是构造的，不说明论文的实验结果无效。对外使用以前，需要一个人对照论文的原文。

**这些结果的级别。** 它们是小而干净的问题的精确答案，加上对七篇论文里十条已发表的陈述的检验。它们不是著名的难题。

### 3.14 训练程序的细节、评委和版本、提前停止、三个公开问题的进展

[docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md](docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md) 是 12 月 25 日第十二轮的结果：十三个定理，在十三个 Lean 文件里。下面是简短的列表；条件、读法和限制在文档里。

**这一轮的十三个文件里，十个有两次审查。** 12 月 25 日，Claude Opus 5.6 的独立的实例审查了全部文件；它们没有参加证明。12 月 29 日，另一个模型（codex，gpt-6.3-astra）审查了十个文件（I4、J1、J2、J3、K1、K2、M1、M2、M3、M4）和文档里对应的部分。它没有找到错的 Lean 定理；它找到的文字问题（条件、读法、更早的来源）经过核对以后已经改正。I1、I2、I3 的那一部分审查没有完成（服务方的内容过滤器停止了会话），所以这三个文件只有 Opus 的审查。

**这一轮的大多数定理讲程序的做法，不讲论文里的保证。** 只有 I2、K2 和 M2 检验印出的陈述，每一条都只在写明的读法下。

**训练程序里的四个细节（定理 I1、I2、I3、I4）。**

1. **低精度的和（I1）。** 程序先把裁剪以后的和舍入到 8 个有效位，再加噪声。这时一条记录可以把和移动 `32C`（`castThenNoise_not_gdp`，4113 条记录的例子）。一次舍入的一般的上界是 `C·√(3 + k²n²)`，`k = 2/(2^p + 1)`（`norm_rnd_sub_le_root`）。先加噪声再舍入时，界是 `C`（`noise_before_cast_gdp`）。
2. **裁剪以前的权重（I2）。** 权重依赖别的记录时，替换一条记录的最大的改变恰好是 `C·(2 + ∑(1 − ρ_j))`（`isGreatest_replace`）。文件给出"除以批的词数"的两条规则和类别权重的精确值。arXiv 2411.05733 第 1 版的命题 12：如果权重是从私有的标签算出的类别频率的倒数，并且每个批加一个按 `2C` 校准的噪声向量，它按印出的形式在写明的读法下不成立（`dist_threeRecords`、`not_logisticStep_gdp`）。权重公开时它成立。论文没有给出权重的公式，例子不用论文实验的参数。
3. **专家的容量（I3）。** 混合专家的容量按整个批计算时，加上一条记录最多把和移动 `C·min(2n + 1, (2kT + 1)^M)`；专家足够多时，这是最大值（`isGreatest_change`）。对每条记录单独计算容量时，界是 `C`。
4. **从数据算出的抽样率（I4）。** 抽样率是 `1/⌈N/B⌉` 时，取任意一个只看抽样率、噪声、步数和 `ε` 的计算：如果它在抽样率 `1/m` 给出小于 1 的值，就有一个批的大小和一对邻近的数据集，使真实的 `δ(ε)` 大于这个值（`no_valid_account`）。一个例子的 `δ(3)` 至少是 0.91，普通的计算给出最多 0.015（`loader_example`）。抽样率、除数、步数和噪声都公开时，普通的计算有效（`ruleRun_public`）。现象是部分已知的。

**奖励的基线、私有的评委、一直发布新版本（定理 J1、J2、J3）。**

5. **奖励的基线（J1）。** 用强化学习训练、并且裁剪梯度时，奖励减去的平均值决定灵敏度：裁剪每个得分向量、并且只用自己一组的平均值和样本标准差（除数 `G − 1`）时小于 `C`（`ownGroupSum_gdp_iff`）；先裁剪、再减去整批的平均值时恰好是 `2(1 − 1/n)C`（`n ≥ 2`，奖励在 `[0, 1]` 里；`norm_clipThenCentre_sub_eq`）；先减去、再裁剪时可以是 `(2n − 1)C`（`norm_centreThenClip_sub_eq`）；除以整批的标准差时没有 `常数·C` 的界（`exists_clipThenWhiten_sub_gt`）。原则是已知的。这四条规则都不是 arXiv 2610.07212 第 1 版的算法。
6. **私有的评委（J2）。** 一个知道私有数据的评委从 `n` 个隐藏的公开候选里选一个，只发布选中的文字。对全部评委都有效的最小的 `δ` 恰好是 `1 − (1 + e^(−ε/(n−1)))^(−(n−1))`（`isLeast_hiddenDelta`）。所以没有一个纯的参数对全部评委和全部公开的分布有效。两个事件的界是部分已知的（arXiv 2410.18234、arXiv 2502.18779）。发布序号时，在最坏情形没有保护（`indist_withIndex_iff`）。
7. **一直发布新版本（J3）。** 一个病人在每个版本里。总的代价由 `∑ T_j·q_j²` 是不是有限决定（`hockeyStick_versionRun_le`、`tendsto_hockeyStick_versions`）。条件是：抽样率公开，批的大小和噪声固定，观察者看见全部加噪声的和。计划的病人数线性增加时，每个版本用固定的步数，预算永远有限（`hockeyStick_constSteps_le`）；用固定的轮数，最坏情形的 `δ` 趋于 1（`tendsto_hockeyStick_constEpochs`）。

**提前停止和阈值检查（定理 K1、K2）。**

8. **只发布停止的时间（K1）。** 每次检查用新的高斯噪声、隐藏的分数不再使用、分数向同一个方向移动时，`T` 次检查的精确的最坏代价等于对 `T` 个正态变量的最大值做一次阈值检查的代价（`isGreatest_late`、`isGreatest_early`、`stopTime_dp_iff`）。在文档的例子的隐私水平，一次比较里的 Laplace 噪声的标准差更小（数值）。
9. **带高斯噪声的 AboveThreshold（K2）。** 对每个 `T` 有一个上界，预算只像 `√(ln T)` 那样增长（`prob_le_mixed`、`approx_mixed`）。噪声固定，并且查询减去阈值的值没有下界时，对全部 `T` 都有效的保证必须有 `δ ≥ 1`（`one_le_of_forall_checks`）。arXiv 2509.08804 第 1 版的定理 1：全部查询向同一个方向移动时成立，常数恰好相同（`approx_same_scales`）；允许不同方向时，它按印出的形式对 `δ = 1/(N + 1)` 和足够大的偶数 `N` 不成立（`same_scales_fail_mixed`），常数 `1/4` 和 `√2` 有效（`approx_mixed_scales`）。Lean 的反例用实数的查询值。查询只取 0 和 1 时也有反例（数值结果，不在 Lean 里）：公开的阈值是 3，`ε₀ = 4`，前一段 `10⁸` 次检查，后一段 `10⁵` 次检查，超出量大约是 `2.58δ`；阈值 3 高于查询值的范围，这些参数离论文的实验很远。第十三轮把这个情形做成了 Lean 定理（3.15 节）；阈值在 `[0, 1]` 里时，阈值 1 和 1/2 有数值的反例，阈值 0 的情形仍然公开。在论文实验的参数下，印出的不等式成立（数值）。2020 年的一篇相关的论文只读到摘要，所以这里的"没有找到"比较弱。

**上一轮的三个公开问题（定理 M1、M2、M3、M4）。**

10. **合并的本地模型（M1，接着 V1）。** 如果裁剪以后的一步不放大距离，最小的有效的参数恰好是 `T/(σ√(T + N − 1))`（`mergedSum_nonexpansive_gdp_iff`）。**警告：**"凸的光滑的损失和小的步长"不保证这个条件；二维的一个凸的损失对每个步长都放大距离（`warn_expansive_all_steps`）。这个现象和它的构造是已知的（arXiv 2606.28123）；文件只增加具体的有理数和 Lean 证明。一般的凸的损失的问题仍然公开。
11. **误差反馈的阈值（M2，接着 U3）。** 批的大小固定，换一条记录。原始梯度被第一次裁剪去掉的部分不大于第二个裁剪长度 `C₂` 时，隐藏的状态不积累，全部输出是裁剪长度为 `C₁ + H` 的一次 DP-SGD 的输出和公开的噪声的函数（`state_eq_of_card`、`run_eq_dpsgd`）。这个部分大于 `C₂` 时，有例子把很多步的影响存起来，在最后一步发布，以前的输出完全相同（`exists_silent_store`）；例子的梯度依赖步数。对 Poisson 抽样的读法，这里没有 Lean 的结论。
12. **推测解码的一个计算（M3，接着 V2）。** 旁观者也看见被拒绝的草稿词时，五个点上的一对分布对每个词数 `T` 和每个 `ε` 给出有效的上界（`starAccount_mem_upperBounds`）。词表至少有四个词、`ε ≥ T·ε*` 时，精确值是 `1 − (1 − V)^T`（`isGreatest_adaptive_of_starLevel`）；更大的 `ε` 不能使需要的 `δ` 更小。五个点的构造容易由已知的结果得到（arXiv 2207.04380）。
13. **两个词的精确值（M4）。** 一对分布不能同时在两个水平达到单个词的曲线（`draftView_two_levels`、`not_exists_common_pair`）。两个词、`ε ≥ ε*` 时有精确值（`isGreatest_two_tokens`）。`0 ≤ ε < ε*` 的情形仍然公开。

"按印出的形式不成立"的意思和 3.9 节相同。例子是构造的，不说明论文的实验结果无效。对外使用 I2、K2 和 M2 以前，需要一个人对照论文的原文。

**这些结果的级别。** 它们是小而干净的问题的精确答案。它们不是著名的难题。我们认为最有用的是两条规则：裁剪以前，一个梯度只能乘公开的数或者只依赖同一条记录的数；抽样率、除数、步数和噪声都必须是公开的。
### 3.15 高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码

[docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md](docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md) 是 12 月 29 日第十三轮的结果：十个定理（T1 到 T10），在十个 Lean 文件里。下面是简短的列表；条件、读法和限制在文档里。

**这一轮的分工和以前不同。** Lean 的证明由另一个模型（codex，gpt-6.3-astra）写。新的调研也由它做。候选的结论和每个 Lean 文件由 Claude Opus 5.6 的独立的实例检查：它们没有参加证明，自己读论文，自己写程序重新计算。Claude 选择目标，检查编译、公理和陈述，并且改正审查指出的文字。审查没有找到错的定理；它指出的文字问题已经改正，改正以后的文字没有再被审查。十份审查报告是 `reviews/opus_scan13_lean_audit_p1_manytokens.md`、`p2_balance`、`p3_loader`、`p4`、`p5_majority`、`p6_inrange`、`p7_lifetime`、`p8_whitening`、`p9_reference` 和 `p10_pairs`（同样的前缀）。

**只有 T1、T2 和 T7 检验印出的陈述，每一条都只在写明的读法下。** T2 也证明一个正面的结论：阈值是 0 时，印出的不等式成立。别的定理讲程序的做法。

**带高斯噪声的阈值检验，和一个固定的参考分数（定理 T1、T2、T3）。**

- **T1：带高斯噪声的 AboveThreshold，查询只取 0 和 1（接着 K2）。** 文件 `DPLean/Selection/GaussianThresholdBinary.lean`。对每个 `ε₀ > 0` 和每个足够大的 `N`，有一个公开的阈值 `τ > 1`、两组取值在 `{0, 1}` 里的查询（它们向不同的方向改变）和一个事件，使 arXiv 2509.08804 第 1 版定理 1 印出的不等式在 `δ = 1/(N + 1)` 时不成立（`same_scales_fail_binary`）。这个阈值随 `N` 趋于无限（`binaryThreshold_tendsto`）。文件也证明一个对全部 `N` 都有效的界，条件是查询减去阈值的值有下界（`approx_mixed_lower_bounded`）；它的常数比印出的大。证明里的 `N` 很大；数值上，`ε₀ = 4` 时反例从大约 `10⁸` 次检查开始。阈值在 `[0, 1]` 里的情形是 T2。数值结果（两个独立的程序，不在 Lean 里）：阈值是 1、`ε₀ = 12`、两段 `10⁹` 和 `10³` 次检查时，超出量大约是 `1.49δ`；阈值是 1/2、`ε₀ = 32`、两段 `5·10¹⁴` 和 3 次检查时，大约是 `5.2δ`。这些 `ε₀` 离论文的实验很远。
- **T2：带高斯噪声的 AboveThreshold，阈值在查询的范围以内（接着 T1）。** 文件 `DPLean/Selection/GaussianThresholdInRange.lean`。查询在 `[0, 1]` 里；公开的阈值是 `τ`；被检验的仍然是 arXiv 2509.08804 第 1 版的定理 1。文件有三条定理。（a）`τ ≥ 0` 并且 `0 < δ ≤ 1/2` 时，对全部 `N`、全部两组查询和全部事件，隐私的不等式在预算 `5ε₀²/32 + (√5/2)·ε₀·√(ln(1/δ)) + τ·ε₀²/8 − ε₀/80` 下成立（`approx_inRange`）。所以阈值是 0 时，印出的不等式成立，并且还有 `ε₀/80` 的余量。论文的例子用的阈值是 0。（b）印出的不等式不成立时，必须有 `τ·ε₀ > 1/10`（`inRange_failure_requires`）。（c）`√10 − 3 < τ ≤ 1`（`√10 − 3` 大约是 0.1623）并且 `ε₀ ≥ 4000/(τ + 3 − √10)` 时，有两组取值在 `{0, 1}` 里的查询，使印出的不等式在 `δ = 1/(N + 1)` 时不成立（`same_scales_fail_inRange`）。限制：（c）的参数没有实际的意义。`τ = 1` 时它需要 `ε₀ ≥ 4775`，检查的次数大约是 `10^920730`（数值）。数值上，小得多的参数已经有反例（`τ = 1` 时 `ε₀ = 12`；见 T1）。仍然公开：`0 < τ ≤ √10 − 3` 并且 `τ·ε₀ > 1/10` 的情形（一个数值的搜索在 `τ ≤ 0.16` 没有找到反例；搜索不是证明），和 `√10 − 3 < τ ≤ 1` 时中间的 `ε₀`。与检查的次数无关的界是部分已知的（arXiv 2402.06137 的定理 7，常数不同）；我们没有找到 `approx_inRange` 的界。
- **T3：一个固定的带噪声的参考分数（接着 K1）。** 文件 `DPLean/Selection/FixedNoisyReference.lean`。两种规则有同一个公式。（一）一个参考分数只加一次高斯噪声 `N(0, τ²)`；`T` 个挑战者的真实分数在两个数据集上相同，每个挑战者有新的噪声 `N(0, σ²)`；只发布"哪一次检查最早达到带噪声的参考"。（二）`K = T + 1` 个候选都有噪声 `N(0, σ²)`，只发布赢家；两个数据集只有一个候选的真实票数不同，差不超过 `Δ`。精确的隐私曲线是 `referenceProfile`：它是"保留参考"和"离开参考"两个事件的值里较大的一个，并且在全部挑战者的分数相等时达到（`stopValues_isGreatest`、`oneCountValues_isGreatest`）。`T = 1`、`τ = σ` 时，它是参数为 `Δ/(√2·σ)` 的高斯机制的曲线（`referenceProfile_one`）。简单的界对改变的分数用高斯机制（参数 `Δ/τ`）；精确的值更小。数值（审查报告，不在 Lean 里）：`T = 9`、`τ = σ = 2`、`Δ = 1`、`ε = 0.5` 时是 0.0349，简单的界是 0.0524；要达到 `(1, 10⁻⁵)`，`T = 1, 2, 9, 99` 时最小的 `σ = τ` 是 2.64、2.97、3.35、3.54，简单的界需要 3.73。所以候选少时差别明显，候选多时差别很小。限制：别的候选的分数必须在两个数据集上相同。全部候选用同一个私有的验证集打分时，一个病人改变全部分数，这条定理不适用；一票从一个候选移到另一个候选时也不适用（数值的反例在文件的说明里）。票数是整数时这个值是上界；是否达到没有证明。它回答了 `DPLean/Selection/GaussianWinnerSup.lean` 留下的 `K ≥ 3`、实数票数的情形。两个一般的公式没有找到；`T = 1` 的情形容易得到。

**训练程序里的三个细节（定理 T4、T5、T6）。**

- **T4：混合专家模型的均衡损失（接着 I3）。** 文件 `DPLean/Noise/LoadBalanceRelease.lean`。模型是抽象的：每条记录有一个线性映射 `J_i`（算子范数不超过 `R`），发布的和是这些映射作用在整批的平均负载上。加上一条记录时，这个和的最大的改变恰好是 `R·(√(n² + 1) + √2·n)/(n + 1)`（`isGreatest_loadChanges`；`n` 固定时的这个值已经在第十二轮 I3 的文件里）。它小于 `R·(1 + √2)`，趋于这个数，但是不达到（`isLUB_loadChanges`）。文件也给出替换一条记录的精确值（`isGreatest_swapChanges`）、每个词选 `k` 个专家时的精确值（`isGreatest_tokenLoadChanges`，需要至少 `2k` 个专家）和对应的高斯机制的保证（`balanceRelease_gdp`）。均衡项放在裁剪**以前**时，上界是 `C + √2·R·n/(n + 1)`（`clipBalanceSum_le`）；映射的范数是 `√2·(n + 1)·C` 时，一条记录可以翻转全部裁剪以后的梯度，改变是 `(2n + 1)·C`（`exists_clipBalance_flip`）。限制：每条记录在平均值里的权重相同；按词数加权的损失只在每条记录的词数相同时有这个形式。门的和是 1 时，映射把全是 1 的向量映到 0，这时上界仍然有效，但是专家的个数有限时最大值不达到。与 `n` 无关的界是部分已知的（arXiv 2310.03104 的定理 4.2 的论证给出小于 `3R` 的界）；精确值没有找到。
- **T5：按词数装批的数据加载器。** 文件 `DPLean/DataPipeline/TokenBudgetLoader.lean`。模型：记录的次序是固定的和公开的；每条记录的长度在 `ℓ` 和 `L` 之间；一个批从列表的开头取记录，直到长度的和超过预算 `W`。加上一条记录时，这个批最多失去 `K = ⌈L/ℓ⌉` 条旧的记录（`token_displacement`；这个计数已经在第十二轮 I3 的文件里）。所以裁剪以后的梯度的和最多改变 `(1 + K)·C`（`token_sens`）。`W ≥ L` 并且 `ℓ` 整除 `W` 时，这个值恰好达到（`token_isGreatest`）。长度全部相同时，上界是 `2C`（`uniform_token_sens`）；这是已知的值（arXiv 2508.15089、arXiv 2610.42139）。加载器跳过放不下的记录并且继续时，上界是 `2K·C`（`skip_sens`）；这个上界通常不达到，文件只对一组参数给出精确值（`skip_isGreatest`）。记录按长度排序、每 `B` 条切成一个批、发布全部批的和时，加在第一个批里的一条记录可以改变每一个批：有 `n` 个满的批时，全部和组成的向量的灵敏度恰好是 `√(4n + 1)·C`（`sorted_isGreatest`），对应的高斯机制的保证是 `sorted_gdp`。限制：按词数的两个定理只讲从开头取的**一个**批；把整个列表连续切成很多批时，后面的批可以改变更多，这个界不适用。批的代价是长度的和；带填充的代价（最长的长度乘记录数）是另一条规则。文件不检验任何一个具体的程序。这些公式容易得到；我们没有找到写出它们的来源。
- **T6：一直发布新版本时，从私有的数据大小算抽样率的两条规则（接着 I4 和 J3）。** 文件 `DPLean/Sampling/LifetimePrivateRates.lean`。一个队列一直增长；每个版本用 DP-SGD 重新训练并且发布；同一条记录在以后的每个版本里。"比例规则"用抽样率 `B/N`。"加载器规则"用 `1/批的个数`，批的个数是 `N/B` 向上取整。在同一个日程上（第 `j` 个版本的批的大小是 `k = j + 2`，共同的记录数是 `k²`，噪声和每个版本的步数相同），两条规则的结果不同（`square_fates`）。加载器规则的一个例子的损失对每个 `ε` 趋于 1（`tendsto_loaderLoss`），所以没有一个固定的 `(ε, δ)`（`δ < 1`）对全部版本数有效。比例规则对每个 `δ > 0` 有一个对全部版本数有效的 `ε`（`ratioLoss_le`、`squareRatio_budget`）。对同一类例子（共同的记录都贡献同一个单位向量），任意有限个版本、任意的共同记录数和抽样率时的下界是 `versionSums_ge`。限制：这是"有限对无限"的结论，不是"小"的结论。极限很慢：每个版本一步、`σ = 1` 时，数值上 1000 个版本以后 `δ(1)` 大约是 0.64，10000 个版本以后大约是 0.75。比例规则的有限的预算很大（`T = σ = 1`、`δ = 10⁻⁵` 时公式给出 `ε` 大约是 15.6），没有实际的用处。加载器规则的结果需要批的大小增长，并且每个版本的大小都在一个跳变点上；这是最坏的日程，不是典型的数据。`square_fates` 的两半是不同的 Lean 对象（一个例子，和全部允许的运行）；一个纸上的论证连接它们。步数是公开的，发布里没有除数。"从私有的大小算抽样率会破坏保证"是已知的（arXiv 2405.20769 第 9 节，arXiv 2602.17454 第 4.3.7 节）；两条规则在一个日程上的比较没有找到，它容易得到。

**用户和病人（定理 T7、T8）。**

- **T7：用户级私有均值的用户数（检验 arXiv 2311.03797 第 1 版的定理 3.2）。** 文件 `DPLean/Sampling/ConcentrationGateMean.lean`。算法 2 有三步：先用带 Laplace 噪声的检验看用户的值是否集中；然后去掉离群的用户；最后发布带高斯噪声的均值。定理 3.2 印出的用户数的条件是 `n ≥ (8·log(T/γ) + 8·log(T/δ))/ε`。读法 R1：`T = 1`；每个用户有一个实数；`γ = δ`；Laplace 的尺度是 `4/ε` 和 `8/ε`（算法 2 用 `ε/2` 调用算法 1）。在这个读法下，`n = 450`、`ε = 1/2`、`δ = 10⁻⁶`、半径 `τ = 1/1000` 时，印出的条件成立，但是有两组只差一个用户的数据和一个事件，使印出的隐私的不等式不成立（`gate450`、`gate450_not_private`）。Lean 证明的差大于 `36δ`；数值的差大约是 `137δ`。一般的定理：`n ≥ 3` 并且 `δ < (3/16)·exp(−3n/(10·b_q))` 时，有一个半径使隐私不成立（`gate_printed_noise`；`b_q` 是第二个 Laplace 的尺度）。对每个 `0 < ε < 10` 和每个 `0 < δ ≤ 1/200`，有一个满足印出的条件的 `n` 和一个半径，使隐私不成立（`gate_R1`；它不讲每一个 `n`）。如果算法在每个半径都满足隐私，那么 `n ≥ 80·log(3/(16δ))/(3ε)`（`gate_necessary`）。**什么仍然有效。** 同一篇论文的命题 3.6 用更强的条件 `n ≥ 40·log(4T/δ)/ε`；在上面的参数下它需要至少 1217 个用户（数值）。在那个条件下，这一族例子的下界小于 `δ`，所以它不给出反例（`gate_prop36`；这条定理不是命题 3.6 的证明，我们没有检查命题 3.6 的证明）。两个条件的阶相同，只有常数不同，所以这个例子不影响论文的效用的结论和速度。另一种读法 R1'（尺度 `2/ε` 和 `4/ε`）加上 `γ = δ` 时，这一族例子的下界也小于 `δ`（`gate_R1_prime_equal`）；数值上，在上面的参数下这一族没有反例。`γ = 1/2` 时有反例（`gate_R1_prime`）。所以结论依赖读法。论文没有写 `γ` 的范围。**限制。** 我们只读了 arXiv 第 1 版的网页，没有读会议的版本，对它没有结论。参数是我们选的，不是论文的实验的参数。更晚的论文用同一个过滤器和更大的常数（arXiv 2410.18391、arXiv 2611.28460 的引理 B.2）；我们没有找到指出定理 3.2 的常数的公开的说明。一个读者比较印出的常数（8 + 8）和证明需要的常数（40）以后，容易得到这个例子。所以这是关于一个印出的常数的说明，不是大的结果。
- **T8：奖励的白化，一个病人有几个提示（接着 J1）。** 文件 `DPLean/PostTraining/WhiteningPatientUnit.lean`。程序用整批的平均值和标准差把奖励变成系数；更新是"系数 × 裁剪以后的得分向量"的和，除以公开的 `G`。去掉一个病人的 `r` 个回答、留下 `m` 个回答（`n = m + r`）时，系数的改变最多是 `√(n(n + m))`（`change_le_sqrt`）。没有稳定常数、奖励在 `[0, 1]` 里时，最小上界是 `signBound m r`（`change_le_sign`、`sign_isLUB`）；`m` 和 `r` 是正的偶数时它至少是 `m + √(nr)`（`exists_even_near`）。所以更新的改变的最小上界在 `n·C/G` 和 `√2·n·C/G` 之间（`update_le`、`exists_update_eq`）：这是整批的量级，不是一个病人的量级。奖励只取 0 和 1 时，最大值恰好是 `2q/(√q + nc)`，这里 `q = j(n − j)`，`j = min(r, ⌊n/2⌋)`，`c` 是稳定常数（`change_le_binary`、`exists_binary_eq`）。一次带高斯噪声的发布是 `μ`-GDP，当且仅当每对允许的大小都满足 `(C/G)·signBound/σ ≤ μ`（`patient_gdp_iff`）。数值的例子（审查报告，不在 Lean 里）：一批有 128 个提示，这个病人有 4 个，`G = 4`；只减去平均值时改变最多是 `7.75C`，白化时是 `44.5C`（0 和 1 的奖励）和 `148.3C`（实数的奖励）。限制：这是最坏情形。得分向量可以是任何长度不超过 `C` 的向量；接近上界的奖励很特别（留下的回答的奖励几乎相同）。除数是公开的 `G`；只有一次更新；至少留下一个提示。"整批的统计量破坏逐条记录的界"是已知的；一个提示时的量级 `√n` 在 J1 里；0 和 1 的公式容易得到；实数的最小上界没有找到。规则：在每个提示或者每个病人自己的一组回答里计算统计量。

**解码（定理 T9、T10）。**

- **T9：推测解码，三个或者更多的词（接着 M3 和 M4）。** 文件 `DPLean/Prediction/SpeculativeManyTokens.lean`。词数 `T ≥ 3`、词表至少有四个词、`ε ≥ (T − 2)·ε₀ + ε*` 时，最大的值恰好是 `1 − (1 − V)^T`（`isGreatest_many_tokens`）。一步的递推对每个实数 `ε` 成立（`many_tokens_step`）。这个范围和上一轮的范围 `ε ≥ T·ε*` 互相不包含；文件给出它们的次序（`many_tokens_ranges`）。一个由递推定义的阈值给出更大的范围（`isGreatest_iterated_tokens`、`iterationThreshold_le`）。这些范围是充分的，不是最大的：`T = 3`、`ε₀ = 1` 时，一个搜索程序在水平 1.2012 以下找到更大的值，递推的阈值是 1.5339（数值）。`T ≥ 3` 的完整的曲线仍然公开。
- **T10：扩散解码里一步同时选两个位置（一项的精确的最坏值）。** 文件 `DPLean/Prediction/PairSelectionOrderTwo.lean`。模型是抽象的：`m` 个位置有正的权重，程序一次抽出一对位置，概率和两个权重的乘积成正比；公开的输入的权重是 `w_i`，私有的输入的权重是 `w_i·r_i`，因子 `r_i` 的比不超过 `e^t`。两个分布的 2 阶 Rényi 散度最多是 `2·log(1 + c·(cosh t − 1))`，`c = (m − 2)/(2(m − 1))`（`pair_privacy`，`m ≥ 2`，两个方向）。`m` 是偶数并且 `m ≥ 4` 时，这个值是最大值（`pair_divergence_isGreatest`）；等号的条件是 `pairSum_eq_iff`，所以 `m` 是奇数并且 `m ≥ 5` 时上界不达到。这个值不大于 `min(2t, t²)`（`pairFactor_log_le`）。来源：arXiv 2612.33609 第 1 版的引理 3 在 2 阶时对这一项给出 `min(2t, t²)`；论文的界**仍然有效**，它的第 VIII 节说更紧的计算是公开的问题。数值（审查报告，不在 Lean 里）：在论文的一组实验参数下，总的 `ε` 从 798.8（印出的界）和 727.2（已知的值域有界的界）降到 531.1；大部分下降来自简单的极限 `4·log cosh(t/2)`（542.7）。限制：531 仍然没有实际的意义，所以实际的结论没有改变。定理只讲一项、2 阶和每步两个位置；它不描述完整的解码器，也不说整个过程的界是紧的。论文的邻近关系是一份文件和它自己的公开的删减版，不是病人级的关系。值域有界时的界 `2·log cosh t` 是已知的（arXiv 2510.25746 的定理 26，arXiv 2610.19573 的推论 5）；成对选择的精确公式没有找到。文件里的 `pair_divergence_isGreatest` 是审查者写的定理，由 Lean 检查。

"按印出的形式不成立"的意思和 3.9 节相同。这十条都是小而干净的问题的精确答案，不是著名的难题。把 T1、T2 和 T7 用在对外的材料里以前，一个人必须先对照论文的原文。

### 3.16 高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪

[docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md](docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md) 是 12 月 29 日第十四轮的结果：八个定理（D1 到 D8）。六个在新的 Lean 文件里，两个是已有的文件里的补充。下面是简短的列表；条件、读法和限制在文档里。

**分工和第十三轮相同。** 候选来自 codex（gpt-6.3-astra）的调研。Claude Opus 5.6 的独立的实例在证明以前复查每个候选。Lean 的证明由 codex 写。Claude Opus 5.6 的另外的独立的实例审查每个 Lean 文件。审查没有找到错的定理；它指出的文字问题已经改正。

**只有 D3 和 D6 检验印出的陈述，每一条都只在写明的读法下。** 别的定理给出精确的答案或者上界，或者回答以前的文档留下的问题。

**选择和排名（定理 D1、D2）。**

- **D1：一个病人改变全部分数时，高斯胜者的精确的隐私曲线（接着 T3）。** 文件 `DPLean/Selection/GaussianWinnerAllScores.lean`。`K ≥ 2` 个候选在同一个私有的验证集上打分；每个分数加独立的噪声 `N(0, σ²)`；只发布一次胜者；一个病人可以改变每个分数，最多 `Δ`。对每个 `ε ≥ 0`，取遍全部分数的对和全部事件的最大值恰好是 `groupWin j (K−j) (t + 2Δ/σ) − e^ε·groupWin j (K−j) t` 的最大值，取遍组的大小 `0 < j < K` 和实数 `t`，并且达到（`supValues_isGreatest`）。最坏情形是两组分数：病人把一组升高 `Δ`，把另一组降低 `Δ`。验证集有 `N` 行、病人替换 `k` 行时也有精确的公式（`panelValues_isGreatest`）。`K ≤ 3` 时它等于 T3 的值（`supValues_isGreatest_small`）。数值：目标是 `(1, 10⁻⁵)` 时，需要的 `σ/Δ` 是 5.28、6.91、7.96（`K = 2, 8, 32`）；发布全部带噪声的分数的界需要 5.28、10.55、21.10。两组一样大的例子已经在 arXiv 2605.29388 第 1 版的附录 B.1 里；arXiv 2503.10945 第 3 版把一般的问题列为公开的问题。对全部分数和全部事件的精确曲线，我们没有找到。它不是封闭的公式；只讲一次发布。
- **D2：排行榜里一个评分人的精确的纯代价。** 文件 `DPLean/PostTraining/ComparisonGraphLaplace.lean`。设置来自 arXiv 2611.13485 第 1 版的机制 (3.1)：从成对的比较拟合分数，目标函数加尺度是 `l` 的 Laplace 噪声，发布完整的分数向量。那篇论文的命题 1 用另一种邻近关系，它仍然成立。这里日程是公开的，一个单位改变自己的全部判断。发布满足纯 `ε`-DP，当且仅当 `2·maxCut/l ≤ ε`（`statistic_pure_iff`、`ridgeLaw_pure_iff`）；`maxCut` 是这个单位的比较里能被一个划分分开的最大个数。每次比较的两端不同时，它至少是比较数的一半（`card_le_twice_maxCut`）。`(ε, δ)` 的最坏情形总是来自一个排名（`ridgeLaw_approx_iff`）。灵敏度的恒等式已知（arXiv 0908.1397）。

**检索和解码（定理 D3、D4）。**

- **D3：按记录记账的过滤器（检验 arXiv 2511.04332 第 1 版里定理 1 后面的一句陈述）。** 文件 `DPLean/Prediction/IndividualFilterRetrieval.lean`。先说仍然成立的部分：定理 1 讲预算用完时停止整个计算的过滤器，它不受影响。被检验的陈述说算法 1 满足 `(α, ε_max)`-Rényi DP。读法：第 5 行用当前的活动集，第 8 行用更新以后的活动集。参数：`k = M = 1`、两个类别、`T = 2`、`α = 2`、`ε_max = log(7/3)`、`δ_max = 0`、`σ = 1/(√2·probit(3/4))` 和四条写明的记录。这时每条留下的记录都没有超过预算（`retained_budget`），但是两次回答的二阶矩是 `49/9`，允许的值是 `7/3`（`three_quarters_filter`）。原因已知：付费的记录的集合依赖私有的数据（arXiv 2008.11193）。这是一个带有精确例子的说明；参数不是论文的实验的参数。
- **D4：修复后的推测解码的最小的纯参数（接着 V2）。** 文件 `DPLean/Prediction/SpeculativeDecoding.lean` 里新加的部分。观察者看见被拒绝的草稿词。写 `E = e^(ε₀)`。参数 `log[(E − β)²/(E·(1 − β)²)·(1 + β·tanh(ε₀/2)/(1 − β))]` 对每个有限的词表足够（`repairDraftView_le_sharp`）；词表至少有四个词时它是最小的（`isLeast_repairDraftCost`）。它不大于第十一轮的参数（`repairDraftCost_le`）。`ε₀ = 0.1`、`β = 0.5` 时是 0.3306 对 0.3727（数值）。

**训练的程序（定理 D5、D6）。**

- **D5：按词数切成接连的批（接着 T5）。** 文件 `DPLean/DataPipeline/SuccessiveTokenBatches.lean`。列表的次序是公开的；每个批是剩下的列表里长度的和不超过 `W` 的最长的前缀；程序发布前 `T` 个批的和。长度在 1 和 `L` 之间、`1 ≤ L ≤ W` 时，加上或者去掉一条记录的精确的 L2 灵敏度是 `C·√(∑_{i<T} (d(i) + d(i+1))²)`，`d(i) = min(W, 1 + i·(L − 1))`（`slot_isGreatest`）。`L > 1` 时影响一批比一批大，最后整个批都改变。批的个数最多改变 2（`batchCount_insert`）。实际的结论：对加上或者去掉一条记录的隐私，不要使用接连的装批。带填充的词数不包括在内。
- **D6：图训练里按出现次数裁剪，包括噪声的例子（接着 U1；检验 arXiv 2506.08347 第 3 版的推论 4.1 和公式 (3)）。** 文件 `DPLean/MultiAttribution/FrequencyClippingMechanism.lean`。先说仍然成立的部分：定理 4.2 假设一个灵敏度的界，它不受影响；在论文的实验的抽样率（`10⁻⁵`），我们没有找到超过界的例子。两种读法：出现次数在抽到的批里计算；度数的上限不改变度数都不超过 `K` 的图。参数：一次更新、阶 2、`σ = 1/2`、`C = 1`、`K = 5`、`k_neg = 4`、抽样率 1（小图）和 10000/10005（大图）。印出的界最多是 4（`printedAverage`）；对每个 `ε ≤ 8`，阶 2 的 Rényi 界不成立（`printedRates`、`printedUpdate`），所以两种 Rényi 散度的定义都包括在内。对每个共同的抽样率也有图使任何有限的界不成立（`anyCommonRate`）。梯度是例子的输入。按字面使用被引用的抽边的算法并且 `K = 5` 时，我们不作结论。

**病人级的两个补充（定理 D7、D8）。**

- **D7：抽病人还是抽记录。** 文件 `DPLean/Sampling/CappedSamplerComparison.lean`。投影来自 arXiv 2611.38585 第 1 版；那篇论文的整批的结果仍然成立。先抽样，再把每个病人的记录数限制到 `D`。一个病人最多有 `K` 份记录，`X` 是以概率 `q` 抽记录时抽到的他的记录数，`2 ≤ D ≤ K`。以概率 `p` 抽病人的曲线在每个 `ε ≥ 0` 都不高于抽记录的曲线，当且仅当 `p ≤ Pr[X ≥ D]`（`patient_le_iff`、`largest_rate`）。平均保留的记录数相同时，抽病人在足够大的 `ε` 严格地更差（`matched_rate_gt`、`eventually_patient_gt`）。两条曲线对带投影的训练有效，并且由一个星形的例子达到（`note_private`、`patient_private`、`star_reached`）。它只比较隐私，不比较效用；步数多时，交叉点的 `δ` 可以小到没有实际的意义（数值）。
- **D8：带稳定常数的奖励白化（接着 T8）。** 文件 `DPLean/PostTraining/WhiteningPatientUnit.lean` 里新加的部分。标准差加上 `c ≥ 0`；奖励在 `[0, 1]` 里；除数是公开的 `G` 或者实际的回答数。去掉一个病人时，更新的改变最多是 `(C/b)·H`，`H` 是一个闭式的上界（`changeR_le_stabBound`、`transfer_public`、`transfer_counts`）；`c = 0`、除数公开时，`H` 是 T8 的值（`stabBound_zero`）。`c > 0` 时它只是上界。数值：`c = 10⁻⁸` 到 `10⁻⁴` 让最坏情形的值最多减少大约 9%；除以实际的回答数时，更新和它的改变按同一个比例变小。所以 T8 的结论和规则不变：在病人自己的回答里或者用公开的统计量做白化。

"按印出的形式不成立"的意思和 3.9 节相同。这八条都是小而干净的问题的精确答案或者带有完整例子的说明，不是著名的难题。其中最有用的是 D1。把 D3 和 D6 用在对外的材料里以前，一个人必须先对照论文的原文。

### 3.17 第十五轮（12 月 30 日）：两次自适应的比较，和这一轮别的结果

这一节是 12 月 30 日第十五轮的结果。每个结果通过独立审查以后马上加入，所以这一节的条目是一条一条加上的。字母已经用完，所以这一轮的定理的编号是 15.1、15.2 等等；前面的数是轮数。

**分工和第十四轮相同。** 候选来自 codex（gpt-6.3-astra）的调研。Claude Opus 5.6 的独立的实例在证明以前复查每个候选。Lean 的证明由 codex 写。Claude Opus 5.6 的另外的独立的实例审查每个 Lean 文件。到现在为止，审查没有找到错的定理；它指出的文字问题已经改正。

- **15.1：同一个验证集上的两次高斯比较，第二次可以依赖第一次的胜者（接着 D1）。** 文件 `DPLean/Selection/TwoAdaptiveDuels.lean`。一个私有的验证集有 `N` 行，一个病人替换其中 `k` 行（`0 < k < N`）。一次比较取两个候选：每个候选在每一行的效用在 `[0, 1]` 里；程序给两个平均值各加独立的噪声，标准差是 `z/N`；程序只发布胜者。程序做两次比较。"自适应"的意思是：第二次比较哪两个候选，可以依赖第一次的胜者。"固定"的意思是：第二次的比较不依赖第一次的胜者。写 `s = √2·k/z`，`C = (N − k)/(√2·z)`，`p(x) = Φ(x + s/2)`，`q(x) = Φ(x − s/2)`。
  - 对每个 `ε`，自适应时最大的 `δ` 有精确的公式，并且达到；最大值取遍全部允许的比较和两个胜者的全部事件（`adaptiveDuels_isGreatest`）。固定时也有精确的公式（`fixedDuels_isGreatest`）。
  - `ε = 0` 时，自适应的值严格地大于固定的值；这对全部 `s > 0` 和 `C > 0` 成立（`fixed_lt_adaptive`）。所以固定日程的精确曲线不是自适应的程序的有效的界。
  - `e^ε ≥ p(−C)/q(−C)` 时，两个值相同（`adaptive_eq_fixed`）。数值上，这个阈值不是最小的：`(N, k, z) = (20, 5, 10)` 时它是 `ε ≥ 1.1146`，但是两个值在 `ε` 大约是 0.70 时已经相同。
  - 没有一种比较的选法对全部 `ε` 都是最坏的（`no_single_strategy`）。所以自适应的曲线是很多条曲线的上包络，不是一对数据集的曲线。
  - 行的模型：`panelPairs_eq_duelPairs` 证明一次比较的全部可能的概率对恰好是上面的 `s` 和 `C` 给出的集合。两次比较的乘积是定义；"一对数据集同时实现三个节点的概率对"有一个短的论证，它不在 Lean 里。
  - 数值，不在 Lean 里：`(N, k, z) = (20, 5, 10)` 时，`ε = 0` 的值是 0.354729（自适应）和 0.333747（固定）。在检查过的六组参数里，这个增加是固定的值的 6.2% 到 6.8%；`δ = 10⁻⁵` 时，两个 `ε` 的差别最多大约是 `10⁻⁴`。增加不总是这么大：`(20, 5, 100)` 时它大约是 0.04%。
  - 已有的工作：递推的公式，以及有界范围的机制在自适应时的差别，已经在 arXiv 1909.13830 第 2 版里（引理 3.2、定理 4、引理 6.4）。高斯比较的这些公式和"对全部正的参数严格"，我们没有找到；它们容易从已知的方法得到。独立审查把它叫做"一个小的精确答案"。
  - 实际的意义：差别很小。通常的自适应组合的界仍然有效。需要精确的值时，使用自适应的公式。
  - 不在 Lean 里：重复使用一个没有发布的分数；胜者必须参加下一次比较的规则；两个值相同的最小的阈值。
- **15.2：固定大小的隐藏的批，一个病人有几行时的纯的比；带高斯噪声的"前 `m` 名"的选择（接着 D1 和 15.1）。** 文件 `DPLean/Sampling/FixedBatchGroupPure.lean`。数据有 `N` 行，一个病人有其中 `k` 行，邻近的数据集替换这 `k` 行。每一轮，程序不放回地抽一个大小是 `b` 的批；批不发布。`J` 是批里这个病人的行数；它服从超几何分布。
  - 一般的引理：如果批里有 `j` 行病人的数据时，输出的概率的比最多是 `R(j)`，`R` 非负并且不减，那么对批取平均以后，比最多是 `E[R(J)]`（`sum_le_groupMean_of_groupBound`）。这里"最多是 `R(j)`"的意思写在定义 `GroupBound` 里：它比较共用不变的行的两个批。只对每个批单独有界是不够的。同一个批用 `T` 轮时，界是 `E[R(J)^T]`（`sum_le_groupMean_pow`）。这些界可以达到（`groupMean_isGreatest`）。`R` 严格递增、`T ≥ 2` 时，`E[R(J)]^T < E[R(J)^T]`（`groupMean_pow_lt`）。
  - 例子：`K` 个候选，每个候选的分数是批里一列的和，每个数在 `[0, 1]` 里；每个分数加独立的噪声 `N(0, z²)`；程序只发布最高的 `m` 个候选的集合。这时 `R(j)` 有明确的公式（`setProb_ratio_le`）。`T` 轮的全部输出的最大的对数似然比是精确的：每轮抽新的批时是 `T·log E[R(J)]`，一直用同一个批时是 `log E[R(J)^T]`（`setLogLosses_isGreatest`）。`T ≥ 2`、`0 < k < N`、`0 < b < N` 时，第二个值严格地更大（`fresh_lt_reused`）。Gumbel 噪声只有两组分数时的概率的闭式（`gumbelSetH_eq`），没有比的界。
  - 数值，不在 Lean 里：`(N, k, b, K, m, z, T) = (200, 5, 10, 6, 2, 10, 3)` 时，精确的值是 0.5325（新的批）和 0.8922（同一个批）。"先用一行的界，再用组隐私"给出 0.5433 和 0.9628。
  - 范围：这里只有纯 `ε`，没有 `(ε, δ)`；只有替换，没有加上或者去掉行。纯 `ε` 不是实际工作里常用的量。公式需要对数凹的噪声：对 Cauchy 噪声有一个数值的例子超过公式（不在 Lean 里）。
  - 已有的工作：组的超几何混合对高斯的 DP-SGD 已知（arXiv 2401.10294 的定理 3.3；arXiv 2403.04867 的命题 H.7）；一行的抽样因子已知（arXiv 1807.01647 的定理 9）；一个胜者的比已知（arXiv 2402.06137 第 2 版的定理 8）；对一条记录，同一个批和新的批的比较已知（arXiv 2610.27710）。一般的纯的引理容易得到。有界分数的"前 `m` 名"的比和精确的组合，我们没有找到。独立审查把它叫做"一个小的精确答案"；引理本身只是一个说明。
- **15.3：用私有的曲率选择训练哪个因子（检验 arXiv 2605.05769 第 1 版的定理 1 和附录 D 的论证，只在写明的读法下）。** 文件 `DPLean/Selection/PrivateCurvatureChoice.lean`。低秩微调有两个因子 `A` 和 `B`。这种方法每一轮只训练一个因子，并且用一个分数选择它：分数用带噪声的梯度和一个曲率项。
  - 先说仍然成立的部分：梯度更新的隐私保证（使用正确的会计时）不受影响。分数只用已经发布的带噪声的梯度（两个因子共用一个裁剪）并且曲率是公开的或者来自已经记账的私有的发布时，选择是后处理。收敛的结果不在这个分析里。
  - 读法：梯度带噪声；曲率来自同一个私有的小批；选择分数最大的因子；分数在一轮开始时计算。附录 D 写明前三点，没有写明分数的时间。算法 1 把分数列在本地更新以后。这个文件的定理只讲"一轮开始时"的读法。
  - 例子（`private_curvature_failure`）：秩是 1，两个因子是数，`A⁰ = 1`，`B⁰ = 0`，学习率是 `η`，一条记录的损失是 `(k/2)·W²` 或者 0。第一轮更新 `B`，第二轮更新分数更大的因子。没有这条记录时，`A` 不变的概率是 `1/2`。有这条记录并且 `η·k ≥ 2` 时，这个概率是 0。所以对任何噪声尺度，`δ < 1/2` 的 `(ε, δ)` 都不成立。`η·k < 2` 时，概率是 `(2/π)·arctan √(1 − η·k/2)`（`factorLaw_arctan`）。
  - 这个例子的条件：对手选择这条记录的损失；`η·k ≥ 2` 是大的曲率，裁剪梯度不限制它；这里一条记录就是整个批。批有 `n` 条记录时，一条记录对曲率的贡献是 `k/n`。参数是一个小的数学例子的参数，不是论文的实验的参数。我们没有读论文的代码。
  - 另一种时间（数值，不在 Lean 里）：曲率在本地更新以后计算时，选择仍然依赖这条记录，但是概率不是 0（`η·k = 2`、`σ = 10` 时大约是 0.84）。所以"对每个 `ε` 都有 `δ ≥ 1/2`"只属于"一轮开始时"的读法。
  - 可以使用的规则（`noisy_curvature_gdp`）：如果每一轮里带噪声的梯度是 `(1/σ)`-GDP，带噪声的曲率向量是 `(Γ/τ)`-GDP，那么任何选择的规则和任何最后的发布一起是 `√(T·(1/σ² + Γ²/τ²))`-GDP。这两个条件是假设；使用的人必须自己建立它们（裁剪每条记录的曲率向量到 `Γ`，加尺度是 `τ` 的噪声）。`noisyGapBit_approx_iff` 是库里已有的一个定理的另一种写法。
  - 已有的工作："依赖数据的选择不是免费的"是已知的（arXiv 2207.01560 的定理 4.2；arXiv 2503.12822 的命题 4.1 和 4.2；arXiv 2605.17432）。这个具体的例子，我们没有找到；它容易得到。独立审查把它叫做"一个带有精确例子的说明"。把它用在对外的材料里以前，一个人必须先对照论文的原文。
- **15.4：一次运行的审计，同时有病人级别和医院级别的保证时，"全部猜对"的最大概率（接着 L7 和 L16）。** 文件 `DPLean/Auditing/JointPatientHospitalAudit.lean`。一个医院有 `n` 个病人。每个病人有一个独立的、均匀的秘密比特。同一个发布有两个保证：病人级别的 `(ε, δ)`（改变一个比特），和医院级别的纯的 `η`（把全部比特换成任何别的比特）。审计者看发布，然后最多猜 `r` 个病人的比特；`r` 提前固定。"成功"的意思是：审计者做了 `r` 个猜测，并且它们全部正确。少于 `r` 个猜测算失败。写 `E = e^ε`，`H = e^η`，`D = nδ/r`。
  - 精确的值（`joint_audit_upper`、`joint_audit_attained`）：成功的概率最多是 `jointCeil`。它是方程 `x + Σ_{i=1}^{r} C(r,i)·max(x/H, (x − D)/E^i) = 1` 在 `[0, 1]` 里唯一的根（`jointCeil_unique`）。有一个机制同时满足两个保证并且达到这个值；这对 `r < n` 也成立。
  - 闭式（`joint_minimum`）：这个根是 `(1 + D·A_k)/(1 + A_k + B_k/H)` 在 `0 ≤ k ≤ r` 上最小的值，这里 `A_k = Σ_{i=1}^{k} C(r,i)/E^i`，`B_k = Σ_{i=k+1}^{r} C(r,i)`。
  - 和单独的检验的比较（`joint_comparison`）：只用病人的保证时，值是 `p = min(1, D + (1 − D)·(E/(1+E))^r)`。只用医院的保证时，值是 `h = H/(H + 2^r − 1)`。联合的值等于 `p`，当且仅当 `E^r·p ≤ H·(p − D)`。它等于 `h`，当且仅当 `H·(h − D) ≤ E·h`。两个条件都不成立时，它严格地小于 `p` 和 `h`。
  - 例子（`joint_seven`）：`n = r = 7`，`E = 2`，`H = 10`，`δ = 10⁻⁵`。联合的值是 `160021/3284000`（大约 0.0487），它小于 `1/20`。两个单独的值都大于 `1/20`（数值：0.0585 和 0.0730）。所以在百分之五的水平上，每个单独的检验都不拒绝，联合的检验拒绝。
  - 医院的保证是近似的 `(η, b)` 时，文件只有 `r = n` 时的一个上界（`joint_approx_upper`）。条件 `r = n` 是需要的：`r < n` 时同一个公式不是上界（定理 15.14）。数值（不在 Lean 里）：这个上界一般不可以达到（`n = r = 4`，`E = 3`，`H = 4`，`b = 3/10`，`δ = 0`：公式给出 `1161/3670`，线性规划给出 `3/10`）。
  - 怎样读一次拒绝：拒绝的是"两个保证同时成立"。它只在一种情况下说明 `ε` 的问题：纯的 `η` 已经用别的方法对同一个发布证明。从病人的保证用组隐私得到的医院的保证不给出新的信息（`δ = 0` 时 `H = E^n`，联合的值就是 `p`）。
  - 范围：这里只有"全部猜对"的事件。允许几个错误的阈值在定理 15.11 里。数值（不在 Lean 里，允许错误的四个例子）：我们比较有和没有医院的保证时，不被拒绝的最小的 `ε`。`η` 比医院的检验自己拒绝的边界高 0.1 时，这个 `ε` 增加 0.28 到 0.68；高 0.5 时增加 0.05 到 0.22；高 2 时增加不到 0.04。所以联合的检验只在一个窄的范围里有用。
  - 已有的工作：`δ = 0` 时这个值本质上已知（arXiv 1109.6761 的定理 4.1 的距离论证）。病人的不等式来自 arXiv 2410.22235 第 1 版的定理 9（在 arXiv 2305.08846 以后）。只用病人的保证的值在库里（L7、L16）。`δ > 0` 时的联合的值，我们没有找到。独立审查把它叫做"一个小的精确答案"，重要性最多是中等。
- **15.5：两个标签的教师投票，只发布带高斯噪声的标签（检验 arXiv 2605.26802 第 1 版第 3.2 节的式 (2)，只在写明的读法下）。** 文件 `DPLean/Selection/BinaryTeacherVote.lean`。`k` 个教师模型对一个问题投票，标签有两个。程序对一个票数 `n` 加噪声 `N(0, σ²)`，并且只发布标签"`n + 噪声 > k/2`"。一个病人最多影响 `s` 个教师，所以票数最多变化 `s`。写 `μ = s/σ`。
  - 精确的曲线（`label_profile`、`label_gain_eq`）：对全部实数的票数，这个标签的 `(ε, δ)` 曲线恰好是 `μ`-GDP 的曲线 `Φ(μ/2 − ε/μ) − e^ε·Φ(−μ/2 − ε/μ)`。所以对一次查询和一个固定的 `ε`，只发布标签不比发布带噪声的票数便宜。对整数的票数，这个值可以达到，当且仅当 `k/2 − s/2 − ε·σ²/s` 是一个自然数 `m` 并且 `m + s ≤ k`（`label_profile_nat_iff`）；这个条件不成立时，整数的票数有严格的节省。
  - 不依赖票数的界（`label_moment_le`）：每个阶 `α > 1` 的 Rényi 矩最多是库里的 `bitMoment α μ t` 对 `t` 的上确界。
  - 纯的参数（`label_pure_iff`）：`k ≥ 1`，整数的票数，改变一票。最小的纯的 `ε` 是 `log(Φ((1 − k/2)/σ) / Φ(−(k/2)/σ))`。
  - 印出的代价（依赖数据）。读法：一个带噪声的票数；`q = Φ(−|n − k/2|/(σ√2))`；式子在 `q·e^{2/σ²} < 1` 时使用；邻近的意思是改变一票（论文没有写明投票的邻近关系）。`k = 8`、`σ = 1`、票数 7 和 8、阶 10 时，按印出的形式，这个不等式在这些参数和这个读法下不成立（`eight_teacher_witness`）：印出的式子小于真的矩；用它转换出的 `ε`（`δ = 10⁻⁵`）小于 3，但是标签在 `ε = 3` 时的 `δ` 大于 `10⁻⁵`。数值（不在 Lean 里）：阶 10 的印出的代价是 1.547（票数 7）和 1.327（票数 8），真的散度是 3.018；`ε = 3` 时的 `δ` 是 0.00071。在平票（`k` 是偶数）和大的 `σ` 时，对每个阶 `α > 2π`，平票处的印出的代价也小于真的散度（`tie_bound_fails`）。
  - 仍然成立的部分：论文自己的备用的代价 `α/σ²`（改变一票）成立，`α/(2σ²)` 也够。组合和转换的步骤成立。只看标签的生成器是后处理。论文没有给出实验里的 `k` 和 `σ`，所以这里对论文报告的预算没有结论。
  - 原因（不在 Lean 里）：印出的式子有一个 `(2γ, 0)`-DP 的机制的界的形式（arXiv 1610.05755 的定理 3），这里用 `2/σ²` 代替 `2γ`。但是带阈值的高斯票数不是 `(2/σ², 0)`-DP。高斯的界在 arXiv 1802.08908 的定理 6 里。
  - 可以使用的规则：用不依赖数据的 `bitMoment`，`μ = s/σ`。数值（不在 Lean 里）：`σ = 40`、1000 次查询、`δ = 10⁻⁵` 时，一票的预算是 3.231（标签的代价）、4.106（`α/(2σ²)`）和 6.003（`α/σ²`）。
  - 已有的工作："发布依赖数据的代价有危险"是已知的（arXiv 1610.05755、arXiv 1802.08908；arXiv 2406.13985 讲一个有关的方法）。高斯的曲线和它的阈值检验是已知的（arXiv 1805.06530 的定理 5 和 8）。印出的代价在这里不成立，我们没有找到别人写过；它容易得到。正面的结果大部分已经在库里。独立审查把它叫做"一个带有精确例子的说明，加上两个小的精确答案"，重要性是低到中等。把它用在对外的材料里以前，一个人必须先对照论文的原文。
- **15.6：先投影再合并的低秩适配器，一个病人在几个医院有记录时的隐私（检验 arXiv 2608.03267 第 1 版的定理 1 式 (18)，只在写明的读法下；接着 W1）。** 文件 `DPLean/Sampling/ProjectedAdapterMerge.lean`。`K` 个医院各自有一个更新，每个更新加高斯噪声（标准差 `σ`）。服务器不发布普通的平均：它先从带噪声的更新计算一个主方向，然后只发布加权的和在这个方向上的投影。Lean 里的模型：秩是 1，每个医院的更新是两个实数，一轮，全部医院参加。一个病人在医院 `i` 最多把更新改变 `k_i`（欧氏距离）。写 `S = Σ k_i²`。
  - 上界（`projMerge_gdp`、`projMerge_le`）：对任何可测的方向规则，发布是 `√S/σ`-GDP。原因：噪声在规则以前加入，所以投影是后处理。
  - 下界（`projMerge_iSup`、`projMerge_sequence`、`projMerge_gt`）：权重是正的时，对每个主方向的规则，邻近的输入上的 hockey-stick 散度的上确界恰好是 `deltaGauss ε (√S/σ)`。所以在最坏的情况下，投影不减少隐私的代价。这是上确界；Lean 里没有关于达到的陈述。
  - 比较（`count_comparison`）：`(Σ k_i)² ≤ K·S`，等号成立当且仅当全部 `k_i` 相同。等权的平均的参数是 `(Σ k_i)/(σ·√K)`，所以 `k_i` 不相同时，投影以后的最坏情况严格地更大。这个比较只对等权的平均：权重和 `k_i` 成正比时，加权的平均的参数也是 `√S/σ`。它不比较效用。
  - 印出的速率（`fedgsa_no_constant`）。读法：`O` 是一个不依赖 `K` 的常数；噪声加在裁剪以后的和上；观察者看最后的两个因子；替换一条记录，敏感度是 1；`q_D = q_K = m = T = 1`（一步，全部数据）。噪声的方差是 `C₀·log²(2/δ)/(ε²·K)` 时，对每个 `C₀ > 0`、`ε > 0` 和 `0 < δ < 1`，`K` 足够大时发布不是 `(ε, δ)`-DP。所以按印出的形式，这个陈述在这些参数和这个读法下不成立。数值（不在 Lean 里）：`C₀ = 1`、`δ = 10⁻⁵` 时，最小的失败的 `K` 是 9（`ε = 3`）和 8（`ε = 6`）。
  - 仍然成立的部分：后处理的论证成立；没有因子 `1/K` 的普通的本地会计的保证成立。如果常数可以依赖 `K`，或者 `σ²` 是已经平均的噪声的方差，这个例子不给出违反。论文没有印出常数、邻近的定义和噪声的归一化，也没有印出实验里的 `K`；这里不检验任何报告的模型。
  - 范围：只有秩 1 和两个输出。上确界在输入上取，所以它对典型的数据没有结论（数值，不在 Lean 里：中心是 0 的输入的散度明显更小，例如 0.32 对 0.43）。"真的记录怎样给出这个模型"是写下的论证，不在 Lean 里。
  - 已有的工作：对印出的速率的疑问是部分已知的：一个公开的机器审稿对这篇论文提出了它，库里的 W1 对另一个方法处理同一个方差（那里一个本地步时除以 `K` 是对的；这里一步就够）。上界容易得到。投影合并的上确界，我们没有找到；arXiv 2610.33712 的定理 10 和 arXiv 2505.12805 第 2 版的推论 3.1 是有关的保证，它们没有下界。独立审查把它叫做"一个小的精确答案"，一个短的配套结果，重要性中等。把它用在对外的材料里以前，一个人必须先对照论文的原文。
- **15.7：一次运行的审计，训练集里恰好有 `h` 个候选的病人时的精确的最大值（接着 L7、L16 和 15.4）。** 文件 `DPLean/Auditing/FixedCountAudit.lean`。有 `n` 个候选的病人。训练集是其中 `h` 个病人的一个均匀的子集：个数是固定的，不是每个病人独立地投硬币。一个病人的全部记录一起进入或者一起不进入。隐私的保证是对"交换"说的：把一个在训练集里的病人换成一个不在训练集里的病人，参数是 `(ε, δ)`。审计者看一次发布，然后给出最多 `r` 个"在训练集里"的病人。`r` 和阈值 `v` 提前固定。"成功"的意思是：给出的病人里至少有 `v` 个真的在训练集里。
  - 精确的值（`fixedCount_upper`、`fixedCount_attained`）：写 `E = e^ε`。把权重 `C(h,j)·C(n−h,r−j)·E^j`（`j` 从 0 到 `r`）归一化，得到 `P(j)`；`B` 是 `P(j)` 从 `v` 到 `r` 的和。成功的概率最多是 `min(1, B + δ·h(n−h)·B(1−B)/(α(v)·P(v)))`，这里 `α(j) = j·(n − h − (r − j))`。条件是 `max(0, h+r−n) < v ≤ min(h, r)`；别的阈值是平凡的（值是 1 或者 0）。有一个机制满足这个保证并且达到这个值，所以它是最大值。`δ = 0` 时 `B` 是 Fisher 非中心超几何分布的尾部。
  - 全部猜对（`fixedCount_perfect`）：`r = v = h` 时，值是 `δ + (1 − δ)/Σ_t C(h,t)·C(n−h,t)·e^{−ε·t}`。
  - 给出的病人的个数依赖输出时（`fixedCount_variable`）：文件只有一个上界。它不是精确的值。
  - 一个警告的例子（`twoPatient_gap`）：两个候选，一个在训练集里。有一个机制对"加上或者去掉一个病人"是纯的 `ε`-DP，并且它猜对的概率是 `1 − e^{−ε}/2`。这个数严格地大于 `e^ε/(1+e^ε)`，就是独立的秘密的界在同一个 `ε` 时给出的数。所以独立的秘密的界不能直接用在固定个数的设计上。这不反驳印出的定理：arXiv 2305.08846 第 1 版的定理 5.2 和 arXiv 2410.22235 第 1 版的定理 9 写明独立的秘密。
  - 怎样换算（不在 Lean 里；这是已知的）：一次交换是一次去掉和一次加上。所以对"加上或者去掉"的 `(ε, δ)` 给出对交换的 `(2ε, (1+e^ε)·δ)`。
  - 数值（不在 Lean 里）。第一组：水平 5%，`δ = 10⁻⁶`，100 个候选，50 个在训练集里，全部猜对。这时审计最多可以证明交换的参数 6.103；换算成"加上或者去掉"的参数是 3.051。100 个独立的比特全部猜对时是 3.493。第二组（证明前的复查的线性规划，浮点数）：`n = 100`、`h = 50`、`r = v = 10`、"加上或者去掉"的 `ε = 1`、`δ = 0` 时，独立的秘密的界给出 0.0436，但是固定个数时真的最大值是 0.0770。这些数不比较训练过程的功效。
  - 范围：只有"猜这个病人在训练集里"的猜测有分数；"猜不在"的猜测不在这个文件里。这个构造是一个抽象的机制，不是一个训练算法。
  - 已有的工作：`δ = 0` 时全部猜对的值可以从 arXiv 1109.6761 第 1 版的定理 6.1 和 6.2 得到。`h = 1`、`δ = 0` 时达到的机制是本地隐私的子集机制（arXiv 1607.08025）。arXiv 2501.13278 第 1 版研究同一种交换的隐私，它没有成功概率的公式。固定大小的随机划分在实际的审计里使用（arXiv 2506.15349、arXiv 2507.15836）。对全部 `h`、`r`、`v` 和 `δ > 0` 的公式，我们没有找到。独立审查用不假设对称的线性规划检查了 315 个小的例子，并且把它叫做"一个小的精确答案"，重要性最多是中等。
- **15.8：排行榜的居中的分数的精确的纯代价（补全 D2）。** 文件 `DPLean/PostTraining/CentredComparisonScores.lean`。设置和 D2 相同：`n` 个公开的模型的分数从成对的比较拟合（逻辑损失的和、岭惩罚、带独立的 Laplace 系数的线性项，尺度是 `l`）；比较的安排是公开的；一个单位（一个评分人或者一个病人）可以改变它自己的全部标签。D2 证明：发布全部分数的向量是纯的 `ε`-DP，当且仅当 `2·maxCut/l ≤ ε`。这里的问题是：只发布居中的分数（向量减去它在全部模型上的平均值）时，精确的代价是多少。
  - 精确的代价（`centredStatistic_pure_iff`、`centredLaw_pure_iff`）：发布居中的分数是纯的 `ε`-DP，当且仅当 `B/l ≤ ε`。`B` 是"平衡的割"：把模型分成大小相同的两边（每边 `⌊n/2⌋` 个，`n` 是奇数时一个模型不在两边里），数这个单位的比较里跨两边的那些，每个算 2，一端在两边以外的算 1，然后取最大值。全部公开的模型都算，也包括这个单位没有比较的模型。`n` 是偶数时，`B` 是最大二等分的两倍。
  - 和 D2 的比较：`B ≤ 2·maxCut`（`balancedCut_le_twice_maxCut`）。全部向量的代价是正的时，节省的倍数严格地小于 2（`maxCut_lt_balancedCut`）。很多单位没有节省：如果一个最大的割可以用这个单位没有比较的模型填成平衡的，那么 `B = 2·maxCut`（`balancedCut_of_room`）；一个单位最多涉及 `⌊n/2⌋` 个模型时就是这样（这个条件在独立审查的 Lean 检查里，不在库里）。
  - 例子（`balancedCut_star`、`balancedCut_full_star`、`balancedCut_allPairs`）：一个参考模型和 `k` 个别的模型比较时，`B = min(2k, n)`，`maxCut = k`。所以只有 `k > n/2` 时才有节省；参考模型和全部别的模型比较时是 `n` 对 `2(n−1)`。每一对模型都比较一次时没有节省。
  - 只发布排名时（`uniformRanking_iff`、`ranking_isLUB`、`orderLaw_strict`）：`B/l` 是对全部公开的背景（可以有重复的比较）一致成立的最小的界，它是一个上确界。对每个固定的、有限的安排，`B > 0` 时排名的代价严格地小于 `B/l`。
  - 范围：只有纯的 DP。对独立的各向同性的高斯噪声，居中不给出节省（不在 Lean 里）。安排是公开的并且固定；"参加或者不参加"的改变不在这里。
  - 已有的工作：没有印出的陈述被反驳。arXiv 2611.13485 第 1 版也定义和为零的拟合，并且用后处理得到它，保证不变；它没有给出更小的代价。投影以后的 Laplace 噪声的充分的保证在 arXiv 2108.11527 的推论 17 和 arXiv 2410.17468 的命题 32 里。arXiv 2507.09388 第 1 版的命题 3.1 给出充分的条件。平衡的割的公式和排名的上确界，我们没有找到。独立审查把它叫做"一个小的精确答案"：它比一个说明多，但是它是已有文件的补全，不是单独的主要结果。
- **15.9：零阶的私有训练里，隐藏随机的方向能省多少隐私（一步，一个方向）。** 文件 `DPLean/Noise/HiddenGaussianDirection.lean`。零阶的方法不计算梯度。一步里，程序抽一个高斯的方向 `U`（维数是 `d`），沿着它计算损失的差的和（一个数），给这个数加噪声 `N(0, σ²)`，然后发布"带噪声的数乘 `U`"。问题是：如果观察者只看到这个乘积 `Y`，不看到 `U`，隐私是否更好。模型：这个数是 `U` 的一个可测的函数；病人的贡献最多把它改变 `k`；别的记录的共同的和的绝对值最多是 `m`。写 `T = k/2 − ε·σ²/k`，`G` 是 `(k/σ)`-GDP 的曲线在 `ε` 处的值。
  - 方向公开时（`public_isGreatest`）：最大的值恰好是 `G`。
  - 方向隐藏时（`hidden_eq_public_iff`）：隐藏的和公开的最大值相同，当且仅当 `|T| ≤ m`。所以别的记录的和的范围足够大时，在这个 `ε` 处隐藏方向不省任何隐私。原因：这个数可以依赖方向（有限差分对方向是奇函数），所以发布的向量可以带出带噪声的数的符号（`sign_hockeyStick`）。如果这个数是不依赖方向的常数，这个构造不能使用（证明前的复查：那时隐藏总是严格地更好；不在 Lean 里）。
  - `m < |T|` 时（`hidden_lt_public`）：隐藏的值严格地更小。文件里的明确的常数只说明"严格"；它太小，不能当作一个数使用。
  - 维数的界（`direction_gap_le`）：`d ≥ 3` 时，公开的值减去隐藏的值最多是 `(1 + e^ε)·T²/(√(2πe)·σ²·(d − 2))`。它是 `1/d` 的量级，但是常数不小：`ε = 1`、`δ = 10⁻⁵`、`m = 0` 时，这个界在 `d = 10⁴` 是 `1.16·10⁻³`，在 `d = 10⁶` 是 `1.16·10⁻⁵`，都大于 `δ`。所以对小的 `δ`，下面的读法依靠数值，不依靠这个定理。
  - 实用的读法（数值，不在 Lean 里）：`k = 1`、`δ = 10⁻⁵`、`ε = 1` 时，公开的噪声尺度大约是 3.73。`m ≥ 13.42` 时参数在区间里，所以一个有 31 条别的记录的普通的批没有节省。`m = 0` 时，可以省的噪声大约是 0.032%（`d = 10⁴`），和少于 0.001%（`d = 10⁶`）。所以对一次最坏情况的发布，隐藏方向不支持明显更小的噪声。
  - 范围：一步，一个方向，没有子抽样，全部层。模型允许任何可测的和，这比一个具体的损失族大：上界对每个损失族成立，但是一个受限制的族的值可以更小。多步、只发布最后的模型、几个方向都不在这里。
  - 已有的工作：arXiv 2612.28713 第 1 版里没有陈述被检验或者反驳：它的后处理的论证对两种观察者都成立（它的附录 A.4 不在 HTML 页面里，没有读）。"零阶的估计能不能放大加性噪声的隐私"是 arXiv 2507.05610 第 2 版提出的问题。arXiv 2506.00158 第 3 版对"多步、只发布最后一个迭代"报告正面的答案；这和这里的一次发布不冲突。最近的机制是 arXiv 2601.21719 第 1 版的定理 5（噪声以后的随机投影，一个上界）。arXiv 2310.09639 把方向当作公开的信息。这个阈值，我们没有找到；充分的方向容易得到。独立审查把它叫做"一个小的精确答案"，重要性是低到中等。
- **15.10：按词数切成接连的批，每一批的行数相同时的精确的灵敏度（补全 D5）。** 文件 `DPLean/DataPipeline/EqualFloorBatches.lean`。模型和 D5 相同：列表的次序是公开的；每个批是剩下的列表里长度的和不超过 `W` 的最长的前缀；程序发布前 `T` 个批的裁剪的和；相邻的意思是加上或者去掉一行。这里行的长度在 `ℓ` 和 `L` 之间。D5 对 `ℓ = 1` 有精确的值；对 `ℓ > 1` 只有一个上界（`slot_min_sens`）。
  - 条件：`m·L ≤ W < (m+1)·ℓ` 并且 `m ≥ 1`。它的意思是：`W/L` 和 `W/ℓ` 的整数部分都是 `m`，所以只要还有行，每个批恰好有 `m` 行（`equalFloor_cut`）。
  - 精确的值（`equalFloor_isGreatest`）：L2 灵敏度恰好是 `C·√(4T)`。加标准差是 `σ` 的高斯噪声时，发布满足 `μ`-GDP，当且仅当 `C·√(4T)/σ ≤ μ`（`equalFloor_gdp_iff`；条件是 `T > 0` 或者 `μ ≥ 0`）。
  - 一个严格的例子（`equalFloor_strict`）：`(W, ℓ, L, T) = (4, 2, 2, 2)` 时，精确的值是 `C·√8`，D5 的上界是 `C·√13`。所以 D5 的上界对 `ℓ > 1` 不总是达到；D5 的文件以前只把这句话写成数值。这个例子里全部行的长度相同，所以它只是换了单位。长度不同的例子：`(8, 3, 4, 2)` 时精确的值是 `C·√8`，上界是 `C·√25`（25 是算术，不是这个文件的定理）。
  - 范围：条件是窄的。它要求 `L/ℓ < (m+1)/m`；`m = 1` 时 D5 的上界已经是同一个值。对一般的最小长度，证明前的复查有一个两个分支的递归公式（手工检查和数值检查，不在 Lean 里）；`L ≥ 2ℓ` 时 D5 的上界最多比它大 10.3%（数值）。实际的结论不改变：加上一行仍然可以改变每一个发布的批，所以应该把每条记录独立地分到一个批。带填充的词数不包括在内。
  - 已有的工作："一行把后面的行推到下一个批"这个效应是已知的（arXiv 2508.15089、arXiv 2610.42139；arXiv 1512.02897 对排序以后的组有同类的论证）。这个行数相同的陈述，我们没有找到；它容易从长度是 1 的结果得到。独立审查把它叫做"已有文件的一个小的补全"，它不是一个新的结论。
- **15.11：一次运行的审计，病人级别和医院级别的保证同时成立，并且允许几个错误（接着 15.4）。** 文件 `DPLean/Auditing/JointAuditThreshold.lean`。模型和 15.4 相同：一家医院有 `n` 个病人，每个病人有一个独立的公平的比特；发布对"改变一个病人的比特"满足 `(ε, δ)`，对"改变整个向量"满足纯的 `η`。审计者最多给出 `r` 个猜测。`r` 和 `t` 提前固定（`0 ≤ t < r ≤ n`）。"通过"的意思是：至少有 `r − t` 个猜测是对的；猜测少于 `r − t` 个时不能通过。15.4 是 `t = 0` 的情况。写 `E = e^ε`，`H = e^η`，`D = nδ/r`。
  - 精确的值（`joint_threshold_upper`、`joint_threshold_attained`）：通过的概率最多是 `jointThresholdValue r t ε η D`，并且有一个机制满足两个保证（同样的 `ε`、`η`、`δ`）并且达到这个值。这个值是两个变量的一个最大值（`threshold_isGreatest`）。变量 `a`、`c` 满足 `1/(2^r·H) ≤ a ≤ 1/2^r` 和 `a ≤ c ≤ H·a`。写 `b = E·c + D/C(r−1, t)`。要取最大值的数是这两个数里小的一个：`Σ_{i≤t} C(r,i)·min(H·a, E^{t−i}·b)`，和 `1 − Σ_{i>t} C(r,i)·max(a, c/E^{i−t−1})`。
  - 例子（`threshold_four`）：`n = r = 4`，`t = 1`，`E = 2`，`H = 5`，`δ = 1/50`。联合的值是 `1609/2850`（大约 0.565）。只用病人的保证时是 `137/225`（大约 0.609）。只用医院的保证时是 `25/36`（大约 0.694）。联合的值严格地小于这两个数。
  - 一致性（`joint_threshold_zero`）：`t = 0` 时这个值等于 15.4 的根。单调性（`joint_threshold_mono`）：这个值对 `ε` 是单调的，所以"不被拒绝的最小的 `ε`"有意义。
  - 数值（不在 Lean 里）：水平 5%，`δ = 0`，`n = r = 10`，`t = 1`。只用病人的保证时，不被拒绝的最小的 `ε` 是 0.430。医院的检验自己拒绝的边界大约是 `η = 1.58`。`η` 比这个边界高 0.1、0.5、1、2 时，联合的检验给出 0.715、0.480、0.446、0.430。所以联合的检验只在这个边界附近有明显的作用。
  - 怎样读一次拒绝：和 15.4 相同。拒绝的是"两个保证同时成立"。
  - 范围：医院的保证是纯的；有 `δ` 的医院的保证不在这里。阈值必须提前固定。
  - 已有的工作：只有一个保证时，"最多几个错误"的界在 arXiv 2509.08704 第 1 版的定理 3 和 arXiv 2410.22235 第 1 版的定理 9 里。纯的保证下猜整个秘密的距离论证在 arXiv 1109.6761 里。两个保证和一个阈值的联合的值，我们没有找到。独立审查用不假设对称的线性规划检查了 1480 个小的例子（`n ≤ 4`；最大的差是 `1.7·10⁻¹⁴`），并且把它叫做"一个小的精确答案"。
- **15.12：一次运行的审计，记录级别和病人级别的保证同时成立（每个病人有 `k` 条记录）。** 文件 `DPLean/Auditing/RecordPatientAudit.lean`。有 `n` 个病人；每个病人有 `k` 个记录的位置，每个位置是"有"或者"没有"。审计给每个病人投一个公平的硬币，并且让这个病人的全部 `k` 个位置跟随这个硬币。审计者看一次发布，然后猜全部 `n` 个比特。"成功"的意思是全部猜对。发布有两个纯的保证。它们对全部输入成立，也对"一个病人只有一部分记录"的输入成立（审计不抽这种输入）。第一个是记录级别的保证：改变一个位置，`E = e^ε`。第二个是病人级别的保证：把一个病人的记录换成任何别的样子，`H = e^η`。写 `h = H/(1+H)`。
  - 上界（`record_patient_cut`）：成功的概率最多是 `h^(n−1)·c_k(E)`。这里 `c_k = 1 − 1/D_k`，`D_{2m} = 2E^m`，`D_{2m+1} = (1+E)·E^m`。只有病人级别的保证时，上界是 `h^n`（`patient_upper`），并且可以达到（`patient_block_attained`）。
  - 记录级别的保证什么时候有用（`ceiling_iff`、`cut_strict`）：`h^n` 是两个保证下的最大值，当且仅当 `H ≤ D_k − 1`。`H > D_k − 1` 时，上界严格地小于 `h^n`。`D_k − 1` 大约是 `2E^{k/2}`；组隐私给出的数是 `E^k`，它更大。所以在 `D_k − 1 < H < E^k` 这个范围里，病人级别的保证比组隐私给出的保证强，但是记录级别的保证仍然给审计新的信息。
  - 两个病人，每人两条记录（`pair_greatest`、`pair_strict`）：最大值恰好是 `min(h², h·(1 − 1/(2E)), R₂(E))`。`R₂(E)` 是只有记录级别的保证时的最大值（`record_two_upper`、`record_two_attained`）：`E ≤ 3` 时它是 `E(2E−1)/(2(E²+1))`，`E > 3` 时它是 `1 − 3/(4E)`。联合的值严格地小于两个单独的值，当且仅当 `2E − 1 < H < min(E², 4E − 3)`。
  - 例子（`six_patients`）：`n = 6`，`k = 2`，`E = 5/4`，`H = 31/20`。上界是 `28629151/575042085`（大约 0.0498），它小于 `1/20`；`h^6`（大约 0.0504）大于 `1/20`。所以 6 个猜测全部对时，5% 的检验拒绝"两个保证同时成立"，但是不拒绝单独的病人级别的保证。只有记录级别的保证时的值不在文件里（数值：大约 0.0504，也大于 5%）。
  - 收益小（数值，不在 Lean 里）：每人两条记录，6、8、10 个病人时，5% 的检验不拒绝的最小的病人级别的参数，比只用病人级别的保证的检验大 0.009、0.026、0.040。
  - 范围：两个保证都是纯的。带噪声的梯度训练的会计通常给出 `(ε, δ)` 或者权衡曲线。所以这个结果适用于有纯的保证的机制，或者适用于只知道这两个数的审计者。一次拒绝说的是"两个保证同时成立"。`H` 大于阈值时，一般的 `n` 和 `k` 的精确的最大值不在文件里。
  - 已有的工作：一个病人的常数 `c_k` 是已知的（arXiv 2608.27782 第 1 版的引理 4.4；arXiv 1905.02383 的定理 2.14）。arXiv 2611.40750 第 1 版的定义 4 同时要求纯的记录级别和用户级别的保证；我们在那里没有找到审计或者猜测的界。两个以上病人的联合的结论，我们没有找到。上界从两个单独的界用几行得到。独立审查用不假设对称的线性规划检查了 216 组参数，并且把它叫做"一个小的精确答案"。
- **15.13：把候选的病人随机地分成两半的审计：两个修正，和几家医院的精确的值（接着 15.7）。** 文件 `DPLean/Auditing/RandomHalfAudit.lean`。很多审计从 `2h` 个候选的病人里均匀地选恰好 `h` 个放进训练集，然后使用为"独立的硬币"证明的界。定理 15.7 的例子说明这个用法可以无效。这个文件给出两个修正；它们都不需要新的训练。前三项是推论和一个小的例子。
  - 修正一，条件化（`half_upper`）：保证对全部的包含向量成立时（对"加上或者去掉一个病人"的 `(ε, δ)`），"至少 `v` 个猜测对"的概率最多是 `4^h/C(2h,h)` 乘独立的硬币的界。这个因子最多是 `2√h`（`half_factor_sqrt`）；它大约是 `√(πh)`（数值：100、1000、5000 个候选时是 12.6、39.6、88.6）。因子乘的是一个概率，所以修正以后的界可以大于 1。
  - 修正二，训练以后配对（`pairing_law`、`matched_upper`）：训练以后，用新的随机数把"在训练集里"的候选和"不在训练集里"的候选随机地配成 `h` 对。审计者看到这些对，但是不看到每对里哪一个在训练集里；每对最多猜一次。这时每对的"哪一边"是独立的公平的比特（`pairing_law`）。所以独立的硬币的界对 `h` 个秘密成立，条件是保证是对"交换"说的（`matched_upper`）。从"加上或者去掉"的 `(ε, δ)` 换算到交换，得到 `(2ε, (1+e^ε)·δ)`；所以 `δ = 0` 时可以证明的 `ε` 减半。
  - 一个精确的小例子（`six_channel`、`six_numbers`）：6 个候选，`e^ε = 6/5`，`δ = 0`。有一个机制，它对任何两个输入的概率的比都不超过 `6/5`；在均匀的一半下，6 个猜测全部对的概率是 `6/101`（大约 5.94%）。独立的硬币的界在这里是 `(6/11)^6`（大约 2.63%），并且 `(6/11)^6 < 1/20 < 6/101`。
  - 几家医院，每家有固定的个数（`quota_upper`、`quota_attained`）：医院 `j` 从 `n_j` 个候选里恰好放进 `h_j` 个。保证是对"一家医院里的一次交换"说的 `(ε, δ)`。猜对全部医院的全部集合的概率的最大值恰好是 `δ + (1 − δ)/∏_j Z_j`，这里 `Z_j = Σ_t C(h_j,t)·C(n_j−h_j,t)·e^{−ε·t}`。`δ > 0` 时它不是各家医院单独的值的乘积。
  - 关于一句印出的话（只在写明的读法下；这是审查者的读法）：arXiv 2506.15349 第 1 版第 2.1 节说，随机的一半和 `K = 2` 的集合设计等价。如果一半是在全部的一半里均匀地选的，并且对是固定的和公开的，这句话对 6 个候选不成立：一边有 20 个等可能的集合，另一边有 8 个。如果对是均匀地随机抽的并且审计者不使用它们，两个设计的分布相同。独立的硬币的界（arXiv 2305.08846 第 1 版的推论 5.4）没有对"随机的一半，全部候选都计分"证明。两个被引用的定理在它们自己的假设下都成立。这不说明任何一个报告的数太大。arXiv 2507.15836 第 1 版也使用一半的划分。
  - 哪个修正更好（数值，不在 Lean 里）：猜测的个数等于 `h` 时，换算以后的定理 15.7 的精确的值更好。猜测少（`r = h/5`）并且 `h ≥ 500` 时，条件化的修正更好，因为换算使 `ε` 加倍。一个例子：`h = 2500`，`ε = 1`，`δ = 10⁻⁵`，5000 个猜测里 3760 个对。独立的硬币的界是 0.00052，修正以后是 0.0465；可以证明的 `ε` 从 1.055 降到 1.001。
  - 已有的工作：训练以前固定的对在 arXiv 2305.08846 第 1 版的附录 A 里。arXiv 2612.14300 第 1 版的分层的审计使用独立的硬币。条件化的修正容易得到。训练以后配对、6 个候选的例子和 `δ > 0` 时几家医院的值，我们没有找到；它们的证明都短。独立审查用不假设对称的线性规划检查了 124 个几家医院的例子，并且用穷举检查了配对的分布。
- **15.14：只在"单调的"错误分布上计算，可以给出无效的审计的界（接着 15.4 和 15.11）。** 文件 `DPLean/Auditing/MonotoneLawObstruction.lean`。背景：计算一次运行的审计的界时，一个通常的简化是只看这样的猜测的分布：一个错误模式的概率只跟错误的个数有关，并且错误越多，概率越小。我们把这样的分布叫做"单调的"。邻居只差一个秘密时（只有病人级别的保证），这个简化是有效的（库里的 `exists_monotone_feasible`）。这个文件说明：有一个带松弛的组的保证时（医院级别的 `(η, b)`，`b > 0`；邻居差很多个秘密），这个简化可以无效。
  - 小的例子（`four_witness`、`four_monotone_bound`）：4 个病人，猜 2 个。病人的保证是 `(log 2, 0)`，医院的保证是 `(log(3/2), 1/20)`。有一个机制，它满足两个保证，并且成功的概率是 `37/100`。每个单调的分布最多是 `11/30`；这个界只使用医院的保证。`37/100 > 11/30`。
  - 库自己的公式（`four_root`、`partial_exceeds_root`）：定理 15.4 的近似的上界 `joint_approx_upper` 有条件 `r = n`。这个条件是需要的：`n = 4`、`r = 2` 时公式给出 `11/30`，上面的机制超过它。
  - 改变 5% 的决定的例子（`ten_witness`、`ten_monotone_bound`）：10 个病人，猜 6 个。病人的保证是 `(log(7/4), 0)`，医院的保证是 `(log 3, 1/100)`。单调的分布最多是 `931/19050`（大约 0.0489），它小于 `1/20`。一个机制满足两个保证，并且 6 个猜测全部对的概率是 `1001/20000`（大约 0.05005），它大于 `1/20`。所以一个使用单调的界的审计认为自己的错误水平低于 5%，但是它拒绝这个满足保证的机制的概率大于 5%。
  - 审计者经常不报告时（`report_upper`、`report_seven`）：审计者只在一部分运行里报告 `r` 个猜测；报告的平均概率是 `ρ`，审计者必须知道 `ρ`。这时"报告并且全部对"的概率最多是 `ρ·jointCeil r ε η (nδ/(rρ)) 0`（病人的保证 `(ε, δ)`，纯的医院的保证 `η`）。条件化把病人的 `δ` 除以 `ρ`。例子：`n = 100`，`r = 7`，`E = 2`，`H = 10`，`δ = 10⁻⁵`，`ρ = 1/100`。"报告以后全部对"的界是 `15/262`（大约 0.0573），它大于 `1/20`。每次都报告时同一个界是 `1603/32840`（大约 0.0488；不在 Lean 里）。所以"每次都报告"的界不可以用在很少报告的审计上。
  - 全部病人都猜时问题也存在（`full_witness`、`full_monotone_bound`、`full_monotone_attained`、`full_root`）：`n = r = 4`，病人的保证是 `(log 4, 0)`，医院的保证是 `(log(5/4), 2/5)`。单调的分布的最大值恰好是 `71/230`（大约 0.3087）。一个不单调的分布满足两个保证，并且达到 `6/19`（大约 0.3158）。库的上界 `joint_approx_upper` 在这里是 `528/1295`；它仍然成立，因为它和"只看单调的分布"是两件不同的事。这个例子是独立审查找到的。
  - 范围：医院的保证是纯的时，定理 15.4 和 15.11 不受影响，因为达到最大值的分布是单调的。对只猜一部分病人的两个例子，Lean 只证明单调的界是上界（数值：它们可以达到）。差是小的：三个例子里是 0.0033、0.0012 和 0.0071。高斯的保证下也有同样的现象（数值，不在 Lean 里：12 个病人，猜 7 个，病人 `μ = 0.45`，医院 `μ = 0.815`，全部分布 0.0502，单调的分布 0.0498）。
  - 已有的工作：arXiv 2410.22235 第 1 版的定理 9 给出"有限个猜测"的界；我们在它里面没有找到单调的分布。条件化的代价 `δ/ρ` 是通常的。这些例子是数学的选择；它们不针对任何一个印出的定理。在 2026 年 12 月 30 日的搜索里，我们没有找到这个分离。独立审查用穷举检查了两个机制（256 对输入；1024 个向量和 13440 个输出），并且用 128 个线性规划检查了报告的界。它把这个结果叫做"一个小的精确答案，带一个有用的警告"。
- **15.15：两种审计设计的比较：固定个数的划分，和独立的硬币（接着 15.7 和 15.13）。** 文件 `DPLean/Auditing/AuditDesignComparison.lean`。问题：计划一次审计时，候选的病人怎样放进训练集？第一种设计从 `n` 个候选里均匀地选恰好 `h` 个（固定个数的划分）。第二种设计给每个候选投一个公平的硬币，或者从每对候选里选一个。答案取决于被审计的保证是哪一种。这里只比较"全部猜对"的界；界越小，检验越强。这个文件是短的：两个比较是库里两个闭式的比较。
  - 保证是对"交换"说的（`splitBound_le_pairs`、`splitAudit_le_pairs`）：`2h ≤ n` 时，固定个数的划分的界不大于 `h` 对的界。所以对交换的保证，固定个数的划分不比配对差。
  - 保证是对"加上或者去掉一个病人"说的（`uniformBits_upper`、`bits_every_prior`、`split_ge_bits`）：`n` 个独立的硬币的界是 `δ + (1−δ)·(e^ε/(1+e^ε))^n`。有一个满足保证的机制，它在每一个秘密向量上都恰好达到这个值。所以不管候选怎样抽，全部猜对的最大概率都不小于这个值（`bits_every_prior`）；固定个数的划分是一个特别的情况（`split_ge_bits`）。所以对"加上或者去掉"的保证，独立的硬币给出最小的界。
  - 换算（`exchange_of_secretDP`、`splitAudit_converted`、`bits_le_converted`）：`(ε, δ)` 的"加上或者去掉"的保证给出 `(2ε, (1+e^ε)·δ)` 的交换的保证。用它可以对固定个数的划分得到一个充分的界；这个界不小于独立的硬币的界。
  - 增长（`splitBound_growth`）：`D = h(n−h)`，`A = (1−δ)/(α−δ)`。`e^ε ≤ D/(A−1)` 时，固定个数的划分的界不大于 `α`；`e^ε ≥ D/log A` 时，它不小于 `α`。所以在水平 `α` 上，全部猜对可以拒绝的最大的交换参数像 `log(h(n−h))` 一样增长。
  - 数（数值，不在 Lean 里）：`ε = 3`，`δ = 10⁻⁶`，水平 5%。对交换的保证，固定个数的划分需要 23 个候选（放进 11 个），配对需要 124 个候选（62 对）。对"加上或者去掉"的保证，独立的硬币需要 62 个候选；固定个数的划分用换算的界需要 96 个，用线性规划的精确的值需要 95 个。线性规划（`n ≤ 5`）：在"加上或者去掉"的保证下，固定个数的划分的精确的值是独立的硬币的界的 1.07 到 3.86 倍；换算的界是精确的值的 1 到 1.27 倍。
  - 实际的规则：审计交换的保证时，使用固定个数的划分。审计"加上或者去掉"的保证时，使用独立的硬币。范围：这里只有"全部猜对"；这些是界的比较，它们不说明一个真的攻击的能力。
  - 已有的工作：`δ = 0` 时的闭式是已知的（arXiv 1109.6761 第 1 版）。换算在 arXiv 2305.08846 第 1 版的附录 A 里。arXiv 1103.5188 的定理 1 对每个先验给出泄露的比的界；它不说哪个先验的成功概率最小。两个比较和增长的界容易得到；在 2026 年 12 月 30 日的搜索里，我们没有找到这个形式。`split_ge_bits` 是独立审查加上的。审查把这个文件叫做"一个短的推论文件"，并且说 `bits_every_prior` 是它最强的部分。
- **15.16：去掉一个病人：重新训练的结果不确定时，一个发布需要多大的松弛（一个新的方向：病人的退出）。** 文件 `DPLean/Unlearning/AmbiguousTarget.lean`。背景：医院要从训练好的模型里去掉一个病人，并且不想完全重新训练。"有保证的去除"的意思是：发布的模型的分布，和"没有这个病人重新训练"的模型的分布，在两个方向上都满足 `(ε, δ)` 的不等式。arXiv 2612.40003 第 1 版说明一个困难：两个不同的数据集可以给去除的程序完全相同的信息，但是它们的重新训练的结果不同。这时程序只有一个发布的分布，这个分布必须同时接近全部可能的重新训练的分布。问题：这样的发布需要的最小的 `δ` 是多少？
  - 重新训练的结果是 `N` 个确定的点（`finiteTargetBound`、`leastPointSlack`）：对每个实数 `ε`，`δ ≥ 1 − 1/N`。`ε ≥ 0` 时，在这 `N` 个点上均匀地抽样恰好达到这个值，所以它是最小的 `δ`。
  - 无穷多个点（`infiniteTargetBound`、`exampleOneBound`）：`δ ≥ 1`。那篇论文的例子 1 有一个区间的重新训练的结果（权重 `(c + 2, 1)`，`1 ≤ c ≤ 3`）。所以在这个例子里，重新训练是确定的时，没有 `δ < 1` 的保证。论文印出的界是 `δ ≥ 25/B`；它成立，并且在这个例子里最多是 `1/4`。
  - 范围：上面两条只对确定的重新训练说。论文的定义也允许带噪声的重新训练；上面的结论对它不适用。Lean 不证明论文的例子里的网络的计算；它把重新训练的权重当作已知的。
  - 高斯的模型（我们自己的模型，不是论文里的）：重新训练的分布是 `N(m, 1)`，均值 `m` 可以是 `[−a, a]` 里的任何数。写 `G(ε, μ)` 是均值相差 `μ` 的两个单位高斯的 `δ`，`D = G(2e, 2a)/(1 + e^e)`。下界（`gaussianTargetBound`）：对每个实数 `e`，只用两个端点，`δ ≥ D`。达到（`leastEndpointSlack`、`leastIntervalSlack`）：`e ≥ a²` 并且两个归一化的条件成立时，有一个具体的对称的密度恰好达到 `D`，对两个端点和对整个区间都是这样。所以这时最小的 `δ` 恰好是 `D`。
  - 两个归一化的条件是假设。数值的搜索（不在 Lean 里；大约 24000 对满足 `e ≥ a² > 0` 的参数）没有找到它们不成立的情况。`e = 3`、`a = 1` 时它们在 Lean 里证明了，所以这一对参数的最小的 `δ` 没有别的假设（`leastIntervalSlack_three_one`）。这三个定理是独立审查加上的。
  - 数（数值，不在 Lean 里）：`e = 3`，`a = 0.75` 时，最小的 `δ` 大约是 `7.9 × 10⁻⁶`；放在中点的单位高斯需要大约 `2.25 × 10⁻⁵`（2.85 倍）。`δ = 10⁻⁵`，`a = 0.75` 时，最小的 `e` 大约是 2.960；中点的高斯需要 3.147。`e < a²` 时下界可以不达到（`e = 0.1`，`a = 0.5`：线性规划的最小值是 0.15901，下界是 0.15314）。
  - 已有的工作：对确定的点的论证的一部分是已知的。arXiv 2610.10519 第 1 版的定理 3.1 用同样的想法（一个发布，很多个分开的目标）；它给出 Rényi 的保证的 `ε` 的下界，不是 `δ` 的界。高斯的曲线来自 arXiv 1805.06530。在 2026 年 12 月 30 日的搜索里，我们没有找到例子 1 的 `δ ≥ 1` 和高斯的区间的最小的密度。审查把前三个结果叫做"注记"，把最小的密度和区间的结果叫做"一个小的精确答案"。证明前的复查说重要性是小到中等。
- **15.17：相关噪声的会计：重要性抽样的二阶矩的界，和一个不用抽样的上界。** 文件 `DPLean/Correlated/MixtureSecondMoment.lean`。背景：训练使用相关的高斯噪声时，隐私的计算可以化成一对分布：`Q = N(0, I)` 和一个混合 `P = Σ π_i N(v_i, I)`。混合里的每个高斯叫做一个模式。写 `x_i = dN(v_i, I)/dQ`，`L = Σ π_i x_i`。那么 `δ(ε) = ∫ (L − e^ε)₊ dQ`。arXiv 2611.17596 第 1 版用重要性抽样估计这个积分。需要的抽样次数取决于估计量 `Y` 的二阶矩。论文有界 `E Y² ≤ B·δ`，并且在 7.2 节的最后问：有没有更有用的二阶矩的界？这个文件给出一个这样的界。它是对这个问题的一部分的回答。
  - 二阶矩（`secondMoment_le`、`forwardSample_sq_le`）：`E Y² ≤ B·min(δ, c·δ + d(h, M))`。`M = ∫ W² dQ`；`W` 是不同的模式之间的乘积的和。`c` 和 `d` 是明确的系数；`0 < h < 1` 可以选。`min` 里的第一项是论文的界；第二项是这个文件加上的。
  - 不用抽样的上界（`profile_le_components`、`hockeyStick_weightedShifts_le`）：对 `0 < r < 1`，`δ ≤ Σ_i ∫ (π_i x_i / r − e^ε)₊ dQ + d(r, M)`。和里的每一项只有一个模式，所以它有闭式。
  - 高斯的闭式（`gaussian_crossMoment`）：`M` 是一个有限的和；它只用向量 `v_i` 之间的内积。
  - 抽象的形式：前两个定理对任何测度 `Q` 和任何正的可测函数 `x_i` 成立；它们不需要高斯分布。从训练的过程到这一对分布的化简是另外的假设，不在这个文件里。
  - 数（数值，不在 Lean 里；`ε = 10`；"带"的数量是噪声的相关的长度）：带少时收益大。4 条带、1000 个模式、`σ = 0.42`：`B·δ` 是 `1.05 × 10⁻¹²`，第二项是 `1.72 × 10⁻¹⁵`，抽样次数少大约 770 倍。4 条带、100 个模式、`σ = 0.40`：少大约 50 倍。4 条带、10 个模式、`σ = 0.57`：少 3.6 倍。在收益是 50 倍或者更大的行里，不用抽样的上界是估计的 `δ` 的 1.4 到 2.4 倍；所以那里不用抽样的上界更有用。
  - 限制：模式强烈重叠时，第二项可以比 `B·δ` 大。论文的最实际的实验（256 条带，7000 个模式，`σ = 0.40`）就是这样：那里没有收益。所以这个界不改变那个实验的抽样次数。
  - 已有的工作：`E Y² ≤ B·δ` 在 arXiv 2611.17596 里。由二阶矩得到抽样次数的规则是已知的（arXiv 2304.07927 的定理 13）；另一种重要性抽样的二阶矩的界在同一篇论文的定理 23 里。`M` 的闭式是已知的类型（arXiv 2601.21636 第 3 版的引理 3.2）；那篇论文对同一个机制给出不用抽样的会计方法。在 2026 年 12 月 30 日的搜索里，我们没有找到 `min` 里的第二项和不用抽样的上界的这个形式；后者容易得到。证明前的复查说重要性是中等，并且说别人也做的风险是中等到高。
- **15.18：连续的退出：只知道误差的界时，自适应的高斯噪声不比独立的噪声好（接着 15.16）。** 文件 `DPLean/Unlearning/AdaptiveReleaseNoise.lean`。背景：医院在每一次退出的请求以后再发布一次模型。第 `t` 次发布是一个便宜的近似的更新加高斯噪声。完全重新训练的结果和近似的更新相差最多 `r_t`；`r_t` 是一个有保证的误差的界。保证是：全部 `T` 次发布的序列，和使用完全重新训练的序列，满足 `μ`-GDP。arXiv 2610.11628 第 1 版对固定的噪声找到最好的协方差（命题 4.5），并且在第 6 节问：噪声可以依赖以前的发布和请求时，需要的方差能不能更小？这个文件处理这个问题的一个情况：只知道每一步的界 `r_t`，不知道相邻两步的误差的差的界。
  - 下界（`adaptiveReleaseLower`）：噪声的规则可以依赖以前的发布。如果每一步的噪声的方差最多是 `V`，并且保证对全部允许的误差成立，那么 `Σ r_t² ≤ μ²·V`。
  - 上界（`independentRelease`）：每一步使用独立的、方差是 `V` 的高斯噪声。`Σ r_t² ≤ μ²·V` 时，保证在两个方向上成立。
  - 两个合起来（`adaptiveReleaseCap_iff`）：可以使用的 `V` 恰好是满足 `Σ r_t² ≤ μ²·V` 的那些。所以在这个情况里，最小的 `V` 是 `(Σ r_t²)/μ²`，并且独立的噪声达到它。
  - 两个扩展。第一，噪声的大小可以依赖当前的误差的符号，条件是两个规则只使用以前的发布（`predictableReleaseLower`）。第二，"每一步的方差最多是 `V`"可以换成"噪声的大小的平方在参考的分布下的平均值最多是 `V`"（`meanScaleReleaseLower`）。
  - 请求可以依赖以前的发布（`requestRelease`）：两个均值的规则在每个状态上相差最多 `r_t` 时，独立的噪声给出 GDP 的一个方向。条件是对称的，所以交换两个规则给出另一个方向。
  - 模型：Lean 用 `2^T` 个假设表示误差；在每个假设里，每一步的误差是 `+r_t` 或者 `−r_t`。Lean 里的规则的类比真的机制大（规则可以看别的时间的符号），所以下界更强。审查检查了：对只使用以前的发布的规则，这个模型恰好说"给定过去，这一次发布是高斯的"。
  - 范围：这是那个问题的一个容易的情况。知道相邻两步的误差的差的界时，问题仍然开放；论文自己的自适应的收益（`M` 个请求时是 `(log M)²` 的量级）在那一部分里。有这种界时，论文的随机游走的噪声比独立的噪声好（数值，不在 Lean 里：3 个请求时方差的最大值是 81 对 98；10 个请求时是 10000 对 25333）。Lean 里的每次发布是一个数；向量的发布不在 Lean 里。下界限制的是给定过去的条件方差；论文衡量的是边缘方差。
  - 数（数值，不在 Lean 里；`μ = 1`；误差的界是 `r(m) = m²`，`m` 是已经去掉的记录的数量）：两个病人有 1 条和 2 条记录。先处理有 1 条记录的病人：需要的方差是 82。先处理有 2 条记录的病人：97。两个请求合成一次发布：81。分成三次，每次一条记录：98。
  - 已有的工作：固定的协方差的最优值是论文的命题 4.5。命题 3.5 已经包括"方差依赖以前的输出"的一个充分的预算。自适应的规则的下界容易从命题 4.5 的论证（对符号取平均）得到；在 2026 年 12 月 30 日的搜索里，我们没有找到这个陈述。一个公开的开放问题的网页列出了这个问题，所以别人的回答可能出现。审查把下界和等价叫做"小的精确答案"，把两个扩展叫做"注记"。证明前的复查说重要性最多是中等，并且说别人也做的风险是高。
- **15.19：扩散解码里一步同时选 `k` 个位置（接着 T10）。** 文件 `DPLean/Prediction/SubsetSelectionOrderTwo.lean`。背景：T10 处理每步选两个位置的情况。这个文件处理每步选 `k` 个位置的情况。模型和 T10 相同：`m` 个位置有正的权重；程序一次抽出 `k` 个位置的集合，概率和这些权重的乘积成正比；公开的输入的权重是 `w_i`，私有的输入的权重是 `w_i·r_i`，因子 `r_i` 的比不超过 `R = e^t`。
  - 2 阶的界（`subset_privacy`）：两个分布的 2 阶 Rényi 散度，在两个方向上，最多是 `2·min(k, m−k)·log cosh(t/2)`。`k = m` 时这个界是零。
  - 它后面的不等式（`E_orderTwo`、`E_orderTwo_min`）：`E_k` 是 `k` 次的初等对称和。`E_k(w·r²)·E_k(w) ≤ C^min(k, m−k)·E_k(w·r)²`，`C = (1+R)²/(4R)`。
  - 每个输出上的界（`subset_pure`）：在每个输出上，两个概率的比最多是 `R^min(k, m−k)`。`R > 1` 并且 `0 < k < m` 时不等式是严格的。
  - 这个常数是最小的（`pure_approach`、`subset_pure_isLUB`）：在每个固定的输出上，比的上确界恰好是 `R^min(k, m−k)`。所以这个界不达到，但是不能改小。
  - 和 T10 的比较（`pair_comparison`）：`k = 2` 时，T10 的值不大于这个文件的界。`m = 2` 和 `m = 3` 时两个值相等。
  - 来源和范围：arXiv 2612.33609 第 1 版的引理 3 对这一项给出 `min(ηΔ, αη²Δ²/8)`；这里 `t = ηΔ/k`。论文的界**仍然有效**。论文印出的全部的总 `ε` 使用 `k = 2` 和 2 阶；在那里 T10 已经给出更小的值。所以这个文件不改变论文印出的任何数。它对 `k > 2` 有用；论文对 `k = 4, 8, 16` 只报告运行时间。每个输出上的常数只在 `m < 2k` 时比论文的 `ηΔ` 小。定理只讲一项，历史和草稿是固定的；它不描述完整的解码器。
  - 数值（审查报告，不在 Lean 里；论文的会计，`(β, η) = (0.01, 30)`，2 阶，896 个词，`δ = 10⁻⁶`）。四个数按顺序是：印出的界；已知的值域有界的界；这个文件的界；精确的最坏值。`k = 2`：798.8，727.2，542.7，531.1。`k = 4`：402.2，367.5，223.4，216.1。`k = 8`：203.9，187.7，106.9，103.8。`k = 4` 和 `k = 8` 的两行把论文的会计用在这两个大小上；论文没有印出这两行。限制：这些 `ε` 仍然没有实际的意义。
  - 紧不紧（审查的数值，不在 Lean 里）：2 阶的界在 `k = 1` 和 `k = m−1` 时达到。在 `1 < k < m−1` 时，审查的搜索没有达到它（`m = 4`，`k = 2`，`t = 1`：最坏值是界的 69%）。`k > 2` 的精确的最坏值只有数值的公式，不在 Lean 里。
  - 已有的工作：`k = 1` 是经典的 Cassels 不等式，也是 arXiv 2510.25746 的定理 26 在 2 阶的情况。`k = 2` 在 T10 里。一般的 `k` 的界容易由归纳得到；每个输出上的常数容易由一个短的计数得到。在 2026 年 12 月 30 日的搜索里，我们没有找到这两个陈述。审查把 2 阶的界叫做"小的、有用的界"，把另外两个结果叫做"注记"。证明前的复查说重要性是小到中等。
  - 这个文件怎样做成：一个模型写了证明；它的会话在写说明文字以前停止。协调的模型根据复查报告写了说明文字。独立审查检查了这两部分：证明没有问题；说明文字有七处修改，其中三处是中等的。

---

## 4. 第二类：一个预印本里的猜想的反例

代码在 `DPLean/Literature/ElsUls*.lean` 这六个文件里。完整的说明在 [docs/文献对照.md](docs/文献对照.md) 的 4.2 节。

### 4.1 两种抽样方法

来源是这篇论文：Charles、Ganesh、McKenna、McMahan、Mitchell、Pillutla、Rush，*Fine-Tuning Large Language Models with User-Level Differential Privacy*，arXiv:2407.07737（2024 年）。

这是一篇预印本。它的正式版本发表在 IEEE SaTML 2025。**猜想 1 只在预印本里。正式的版本里没有它。** 4.8 节说明这一点。下面说"论文"的时候，意思是这篇预印本。

论文研究用户级的 DP：隐私单位是一个用户。相邻的两个数据集相差一个用户。设每个用户有 `K` 个样本。论文比较两种方法。

- **ELS**（按样本抽样）。每一步，每个样本独立地以概率 `p` 进入批。算法裁剪每个样本的梯度。
- **ULS**（按用户抽样）。每一步，每个用户以概率 `p` 进入批。算法先把一个用户的全部样本的梯度取平均，再裁剪一次。

现在只看一个用户。我们用裁剪半径作为长度的单位。论文的隐私分析把每一步化成两个一维的分布：

- 数据集里没有这个用户的时候，输出是均值为 0 的正态分布。
- 数据集里有这个用户的时候，输出是"这个用户的影响"加上同样的正态噪声。

| 方法 | 这个用户在一步里的影响 |
|---|---|
| ELS | 进入批的样本的个数。它是 0 到 `K` 之间的整数，服从二项分布 `Binom(K, p)` |
| ULS | 0 或者 1。它以概率 `p` 是 1 |

`T` 步的训练对应这两个分布各自的 `T` 重的独立乘积。论文用这些乘积计算隐私保证。**Lean 里证明的结论，都是关于这些分布的结论。** "这些分布能代表实际的训练过程"是论文自己的分析。我们没有形式化这一步。

ELS 的影响最大是 `K`，ULS 的影响最大是 1。把 ELS 的输出除以 `K`：影响变成 `Binom(K, p) / K`，噪声也除以 `K`。所以"ELS 用噪声 `K·σ`"和"ULS 用噪声 `σ`"是同一个尺度上的比较：这时两种方法的噪声相同，只有"影响"的分布不同。两种方法用相同的裁剪半径，并且都把更新除以批的期望大小的时候，这两个噪声在模型的更新里一样大。

**最小噪声。** 固定 ε、δ、`T`、`p`、`K`。如果一个正的噪声让上面的 `T` 步的两个分布满足 (ε, δ)-DP 的两个不等式，我们说这个噪声**够用**。`σ_ELS` 是 ELS 的全部够用的噪声的下确界。下确界是这些噪声的最大的下界。它可以是 0：如果每一个正的噪声都够用，下确界就是 0。`σ_ULS` 的定义相同。我们把这两个数叫 ELS 和 ULS 的**最小噪声**。

### 4.2 猜想说什么

论文的猜想 1（arXiv 第 1 版，第 3 节）的原文是：

> Let G_ULS = G_ELS = K, and p = q. For all ε, δ, T, p, and K, σ_ELS ≤ K·σ_ULS.

它的意思是：对全部的参数，ELS 的最小噪声不超过 ULS 的最小噪声的 `K` 倍。也就是说，在上面的比较里，ELS 从不比 ULS 差。

论文证明了一个弱的版本：一步，一个方向，整数阶的 Rényi 散度（论文的引理 1）。论文说 (ε, δ) 的版本"challenging to prove"。

### 4.3 为什么猜想看起来是对的

`Binom(K, p) / K` 和"以概率 `p` 是 1"这两个随机数的平均值相同。它们都是 `p`。但是前一个更集中：它很少取到 1。直觉是：集中的影响比分散的影响更难被发现。所以 ELS 应该更隐私。

### 4.4 我们的结果

**按照原文的定义，猜想 1 的全称陈述不成立。** "全称陈述"的意思是"对所有的 ε、δ、`T`、`p`、`K`"这句话。

**一个解释。** 上面的直觉漏了一件事。两种方法"抽到这个用户"的概率不同。

- ULS 在 `T` 步里至少一次抽到这个用户的概率是 `a_T = 1 − (1−p)^T`。
- ELS 在 `T` 步里至少一次抽到他的某个样本的概率是 `a_{KT} = 1 − (1−p)^{KT}`。当 `K ≥ 2` 的时候，它比 `a_T` 大。

所以 ELS 抽到这个用户的概率更大。抽到以后，它的平均影响更小。噪声很小的时候，观察者容易看出这个用户有没有被抽到。这时"更容易被抽到"更危险。这解释了下面的反例 A 和 B。噪声大的时候，哪种方法更好还取决于别的参数。反例 C 说明：`ε = 0`、`K = 2` 的时候，ELS 在每一个噪声下都更差。

我们有三类反例。每一类都有 Lean 证明。每一行都要求 `0 < p < 1`。

| 反例 | 步数 `T` | `K` | ε | δ | ULS 的最小噪声 |
|---|---|---|---|---|---|
| A | 每个 `T ≥ 1` | 每个 `K ≥ 2` | 每个 `ε ≥ 0` | 每个满足 `a_T ≤ δ < a_{KT}` 的 δ | 0 |
| B | 每个 `T ≥ 1` | 每个 `K ≥ 2` | 每个 `ε ≥ 0` | 某个 `0 < δ < a_T`。减小 `p` 可以让 δ 任意小 | 正的，有限的 |
| C | `T = 1` | `K = 2` | 0 和足够小的正数。允许的范围可以依赖 δ | 任意小的正数。`p` 是固定的 | 正的，有限的 |

在反例 B 和 C 里，ELS 的最小噪声也是正的和有限的。

- **反例 A** 最简单。当 `δ ≥ a_T` 的时候，每一个正的噪声对 ULS 都够用，所以 `σ_ULS = 0`。但是 `δ < a_{KT}`，所以很小的噪声对 ELS 不够用，`σ_ELS > 0`。那么 `σ_ELS ≤ K · 0` 不成立。这个 δ 不一定大：固定 `T`，取 `δ = a_T`。因为 `a_T ≤ T·p`，所以减小 `p` 可以让这个 δ 任意小。
- **反例 B** 去掉了"ULS 不需要噪声"这个特点。在反例 B 里，两种方法都需要噪声，而且猜想的不等式仍然不成立。
- **反例 C** 让抽样率固定，并且让 δ 任意小。准确的陈述是：固定任意的 `0 < p < 1`。对每个 `η > 0`，存在一个 δ 和一个 `ε > 0`，满足 `0 < δ < η` 和 `δ < p`，使猜想的不等式不成立。这里的 ε 可以依赖 δ。

主要的 Lean 定理：

| 反例 | Lean 定理 | 文件 |
|---|---|---|
| A | `conjecture_one_literal_false_steps` | `ElsUlsSteps.lean` |
| B | `conjecture_one_fails_steps_nondegenerate`、`conjecture_one_fails_steps_small_delta_nondegenerate` | `ElsUlsInterior.lean` |
| C | `conjecture_one_inf_fails_nondegenerate` | `ElsUlsInterior.lean` |

反例 B 的陈述在 Lean 里是这样的：

```lean
theorem conjecture_one_fails_steps_nondegenerate {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ENNReal.ofReal (1 - (1 - p) ^ T) ∧
      0 < sigmaULSSteps T p ε δ ∧ sigmaULSSteps T p ε δ < ⊤ ∧
      0 < sigmaELSSteps K T p ε δ ∧ sigmaELSSteps K T p ε δ < ⊤ ∧
      ¬ (sigmaELSSteps K T p ε δ ≤ K * sigmaULSSteps T p ε δ)
```

读法：对每个 `K ≥ 2`、`T ≥ 1`、`0 < p < 1` 和 `ε ≥ 0`，存在一个 δ。这个 δ 是正的，并且小于 `a_T`。两个最小噪声都是正的和有限的（`⊤` 是无穷大）。最后一行说：猜想的不等式不成立（`¬` 是"不"）。

### 4.5 用数字看两个例子

**例子 1（反例 A）。** 取 `K = 2`，`T = 1`，`p = 0.5`，`δ = 0.6`，ε 是任意的非负数。

- ULS：用户以概率 0.5 不在批里。这时两个数据集的输出完全相同。所以两个输出分布在每个事件上最多相差 0.5。0.5 小于 0.6，所以每一个正的噪声都够用。`σ_ULS = 0`。
- ELS：用户有 2 个样本。至少一个样本在批里的概率是 `1 − 0.5² = 0.75`。噪声很小的时候，观察者几乎总能看出"有样本在批里"。所以两个输出分布相差大约 0.75。0.75 大于 0.6，所以很小的噪声不够用。`σ_ELS > 0`。
- 猜想说 `σ_ELS ≤ 2 · σ_ULS = 0`。这不成立。

一个 δ 很小的例子：`T = 1000`，`K = 2`，`p = 10⁻¹⁰`，`ε = 1`，`δ = a_T`。这个 δ 小于 `10⁻⁷`。它也满足反例 A 的条件。

**例子 2（两种方法都需要噪声）。** 取 `K = 2`，`T = 1`，`p = 0.5`，`ε = 1`，`δ = 0.4999`。这个例子的数是数值计算的结果。Lean 没有检查这些数。

- ULS 用噪声 0.14 就够了。所以 `σ_ULS ≤ 0.14`。
- ELS 用噪声 0.30 还不够。噪声变小的时候，保证不会变好（这一点有 Lean 证明）。所以 `σ_ELS ≥ 0.30`。
- `0.30 > 2 × 0.14 = 0.28`。所以 `σ_ELS ≤ 2 · σ_ULS` 不成立。

**反例 C 的想法。** 取 `ε = 0`，`K = 2`。这时够用的 δ 的最小值是两个输出分布的**全变差距离**：两个分布在同一个事件上的概率的最大的差。ULS 用噪声 `σ`，ELS 用噪声 `2σ`。把 ELS 的输出除以 2。看事件"输出大于 1/2"。计算说明：在这个事件上，两种方法的概率差正好相等。对 ULS，1/2 是最好的阈值。对 ELS，1/2 不是最好的阈值：把阈值向左移一点，概率差变大。所以 ELS 的全变差距离严格大于 ULS 的全变差距离。这对每一个噪声 `σ > 0` 和每一个 `0 < p < 1` 都成立。从这一点出发，再用连续性，可以得到：最小噪声的不等式也不成立，并且 ε 可以取足够小的正数。

### 4.6 一步、固定噪声时成立的比较

我们也证明了一个比较成立的范围（`conjecture_one_holds_large_eps`，在 `ElsUlsPositive.lean` 里）。

条件：一步，`σ > 0`，`K ≥ 1`，`0 ≤ p < 1`，`ε ≥ 1/(2σ²) + 1/σ`，并且 `ε ≥ −K · log(1 − p)`。
结论：对每一个 δ，如果 ULS 用噪声 `σ` 是 (ε, δ)-DP 的，那么 ELS 用噪声 `K·σ` 也是。

所以固定噪声 `σ` 以后，ε 足够大的时候，比较是成立的。这两个条件是这条 Lean 定理的充分条件。Lean 里没有最好的阈值。（12 月 23 日晚上有一个纸上的结果：`K ≥ 2`、`0 < p < 1`、`σ > 0`、一步、删除方向时有唯一的阈值 `ε* > 0`；见 4.9 节的最后一条。）例如 `σ = 1` 的时候，第一个条件要求 `ε ≥ 1.5`。第一个条件依赖 `σ`。所以这条定理没有直接证明两个最小噪声之间的不等式。

### 4.7 没有解决的部分

**实用的范围没有解决。** 实际的训练有这些特点：步数很多；抽样率是一个普通的固定的数；δ 远小于 `a_T`；ε 中等；噪声不太小。这些条件同时成立的时候，我们没有证明，也没有反例。

我们只有数值结果（[docs/文献对照.md](docs/文献对照.md) 的 4.2 节有完整的表）。这些计算比较的是固定噪声下的 δ：`δ_ELS` 是 ELS 用噪声 `K·σ` 时需要的 δ，`δ_ULS` 是 ULS 用噪声 `σ` 时需要的 δ。在参加比较的多步测试点里，抽样率不超过 0.1 并且噪声不小于 0.6 的时候，算出的 `δ_ELS` 都小于 `δ_ULS`。两个 δ 都低于 `10⁻¹⁴` 的测试点没有参加比较。抽样率是 0.75 的时候，也有多步的测试点得到相反的结果。数值结果是证据，不是证明。

### 4.8 贡献和限制

**贡献。**

1. 一个明确的结论：猜想 1 的全称陈述不成立。一个正确的陈述必须限制参数。
2. 反例说明了哪些简单的限制不够。只要求"δ 小"不够。只要求"ε > 0"不够。只要求"步数多"不够。只要求"两个最小噪声都是正的和有限的"也不够。
3. 一个一步的、固定噪声的充分条件（4.6 节）。
4. 对反例 A 和 B 的一个解释：ELS 抽到用户的概率更大（4.4 节）。
5. 三类反例和 4.6 节的充分条件都有 Lean 证明。数值的例子是另外算的，Lean 没有检查它们。Lean 里的定义按照原文：最小噪声是下确界；(ε, δ) 的条件看两个方向；`T` 步的对象是 `T` 重的独立乘积。一次外部审查对照了 arXiv 第 1 版的原文。

**文献检查的结果。** 我们在 2026 年 12 月 21 日做了文献检查。检查看了 arXiv 版和发表版的引用记录（54 篇和 6 篇），搜索了相关论文的全文，并且做了多次网络搜索。除了预印本自己的引理 1，这次检查没有找到针对这个猜想的证明、反例或者部分结果。笔记在 `research_notes/` 里的 `prior_art_els_uls_conjecture.md`。

**限制。**

- **猜想只在预印本里。** arXiv 上只有第 1 版（2024 年 7 月）。它有猜想 1。这篇论文后来发表在 IEEE SaTML 2025，题目改成了 *Learning with User-Level Differential Privacy Under Fixed Compute Budgets*。我们在 2026 年 12 月 21 日读了正式版本的全文。正式的版本里没有猜想 1，也没有预印本的引理 1。作者没有说明删除的原因。所以准确的说法是：我们反驳的是预印本里的猜想。它不是正式版本里的结论。
- **正式的版本做了另一个比较。** 它的第 IV 节只用数值计算比较两种方法。那个比较的参数不同：ULS 的每个用户只取 1 个样本；ELS 的抽样率是 ULS 的抽样率除以组的大小；两种方法用相同的噪声。作者报告：在大多数测试点上，ULS 的 ε 不比 ELS 的 ε 大。这是数值的结论，不是定理。我们的 Lean 定理不涉及这个比较。完整的说明在 [docs/文献对照.md](docs/文献对照.md) 的 4.2 节。
- **反例不在实用的范围里。** 它们不说明论文的实验结论有问题。猜想在实用的范围里可能是对的。
- **反例 A 的构造是初等的。** 它只用了"抽到用户的概率"。我们没有找到用它来反驳这个猜想的文献；别人可能已经知道它。
- 文献检查不完整。
- 反例 B 和 C 的最后四条定理（`ElsUlsInterior.lean` 的 N 部分）有 Lean 证明，但是没有再做外部审查。
- 数值的表没有严格的误差分析。

### 4.9 12 月 23 日的补充

- **Rényi 形式对每个实数阶成立。** 预印本的引理 1 对整数阶 `α > 1` 证明了：ELS 用噪声 `K·σ` 的 Rényi 散度不超过 ULS 用噪声 `σ` 的 Rényi 散度（一步，删除方向）。我们对每个实数阶 `α > 1` 和 KL 散度证明了同一个不等式（`binomial_mixMoment_le`、`binomial_mixEntropy_le`，在 `DPLean/Sampling/` 里）。证明用"凸序"：`Binom(K, p)/K` 比"以概率 `p` 是 1"更集中。所以 4.3 节的直觉对一步的 Rényi 散度是对的，对 `(ε, δ)` 不总是对的。
- **反例 C 的补充。** `ε = 0`、一步、`p = 1/2` 时，对每个 `K ≥ 2` 和区间 `(0, 1/2)` 里的每个 `δ`，`σ_ELS > K · σ_ULS`（`tvNoise_binomial_gt`，在 `DPLean/Sampling/UserSamplingConjecture.lean` 里）。反例 C 用同一个想法，对 `K = 2` 和每个 `0 < p < 1`；它的 `δ` 的范围不同。`tvNoise_binomial_gt` 这条定理只有 `p = 1/2`；这时 `1 − (1−p)^K > 1/2`，所以区间 `(0, 1/2)` 整个在不成立的范围里。一般的 `p` 见下一条。

- **全部抽样率（12 月 23 日晚上）。** 一步、`ε = 0` 时，对每个 `K ≥ 2`、每个 `0 < p < 1` 和每个 `δ > 0`：`σ_ELS > K · σ_ULS` 当且仅当 `δ < 1 − (1−p)^K`（`tvNoise_binomial_gt_iff`，在 `DPLean/Sampling/UserSamplingAllRates.lean` 里）。所以在这个情形里，猜想恰好在这个区间不成立。证明需要一条新的事实：ELS 的总变差距离除以 `p`，作为 `p` 的函数不增加（`elsTV_div_antitoneOn`，在 `DPLean/Sampling/BinomialTVRatio.lean` 里）。限制没有变：只有一步，只有 `ε = 0`。噪声固定时（`K ≥ 2`，`0 < p < 1`，`σ > 0`；ELS 用 `K·σ`，ULS 用 `σ`；一步，删除方向），有唯一的阈值 `ε* > 0`：`ε ≥ ε*` 时 ELS 的 `δ` 不大（纸上的证明，不在 Lean 里）。实用的范围（4.7 节）仍然没有解决。

说明在 [docs/提取风险与凸序定理.md](docs/提取风险与凸序定理.md) 的第 5 节和 [docs/离散高斯、解码、抽样率与审计.md](docs/离散高斯、解码、抽样率与审计.md) 的第 4 节。

---

## 5. 第三类：框架和它的核心定理

代码在 `DPLean/Core` 和 `DPLean/Paper` 里。完整的说明在 [docs/框架说明.md](docs/框架说明.md)。

### 5.1 框架的想法

框架只用一个概念描述"两个分布有多像"：**隐私曲线**。隐私曲线是一个函数 `c`。它给出一个概率的上界：知道事件 `S` 在第一个分布下的概率 `P(S)` 以后，`c(P(S))` 限制它在第二个分布下的概率 `Q(S)`。(ε, δ)-DP 对应曲线 `c(x) = e^ε · x + δ`。纯 DP 是 `δ = 0` 的情况。高斯 DP 用另一族曲线。所以每一条通用的定理只需要证明一次。它对三种 DP 都成立。

框架用分组描述隐私单位（2.3 节）。一条定理可以同时对几个分组成立。例如：同一个噪声，对病人给出一个参数，对标注员给出另一个参数。

### 5.2 核心定理

| 定理说什么 | Lean 定理 |
|---|---|
| 高斯 DP 的组合。设 `μ₁, μ₂ ≥ 0`。第二步可以依赖第一步的输出，但是对第一步的每个输出，第二步都必须是 μ₂-GDP 的。那么两步合起来是 `√(μ₁² + μ₂²)`-GDP 的 | `gdp_composes` |
| 上面的参数是通用的值里最好的：它不能再减小 | `gdp_composes_tight` |
| 当 `μ ≥ 0` 的时候，高斯 DP 的两种定义（看事件；看随机的假设检验）是等价的 | `indist_gdp_iff_test` |
| 两个正态分布有相同的正的方差 `v`。它们是 μ-GDP 接近的，当且仅当 `\|m₂ − m₁\| / √v ≤ μ` | `gaussianReal_gdp_iff` |
| 当 `μ > 0`、`ε ≥ 0` 的时候，μ-GDP 可以换算成 (ε, δ)-DP。对 `N(0, 1)` 和 `N(−μ, 1)` 这一对分布，公式给出的 δ 是最小的值 | `Curve.gdp_le_approx`、`deltaGauss_exact` |
| 抽样放大的一个"当且仅当"的形式。设 `0 < q ≤ 1`，`ε ≥ 0`，`M = (1−q)·R + q·Q`。"对所有事件，`M(S) ≤ [1 + q(e^ε − 1)]·R(S) + q·δ`"成立，当且仅当"对所有事件，`Q(S) ≤ e^ε·R(S) + δ`"成立 | `mix_amplify_iff` |
| (ε, δ) 的组合。设 `ε₁, ε₂ ≥ 0`，`δ₁, δ₂` 在 0 和 1 之间。两步可以合成 `(ε₁ + ε₂, 1 − (1−δ₁)(1−δ₂))`。这个 δ 是最小的通用的上界。它不超过 `δ₁ + δ₂` | `approx_composes_sharp`、`approx_composes_sharp_optimal` |
| `T` 步的 DP-SGD，每一步可以依赖以前的输出。每一步的记录权重预先固定，并且非负。相邻关系是"把一个组的记录换成空值"。`B_j` 是分组 `j` 里各个组的 `√(Σ_t W_u(t)²)` 的上界，`W_u(t)` 是组 `u` 在第 `t` 步的权重的和。那么最终的状态对分组 `j` 是 `(B_j / σ)`-GDP 的。同一个噪声对每个分组都给出这样一个参数 | `prop2_dpsgd_multi` |
| 如果每个 `B_j` 是正的，并且有一个组达到它，那么有一个训练的例子（它保存每一步的带噪声的查询结果），它对全部分组同时达到这些参数 | `dpsgd_transcript_multi_iff` |

### 5.3 文献里有什么，我们加了什么

这些定理的数学内容是已知的。它们来自 Dong、Roth、Su（高斯 DP），Balle、Barthe、Gaboardi（抽样放大），Kairouz、Oh、Viswanath（组合）等人的论文，或者是这些论文的结果的推论。

我们加的是：这些定理在 Lean 里的完整的证明。证明处理的是连续的分布。我们调研了已有的机器检查的 DP 证明（笔记在 `research_notes/` 里的 `formal_verification.md`）：

| 已有的工作 | 它有什么 | 它没有什么 |
|---|---|---|
| SampCert（Lean，PLDI 2025） | 纯 DP、zCDP、离散的噪声采样器、组合 | 高斯 DP、抽样放大、DP-SGD、连续的高斯机制 |
| Sato 和 Minamide（Isabelle，CPP 2025） | (ε, δ)-DP、拉普拉斯机制、基本的组合 | 高斯机制、抽样放大 |
| Sato（Isabelle，2026 年的草稿） | 连续分布的 Rényi DP、高斯机制、自适应的组合、抽样 SGD 的一个不紧的界 | 高斯 DP、上表里的抽样放大的等价形式 |
| 一个 Lean 仓库（`Tongji708A/verified-gaussiandp`） | 关于参数 μ 的代数公式、简单检验的边界性质、几个例子 | 高斯 DP 的组合定理的证明 |

调研没有找到下面这些内容的机器检查证明：高斯 DP 的组合定理的完整证明和它的紧性；高斯 DP 的两种定义的等价；上表里的抽样放大的等价形式；对几个交叉的分组同时成立的组级 DP-SGD 的界。

这次调研没有检查 EasyCrypt，也没有检查 SampCert 在 2025 年以后的更新。它也没有逐条核实 5.2 节的每一条定理。

---

## 6. 第四类：别的定理，和它们的来源

这一类有很多条定理。在公开这个仓库以前，我们对其中的大部分做了文献检查。结果是：**这一类里没有一条定理应该叫"新定理"。** 它们的价值是：它们在同一个框架里，有机器检查的证明。对很多上界，我们还证明了一个达到上界的例子，或者证明了上界在极限下可以达到。

标记的意思：

- **已知**：文献里有这个陈述。
- **推论**：它是一条已知定理的直接推论。我们没有找到这个形式的陈述。
- **小的陈述**：我们没有在文献里找到它。它的证明很短。

| 内容 | 一句话的陈述 | 标记 | 最接近的来源 |
|---|---|---|---|
| 组的因子 `k`（`prop1_gdp`、`prop1_gdp_tight`） | 每个组最多有 `k` 条记录的时候，记录级的 μ-GDP 给出组级的 `kμ`-GDP。有一个高斯机制达到这个界 | 已知 | Dwork 和 Roth 的教科书；Dong、Roth、Su |
| 一个噪声，几个分组（`prop2_min_noise`） | 机制是一步的"裁剪、加权求和、加高斯噪声"。`W_j` 是分组 `j` 的最大的组权重。分组的个数有限，并且至少有一个。各个 `W_j` 和目标 `μ_j` 都是正数。这时最小的噪声是各个 `W_j / μ_j` 的最大值，不是它们的和 | 推论 | 高斯机制的精确曲线；DPolicy（arXiv 2505.06747）已经有"一个机制、多个隐私单位"的想法 |
| 容量的线性规划（`Grouping.isGreatest_isLeast`） | 记录和组的个数有限。每个组的容量非负。每条记录至少属于一个组。这时可行的权重的最大的总和，等于分数覆盖的最小代价 | 已知 | 线性规划的强对偶定理 |
| 三层裁剪（`prop4_record`、`prop4_user`、`prop4_org`） | 每条记录只出现一次，各层的裁剪半径非负。替换一条记录、一个病人或者一个医院的数据的时候，敏感度分别不超过 `2C₀`、`2C₁`、`2C₂` | 没有单独做文献检查 | 一层裁剪的 `2C` 是已知的 |
| 两层裁剪，删除一个次分组的组（`secondary_sens_remove_isGreatest`） | 先裁剪记录，再裁剪用户。权重和裁剪半径非负，空间不是零维的。删除一个标注员的全部记录的时候，输出变化的最大值有精确的公式 | 旧的界：已知的结果的推论。带"组外的权重"的加细和"达到"：小的陈述 | DP-BREM（arXiv 2306.12608）的引理 2 和引理 5 |
| 抽样的单位比保护的单位大（`prop6_sandwich`、`prop6_direction_tendsto`、`prop6_T_steps_gauss_iff`） | 抽样的单位是医院，保护的单位是病人。固定病人的影响、噪声和 ε。在高斯模型里，医院的别的记录造成的总位移趋于无穷的时候，最坏方向的保证只把 δ 乘上抽样率，ε 不缩小。各步独立同分布、抽样的结果可见的时候，还有精确的多步公式 | 现象：已知。有限位移时的下界：小的陈述。极限和多步公式：推论 | Bun 等（FORC 2022）；Hasırcıoğlu 和 Gündüz（arXiv 2205.01556） |
| 抽样的另一个方向（`Indist.mix_amplify_symm_sharp`） | 两个方向统一用同一个 ε 的时候，另一个方向的最小的通用的 δ 上界。有一个两点分布的例子达到它 | 推论 | Zhu、Dong、Wang（AISTATS 2022）的定理 11 |
| 标签保证加输入保证（`full_of_label_input`、`label_dp_not_full`） | 同一个机制对同一个分组有标签的保证和输入的保证的时候，它有完整记录的保证。只有标签的保证不能保护输入 | 推论；已知 | Ghazi、Kumar、Manurangsi、Steinke（ITCS 2023） |
| 标签的随机响应（`rrLabels_multi_exact`） | 每个二值标签独立地做参数是 `ε ≥ 0` 的随机响应。对每个分组，最小的纯 DP 参数等于这个分组的最大的组的大小乘 ε | 推论 | Kairouz、Oh、Viswanath |
| 教师集成（`pate_gdp_multi`、`pate_crossed`） | 每个教师只读自己的数据块。每个组最多碰到 `τ` 个数据块。一票的变化最多是 `Δ₁`，噪声的标准差是 `σ > 0`。这时组级的高斯 DP 参数不超过 `τ·Δ₁/σ`。如果任意两条记录都能通过"在同一个组里"连起来，两个分组同时做到 `τ = 1` 就只能用一个非空的数据块 | 多个分组的上界：推论。连通性的结论：初等的事实 | PATE；Zhu 等（arXiv 2010.04851）；数据拆分的文献 |
| 多阶段的流水线（`pipeline_touched`、`rlhf_two_stage`） | 每个阶段从任意的状态出发都有自己的保证。计算一个组的上界的时候，只需要加上可能读这个组的记录的阶段的参数。例如：策略阶段不读标注员的记录，那么标注员只算奖励模型阶段；病人算两个阶段的和 | 已知；推论 | Ebadi、Sands、Schneider（POPL 2015）；Feldman 和 Zrnic（NeurIPS 2021）；Wu 等（ICLR 2024） |
| 拆分的权衡（`card_le_spread_mul_load`、`capped_split_sens_lower`） | 一个组有 `T` 条记录。记录被分到几个数据块里，每个数据块最多有这个组的 `L` 条记录（`L > 0`）。那么这个组至少碰到 `⌈T/L⌉` 个数据块。对每一种这样的拆分，存在一个教师集成：它的记录级的敏感度最多是 1，组级的敏感度至少是 `⌈T/L⌉` | 计数：初等的事实。下界：已知的结果的推论 | Uldp-FL（arXiv 2308.12210） |
| 近期论文的结果（`DPLean/Literature`） | 审计、整群抽样、相关噪声、标签的精确曲线、按记录抽样的组级放大 | 每一条的标记在 [docs/文献对照.md](docs/文献对照.md) 的第 2 节和第 3 节 | 同一个文档 |

每一条的陈述、条件和限制在 [docs/新结论.md](docs/新结论.md) 里。文献检查的笔记在 `research_notes/` 里的 `prior_art_*.md` 这几个文件里。

**读这一类定理时请注意三点。**

1. 很多定理是上界。上界不说明真实的代价正好这么大。
2. "达到"通常是对一个具体的例子说的。它的意思是"没有更好的通用的界"。它的意思不是"每一个机制都至少付这么多"。
3. 标签随机响应的 `k · ε` 只对纯 DP 是精确的。允许 `δ > 0` 的时候，同一个机制的 ε 可以更小。

---

## 7. 怎样自己检查

需要先安装 Lean 的工具 `elan`。然后在仓库的根目录里运行下面三个命令。

第一个命令下载 Mathlib 的已经编译好的文件：

```bash
lake exe cache get
```

第二个命令构建全部代码。如果有一个证明是错的，这个命令会失败：

```bash
lake build
```

第三个命令检查每一条定理依赖的公理：

```bash
lake env lean scripts/AllAxioms.lean
```

第三个命令应该打印：

```
checked 24683 theorems in DPLean; uses of other axioms: 0 []
```

这一行的意思是：每一条定理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。它们是 Lean 的三条标准公理。数字 24683 比 11917 大，因为它也包括 Lean 自动生成的定理。

Lean 的版本是 `v4.34.1`。Mathlib 的版本是 `v4.34.1`。

---

## 8. 目录和文档

| 目录 | 内容 |
|---|---|
| `DPLean/Core` | 框架的核心：隐私曲线、分组、组合、抽样放大、高斯机制、训练过程 |
| `DPLean/Paper` | 一份论文草稿《多重分组差分隐私》的结果 1 到 6，和它们的紧性定理 |
| `DPLean/PostTraining` | 后训练的机制：标签 DP、教师集成、多阶段的流水线、拆分的权衡；标签隐私：一条印出的标签 DP 的界，随机响应加高斯隐私的训练，保护标签的目标扰动；一个标注者的标签的最小最大误差；发布一个排序；同时发布条数和中心；用精确的数据量截断票数；一个私有的排序的精确的参数；强化学习里奖励的基线；用整批做奖励的白化时病人级的灵敏度 |
| `DPLean/Literature` | 近期论文的结果；猜想 1 的结果 |
| `DPLean/OneDirection` | 猜想 12 的证明；自适应 DP-SGD 的单向定理；替换猜想的反例 |
| `DPLean/Shuffle` | 洗牌模型的更强的克隆定理；带参数的版本的反例 |
| `DPLean/Buffers` | BLT 缓冲区的猜想 9.1 的反例 |
| `DPLean/Nested` | 患者内部的组；固定批次大小 |
| `DPLean/Allocation` | 随机分配和泊松抽样的比较：逐点的次序、Rényi 散度、精确的阶、患者级的上界；整条路径的随机的预算 |
| `DPLean/MultiAttribution` | 记录属于多个用户：猜想 6.2 的反例；按出现次数裁剪 |
| `DPLean/Correlated` | 多次参与的矩阵机制：两个分类定理和反例；抽样加相关噪声：自适应输入的例子，两种参与时间表的比较（2 阶和 3 阶）；误差反馈和它的阈值 |
| `DPLean/Renyi` | Rényi 差分隐私的精确群组转换；"大组更好的隐私"的算法 1；发布加噪声的向量的范数 |
| `DPLean/Auditing` | 一次训练的审计：精确公式；用户级的审计（每个用户多个金丝雀）；两个用户时精确的尾概率；用户和医院两种保证的 2 × 2 网格；一条印出的近似 DP 的界的有效范围；用户级的近似 DP；多个用户时精确的尾概率；双侧的审计；一般的网格、2 × 3 网格和 2 × 2 × 2 盒子；每个审计的功效的上限；整条隐私曲线下的审计；近似 DP 下用户级的平均得分；每个用户三只金丝雀 |
| `DPLean/Selection` | 高斯噪声投票；permute-and-flip 和指数机制；裁剪分数上两个机制的精确参数和比较；top-`k` 和 nucleus 截断；分片投票上两个机制的精确参数；nucleus 截断的完整曲线；min-p 截断；top-`k` 和 min-p 的完整曲线；多个词的自适应截断；选 `k` 个候选以后发布一个；有限域投票；病人级的关键词阈值；选关键词个数的一条印出的界；盒子里的最坏的输入对；病人级的调参和它的整条曲线；按桶抽样的一条印出的界；加噪声的投票的赢家；私有的评委从隐藏的候选里选择；只发布停止的时间的提前停止；带高斯噪声的阈值检查（三个文件：实数的查询，只取 0 和 1 的查询，阈值在查询的范围以内）；一个固定的带噪声的参考分数 |
| `DPLean/Prediction` | 用混合做私有预测：固定一个阶的 Rényi 约束的反例和两个阶的修复；乘积解码的一条单词的界；推测解码的精确的泄露，多个词的计算和两个词的精确值；三个或者更多的词在一个范围里的精确值；一步里同时选两个位置时 2 阶的精确的最坏值 |
| `DPLean/DataPipeline` | 训练以前的数据处理：去掉近似重复，标准化，加噪声的最大分数；按词数装批的加载器 |
| `DPLean/DiscreteGaussian` | 离散高斯机制的精确的高斯差分隐私参数（一维的查询，每个整数位移）；向量查询的上界、严格的不等式和最坏的方向；敏感度 2 的最坏方向；几个离散高斯的和；分布式离散高斯的一条印出的保证 |
| `DPLean/Lattice` | 一般的对称整数噪声的精确的高斯差分隐私参数（一个曲率的条件）；离散拉普拉斯噪声 |
| `DPLean/Noise`、`DPLean/Sampling` | 高斯噪声和指数矩；本地隐私下发布多个样本；凸序定理和它的推论；训练轮数固定时实数的比；抽样率和噪声一起选的调度；全部抽样率下的猜想 1（一步，`ε = 0`）；两级抽样和平铺抽样的比较（医院级和病人级）；两条印出的客户端抽样的界；多步的两级抽样；一条印出的服务器保证；跨机构的用户；记录很多的病人；二项机制的一条印出的界；教科书的高斯校准的范围；依赖词的噪声；高斯机制的必要噪声的参数范围；两级抽样率的分配；固定的和随机的参加次数；一条用实际的除数的服务器保证；病人、医生和医院的上限；先取平均的病历；很多本地步的联邦训练；截断的 Laplace 噪声；秘密的随机压缩；一次加噪声的幂迭代；对比学习的损失的灵敏度；合并的本地模型，和不放大距离的本地步的精确值；低精度的和；裁剪以前的权重；专家的容量；从数据算出的抽样率；一直发布新版本；均衡损失的灵敏度；一直发布时从私有的大小算抽样率的两条规则；用户级均值的一条印出的用户数 |
| `DPLean/Extraction` | 秘密提取的精确风险：上界、可以达到、最大值、高斯差分隐私的公式、替换邻接；一个秘密的几次发布；多次提问 |
| `DPLean/Examples.lean` | 9 个短的例子 |
| `docs/` | 十六份说明文档（见下面） |
| `research_notes/`、`reports/` | 文献调研和文献检查的笔记 |
| `reviews/` | 一部分外部审查的提示和结果（见第 9 节） |
| `scripts/` | 检查公理的脚本；计算两个上界的 Python 脚本 |

十六份说明文档：

- [docs/框架说明.md](docs/框架说明.md)：主要的概念、证明的方法、使用的例子。请先读它。
- [docs/新结论.md](docs/新结论.md)：后训练和多重分组的结论，每一条的陈述、Lean 定理名和限制。
- [docs/文献对照.md](docs/文献对照.md)：近期论文的结果和框架的对照；公开的猜想；猜想 1 的完整说明。
- [docs/随机分配与泊松抽样.md](docs/随机分配与泊松抽样.md)：12 月 23 日的主要结果。它不需要别的文档。
- [docs/更多结论与反例.md](docs/更多结论与反例.md)：12 月 23 日的其他结果。
- [docs/提取风险与凸序定理.md](docs/提取风险与凸序定理.md)：12 月 23 日下午的结果：提取风险的精确值；凸序定理；相关噪声和抽样。
- [docs/离散高斯、解码、抽样率与审计.md](docs/离散高斯、解码、抽样率与审计.md)：12 月 23 日晚上的结果：离散高斯的精确参数；裁剪分数的解码；全部抽样率下的猜想 1；用户级审计。
- [docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md](docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md)：12 月 24 日的结果：审计的八个定理；nucleus 和 min-p 截断；固定一个阶的混合；两级抽样；向量的离散高斯。
- [docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md](docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md)：12 月 24 日夜里的结果：整条曲线的审计；top-`k`、min-p 和多个词的解码；多步的两级抽样；跨机构的用户和记录很多的病人；整数噪声；标签隐私；高斯机制的校准。
- [docs/两级抽样的分配、标注者的标签、用户级审计与私有选择.md](docs/两级抽样的分配、标注者的标签、用户级审计与私有选择.md)：12 月 24 日第九轮的结果：两级抽样率的分配；一个标注者的标签和排序；用户级审计；私有的选择。
- [docs/归属上限与调参、合成文本、联邦训练与文本私有化.md](docs/归属上限与调参、合成文本、联邦训练与文本私有化.md)：12 月 24 日第十轮的结果：归属的上限和调参；合成文本；联邦训练和低秩训练；文本的私有化和多次提问。
- [docs/数据处理、误差反馈、模型合并与推测解码.md](docs/数据处理、误差反馈、模型合并与推测解码.md)：12 月 25 日第十一轮的结果：训练以前的数据处理；按出现次数裁剪和对比学习的损失；误差反馈；合并模型、推测解码和排序。
- [docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md](docs/训练程序的细节、评委与版本、提前停止与三个公开问题.md)：12 月 25 日第十二轮的结果：训练程序里的四个细节；奖励的基线、私有的评委和一直发布新版本；提前停止和阈值检查；上一轮的三个公开问题的进展。
- [docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md](docs/高斯阈值检验、装批与抽样率、用户级均值与白化、多个词的推测解码.md)：12 月 29 日第十三轮的结果：带高斯噪声的阈值检验和一个固定的参考分数；均衡损失、按词数装批和从私有的大小算抽样率；用户级均值的用户数和奖励的白化；三个或者更多的词的推测解码；扩散解码里同时选两个位置。这一轮的证明由 codex 写，由独立的 Opus 实例审查。
- [docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md](docs/高斯胜者的精确曲线、排行榜、检索过滤器、接连的批与图训练的裁剪.md)：12 月 29 日第十四轮的结果：高斯胜者的精确的隐私曲线和排行榜；检索的过滤器和修复后的推测解码；接连的批和图训练里的裁剪；抽病人还是抽记录，带稳定常数的白化。
- [docs/单向定理与猜想12.md](docs/单向定理与猜想12.md)：猜想 12 的证明和它的推论；患者内部的组；固定批次大小。
- [docs/洗牌与缓冲区猜想.md](docs/洗牌与缓冲区猜想.md)：洗牌模型和 BLT 缓冲区的两个猜想。

---

## 9. 这些证明是怎样写出来的，以及限制

**写的方法。** 定理的陈述和证明主要是 AI 助手（Claude）写的，一个人负责方向和取舍。Lean 检查了每一个证明。

**为什么还需要审查。** Lean 保证证明没有漏洞。Lean 不保证陈述是我们想说的那件事。所以我们另外用一个不同的模型做了一百次外部审查。这个仓库的 `reviews/` 目录包括其中九十一次的结果。别的九次审查也讨论了不在这个仓库里的内容，所以这里没有包括它们。我们从审查的原文里删除了指向本机文件的链接。第十一轮和第十二轮（12 月 25 日）先有 Claude Opus 5.6 的独立的实例写的十五份和二十一份报告（`reviews/opus_scan11_*.md`、`reviews/opus_scan12_*.md`）；12 月 29 日，不同的模型审查了这两轮的二十三个文件里的二十个（七份报告，`reviews/codex_r11r12_lean_audit_g*.md`）。第十二轮的 I1、I2、I3 的那一次审查没有完成，它们只有 Opus 的审查。第十三轮（12 月 29 日）的分工相反：证明由不同的模型（codex）写，Claude Opus 5.6 的独立的实例审查每个文件（`reviews/opus_scan13_*.md`）；这一轮没有第三方的审查。审查找到过说得太强的句子和不够好的界。我们都改正了。审查没有找到错的完成的定理。它们找到过一个写错的定义条件（在证明以前改正），和很多说得太强的句子。

**全部内容的限制。**

1. 模型是理想化的。例如"一个阶段只读一部分记录"是一个精确的数学条件。真实的系统可能通过缓存或者共享的词表违反它。
2. 框架没有实现数值的隐私会计（RDP 会计和 PLD 会计）。文档里的数值是用另外的脚本算的。Lean 没有检查这些数。
3. 框架的核心不用 Rényi DP 和 zCDP。只有 `DPLean/Renyi`、`DPLean/Allocation` 和 `DPLean/Selection` 用 Rényi 散度的矩。
4. 这里没有训练实验。全部结论是数学结论。
5. 文献检查不完整。标记"已知"的来源是我们读到的最接近的来源，不一定是最早的来源。
6. 猜想 1 的最后四条定理和最后一轮的文档修改没有再做外部审查。

如果你发现一条陈述有问题，或者知道一条我们标记为"没有找到"的结论的来源，请开一个 issue。

---

## 10. 主要的参考文献

- Charles、Ganesh、McKenna、McMahan、Mitchell、Pillutla、Rush。*Fine-Tuning Large Language Models with User-Level Differential Privacy*。arXiv:2407.07737。（猜想 1 的来源）
- Dong、Roth、Su。*Gaussian Differential Privacy*。arXiv:1905.02383。
- Balle、Barthe、Gaboardi。*Privacy Amplification by Subsampling: Tight Analyses via Couplings and Divergences*。arXiv:1807.01647。
- Lebeda、Regehr、Kamath、Steinke。*Avoiding Pitfalls for Privacy Accounting of Subsampled Mechanisms under Composition*。arXiv:2405.20769。（猜想 12 的来源）
- Continuable Intelligence，SOTA 项目。*Two conjectures on the privacy curves of the subsampled Gaussian mechanism*。2026 年 12 月 5 日。https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/main/problems/subsampled-gaussian-privacy （猜想 12 的更早的证明，有 Lean 代码；没有同行评审）
- Chua、Ghazi、Harrison、Leeman、Kamath、Kumar、Manurangsi、Sinha、Zhang。*Balls-and-Bins Sampling for DP-SGD*。arXiv:2412.16802。（3.4 节的问题的来源）
- Che、Xu。*Privacy Amplification Without Independence: How Far Negative Dependence Carries the Guarantees of Poisson Subsampling*。arXiv:2609.01944。（3.4 节的问题 O4、O5 的来源；整数阶的比较）
- Addario-Berry、Broutin、Devroye、Lugosi。*On combinatorial testing problems*。Ann. Statist. 38(5)，2010，arXiv:0908.3437。（`α = 2` 的比较）
- Han、Niles-Weed。*Approximate independence of permutation mixtures*。arXiv:2408.09341。（两种混合分布的 `χ²` 距离）
- Vats。*ShuffleTradeOff-Lean: Comparing Random Allocation and Poisson Subsampling for Differential Privacy, with a Lean 4 Formalization*。Zenodo 25511848，2026 年 12 月。（没有同行评审）
- Rudd。Zenodo 25167006，2026 年 12 月。（本地隐私下发布多个样本；没有同行评审）
- Feldman、Shenfeld。*Privacy Amplification by Random Allocation*。arXiv:2502.08202。
- Dong、Ganesh。arXiv:2602.09338。（猜想 6.2 的来源）
- 专著 arXiv:2506.08201（猜想 4.7 的来源）；Kalinin 等，arXiv:2505.12128。
- Feldman、McMillan、Talwar。*Stronger Privacy Amplification by Shuffling for Rényi and Approximate Differential Privacy*。arXiv:2208.04591。
- Stone。*The stronger clone bound for privacy amplification by shuffling holds for every local randomizer*。2026 年 12 月 15 日。https://drewstone.github.io/research/shuffling-stronger-clones/ （更强的克隆定理的更早的证明；没有同行评审）
- Shvets。*Exact order-two Rényi privacy amplification by shuffling*。Zenodo 25565067（第 1 版）和 25578582（第 3 版），2026 年 12 月 23 日。（没有同行评审；作者说第 3 版的全部定理已用 Lean 4 形式化）
- Balle、Bell、Gascón、Nissim。*The Privacy Blanket of the Shuffle Model*。arXiv:1903.02837。
- Su、Cheng、Wang。arXiv:2511.15051 和 ePrint 2026/667。（3.3 节的问题的来源）
- Dvijotham、McMahan、Pillutla、Steinke、Thakurta。*Efficient and Near-Optimal Noise Generation for Streaming Differential Privacy*。arXiv:2404.16706。（猜想 9.1 的来源）
- Ganesh。*Tighter Privacy Analysis for Truncated Poisson Sampling*。arXiv:2508.15089。
- Kairouz、Oh、Viswanath。*The Composition Theorem for Differential Privacy*。arXiv:1311.0776。
- Zhu、Dong、Wang。*Optimal Accounting of Differential Privacy via Characteristic Function*。arXiv:2106.08567。
- Bun、Drechsler、Gaboardi、McMillan、Sarathy。*Controlling Privacy Loss in Sampling Schemes: An Analysis of Stratified and Cluster Sampling*。arXiv:2007.12674。
- Hasırcıoğlu、Gündüz。*Privacy Amplification via Random Participation in Federated Learning*。arXiv:2205.01556。（3.9 节的定理 S2、S3）
- Ghazi、Kumar、Manurangsi、Steinke。*Algorithms with More Granular Differential Privacy Guarantees*。arXiv:2209.04053。
- Canonne、Kamath、Steinke。*The Discrete Gaussian for Differential Privacy*。arXiv:2004.00010。
- Awan、Ramasethu。*Optimizing Noise for f-Differential Privacy via Anti-Concentration and Stochastic Dominance*。JMLR 25(351)，2024，arXiv:2308.08343。（离散高斯不满足 `(1/σ)`-GDP 的观察）
- Chen、Pandey、Awan。arXiv:2611.01218。（3.7 节的离散高斯问题的来源）
- Su、Su、Wang。arXiv:2410.09296。（离散分布的 trade-off 函数）
- McKenna、Sheldon。*Permute-and-Flip: A new mechanism for differentially private selection*。arXiv:2010.12603。
- Weggenmann、Kerschbaum。*SynTF: Synthetic and Differentially Private Term Frequency Vectors for Privacy-Preserving Text Mining*。arXiv:1805.00904。（裁剪分数上指数机制的更紧的界）
- Steinke、Nasr、Jagielski。*Privacy Auditing with One (1) Training Run*。arXiv:2305.08846。（3.9 节的定理 L7 讲它的近似 DP 的界）
- Mahloujifar、Melis、Chaudhuri。*Auditing f-Differential Privacy in One Run*。arXiv:2410.22235。（3.10 节的定理 L16）
- DPS-MOZO：arXiv:2501.19287。（3.10 节的定理 P3）
- DPVoteRAG：arXiv:2412.04697。（3.10 节的定理 H17）
- arXiv:2401.16251。（3.10 节的定理 S6；3.11 节的定理 S14）
- arXiv:2602.14374。（3.11 节的定理 H19）
- arXiv:2510.10990。（3.12 节的定理 Z1 和 Z2）
- arXiv:2606.00342。（3.12 节的定理 Z3）
- arXiv:2507.09990。（3.12 节的定理 W1）
- arXiv:2509.08195。（3.12 节的定理 W2）
- arXiv:2605.08443。（3.12 节的定理 W3）
- arXiv:2410.08027。（3.12 节的定理 X1）
- arXiv:2505.05922。（3.12 节的定理 X2）
- arXiv:2612.07555。（3.12 节的定理 X3）
- arXiv:2311.14632。（DiceSGD；3.13 节的定理 U3）
- arXiv:2407.19286。（3.13 节的定理 V1）
- arXiv:2101.11693。（3.13 节的定理 V1：更早的反对意见）
- arXiv:2403.13041。（3.13 节的定理 Q1 和 Q2）
- arXiv:2603.00811。（3.13 节的定理 Q3）
- arXiv:2506.08347。（3.13 节的定理 U1；3.16 节的定理 D6）
- arXiv:2310.03104。（3.13 节的定理 U2；3.15 节的均衡损失：与批的大小无关的界的更早的论证）
- arXiv:2306.08173。（3.13 节的定理 U2）
- arXiv:2206.13033。（3.13 节的定理 U2：带因子 `b` 的公式）
- arXiv:2211.17192。（推测解码的算法；3.13 节的定理 V2；3.16 节的定理 D4）
- arXiv:2302.01318。（推测解码的算法；3.13 节的定理 V2）
- arXiv:2610.37682。（3.13 节的定理 V3）
- Puccetti、Wang。arXiv:1512.03232。（3.13 节的定理 V3：重排定理，"反转"的结论容易由它得到）
- arXiv:1409.4271。（3.13 节的定理 V1：有序加权的 `ℓ₁` 范数的原子；最优的合并权重的来源）
- arXiv:2411.05733。（3.14 节的定理 I2）
- arXiv:2207.10635。（3.14 节的定理 I1：舍入以后的和的灵敏度）
- arXiv:2602.17454。（3.14 节的定理 I4：抽样率来自私有的大小）
- arXiv:2610.07212。（3.14 节的定理 J1：用自己一组的优势的算法）
- arXiv:2302.04658。（3.14 节的定理 J2：单侧的界）
- arXiv:2410.18234、arXiv:2502.18779。（3.14 节的定理 J2：两个事件的界的更早的形式）
- arXiv:2509.08804。（3.14 节的定理 K2）
- arXiv:2402.06137。（3.14 节的定理 K2：高斯噪声的稀疏向量方法；3.17 节的定理 15.1：一次比较的纯参数）
- arXiv:2403.00028。（3.14 节的定理 K2：一般的下界）
- arXiv:1808.06651。（3.14 节的定理 M1：迭代带来的隐私放大）
- arXiv:2403.00278。（3.14 节的定理 M1：同一个方法的 GDP 形式）
- arXiv:2606.28123。（3.14 节的定理 M1：凸的损失的裁剪梯度步可以放大距离；现象和构造在这篇论文里）
- arXiv:1902.09788。（3.14 节的定理 M1：引理 C 的常数的来源）
- arXiv:2207.04380。（3.14 节的定理 M3：五个点的构造容易由它得到）
- arXiv:1407.1338。（3.13 节的定理 V2：`tanh(ε₀/2)` 的界）
- ULDP-FL：arXiv:2308.12210。（3.10 节的定理 S9）
- Kairouz、Liu、Steinke。*The Distributed Discrete Gaussian Mechanism for Federated Learning with Secure Aggregation*。arXiv:2102.06387。（3.10 节的定理 G13）
- Agarwal 等人。*cpSGD: Communication-efficient and differentially-private distributed SGD*。arXiv:1805.10559。（3.10 节的定理 G14）
- arXiv:2505.18407。（3.10 节的定理 Y1）
- arXiv:2310.19733。（3.10 节的定理 Y3）
- PeCL：arXiv:2509.12958。（3.10 节的定理 N2）
- arXiv:2602.04895。（3.10 节的定理 R1）
- Balle、Wang。*Improving the Gaussian Mechanism for Differential Privacy: Analytical Calibration and Optimal Denoising*。arXiv:1805.06530。（3.10 节的定理 N1、N3）
- Zhao 等人。arXiv:1911.12060。（高斯机制的校准；3.10 节的定理 N1、N3 的最接近的来源）
- Flemings、Razaviyayn、Annavaram。*Differentially Private Next-Token Prediction of Large Language Models*。arXiv:2403.15638。（PMixED；3.9 节的定理 P1）
- DP-Fusion：arXiv:2507.04531。（3.9 节的定理 P2）
- arXiv:2509.25906。（3.9 节的定理 S4）
- Alvim 等人。arXiv:1109.6761。（按距离给权的最优性论证；3.17 节的定理 15.4 里 `δ = 0` 的情况）
- Delbaen。arXiv:1307.5881。（密度在一个常数和它的固定倍数之间的分布的极值；用户级审计的界用到它）
- Ding 等人。*The Permute-and-Flip Mechanism is Identical to Report-Noisy-Max with Exponential Noise*。arXiv:2105.07260。（permute-and-flip 的积分公式后面的表示）
- SampCert 的论文：*Verified Foundations for Differential Privacy*。arXiv:2412.01671。
- Sato、Minamide。*Formalization of Differential Privacy in Isabelle/HOL*。arXiv:2410.15386。
- arXiv:2605.29388。（3.16 节的定理 D1：两组一样大的例子）
- arXiv:2503.10945。（3.16 节的定理 D1：把带噪声的最大值的隐私曲线列为公开的问题）
- arXiv:2611.13485。（3.16 节的定理 D2：排行榜的机制；3.17 节的定理 15.8）
- arXiv:2108.11527 和 arXiv:2410.17468。（3.17 节的定理 15.8：投影以后的噪声的保证）
- arXiv:2507.09388。（3.17 节的定理 15.8：从成对的比较排名的充分的条件）
- arXiv:2612.28713。（3.17 节的定理 15.9：零阶的私有训练的一步）
- arXiv:2507.05610 和 arXiv:2506.00158。（3.17 节的定理 15.9：零阶的估计能不能放大隐私的问题，和多步时的一个答案）
- arXiv:2601.21719 和 arXiv:2310.09639。（3.17 节的定理 15.9：有关的机制）
- arXiv:2610.42139 和 arXiv:1512.02897。（3.17 节的定理 15.10：一行把后面的行推到下一个批或者下一个组）
- arXiv:2509.08704。（3.17 节的定理 15.11：只有一个保证时，最多几个错误的界）
- arXiv:2608.27782（引理 4.4）和 arXiv:2611.40750。（3.17 节的定理 15.12：一个病人的常数；同时要求记录级别和用户级别的保证的定义）
- arXiv:2612.14300。（3.17 节的定理 15.13：分层的审计，独立的硬币）
- arXiv:1103.5188。（3.17 节的定理 15.15：对每个先验的泄露的界）
- arXiv:2612.40003 和 arXiv:2610.10519。（3.17 节的定理 15.16：去掉一个病人时不确定的重新训练的目标；一个有关的下界）
- arXiv:2611.17596、arXiv:2304.07927 和 arXiv:2601.21636。（3.17 节的定理 15.17：重要性抽样的会计；抽样次数的规则；不用抽样的会计）
- arXiv:2610.11628。（3.17 节的定理 15.18：连续的退出的高斯机制；自适应的协方差的问题）
- arXiv:2612.33609 和 arXiv:2510.25746。（3.17 节的定理 15.19：掩码语言模型的私有解码；值域有界的机制在 Rényi 阶上的界）
- arXiv:0908.1397。（3.16 节的定理 D2：灵敏度的恒等式）
- arXiv:2511.04332。（3.16 节的定理 D3）
- arXiv:2008.11193。（3.16 节的定理 D3：按记录记账需要的条件）
- arXiv:2611.38585。（3.16 节的定理 D7：投影）
- arXiv:2610.07212。（3.16 节的定理 D8：跨提示的白化的问题）
- arXiv:1909.13830。（3.17 节的定理 15.1：有界范围的机制的自适应组合）
- arXiv:2602.15815 和 arXiv:2602.06756。（3.17 节的定理 15.1：不能全部排序的机制的自适应组合）
- arXiv:2401.10294 和 arXiv:2403.04867。（3.17 节的定理 15.2：组的超几何混合）
- arXiv:2105.08233。（3.17 节的定理 15.2：Laplace 噪声的前 k 名的纯的界）
- arXiv:2610.27710。（3.17 节的定理 15.2：一条记录时同一个批和新的批）
- arXiv:2605.05769。（3.17 节的定理 15.3）
- arXiv:2605.26802。（3.17 节的定理 15.5）
- arXiv:2608.03267。（3.17 节的定理 15.6）
- arXiv:2501.13278 和 arXiv:1607.08025。（3.17 节的定理 15.7：固定大小的秘密子集的交换的隐私；子集机制）
- arXiv:2506.15349 和 arXiv:2507.15836。（3.17 节的定理 15.7：使用固定大小的随机划分的审计）
- arXiv:2610.33712 和 arXiv:2505.12805。（3.17 节的定理 15.6：有关的保证，没有下界）
- Papernot 等人。arXiv:1610.05755 和 arXiv:1802.08908。（3.17 节的定理 15.5：教师投票的依赖数据的代价）
- arXiv:2406.13985。（3.17 节的定理 15.5：一个有关的方法的审计）
- arXiv:2207.01560、arXiv:2503.12822 和 arXiv:2605.17432。（3.17 节的定理 15.3：依赖数据的选择的代价）

每一条结论的完整的来源在 `docs/` 和 `research_notes/` 里。

---

## 11. 许可证

这个仓库用 MIT 许可证。全文在 [LICENSE](LICENSE) 里。
