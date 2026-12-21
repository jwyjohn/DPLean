# Machine-checked (formally verified) differential privacy, 2022–2026, and its relation to a Lean 4 + Mathlib GDP / DP-SGD library

Scope note: about 25 searches and fetches (web, arXiv, GitHub, ACM program pages). Every item below has a source URL. Items I could not confirm from a primary page are marked **unverified**. Date of research: 2026-12-21.

## Q1. Lean 4: SampCert, Mathlib probability API, and any Lean work on GDP, f-DP, Rényi divergence, amplification, DP-SGD

### Takeaway
SampCert (PLDI 2025) is the main Lean DP library. It covers pure DP and zCDP (with Rényi divergence), an abstract DP interface with adaptive composition and post-processing, zCDP→(ε,δ) conversion, SVT, parallel composition, and verified *discrete* Laplace/Gaussian samplers, all over countable domains. It has no f-DP/GDP, no continuous Gaussian, no subsampling amplification and no DP-SGD. The only Lean GDP artifact found is a small 2026 GitHub repo (13 declarations). It explicitly calls itself a "simplified model" and checks only algebraic identities such as the root-sum-of-squares μ arithmetic. It is not a proof of the Dong–Roth–Su composition theorem.

### Cited Findings
**SampCert / "Verified Foundations for Differential Privacy"**
- Authors: Markus de Medeiros, Muhammad Naveed, Tancrède Lepoint, Temesghen Kahsai, Tristan Ravitch, Stefan Zetzsche, Anjali Joshi, Joseph Tassarotti, Aws Albarghouthi, Jean-Baptiste Tristan. Venue: PLDI 2025, Proc. ACM Program. Lang. 9(PLDI), Article 191, DOI 10.1145/3729294. Preprints: arXiv 2412.01671 and IACR ePrint 2024/2040 — [PLDI program page](https://pldi25.sigplan.org/details/pldi-2025-papers/45/Verified-Foundations-for-Differential-Privacy); [arXiv](https://arxiv.org/abs/2412.01671v1); [ePrint](https://eprint.iacr.org/2024/2040)
- Code: [github.com/leanprover/SampCert](https://github.com/leanprover/SampCert). The repo says it is used in AWS Clean Rooms Differential Privacy. Principal developer: J.-B. Tristan. Zenodo DOI 10.5281/zenodo.11204806 (v1.0.0, 2024) — [GitHub](https://github.com/leanprover/SampCert)
- Size and claims: more than 12,000 lines of Lean proof. Three contributions: (1) a generic DP foundation that can be instantiated for pure, concentrated and Rényi DP; (2) verified discrete Laplace and discrete Gaussian samplers that "avoid the pitfalls of floating-point implementations"; (3) a probability monad and new proof techniques — [PLDI page / search summary](https://pldi25.sigplan.org/details/pldi-2025-papers/45/Verified-Foundations-for-Differential-Privacy)
- Mechanized content, read from the paper body:
  - an `AbstractDP` interface with monotonicity, sequential **adaptive** composition, post-processing, constant mechanisms, and conversion to approximate DP (`of_app_dp`);
  - a `DPNoise` interface and a generic histogram;
  - `PureDP` with a Laplace-noise theorem (`privNoisedQueryPure_DP`);
  - `zCDP` defined via Rényi divergence, with a Gaussian-noise theorem (`privNoisedQuery_zCDP`);
  - the Bun–Steinke zCDP→(ε,δ) conversion;
  - the Sparse Vector Technique (a pure-DP bound, plus an indirect zCDP bound via Bun–Steinke);
  - parallel composition (parallel histogram).

  The body instantiates only pure DP and zCDP. RDP is named as possible but is not instantiated in the body — [arXiv HTML v3](https://arxiv.org/html/2412.01671v3)
- Limitations listed in Section 6 (headings): countable domains, floating-point algorithms, database types, defining AbstractDP via approximate DP, and single-parameter DP definitions. The paper does not mention subsampling, DP-SGD, f-DP or a continuous Gaussian — [arXiv HTML v3](https://arxiv.org/html/2412.01671v3)
- An independent summary (Sato 2026) says SampCert "contains the formalization of DP and RDP in the discrete setting and the discrete-Laplace and discrete-Gaussian mechanisms" — [Sato, arXiv 2610.25636](https://arxiv.org/abs/2610.25636)

**Lean GDP repo (Tongji708A/verified-gaussiandp)**
- Author: Hao Xu (Tongji University). MIT license, 1 commit, 2026 copyright. Lean 4.31.0 / Mathlib v4.31.0. README: "Simplified model; not a full verification of the paper's theorems."
- It has 13 declarations in 4 modules: trade-off-function boundary lemmas for the trivial test; `gdpCompose_sq`, `gdpCompose_three` and associativity on squared parameters; the p = c/√T scaling identity; and toy counterexamples (a coin-flip α+β>1 test and 100× linear-composition inflation).
- No `sorry`. An axiom audit shows only `propext`, `Classical.choice` and `Quot.sound`. The README does not mention AI use — [GitHub](https://github.com/Tongji708A/verified-gaussiandp)

**Divergence infrastructure in Lean / Mathlib**
- Rémy Degenne's "Lower bounds for hypothesis testing based on information theory" (TestingLowerBounds) formalizes f-divergences, KL, Rényi (`ProbabilityTheory.renyiDiv`), TV, and the data-processing inequality for f-divergences. The repo is no longer maintained, and its code was migrated to "Statlib" — [Reservoir page](https://reservoir.lean-lang.org/@RemyDegenne/testing_lower_bounds); [Renyi doc](https://remydegenne.github.io/testing-lower-bounds/docs/TestingLowerBounds/Divergences/Renyi.html)
- Mathlib's `klDiv` came from that project. According to Degenne's Markov-kernel paper, the KL definition is in Mathlib but "only a few properties have been ported" — [Markov kernels in Mathlib's probability library, arXiv 2510.04070](https://arxiv.org/pdf/2510.04070)
- Lorenzo Luccioli, "Formalizing information theory in Lean 4: divergences, hypothesis testing and the data processing inequality" (master's thesis, Bologna, 2024) — [amslaurea](https://amslaurea.unibo.it/32676/1/MasterThesis.pdf). Sato (2026) says this Lean work covers general f-divergence generators and the post-processing inequality for Rényi divergence. It does **not** cover the composability of Rényi divergence or the approximability of f-divergences — [Sato 2610.25636](https://arxiv.org/abs/2610.25636)
- Mathlib Gaussians: `gaussianReal μ v` (with lemmas for convolution and scaling, and a density form via `gaussianReal_of_var_ne_zero`), plus a `Gaussian/Multivariate` file (a standard Gaussian on a finite-dimensional inner product space, and multivariate Gaussians on `EuclideanSpace ℝ ι`) — [Real docs mirror](https://verified-zkevm.github.io/ArkLib/docs/Mathlib/Probability/Distributions/Gaussian/Real.html); [Multivariate docs mirror](https://bjoernkjoshanssen.github.io/jxm/docs/Mathlib/Probability/Distributions/Gaussian/Multivariate.html). These are third-party doc mirrors. Check the declaration names against the Mathlib version actually pinned.
- Lean measurability for continuous probabilistic programs: Tristan, Tassarotti, Vajjha, Wick, Banerjee, "Verification of ML Systems via Reparameterization" (arXiv 2007.06776, 2020). Cited by Sato as an automated measurability prover — [Sato 2610.25636 references](https://arxiv.org/abs/2610.25636)
- Amy Feng (2026), "Verification of OpenDP Transformations" (Harvard DASH, handle 1/42743980). Sato describes it as formalizing OpenDP functions in Lean. **Unverified**: known only from Sato's reference list; my direct search did not find the page — [Sato 2610.25636](https://arxiv.org/abs/2610.25636)

### Inferences
- In Lean, nothing found mechanizes: f-DP trade-off functions as a measure-theoretic object; the GDP composition theorem with a real proof (Neyman–Pearson / tensorization); GDP tightness; Gaussian or Laplace exact (iff) characterizations; continuous Gaussian mechanism DP; subsampling amplification; or DP-SGD. A library with these would be new in Lean. The closest overlap is SampCert, for composition, post-processing and the zCDP Gaussian over discrete domains.
- The Tongji repo is the only prior Lean artifact named after GDP. Any paper should cite it and state the difference: it proves algebraic identities about μ, not that the composed mechanism is μ-GDP.

### Gaps
- I did not inspect SampCert's latest commits (after PLDI 2025) for new RDP, subsampling or approximate-DP material. The README fetch showed no such items.
- I did not confirm what "Statlib" now contains (for example, whether it has Neyman–Pearson or trade-off functions).

## Q2. Coq/Rocq, Isabelle/HOL, EasyCrypt and program logics / type systems

### Takeaway
Isabelle/HOL is the most active proof assistant for continuous-distribution DP:
- Sato–Minamide (CPP 2025, AFP entry `Differential_Privacy`): (ε,δ)-DP for general adjacency, Laplace, report-noisy-max, basic composition, post-processing, and group privacy for L1 histograms.
- Sato (arXiv draft, Oct 2026): RDP for continuous distributions, the continuous Gaussian mechanism's RDP, RDP adaptive composition, RDP→DP conversions (including Asoodeh et al.), and a "rough" RDP bound for Gaussian SGD with Poisson subsampling. It uses its own joint-convexity rule, *not* the tight subsampled-RDP theorem.

In Rocq, Clutch-DP (PLDI 2026) gives a higher-order separation logic for (ε,δ)-DP of programs. I found no Coq/Rocq formalization of GDP, f-DP or DP-SGD.

### Cited Findings
**Isabelle: Sato & Minamide, "Formalization of Differential Privacy in Isabelle/HOL"**
- Venue: CPP 2025 (co-located with POPL 2025). DOI 10.1145/3703595.3705875; arXiv 2410.15386 — [CPP page](https://popl25.sigplan.org/details/CPP-2025-papers/5/Formalization-of-Differential-Privacy-in-Isabelle-HOL); [dblp](https://dblp.uni-trier.de/rec/conf/cpp/0001M25.html); [arXiv](https://arxiv.org/abs/2410.15386)
- AFP entry "Differential Privacy" by Tetsuya Sato and Yasuhiko Minamide (2025) — [AFP outline](https://www.isa-afp.org/browser_info/current/AFP/Differential_Privacy/outline.pdf)
- Claimed as the first DP formalization that supports continuous distributions.
- Mechanized content:
  - (ε,δ)-DP for a general, possibly asymmetric adjacency relation;
  - a DP divergence Δ^ε with values in `ereal`;
  - monotonicity, reflexivity, transitivity and composability of Δ^ε;
  - post-processing, **basic** sequential composition (ε and δ add), and pre-processing;
  - **group privacy** for the L1 metric on histograms;
  - the continuous Laplace distribution (density and CDF), measurability, and the Laplace mechanism (Δf/b)-DP for list-valued queries;
  - report noisy max: a naive m·ε bound and the refined ε bound (Dwork–Roth Claim 3.9).

  Not covered: advanced composition, RDP/zCDP, Gaussian, subsampling — [arXiv HTML](https://arxiv.org/html/2410.15386v1)
- Design pitfall noted by the authors: they chose `ereal` because `real` is ill-defined for infinite measures and `ennreal` lacks subtraction. Both inequalities appear in the definition because the adjacency relation may be asymmetric (a one-sided vs two-sided definition) — [arXiv HTML](https://arxiv.org/html/2410.15386v1)

**Isabelle: Tetsuya Sato, "Formalization of Rényi Differential Privacy in Isabelle/HOL (Draft version)"**
- arXiv 2610.25636, submitted 19 Oct 2026, cs.CR/cs.LO. A draft, with no venue yet — [arXiv](https://arxiv.org/abs/2610.25636)
- Mechanized content (from the PDF text):
  - convex functions;
  - f-divergences for *nonnegative* generators;
  - Rényi divergence and its composability;
  - RDP for continuous distributions;
  - RDP post-processing and **adaptive composition** (`Renyi-differential-privacy-composition-adaptive`);
  - RDP→DP conversion laws, including Asoodeh et al.'s;
  - moments accountant;
  - the 1-D and multi-dimensional Gaussian mechanism's RDP;
  - Poisson subsampling (about 400 lines) and Gaussian SGD (Algorithm 1, about 700 lines).

  Total size is 18,043 lines including comments. Breakdown: f-divergences 8,178; Rényi/composability 3,203; Gaussian mechanism and SGD 2,739; convex functions 2,361 — [arXiv PDF](https://arxiv.org/pdf/2610.25636)
- Subsampling is handled by a "simpler (but rough)" rule based on the joint convexity of Rényi divergence:

  D_α((1−q)μ+qν₁, (1−q)μ+qν₂) ≤ (1/(α−1)) log((1−q)+q·exp((α−1)D_α(ν₁,ν₂)))

  This is not the tight Mironov / Wang–Balle–Kasiviswanathan analysis. The Rényi divergence between Gaussian mixtures is "postponed to future work". SGD adjacency is replace-one Hamming adjacency on lists — [arXiv PDF](https://arxiv.org/pdf/2610.25636)
- **Pitfall:** "During the trial of formalizations, we found a technical gap in a well-known central lemma for the Gaussian mechanism with subsampling." This is why the author used the rough rule — [arXiv PDF, Conclusion](https://arxiv.org/pdf/2610.25636)
- Related work cited by Sato:
  - Fernandes, McIver, Sadeghi, "Composition Theorems for f-Differential Privacy", FoSSaCS 2026 (LNCS 16503, pp. 462–483; arXiv 2512.21358). It reformulates f-DP as a Galois connection between trade-off functions and QIF channels, gives general composition theorems, and applies them to subsampling and purification. This is a **paper proof, not mechanized**, as far as the sources show — [arXiv](https://arxiv.org/abs/2512.21358v1); [Macquarie record](https://researchers.mq.edu.au/en/publications/composition-theorems-for-ifi-differential-privacy/)

**Rocq: Clutch-DP**
- Haselwarter, Aguirre, Gregersen, Li, Tassarotti, Birkedal, "Modular Verification of Differential Privacy in Probabilistic Higher-Order Separation Logic". PLDI 2026 (PACMPL 10(PLDI), Article 233); arXiv 2604.12713.
- It is a relational approximate probabilistic higher-order separation logic on Iris. The privacy budget is a separation-logic resource. The internal notion is (ε,δ)-iDP, with a semantic model based on approximate couplings. It targets OpenDP-style libraries with higher-order functions and local state. All results are verified in Rocq.
- Code: [logsem/clutch](https://github.com/logsem/clutch), artifact on [Zenodo](https://zenodo.org/records/19089094) — [arXiv](https://arxiv.org/abs/2604.12713); [PLDI 2026 page](https://pldi26.sigplan.org/details/pldi-2026-papers/68/Modular-Verification-of-Differential-Privacy-in-Probabilistic-Higher-Order-Separation)

**Background: CertiPriv, apRHL, type systems**
- CertiPriv is a Rocq library for DP reasoning. It is described in Barthe's "Formalization of Security" chapter (arXiv 2607.28551) — [arXiv](https://arxiv.org/pdf/2607.28551v1)
- apRHL (Barthe et al.) and its variants extend to RDP and f-divergences (Barthe–Olmedo 2013; Sato et al. 2019 approximate span liftings) — [Sato 2610.25636 related work](https://arxiv.org/abs/2610.25636)
- Coupling proofs (Barthe et al., arXiv 1601.05047) — [arXiv](https://arxiv.org/pdf/1601.05047)
- Duet: Near et al., OOPSLA 2019, a Distinguished Paper. It is a higher-order language with a linear type system for statically enforcing DP. It is agnostic to the privacy definition and needs only sequential composition and post-processing. Code: [uvm-plaid/duet](https://github.com/uvm-plaid/duet) — [arXiv 1909.02481](https://arxiv.org/abs/1909.02481v1)
- Forte: a sensitivity type system for Rust, studied against OpenDP transformations (arXiv 2609.30254) — [arXiv](https://arxiv.org/pdf/2609.30254)
- Jazz and Solo: **unverified** — not found in my searches.
- Rocq measure theory recently gained Lebesgue integration, Fubini–Tonelli, Radon–Nikodym and the FTC for Lebesgue integrals (per Sato) — [Sato 2610.25636](https://arxiv.org/abs/2610.25636)

### Inferences
- **Venues.** Mechanized DP appears at PLDI (SampCert 2025, Clutch-DP 2026), CPP (Sato–Minamide 2025) and the AFP. f-DP theory appears at FoSSaCS. The new library's natural venues are CPP, ITP, PLDI/POPL (if program-level) and CSF/S&P/CCS (if privacy-applied). ML/NLP venues would see it as a "theory with machine-checked proofs" paper.
- **Positioning against Sato 2026 (the strongest overlap).** That draft has continuous Gaussian RDP, adaptive RDP composition, and a rough subsampled Gaussian-SGD bound in Isabelle. A Lean library with *exact* Poisson amplification, GDP/f-DP composition with tightness, and group-level DP-SGD for overlapping groups would go well beyond it. The authors should still cite it, and acknowledge it as concurrent work if timing overlaps.
- **Sato's "technical gap" remark.** It suggests a narrative: formalization exposes subtle issues in subsampling lemmas. It is worth checking whether the new library's exact amplification proof sidesteps or resolves the same gap. The paper does not name the lemma in the text I extracted.

### Gaps
- I could not identify which "well-known central lemma" Sato says has a gap. The extracted text does not name it.
- No Coq/Rocq formalization of RDP, the Gaussian mechanism, or f-DP was found. I searched "Coq Rocq formalization differential privacy Gaussian mechanism 2024" and found only CertiPriv and Clutch-DP.
- I did not check EasyCrypt for DP developments from 2022–2026.

## Q3. Is GDP composition, exact Gaussian characterization, amplification by subsampling, group/user-level DP-SGD, or the matrix mechanism mechanized anywhere?

### Takeaway
- **GDP composition theorem (full proof):** no mechanization found. The only Lean GDP artifact checks μ-arithmetic only.
- **Exact (iff) Gaussian/Laplace tightness:** none found.
- **Subsampling amplification:** only Sato's *rough, non-tight* RDP rule in an Isabelle draft.
- **DP-SGD:** only Sato's draft (record-level, replace-one adjacency, rough bound).
- **Group-level, user-level or overlapping-group DP-SGD:** none found.
- **Matrix mechanism:** none found.

### Cited Findings
- **Searches run:**
  - "Lean 4 formalization Gaussian differential privacy f-DP composition": only the Tongji repo, with the search engine itself noting "no complete Lean formalization of f-DP composition" — [Tongji repo](https://github.com/Tongji708A/verified-gaussiandp)
  - "formal verification privacy amplification by subsampling proof assistant": only paper proofs (Balle–Barthe–Gaboardi; Steinke's chapter) and CertiPriv background — [Balle et al. JPC](https://journalprivacyconfidentiality.org/index.php/jpc/article/download/726/696/1230); [Steinke arXiv 2210.00597](https://arxiv.org/pdf/2210.00597)
  - "machine-checked DP-SGD privacy proof formal verification Lean OR Isabelle OR Coq": only Sato's draft — [arXiv 2610.25636](https://arxiv.org/abs/2610.25636)
- Other hits are "verifiable DP training" via zero-knowledge proofs, which check that a *training run* followed the algorithm, not the privacy theorem: VeriDP (ePrint 2026/542) and Confidential-DPproof (ICLR 2024) — [VeriDP](https://eprint.iacr.org/2026/542.pdf); [Confidential-DPproof](https://brave.com/research/files/confidential-dpproof-confident.pdf)
- Auditing work on DP libraries ("Privacy in Theory, Bugs in Practice", arXiv 2602.17454) is empirical, not mechanized — [arXiv](https://arxiv.org/pdf/2602.17454)
- A 2026 tabular-foundation-model DP paper (Alrawajfeh, …, Honkela; arXiv 2610.10068) was reported by the search engine as containing a Lean 4 formalization of its DP-MHCA mechanism. **Unverified**: the arXiv abstract page does not mention Lean, and I did not read the full text — [arXiv](https://arxiv.org/abs/2610.10068)

### Inferences
- The following appear to be genuinely new relative to all mechanized DP found:
  - one-sided privacy curves;
  - a full measure-theoretic GDP composition proof plus tightness;
  - the test form of GDP;
  - iff-tightness for Gaussian and Laplace;
  - exact Poisson amplification;
  - group-level adaptive DP-SGD with arbitrary overlapping groups;
  - multi-level clipping;
  - LP duality for privacy capacity;
  - label-DP chain rule / PATE at group level.

  Partial overlaps:
  - adaptive composition and post-processing: SampCert, Sato–Minamide, Sato 2026;
  - group privacy, L1 histograms only: Sato–Minamide;
  - continuous Gaussian RDP and rough subsampled SGD: Sato 2026.

### Gaps
- No search was specific to "matrix mechanism formal verification" or "user-level DP formalization". The absence for those two rests on the general searches above.
- The search tool covers US-only web results. Non-English (for example Chinese or Japanese) theses could be missed.

## Q4. AI/LLM-assisted formalization: large developments, evaluation practice, venues

### Takeaway
Large agent-produced Lean developments now exist for research mathematics. Math Inc's Gauss produced the strong PNT (about 25k lines, about 1.1k theorems and definitions, about 3 weeks) and later higher-dimensional sphere packing. They are presented as project pages with human scaffolding and review, not peer-reviewed papers. The community discusses misformalized lemmas that the agent skipped or used. I found no paper where an LLM agent produced a mechanized DP library, and no NLP-venue paper pairing DP theory with Lean proofs.

### Cited Findings
- **Math Inc "Gauss": strong PNT in Lean.** About 25k lines and about 1.1k theorems/definitions. "Most statements and proofs were produced by Gauss" with targeted human scaffolding and review. Done in about three weeks, finishing a Tao–Kontorovich challenge from January 2024 — [project page](https://math-inc.github.io/strongpnt); [Fields talk](https://gfs.fields.utoronto.ca/talks/Gauss-agentic-formalization-Prime-Number-Theorem)
- **Audit concerns raised on Lean Zulip:**
  - not all code was Gauss-generated: some files were adapted from PNT+, with modified statements and proofs repaired by Gauss;
  - the agent sometimes skipped misformalized lemmas and sometimes used them.

  This shows why statement review matters — [Zulip thread](https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Math.2C.20Inc.2C.20and.20Gauss.20discussion.html)
- **Math Inc sphere packing.** "Completing the formal proof of higher-dimensional sphere packing" (March 2026). Seen only via a mirror; details **unverified** — [gwern mirror](https://gwern.net/doc/math/2026-03-mathinc-completingtheformalproofofhigherdimensionalspherepacking.html)
- **Agentic Lean Autoformalization (ALA).** NeurIPS 2025 workshop. About 52% accuracy on graduate-level theorems with fewer than 13 tool calls — [OpenReview](https://openreview.net/forum?id=DNunBkhEUx); [NeurIPS page](https://neurips.cc/virtual/2025/loc/san-diego/122473)
- **Evaluation practice.** "Evaluation of LLMs for Mathematical Formalization in Lean" (arXiv 2606.05632) filters outputs with `sorry`, `admit` or omitted macros. A proof passes only if it compiles cleanly — [arXiv](https://arxiv.org/pdf/2606.05632). "Beyond LLM Judge: Mechanical Verification for Agentic Autoformalization" (arXiv 2610.20573) argues for mechanical checks over LLM-as-judge. I did not read its method — [arXiv](https://arxiv.org/pdf/2610.20573)
- **Industry use.** Amazon Science reports a scientist using an LLM with Lean to prove the correctness of Aurora's segment-repair protocol. This is not DP — [Amazon Science](https://www.amazon.science/news/amazon-is-investing-in-the-lean-focused-research-organization)
- **DPrivBench** (arXiv 2604.15851) benchmarks LLM *informal* reasoning about DP. It notes that formal systems give stronger soundness but need expertise — [arXiv](https://arxiv.org/pdf/2604.15851)
- **Presentation norm for audits.** The Tongji GDP repo shows a typical audit format: zero `sorry`, `warningAsError`, `autoImplicit=false`, and an `Axioms.lean` file that prints the axioms of every declaration (only `propext`, `Classical.choice`, `Quot.sound`) — [GitHub](https://github.com/Tongji708A/verified-gaussiandp)

### Inferences
- For credibility, an AI-assisted 900-theorem DP library should report:
  1. axiom audit (`#print axioms` on all headline theorems);
  2. no `sorry` or `admit`;
  3. a human-reviewed list of main statements in paper notation, with each statement mapped to its Lean name. SampCert uses a `paper_mapping.md` file this way — [SampCert repo](https://github.com/leanprover/SampCert);
  4. an explicit list of modelling simplifications.

  The Gauss Zulip discussion shows that reviewers will ask about misformalized statements.

### Gaps
- I did not find ACL/EMNLP papers that pair theory with Lean proofs. I did not run a dedicated search, so this is not a confirmed absence.
- Venue acceptance of the Gauss work (beyond project pages and talks) is not established.

## Q5. Known pitfalls in mechanized DP

### Takeaway
Reported pitfalls include:
- floating-point sampling breaking DP (a motivation for SampCert's discrete samplers);
- countable-domain restrictions;
- asymmetric adjacency, which requires both inequalities;
- the choice of value type for divergences (`ereal` vs `real` vs `ennreal`);
- measurability of continuous mechanisms;
- published proofs with errors: SVT, and Sato's "technical gap" in a subsampled-Gaussian lemma.

### Cited Findings
- **Floating point.** Mironov (2012) showed floating-point Laplace breaks privacy, and Jin et al. (2022) built attacks on it. SampCert therefore verifies discrete samplers, and lists floating-point algorithms and countable domains as limitations — [SampCert arXiv HTML](https://arxiv.org/html/2412.01671v3)
- **SVT.** Lyu, Su and Li (2017) used a careful *paper* proof to show several SVT variants are non-private and that a published proof was wrong — [arXiv 1603.01699](https://arxiv.org/pdf/1603.01699). Barthe et al. note that under a coupling proof the error "is obvious" — [arXiv 1601.05047](https://arxiv.org/pdf/1601.05047). SampCert mechanizes SVT — [arXiv HTML](https://arxiv.org/html/2412.01671v3)
- **Asymmetric adjacency and divergence value types.** Both inequalities are needed for asymmetric adjacency. `ereal` is chosen because `real` is ill-defined for infinite measures and `ennreal` lacks subtraction — [Sato–Minamide arXiv HTML](https://arxiv.org/html/2410.15386v1)
- **Subsampling lemma gap.** Sato found "a technical gap in a well-known central lemma for the Gaussian mechanism with subsampling" and used a rougher joint-convexity bound instead — [Sato 2610.25636 PDF](https://arxiv.org/pdf/2610.25636)
- **DP-SGD analysis errors (not formal).** "Rethinking the Security of DP-SGD: A Corrected Analysis of Differentially Private Machine Learning" (arXiv 2605.15648) appeared in the search results. I did not read its claims; **unverified** — [arXiv](https://arxiv.org/pdf/2605.15648)
- **Lean measurability.** Measurability for continuous probabilistic programs is handled by reparametrization (Tristan et al. 2020) — [Sato 2610.25636](https://arxiv.org/abs/2610.25636)

### Inferences
- A Lean GDP/DP-SGD library should state these design decisions explicitly:
  - whether privacy curves are one-sided (and how symmetry is recovered);
  - real-valued vs discrete mechanisms (no floating point);
  - the measurability hypotheses;
  - the adjacency notion (add/remove vs replace; group/overlap structure).
- These are the points reviewers in this area check.

### Gaps
- The exact lemma behind Sato's gap remark, and whether it affects widely used accountants, is unknown from the extracted text.
- I did not verify the claims of arXiv 2605.15648.
