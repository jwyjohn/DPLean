# Prior art for the partition results C2, C3, C4, E1–E3 (adversarial novelty check, 2026-12-21)

Method: web search, then text search and partial reading of the primary source (arXiv PDFs converted with pdftotext, or the HTML page) for every quote below. The papers were not read cover to cover. "NOT FOUND" means "not found in this pass"; it does not prove that no source exists. Items marked UNVERIFIED were not read in a primary source in this pass.

Item names are those of `docs/新结论.md`, sections 4, 6 and 6b. They are NOT the C1–C9 of `prior_art_own_results.md`. C1 and C5 (factor τ and its attainment) were checked there (its C9) and are not redone.

Verdict legend: KNOWN = stated in a source (or an obviously equivalent form). IMMEDIATE FROM X = a short step from a named known fact. NOT FOUND = no statement found.

Summary: no item is safe to label "new theorem". The most that can be claimed is the formal proofs.

Note: this public copy leaves out the parts of the check that concern material that is not in this repository.

---

## C2. Aligned split: group-level PATE costs the same as record-level PATE — **KNOWN**

- Zhu, Yu, Tsai et al., "Voting-based Approaches for Differentially Private Federated Learning", arXiv 2010.04851. One teacher per agent (AE-DPFL). §4.1: one instance changes at most one agent's prediction, and "The same argument also naturally applies to adding or removing one agent." Thm 5 gives both guarantees with the same noise: agent level (α, Qα/(2σ²))-RDP, instance level (α, Qα/σ²)-RDP. The factor 2 comes from add/remove (agent) versus a changed vote (instance), not from the group. — https://arxiv.org/pdf/2010.04851
- Ginart et al., SubMix, arXiv 2201.00971, Def. 2.4: the partition of user corpora is built so that "any user's data belongs to a single part". Privacy is then defined at the level of a part. — https://arxiv.org/pdf/2201.00971
- Flemings et al., PMixED (NAACL 2024), arXiv 2403.15638: group-level guarantee per subset; it covers users if "each user's data is stored in at most one subset". — https://arxiv.org/pdf/2403.15638
- PATE (ICLR 2017) already mentions teachers on records "from different subsets of users" (see `prior_art_own_results.md`, C9).
- Same condition from the federated side: Marathe et al. (see E3) say parallel composition applies only if each subject's data is at one federation user.
- What remains ours: the formal proof. Keep the caveat in the doc that Δ₁ is a common upper bound; exact sensitivities, and add/remove versus replace, can differ.

## C3. One noise, several groupings: (τ_j·Δ₁/σ)-GDP for each j at the same time — **IMMEDIATE FROM C1 (known) + the Gaussian mechanism theorem (Dong–Roth–Su Thm 2.7)**

- A DP guarantee is a statement about one fixed mechanism and one adjacency relation. So the bound for each j holds separately, and all hold together with no extra cost.
- Two-level instance for PATE: Zhu et al. 2010.04851 Thm 5 (above): one noise, agent-level and instance-level guarantees.
- Other mechanisms with two simultaneous levels: Ghazi, Kumar, Manurangsi, Steinke, "Algorithms with More Granular DP Guarantees", arXiv 2209.04053, Thm 11 (zCDP and per-attribute). — https://arxiv.org/pdf/2209.04053
- Several privacy units tracked at once, as a system: Küchler et al., DPolicy, arXiv 2505.06747, §4.4 "Multiple Privacy Units". — https://arxiv.org/pdf/2505.06747
- Personalised record-level and user-level budgets together: Ding, Chen, Dong, Hybrid-PDP, arXiv 2611.40750. There the budgets are per record and per user, which is harder than our setting. — https://arxiv.org/pdf/2611.40750
- The explicit PATE statement for arbitrary overlapping groupings with spreads τ_j: NOT FOUND.
- What remains ours: that explicit statement and its formal proof. Mathematically trivial; do not call it new.

## C4. Crossed groupings cannot both be aligned (all records linked ⇒ one block) — **KNOWN in the data-splitting literature; IMMEDIATE FROM connected components / the join of two partitions; PATE/DP teacher wording NOT FOUND**

- Elementary reason: a split aligned with both groupings is constant on each connected component of the "shares a group" graph. One component ⇒ one block. In lattice terms, the split must be coarser than the join of the two partitions.
- **Closest source.** `splitGraph` R package, vignette "Modeling site, platform, relatedness, and spatial structure". A strict composite of several groupings makes each connected component one group. It warns: "every relation you add risks merging everything", and shows an example where adding `Subject` to `Site` and `Platform` leaves one group. This is C4 as a worked example, not as a numbered theorem. — https://ftp.fau.de/cran/web/packages/splitGraph/vignettes/modeling-structure.html
- Lavertu et al., "Refnd: Preventing Data Leakage in Relational Datasets", arXiv 2607.19376, §3.2 and §3.4: whole components are assigned to train or test; one component may hold "in the worst case, the entire dataset", which can make a balanced split impossible. Edges there are proximity edges, not two group labels. — https://arxiv.org/pdf/2607.19376
- Joeres, Blumenthal, Kalinina, DataSAIL (Nature Communications 2025): for data with two entities (drug, target), interactions whose two entities fall in different folds are discarded. So a split that respects both sides normally loses data. Their hardness theorem is about the optimisation problem, not about C4. — https://www.nature.com/articles/s41467-025-58606-8
- **Closest DP source.** Ganesh, McKenna, McMahan et al., "It's My Data Too", arXiv 2503.03622, §3 (cyclic Poisson sampling): with records owned by several users, users are partitioned into b groups, and records whose users are in different groups are discarded. Minimising the loss is called "a generalization of the NP-hard k-cut problem". C4 is the zero-loss case: no loss with ≥ 2 non-empty parts is possible only if the hypergraph is disconnected (our inference; the paper does not state it). — https://arxiv.org/pdf/2503.03622
- What remains ours: the transfer to teacher ensembles ("patient × annotator data: τ = 1 for both forces one teacher") and the formal proof. Present it as an observation and cite the splitting literature.

## E1. T ≤ spread × load — **KNOWN (generalised pigeonhole principle)**

- No citation is needed for the inequality. A paper that states it as a named load/spread trade-off for sharding or for DP: NOT FOUND.
- SISA (Bourtoule et al., IEEE S&P 2021), arXiv 1912.03817. §III: a user's data du "can be a single element in the dataset, or a set of elements". §IV assumes each du is in one shard, because this "maximizes the savings in unlearning time". So the benefit of spread 1 is stated there. A spread × load inequality was not found by text search. — https://arxiv.org/pdf/1912.03817
- What remains ours: the names "load" and "spread" and the formal proof.

## E2. Sticky split (T, 1); round-robin (⌈T/n⌉, min(n, T)); product ≤ T + n − 1 — **IMMEDIATE FROM division with remainder; the two designs are KNOWN**

- Bound: n·⌈T/n⌉ ≤ T + n − 1; for T < n the product is T. The explicit product bound as a published statement: NOT FOUND, but it is an exercise.
- Sticky by user in unlearning: Xia et al., CAUSE, arXiv 2410.10128, §4.3 "User-Centered Data Partition": "the same user is partitioned in the same shard". — https://arxiv.org/pdf/2410.10128 . Also a SISA baseline that shards by user in Prakash et al., arXiv 2607.22665, App. D. — https://arxiv.org/pdf/2607.22665
- Round-robin versus sticky across resolvers, compared directly: Hounsel et al., arXiv 2002.09055 (DNS resolvers). Round-robin gives each resolver 1/R of the queries, but several resolvers then see the same domain. Hashing keeps a domain at one resolver, but the load is uneven. The unit is a domain name, not a person. — https://arxiv.org/pdf/2002.09055
- What remains ours: the formal proof. Keep the existing note that round-robin is not optimal in spread for a given load (T = 6, n = 4).

## E3. A cap on the load forces a group-level sensitivity of at least ⌈T/L⌉ for some ensemble — **KNOWN idea; the bound is IMMEDIATE FROM E1 + C5**

- Kato, Xiong, Takagi, Cao, Yoshikawa, Uldp-FL (PVLDB 2024), arXiv 2308.12210, baseline ULDP-NAIVE (Algorithm 1): since one user may be in all silos, "the sensitivity across silos is 𝐶|𝑆|". This is the spread factor for a sum over silos, with spread bounded by the number of silos. — https://arxiv.org/pdf/2308.12210
- Marathe et al., "Subject Granular Differential Privacy in Federated Learning", arXiv 2206.03617, §3: a subject's data can "span across multiple users" of the federation, so parallel composition fails. They call the added loss "horizontal composition" (Thm 3.13). — https://arxiv.org/pdf/2206.03617
- Scope: the lower bound says that SOME ensemble has this sensitivity. It is not a lower bound for every mechanism. It also applies only if someone trains per block and combines the outputs. Mechanisms that clip per user across silos (Uldp-FL's ULDP-AVG) avoid the factor.
- What remains ours: the formal proof.

---

## Suggested README labels

| Item | Label |
|---|---|
| C2 | known; formalised here |
| C3 | direct corollary of known results; formalised here |
| C4 | elementary, known in data splitting; applied here to teacher ensembles |
| E1, E2 | elementary counting; formalised here |
| E3 | direct corollary of known results; formalised here |

## Limits of this check

- The search tool is a general web search. It has no citation search and no access to paywalled text. Google Scholar was not used.
- The PMC copy of DataSAIL returned only a short page (not the article text); the nature.com page was used instead.
- Not read: Nissim–Raskhodnikova–Smith 2007 (sample-and-aggregate), McSherry 2009 (parallel composition), private-kNN papers, and cross-validation texts on crossed random effects. They could contain C2 or C4 in other words. UNVERIFIED.
- Authors are given as "et al." where the full list was not checked.
