import DPLean.Selection.VoteSoftmax
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# LimitedDomain release of the most voted token when one vote moves

**Read this first.** DPVoteRAG (arXiv 2412.04697v3, Algorithm 2 and Theorem 2) does not specify the scale of the Gumbel noise or the
formula of the null score. The public source at commit `28c79e5c6c0b01f9fb5f4ad1091824ea316bf315` uses the scale `1 / ε` in
`utils/dp.py`. The negative verdict of this file depends on this interpretation. With 50 voters, 50 candidates, `V ≥ 52`, `δ = 10⁻⁵`
and `ε = 1, 2, 5`, the privacy inequality for one token that the proof of Theorem 2 assumes then fails. Theorem 2 itself is about the
complete answer. Under the same implementation-scale interpretation, the inequality as printed fails for the five-token parameters
below. With the scale `2 / ε`, which the cited work DP-OPT (arXiv 2312.03724v2, Algorithm 4) prints, and the corresponding calibrated
null score, the domain size of the experiments has a valid guarantee for one token, and this file proves it. The Lean theorems are
statements about the mechanism "LimitedDomain with Gumbel scale `s` and null threshold" as this file defines it.

## The setting

There are `V` tokens and `m` voters. Each voter gives one vote for the next token; `h i` is the number of votes for `i`. The
neighbouring histograms have the same total, and one vote moves from one token to another (`VoteMoved`; `voteHist_moved` shows that
the histogram does not change or one vote moves when one voter changes the vote). The mechanism `ldLaw r k s off d δ` does these steps.

1. It sorts the tokens by the counts. A public priority order `r` breaks ties. It keeps the first `k` tokens (`limitedDomain`;
   `k` is `k̄` in the paper).
2. It gives the null output the score `h_(k+1) + off + s log (d / δ)` (`nullScore`). In the public code `s = 1 / ε`, `off = 1` and
   `d = d_* = min (2, k, V - k)` (`ldStar`).
3. It adds independent Gumbel noise of scale `s` to all these scores and releases the name of the largest one.

`ldLaw` is the normalised exponential-weight law: an output with the score `x` has a probability in proportion to `exp (x / s)`. For
`s > 0`, `integral_gumbel_win` proves the standard integral for the Gumbel winner. `ldLaw_eq_integral` specialises that integral to
the selected tokens and the null score. The interpretation of the integral through independent Gumbel draws uses the usual
conditioning argument, which is not in Lean.

## The results

*Scale `1 / ε` (the public code).*

* `ld_scale_one_event`: `m = k = 50`, `V ≥ 50`, `d = 2`, `δ = 10⁻⁵`, the votes change from `(25, 25)` to `(26, 24)`, and the event
  is the release of the second token. For each `ε ≥ 1`, `P(event) - e^ε Q(event) ≥ (e^ε - 1)² / (2 (1 + e^(2 ε))) - 10⁻⁵`.
* `ld_scale_one_not_private`: for `ε = 2` and `V ≥ 52` the mechanism is not `(2, δ')`-DP for any `δ' < 0.36`. The threshold is made
  for `δ = 10⁻⁵`. A script gives `0.36710` for this pair. For `ε = 1` and `ε = 5` the bounds are `0.17` and `0.49`
  (`ld_scale_one_not_private_one`, `ld_scale_one_not_private_five`; the script gives `0.17597` and `0.49326`).
* `exists_votes_example`: the two histograms come from `50` voters when one voter changes the vote.
* `ld_scale_one_five_steps`: the parameters for one token are `(2, 10⁻⁵)`. The report selects the total target `(10, 10⁻⁴)` and five
  generation steps. If the votes do not depend on the earlier tokens and the noise is fresh and independent, the event "all five
  outputs are the second token" has the probability `P^5` or `Q^5`. An early stop is not in this event. Lean proves
  `P^5 - e^10 Q^5 > 0.031`. This is more than the selected total `δ = 10⁻⁴`, which is not a part of the Lean statement.

*Scale `2 / ε` (the repair). Assume `ε > 0`, `0 < δ < 1` (Lean needs only `δ > 0`) and a fixed injective public priority order.*

* `ld_repair_private`: for `k = m`, `1 ≤ m < V`, offset `1` and `d = d_*`, the mechanism is `(ε, δ)`-DP when one vote moves.
* `ld_repair_of_one_le`: the same guarantee for each `k` with `m ≤ k ≤ V` and each integer `d ≥ 1`. At most one token leaves the
  limited domain (`card_limitedDomain_sdiff_le_one`), so `d = 1` is sufficient for this neighbour relation.
* `ld_scale_two_small_domain`, `ld_scale_two_not_private`: the scale `2 / ε` with the offset `1` can fail when `k < m`. Take `V ≥ 2`,
  `m = 2`, `k = 1`, `d = d_* = 1` and the neighbouring histograms `(2, 0)` and `(1, 1)`. The second token has the priority in a tie.
  For each `ε > 0` and each `0 < δ < 1 - e^(-ε/2)`, the first token has the probability `e^(ε/2) / (e^(ε/2) + 1 / δ) > δ` for the
  first input and zero for the second. `ld_scale_two_example`: more than `2.7 · 10⁻⁵` for `ε = 2`, `δ = 10⁻⁵`.
* `ld_repair_general`: with the offset `2` the guarantee holds for each `k ≤ V`, each vote total `m` and each integer `d ≥ 1`.
* `VoteMoveDP.mixture`: a finite random choice of the public priority order that does not depend on the data keeps these guarantees.

*All tokens available and no null output.* For `V ≥ 2`, `m ≥ 1` and `s > 0` the mechanism is then softmax on the scaled counts. The
exact pure parameter is in `DPLean.Selection.VoteSoftmax` (`softmax_vote_iff`, with `a = m / s` and `b = 1 / s`); the score vectors
that attain it correspond to one integer vote transfer. It is strictly less than `2 / s` (`voteEps_lt_two_mul`). This file does not
prove it again.

## The proof

*Counterexample.* The two probabilities are explicit fractions. The null weight `200000 e^ε` and the `48` tokens with the count `0`
are very small against `e^(25 ε)`. So `P` is close to `1 / 2` and `Q ≤ 1 / (e^(2 ε) + 1)`: a moved vote changes two counts in
opposite directions, and the ratio of the two probabilities is close to `(e^(2 ε) + 1) / 2`, which is more than `e^ε`.

*Repair.* Let `η = ε / 2`. The weight of each common candidate and the null weight change by a factor of at most `e^η`. A comparison
of the ordered counts gives the same bound for the normalizers. So each common output has a probability ratio of at most
`e^(2 η) = e^ε`. The calibrated null weight bounds the probability of a token that leaves the limited domain by `δ`. At most one token
leaves.

## Versions and readings (from the referee report `reviews/codex_scan8_infer_check.md`, Section 3.1, and the audit of this file)

| Version and example | Verdict | Reason |
|---|---|---|
| v1, Theorem 1, one vote moves, scale `1 / ε` | DEPENDS ON A READING | The scale is unspecified. A corpus of singleton shards realizes the example. |
| v2, Theorem 1, same example | DEPENDS ON A READING | The uniform partition argument permits one changed vote. The scale is unspecified. |
| v3, Theorem 2, same example | DEPENDS ON A READING | The theorem concerns the answer. The implementation-scale interpretation fails. |
| Scale of the public `LDGumbelMechanism.get_top1`, mathematical noise law | THE GUARANTEE FOR ONE TOKEN FAILS | The source explicitly uses scale `1 / ε`. |
| v3, whole answer, `T = 5`, selected target `(10, 10⁻⁴)` | DEPENDS ON A READING | With the public-code scale the five-token event violates the inequality for the complete answer (report, Section 3.7, also for the stop). |
| v3, `k̄ = m`, calibrated scale `2 / ε` | NOT CONFIRMED | The guarantee for one token is proved (`ld_repair_private`). |
| General `k̄ < m`, scale `2 / ε`, offset 1 | FAILS for the explicit generalized mechanism | A changing candidate set gives a separate counterexample. It does not concern `k̄ = m`. |

## Modelling choices (from the referee report, Section 3.4, and the audit of this file)

| Choice | Verdict | Check |
|---|---|---|
| One individual's document replaced | MATCHES THE PAPER | Explicit fixed-size relation. |
| One retrieved document replaced | MATCHES THE PAPER | Used in the proof. |
| One vote transferred between tokens | MATCHES THE PAPER | One group may change its output. |
| 50 voters | MATCHES THE PAPER | Experimental parameter. |
| One retrieved document per voter | MATCHES THE PAPER | Experimental parameter. |
| `k̄ = 50` | MATCHES THE PAPER | Experimental parameter. |
| Two nonzero vote counts | MATCHES THE PAPER | No lower bound on distinct proposed tokens. |
| 48 additional zero counts | FROM THE PUBLIC CODE | The code adds Gumbel samples for missing zero-count candidates. Here they are different tokens that the public order selects. |
| Null outcome and stopping | MATCHES THE PAPER | The paper treats null as the end of the answer. Lean has the null output and an inequality for a product of five factors. |
| Scale `1 / ε` | CANNOT TELL | Explicit in public code. Unspecified in the paper. |
| Scale `2 / ε` | CANNOT TELL | Explicit in the cited DP-OPT algorithm. |
| Null score with sensitivity 2 | CANNOT TELL | The formula is from the code and the cited mechanism. Algorithm 2 omits it. For 50 candidates, `V ≥ 52` gives `d_* = 2`. |
| Injective public tie order | MODEL ASSUMPTION | A finite random choice that does not depend on the data is also covered (`VoteMoveDP.mixture`). |
| Independent noise, fresh in each step | MODEL ASSUMPTION | Used for the interpretation of `ldLaw` and of the five-step product. |
| Repeated identical vote counts | MATCHES THE PAPER | A generator may ignore the preceding tokens. The two tokens are distinguishable ordinary tokens. |
| Observing the complete latent voting history | DIFFERS | The final-answer event uses released tokens only. |
| Same mechanism in the reported runs | CANNOT TELL | No access to the executed environment and run records. |

## What stays valid

* The uniform partition argument of the paper stays valid for the retrieval model that its proof uses: a change of one document
  changes at most one voter. Sequential and advanced composition stay valid with correct costs for each step.
* The guarantee of the original limited-domain mechanism (arXiv 1905.04273) is for the addition or removal of one person. Then all
  counts change in the same direction. The examples of this file do not concern that guarantee.
* DPSparseVoteRAG uses the same voting step, so the question of the scale is also relevant there. The report gives no numerical
  counterexample for its complete mechanism.
* Experiments (report, Section 3.12): the published parameter grid includes the parameters of the example (50 voters,
  `ε_token = 1, 2, 5`, `δ_token = 10⁻⁵`). The report did not establish that the evaluated models gave such vote histograms. The
  accuracy measurements are separate from the validity of their privacy labels.

## Limits

* One token, except for `ld_scale_one_five_steps`, which is a statement about a product of five equal probabilities. The file does
  not define the complete RAG algorithm, the retrieval, or the partition. The step from the product to the probability of an answer
  is in Section 3.7 of the report.
* The counterexample is for one pair and one event. It is a lower bound for the worst-case `δ`, not its exact value.
* `ldLaw_eq_integral` uses the integral that is obtained when one conditions on the noise of the winner. The file does not define the
  product measure of the noise, and it does not treat floating-point sampling.
* In the model the tokens with the count `0` in the limited domain are real tokens that the priority order selects.
* For `V < 2` or `m = 0` no vote can move, and `VoteMoveDP` has no content. The examples have valid neighbours.

## Earlier work

* The question of the sensitivity is PARTLY KNOWN. Durfee and Rogers distinguish changes of the scores in one direction and general
  changes in Lemmas 4.1 and 4.3 of arXiv 1905.04273v2; their neighbour relation is the addition or removal of one person.
* The repair for `k = m` FOLLOWS EASILY from the scale `2 / ε` of DP-OPT (arXiv 2312.03724v2, Algorithm 4) and the argument for one
  moved vote.
* The survey arXiv 2610.21245v2 (Table 1) identifies fixed-size replacement for DPSparseVoteRAG and gives the generic group
  conversion. Both voting algorithms of arXiv 2412.04697v3 use the same replacement model.
* MuRAG (arXiv 2511.07637v2) uses an exponential mechanism in place of the limited-domain step. SparsePay-RAG (arXiv 2609.27406v1)
  accounts for a swap that top-`K` retrieval causes.
* The report did not find an earlier explicit report of either counterexample in the sources that it examined.
* The exact pure parameter for the full domain was already in `DPLean.Selection.VoteSoftmax`.

Wording of the report: "With the Gumbel scale used in the public implementation, a vote transfer can violate the per-token privacy
inequality assumed in the proof of Theorem 2. The paper leaves the noise scale implicit. For its experimental choice of
limited-domain size, a scale of `2 / ε` with the corresponding null threshold gives a valid per-token guarantee."
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The mechanism -/

/-- The token `j` comes before the token `i` in the list of tokens sorted by the counts `h`: the count of `j` is larger, or the
counts are equal and `j` has the smaller public priority number `r j`. -/
def Ahead (r h : ι → ℕ) (j i : ι) : Prop := h i < h j ∨ (h i = h j ∧ r j < r i)

instance (r h : ι → ℕ) (j i : ι) : Decidable (Ahead r h j i) := by unfold Ahead; infer_instance

/-- The number of tokens that come before `i`. -/
def ldRank (r h : ι → ℕ) (i : ι) : ℕ := (univ.filter fun j => Ahead r h j i).card

/-- The limited domain: the first `k` tokens in the list sorted by the counts (`k` is `k̄` in the paper). -/
def limitedDomain (r : ι → ℕ) (k : ℕ) (h : ι → ℕ) : Finset ι := univ.filter fun i => ldRank r h i < k

/-- The count of the token at position `k + 1`: the largest count outside the limited domain (`0` if there is no such token). -/
def nextCount (r : ι → ℕ) (k : ℕ) (h : ι → ℕ) : ℕ := (univ \ limitedDomain r k h).sup h

/-- The score of the null output: `h_(k+1) + off + s log (d / δ)`, where `s` is the noise scale. -/
noncomputable def nullScore (r : ι → ℕ) (k : ℕ) (s off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) : ℝ :=
  nextCount r k h + off + s * Real.log (d / δ)

/-- The Gumbel-max weight of each output. `none` is the null output. A token outside the limited domain has the weight `0`. -/
noncomputable def ldWeight (r : ι → ℕ) (k : ℕ) (s off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) : Option ι → ℝ
  | none => Real.exp (nullScore r k s off d δ h / s)
  | some i => if i ∈ limitedDomain r k h then Real.exp (h i / s) else 0

/-- **The LimitedDomain mechanism with Gumbel noise of scale `s`** (the output law in closed form). The mechanism adds independent
Gumbel noise of scale `s` to the counts of the first `k` tokens and to the null score, and releases the name of the largest noisy
score. By the Gumbel-max identity (`integral_gumbel_win`), an output with the score `x` has a probability in proportion to
`exp (x / s)`. -/
noncomputable def ldLaw (r : ι → ℕ) (k : ℕ) (s off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) (o : Option ι) : ℝ :=
  ldWeight r k s off d δ h o / ∑ o', ldWeight r k s off d δ h o'

/-- The number `d_* = min (2, k, V - k)` in the null threshold. -/
def ldStar (V k : ℕ) : ℕ := min 2 (min k (V - k))

/-- One vote moves from the token `y` to a different token `x`. -/
def VoteMoved (h h' : ι → ℕ) : Prop :=
  ∃ x y, x ≠ y ∧ h' x = h x + 1 ∧ h y = h' y + 1 ∧ ∀ j, j ≠ x → j ≠ y → h' j = h j

/-- `(ε, δ)` differential privacy of a law on `Option ι`, for vote histograms with the total `m` when one vote moves. -/
def VoteMoveDP (M : (ι → ℕ) → Option ι → ℝ) (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ h h' : ι → ℕ, ∑ i, h i = m → ∑ i, h' i = m → VoteMoved h h' →
    ∀ S : Finset (Option ι), ∑ o ∈ S, M h o ≤ Real.exp ε * ∑ o ∈ S, M h' o + δ

/-- The histogram of a list of votes. -/
def voteHist {m : ℕ} (v : Fin m → ι) (i : ι) : ℕ := (univ.filter fun t => v t = i).card

omit [Fintype ι] [DecidableEq ι] in
theorem VoteMoved.symm {h h' : ι → ℕ} (H : VoteMoved h h') : VoteMoved h' h := by
  obtain ⟨x, y, hxy, h1, h2, h3⟩ := H
  exact ⟨y, x, hxy.symm, h2, h1, fun j hy hx => (h3 j hx hy).symm⟩

theorem sum_voteHist {m : ℕ} (v : Fin m → ι) : ∑ i, voteHist v i = m := by
  have := card_eq_sum_card_fiberwise (f := v) (s := univ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
  simpa [voteHist] using this.symm

omit [Fintype ι] in
/-- If one voter changes the vote, the histogram does not change or one vote moves. -/
theorem voteHist_moved {m : ℕ} {v v' : Fin m → ι} (t : Fin m) (hv : ∀ j, j ≠ t → v' j = v j) :
    voteHist v' = voteHist v ∨ VoteMoved (voteHist v) (voteHist v') := by
  -- the count is the vote of `t` plus the votes of the others
  have key : ∀ (w : Fin m → ι) (i : ι), voteHist w i =
      (if w t = i then 1 else 0) + ((univ.erase t).filter fun j => w j = i).card := by
    intro w i
    rw [voteHist, ← insert_erase (mem_univ t), filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]; simp [add_comm]
    · simp
  have hsame : ∀ i, ((univ.erase t).filter fun j => v' j = i) = ((univ.erase t).filter fun j => v j = i) := by
    intro i
    refine filter_congr fun j hj => ?_
    rw [hv j (ne_of_mem_erase hj)]
  by_cases h : v' t = v t
  · left; funext i; rw [key, key, hsame, h]
  · right
    refine ⟨v' t, v t, h, ?_, ?_, fun j h1 h2 => ?_⟩
    · rw [key, key, hsame]; simp [Ne.symm h, add_comm]
    · rw [key, key v', hsame]; simp [h, add_comm]
    · rw [key, key v, hsame]; simp [h1.symm, h2.symm]

/-! ### The limited domain -/

omit [Fintype ι] [DecidableEq ι] in
private theorem Ahead.trans {r h : ι → ℕ} {a b c : ι} (h1 : Ahead r h a b) (h2 : Ahead r h b c) : Ahead r h a c := by
  unfold Ahead at *; omega

omit [Fintype ι] [DecidableEq ι] in
private theorem ahead_irrefl (r h : ι → ℕ) (a : ι) : ¬ Ahead r h a a := by unfold Ahead; omega

omit [Fintype ι] [DecidableEq ι] in
private theorem ahead_total {r : ι → ℕ} (hr : Function.Injective r) (h : ι → ℕ) {a b : ι} (hab : a ≠ b) :
    Ahead r h a b ∨ Ahead r h b a := by
  have := hr.ne hab
  unfold Ahead; omega

omit [DecidableEq ι] in
private theorem ldRank_lt {r h : ι → ℕ} {a b : ι} (hab : Ahead r h a b) : ldRank r h a < ldRank r h b := by
  refine card_lt_card ((ssubset_iff_of_subset fun j hj => ?_).2 ⟨a, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.trans hab
  · simpa using hab
  · simpa using ahead_irrefl r h a

omit [DecidableEq ι] in
private theorem ldRank_lt_card (r h : ι → ℕ) (a : ι) : ldRank r h a < Fintype.card ι := by
  refine card_lt_card ((ssubset_iff_of_subset (subset_univ _)).2 ⟨a, mem_univ _, ?_⟩)
  simpa using ahead_irrefl r h a

/-- The limited domain has exactly `k` tokens. -/
theorem card_limitedDomain {r : ι → ℕ} (hr : Function.Injective r) {k : ℕ} (hk : k ≤ Fintype.card ι) (h : ι → ℕ) :
    (limitedDomain r k h).card = k := by
  have hinj : Function.Injective (ldRank r h) := by
    intro a b hab
    by_contra hne
    rcases ahead_total hr h hne with h1 | h1 <;> have := ldRank_lt h1 <;> omega
  have himg : univ.image (ldRank r h) = range (Fintype.card ι) := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (ldRank_lt_card r h a)
    · rw [card_image_of_injective _ hinj, card_range, card_univ]
  have h2 : (limitedDomain r k h).image (ldRank r h) = range k := by
    ext x
    simp only [limitedDomain, mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      have : x ∈ univ.image (ldRank r h) := by rw [himg]; exact mem_range.2 (by omega)
      obtain ⟨a, -, rfl⟩ := mem_image.1 this
      exact ⟨a, hx, rfl⟩
  rw [← card_image_of_injective _ hinj, h2, card_range]

omit [DecidableEq ι] in
private theorem ahead_of_mem {r : ι → ℕ} (hr : Function.Injective r) {k : ℕ} {h : ι → ℕ} {i j : ι}
    (hi : i ∈ limitedDomain r k h) (hj : j ∉ limitedDomain r k h) : Ahead r h i j := by
  have hne : i ≠ j := fun e => hj (e ▸ hi)
  refine (ahead_total hr h hne).resolve_right fun h1 => hj ?_
  simp only [limitedDomain, mem_filter, mem_univ, true_and] at hi ⊢
  exact (ldRank_lt h1).trans hi

omit [Fintype ι] [DecidableEq ι] in
private theorem Ahead.le {r h : ι → ℕ} {i j : ι} (H : Ahead r h i j) : h j ≤ h i := by unfold Ahead at H; omega

/-- If the total count is at most `k`, each token outside the limited domain has the count `0`. -/
theorem eq_zero_of_notMem_limitedDomain {r : ι → ℕ} {k : ℕ} {h : ι → ℕ} (hs : ∑ i, h i ≤ k) {i : ι}
    (hi : i ∉ limitedDomain r k h) : h i = 0 := by
  by_contra h0
  simp only [limitedDomain, mem_filter, mem_univ, true_and, not_lt] at hi
  have hni : i ∉ univ.filter fun j => Ahead r h j i := by simpa using ahead_irrefl r h i
  have h1 : (insert i (univ.filter fun j => Ahead r h j i)).card • 1 ≤ ∑ j ∈ insert i (univ.filter fun j => Ahead r h j i), h j := by
    refine card_nsmul_le_sum _ _ _ fun j hj => ?_
    rcases mem_insert.1 hj with rfl | hj
    · omega
    · have := (mem_filter.1 hj).2.le; omega
  have h2 := sum_le_sum_of_subset (f := h) (subset_univ (insert i (univ.filter fun j => Ahead r h j i)))
  rw [card_insert_of_notMem hni, smul_eq_mul, mul_one] at h1
  unfold ldRank at hi
  omega

theorem nextCount_eq_zero {r : ι → ℕ} {k : ℕ} {h : ι → ℕ} (hs : ∑ i, h i ≤ k) : nextCount r k h = 0 := by
  refine Nat.le_zero.1 (Finset.sup_le fun i hi => ?_)
  exact (eq_zero_of_notMem_limitedDomain hs (mem_sdiff.1 hi).2).le

private theorem le_nextCount {r : ι → ℕ} {k : ℕ} {h : ι → ℕ} {i : ι} (hi : i ∉ limitedDomain r k h) :
    h i ≤ nextCount r k h := le_sup (f := h) (mem_sdiff.2 ⟨mem_univ _, hi⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem VoteMoved.le {h h' : ι → ℕ} (H : VoteMoved h h') (i : ι) : h i ≤ h' i + 1 := by
  classical
  obtain ⟨x, y, -, h1, h2, h3⟩ := H
  by_cases hx : i = x
  · subst hx; omega
  by_cases hy : i = y
  · subst hy; omega
  rw [h3 i hx hy]; omega

/-- **When one vote moves, at most one token leaves the limited domain.** -/
theorem card_limitedDomain_sdiff_le_one {r : ι → ℕ} (hr : Function.Injective r) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {h h' : ι → ℕ} (H : VoteMoved h h') : (limitedDomain r k h \ limitedDomain r k h').card ≤ 1 := by
  have hc : (limitedDomain r k h \ limitedDomain r k h').card = (limitedDomain r k h' \ limitedDomain r k h).card := by
    have h1 := card_sdiff_add_card_inter (limitedDomain r k h) (limitedDomain r k h')
    have h2 := card_sdiff_add_card_inter (limitedDomain r k h') (limitedDomain r k h)
    rw [inter_comm] at h2
    rw [card_limitedDomain hr hk] at h1 h2
    omega
  obtain ⟨x, y, hxy, h1, h2, h3⟩ := H
  -- if `i` is replaced by `j`, then `i` lost the vote or `j` got the vote
  have key : ∀ i ∈ limitedDomain r k h \ limitedDomain r k h', ∀ j ∈ limitedDomain r k h' \ limitedDomain r k h,
      i = y ∨ j = x := by
    intro i hi j hj
    rw [mem_sdiff] at hi hj
    have a1 := ahead_of_mem hr hi.1 hj.2
    have a2 := ahead_of_mem hr hj.1 hi.2
    by_contra hcon
    rw [not_or] at hcon
    have e1 : h i ≤ h' i := by
      by_cases e : i = x
      · subst e; omega
      · rw [h3 i e hcon.1]
    have e2 : h' j ≤ h j := by
      by_cases e : j = y
      · subst e; omega
      · rw [h3 j hcon.2 e]
    unfold Ahead at a1 a2
    omega
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨i, hi, hiy⟩ := exists_mem_ne hgt y
  rw [hc] at hgt
  obtain ⟨j, hj, hjx⟩ := exists_mem_ne hgt x
  exact (key i hi j hj).elim hiy hjx

/-- The sum of the weights of the limited domain changes by a factor of at most `exp η`. -/
private theorem sum_exp_limitedDomain_le {r : ι → ℕ} (hr : Function.Injective r) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {h h' : ι → ℕ} (hle : ∀ i, h i ≤ h' i + 1) {η : ℝ} (hη : 0 ≤ η) :
    ∑ i ∈ limitedDomain r k h, Real.exp (h i * η) ≤ Real.exp η * ∑ i ∈ limitedDomain r k h', Real.exp (h' i * η) := by
  set D := limitedDomain r k h with hD
  set D' := limitedDomain r k h' with hD'
  have hc : (D \ D').card = (D' \ D).card := by
    have h1 := card_sdiff_add_card_inter D D'
    have h2 := card_sdiff_add_card_inter D' D
    have h3 : D.card = k := card_limitedDomain hr hk h
    have h4 : D'.card = k := card_limitedDomain hr hk h'
    rw [inter_comm] at h2
    omega
  have hstep : ∀ i j : ι, h i ≤ h' j + 1 → Real.exp (h i * η) ≤ Real.exp η * Real.exp (h' j * η) := by
    intro i j hij
    rw [← Real.exp_add, Real.exp_le_exp]
    have : (h i : ℝ) ≤ h' j + 1 := by exact_mod_cast hij
    nlinarith
  let e := equivOfCardEq hc
  have h1 : ∑ i ∈ D \ D', Real.exp (h i * η) ≤ Real.exp η * ∑ j ∈ D' \ D, Real.exp (h' j * η) := by
    rw [mul_sum, ← sum_coe_sort (D \ D'), ← sum_coe_sort (D' \ D), ← e.sum_comp]
    refine sum_le_sum fun i _ => hstep _ _ ?_
    have hi := mem_sdiff.1 i.2
    have hj := mem_sdiff.1 (e i).2
    exact (hle i).trans (Nat.add_le_add_right (ahead_of_mem hr hj.1 hi.2).le 1)
  have h2 : ∑ i ∈ D ∩ D', Real.exp (h i * η) ≤ Real.exp η * ∑ i ∈ D' ∩ D, Real.exp (h' i * η) := by
    rw [mul_sum, inter_comm]
    exact sum_le_sum fun i _ => hstep i i (hle i)
  rw [← sum_inter_add_sum_sdiff D D', ← sum_inter_add_sum_sdiff D' D, mul_add]
  exact add_le_add h2 h1

/-! ### The law -/

theorem ldWeight_nonneg (r : ι → ℕ) (k : ℕ) (s off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) (o : Option ι) :
    0 ≤ ldWeight r k s off d δ h o := by
  cases o with
  | none => exact (Real.exp_pos _).le
  | some i => simp only [ldWeight]; split_ifs <;> positivity

/-- The normalizer: the null weight plus the weights of the limited domain. -/
theorem sum_ldWeight (r : ι → ℕ) (k : ℕ) (s off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) :
    ∑ o, ldWeight r k s off d δ h o =
      Real.exp (nullScore r k s off d δ h / s) + ∑ i ∈ limitedDomain r k h, Real.exp (h i / s) := by
  rw [Fintype.sum_option]
  simp only [ldWeight, sum_ite_mem, univ_inter]

theorem sum_ldWeight_pos (r : ι → ℕ) (k : ℕ) (s off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) :
    0 < ∑ o, ldWeight r k s off d δ h o := by rw [sum_ldWeight]; positivity

theorem ldLaw_nonneg (r : ι → ℕ) (k : ℕ) (s off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) (o : Option ι) :
    0 ≤ ldLaw r k s off d δ h o := div_nonneg (ldWeight_nonneg ..) (sum_ldWeight_pos ..).le

theorem sum_ldLaw (r : ι → ℕ) (k : ℕ) (s off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) :
    ∑ o, ldLaw r k s off d δ h o = 1 := by
  simp only [ldLaw]
  rw [← sum_div, div_self (sum_ldWeight_pos ..).ne']

/-! ### The repair with the noise scale `2 / ε` -/

/-- The common part of the two repaired guarantees. The hypothesis `hun` says that the null score is large enough for each token
that leaves the limited domain. -/
private theorem ld_event_le {r : ι → ℕ} (hr : Function.Injective r) {k : ℕ} (hk : k ≤ Fintype.card ι) {u off δ : ℝ} (hu : 0 < u)
    (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d) {h h' : ι → ℕ} (H : VoteMoved h h')
    (hnext : nextCount r k h' ≤ nextCount r k h + 1)
    (hun : ∀ i ∈ limitedDomain r k h \ limitedDomain r k h', (h i : ℝ) ≤ nextCount r k h + off) (hnext' : nextCount r k h ≤ nextCount r k h' + 1)
    (S : Finset (Option ι)) :
    ∑ o ∈ S, ldLaw r k (2 / u) off d δ h o ≤ Real.exp u * ∑ o ∈ S, ldLaw r k (2 / u) off d δ h' o + δ := by
  obtain ⟨η, hη⟩ : ∃ η, η = u / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hdiv : ∀ x : ℝ, x / (2 / u) = x * η := fun x => by rw [hη]; field_simp
  have hu2 : Real.exp u = Real.exp η * Real.exp η := by rw [← Real.exp_add, hη]; congr 1; ring
  set Z := ∑ o, ldWeight r k (2 / u) off d δ h o with hZ
  set Z' := ∑ o, ldWeight r k (2 / u) off d δ h' o with hZ'
  have hZ0 : 0 < Z := sum_ldWeight_pos ..
  have hZ0' : 0 < Z' := sum_ldWeight_pos ..
  have hE := Real.exp_pos η
  have hnull : ∀ g g' : ι → ℕ, nextCount r k g ≤ nextCount r k g' + 1 →
      Real.exp (nullScore r k (2 / u) off d δ g / (2 / u)) ≤
        Real.exp η * Real.exp (nullScore r k (2 / u) off d δ g' / (2 / u)) := by
    intro g g' hg
    rw [hdiv, hdiv, ← Real.exp_add, Real.exp_le_exp]
    have : (nextCount r k g : ℝ) ≤ nextCount r k g' + 1 := by exact_mod_cast hg
    unfold nullScore
    nlinarith
  -- the normalizers
  have hZZ : Z' ≤ Real.exp η * Z := by
    rw [hZ, hZ', sum_ldWeight, sum_ldWeight, mul_add]
    refine add_le_add (hnull h' h hnext) ?_
    simp only [hdiv]
    exact sum_exp_limitedDomain_le hr hk H.symm.le hη0.le
  -- one common output
  have hcommon : ∀ w w' : ℝ, 0 ≤ w' → w ≤ Real.exp η * w' → w / Z ≤ Real.exp u * (w' / Z') := by
    intro w w' hw' hw
    rw [← mul_div_assoc, div_le_div_iff₀ hZ0 hZ0', hu2]
    calc w * Z' ≤ (Real.exp η * w') * (Real.exp η * Z) := mul_le_mul hw hZZ hZ0'.le (by positivity)
      _ = _ := by ring
  -- one token that leaves the limited domain
  have hloss : ∀ i ∈ limitedDomain r k h \ limitedDomain r k h', Real.exp (h i * η) / Z ≤ δ := by
    intro i hi
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : Real.exp (h i * η) * (d / δ) ≤ Real.exp (nullScore r k (2 / u) off d δ h / (2 / u)) := by
      rw [hdiv, nullScore, add_mul, Real.exp_add]
      have e : 2 / u * Real.log (d / δ) * η = Real.log (d / δ) := by rw [hη]; field_simp
      rw [e, Real.exp_log (by positivity)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (hun i hi) hη0.le
    have h2 : Real.exp (nullScore r k (2 / u) off d δ h / (2 / u)) ≤ Z := by
      rw [hZ, sum_ldWeight]
      have : 0 ≤ ∑ i ∈ limitedDomain r k h, Real.exp (h i / (2 / u)) := sum_nonneg fun _ _ => (Real.exp_pos _).le
      linarith
    rw [div_le_iff₀ hZ0]
    have h3 : Real.exp (h i * η) / δ ≤ Z := by
      refine le_trans ?_ (h1.trans h2)
      rw [← mul_div_assoc]
      gcongr
      exact le_mul_of_one_le_right (Real.exp_pos _).le hd1
    rw [div_le_iff₀ hδ] at h3
    linarith
  -- the pointwise bound with the lost mass
  let L : Option ι → ℝ := fun o => o.elim 0 fun i => if i ∈ limitedDomain r k h \ limitedDomain r k h' then δ else 0
  have hL0 : ∀ o, 0 ≤ L o := by
    rintro (_ | i)
    · exact le_rfl
    · change 0 ≤ if _ then δ else 0
      split_ifs <;> linarith
  have hpt : ∀ o, ldLaw r k (2 / u) off d δ h o ≤ Real.exp u * ldLaw r k (2 / u) off d δ h' o + L o := by
    rintro (_ | i)
    · change _ ≤ _ + (0 : ℝ)
      rw [add_zero]
      exact hcommon _ _ (Real.exp_pos _).le (hnull h h' hnext')
    · change _ ≤ _ + (if _ then δ else 0)
      by_cases hi : i ∈ limitedDomain r k h \ limitedDomain r k h'
      · rw [ite_eq_left hi]
        have h1 := hloss i hi
        have h2 := mul_nonneg (Real.exp_pos u).le (ldLaw_nonneg r k (2 / u) off d δ h' (some i))
        have h3 : ldLaw r k (2 / u) off d δ h (some i) = Real.exp (h i * η) / Z := by
          rw [ldLaw, ← hZ]
          simp only [ldWeight, ite_eq_left (mem_sdiff.1 hi).1, hdiv]
        linarith
      · rw [ite_eq_right hi, add_zero]
        refine hcommon _ _ (ldWeight_nonneg ..) ?_
        simp only [ldWeight, hdiv]
        by_cases h1 : i ∈ limitedDomain r k h
        · have h2 : i ∈ limitedDomain r k h' := by
            by_contra h2; exact hi (mem_sdiff.2 ⟨h1, h2⟩)
          rw [ite_eq_left h1, ite_eq_left h2, ← Real.exp_add, Real.exp_le_exp]
          have : (h i : ℝ) ≤ h' i + 1 := by exact_mod_cast H.le i
          nlinarith
        · rw [ite_eq_right h1]
          split_ifs <;> positivity
  have hLsum : ∑ o ∈ S, L o ≤ δ := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun o _ _ => hL0 o).trans ?_
    rw [Fintype.sum_option]
    change (0 : ℝ) + ∑ i, (if i ∈ limitedDomain r k h \ limitedDomain r k h' then δ else 0) ≤ δ
    rw [zero_add, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have : ((limitedDomain r k h \ limitedDomain r k h').card : ℝ) ≤ 1 := by
      exact_mod_cast card_limitedDomain_sdiff_le_one hr hk H
    nlinarith
  calc _ ≤ ∑ o ∈ S, (Real.exp u * ldLaw r k (2 / u) off d δ h' o + L o) := sum_le_sum fun o _ => hpt o
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; linarith

/-- **The repaired guarantee for a limited domain of size `k ≥ m`, for each number `d ≥ 1` in the null threshold.** The noise scale
is `2 / ε`, and the null score is `1 + (2 / ε) log (d / δ)` (the count at position `k + 1` is `0`). Because at most one token leaves
the limited domain, `d = 1` is sufficient. -/
theorem ld_repair_of_one_le {r : ι → ℕ} (hr : Function.Injective r) {m k : ℕ} (hmk : m ≤ k) (hk : k ≤ Fintype.card ι)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d) :
    VoteMoveDP (ldLaw r k (2 / ε) 1 d δ) m ε δ := by
  intro h h' hs hs' H S
  have n0 : nextCount r k h = 0 := nextCount_eq_zero (by omega)
  have n0' : nextCount r k h' = 0 := nextCount_eq_zero (by omega)
  refine ld_event_le hr hk hε hδ hd H (by omega) (fun i hi => ?_) (by omega) S
  have h1 := H.le i
  rw [eq_zero_of_notMem_limitedDomain (by omega) (mem_sdiff.1 hi).2] at h1
  rw [n0]
  exact_mod_cast h1

/-- The null score of the repaired mechanism with `k = m`. -/
theorem nullScore_repair (r : ι → ℕ) {m : ℕ} {h : ι → ℕ} (hs : ∑ i, h i = m) (ε δ : ℝ) (d : ℕ) :
    nullScore r m (2 / ε) 1 d δ h = 1 + 2 / ε * Real.log (d / δ) := by
  rw [nullScore, nextCount_eq_zero hs.le]; simp

/-- **The repair for the experimental domain size `k̄ = m`** (report, Section 3.10). For `1 ≤ m < V`, noise scale `2 / ε` and the
null score `1 + (2 / ε) log (d_* / δ)` with `d_* = min (2, m, V - m)`, the mechanism is `(ε, δ)`-DP when one vote moves. -/
theorem ld_repair_private {r : ι → ℕ} (hr : Function.Injective r) {m : ℕ} (hm : 1 ≤ m) (hmV : m < Fintype.card ι)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    VoteMoveDP (ldLaw r m (2 / ε) 1 (ldStar (Fintype.card ι) m) δ) m ε δ :=
  ld_repair_of_one_le hr le_rfl hmV.le hε hδ (by unfold ldStar; omega)

/-- **A repair for each limited domain size `k` and each number of votes `m`** (report, end of Section 3.11): noise scale `2 / ε`
and the null score `h_(k+1) + 2 + (2 / ε) log (d / δ)` with `d ≥ 1`. The offset is `2`, not `1`. -/
theorem ld_repair_general {r : ι → ℕ} (hr : Function.Injective r) (m : ℕ) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d) :
    VoteMoveDP (ldLaw r k (2 / ε) 2 d δ) m ε δ := by
  intro h h' _ _ H S
  have hnext : ∀ g g' : ι → ℕ, (∀ i, g i ≤ g' i + 1) → nextCount r k g ≤ nextCount r k g' + 1 := by
    intro g g' hg
    refine Finset.sup_le fun j hj => ?_
    rw [mem_sdiff] at hj
    by_cases hj' : j ∈ limitedDomain r k g'
    · -- another token left the limited domain, because the two domains have the same size
      have hc : (limitedDomain r k g \ limitedDomain r k g').Nonempty := by
        rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
        intro hsub
        have := eq_of_subset_of_card_le hsub (by rw [card_limitedDomain hr hk, card_limitedDomain hr hk])
        exact hj.2 (this ▸ hj')
      obtain ⟨i, hi⟩ := hc
      rw [mem_sdiff] at hi
      have h1 := (ahead_of_mem hr hi.1 hj.2).le
      have h2 := hg i
      have h3 := le_nextCount hi.2
      omega
    · have h2 := hg j
      have h3 := le_nextCount hj'
      omega
  refine ld_event_le hr hk hε hδ hd H (hnext _ _ H.symm.le) (fun i hi => ?_) (hnext _ _ H.le) S
  have h1 := H.le i
  have h2 := le_nextCount (mem_sdiff.1 hi).2
  have h3 := hnext _ _ H.symm.le
  have : h i ≤ nextCount r k h + 2 := by omega
  exact_mod_cast this

omit [DecidableEq ι] in
/-- **Random order of the tokens with equal counts.** A mixture over public priority orders `r ω`, with weights `w ω ≥ 0` of sum
`1` that do not depend on the votes, has the same guarantee. -/
theorem VoteMoveDP.mixture {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    {M : Ω → (ι → ℕ) → Option ι → ℝ} {m : ℕ} {ε δ : ℝ} (hM : ∀ ω, VoteMoveDP (M ω) m ε δ) :
    VoteMoveDP (fun h o => ∑ ω, w ω * M ω h o) m ε δ := by
  intro h h' hs hs' H S
  have e : ∀ g : ι → ℕ, ∑ o ∈ S, ∑ ω, w ω * M ω g o = ∑ ω, w ω * ∑ o ∈ S, M ω g o := by
    intro g; rw [sum_comm]; simp_rw [mul_sum]
  rw [e, e, mul_sum]
  calc _ ≤ ∑ ω, (Real.exp ε * (w ω * ∑ o ∈ S, M ω h' o) + w ω * δ) := by
        refine sum_le_sum fun ω _ => ?_
        have := mul_le_mul_of_nonneg_left (hM ω h h' hs hs' H S) (hw ω)
        linarith
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hw1, one_mul]

/-! ### The counterexample at the noise scale `1 / ε` -/

/-- A histogram with the count `a` for the token `x`, the count `b` for the token `y` and `0` for the others. -/
def twoCounts (x y : ι) (a b : ℕ) (i : ι) : ℕ := if i = x then a else if i = y then b else 0

private theorem sum_twoCounts {x y : ι} (hxy : x ≠ y) (a b : ℕ) : ∑ i, twoCounts x y a b i = a + b := by
  have : ∀ i, twoCounts x y a b i = (if i = x then a else 0) + (if i = y then b else 0) := by
    intro i
    unfold twoCounts
    by_cases h1 : i = x
    · subst h1; simp [hxy]
    · simp [h1]
  simp [this, sum_add_distrib]

omit [Fintype ι] in
private theorem twoCounts_moved {x y : ι} (hxy : x ≠ y) (a b : ℕ) :
    VoteMoved (twoCounts x y a (b + 1)) (twoCounts x y (a + 1) b) :=
  ⟨x, y, hxy, by simp [twoCounts], by simp [twoCounts, hxy.symm], fun j h1 h2 => by simp [twoCounts, h1, h2]⟩

/-- The normalizer for two positive counts when the limited domain has room for all votes: `k - 2` other tokens have the count `0`
and the weight `1` each. -/
private theorem sum_ldWeight_twoCounts {r : ι → ℕ} (hr : Function.Injective r) {k : ℕ} (hk : k ≤ Fintype.card ι) {x y : ι}
    (hxy : x ≠ y) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ k) (s off : ℝ) (d : ℕ) (δ : ℝ) :
    ∑ o, ldWeight r k s off d δ (twoCounts x y a b) o =
      Real.exp ((off + s * Real.log (d / δ)) / s) + (Real.exp (a / s) + Real.exp (b / s) + ((k : ℝ) - 2)) := by
  have hs := (sum_twoCounts hxy a b).trans_le hab
  have hx : x ∈ limitedDomain r k (twoCounts x y a b) := by
    by_contra h; have := eq_zero_of_notMem_limitedDomain hs h; simp [twoCounts] at this; omega
  have hy : y ∈ (limitedDomain r k (twoCounts x y a b)).erase x := by
    refine mem_erase.2 ⟨hxy.symm, ?_⟩
    by_contra h; have := eq_zero_of_notMem_limitedDomain hs h; simp [twoCounts, hxy.symm] at this; omega
  rw [sum_ldWeight, nullScore, nextCount_eq_zero hs, ← add_sum_erase _ _ hx, ← add_sum_erase _ _ hy]
  have h1 : ∑ i ∈ ((limitedDomain r k (twoCounts x y a b)).erase x).erase y, Real.exp ((twoCounts x y a b i : ℝ) / s) =
      (k : ℝ) - 2 := by
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun i hi => ?_, sum_const, card_erase_of_mem hy, card_erase_of_mem hx,
      card_limitedDomain hr hk, nsmul_eq_mul, mul_one, Nat.sub_sub, Nat.cast_sub (by omega)]
    · norm_num
    · have h1 := ne_of_mem_erase hi
      have h2 := ne_of_mem_erase (mem_of_mem_erase hi)
      simp [twoCounts, h1, h2]
  rw [h1]
  simp [twoCounts, hxy.symm, add_assoc]

/-- The closed form of the probability of the second token `y` in the report's example: noise scale `1 / u`, `k = 50`,
`d = 2`, `δ = 10⁻⁵`, total count `50`. The null weight is `200000 e^u`, and the `48` other tokens have the total weight `48`. -/
theorem ldLaw_second_token {r : ι → ℕ} (hr : Function.Injective r) (hV : 50 ≤ Fintype.card ι) {x y : ι} (hxy : x ≠ y)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 50) {u : ℝ} (hu : 0 < u) :
    ldLaw r 50 (1 / u) 1 2 (1 / 100000) (twoCounts x y a b) (some y) =
      Real.exp (b * u) / (Real.exp (a * u) + Real.exp (b * u) + 48 + 200000 * Real.exp u) := by
  have hy : y ∈ limitedDomain r 50 (twoCounts x y a b) := by
    by_contra h
    have := eq_zero_of_notMem_limitedDomain ((sum_twoCounts hxy a b).trans_le hab.le) h
    simp [twoCounts, hxy.symm] at this; omega
  have e : (1 + 1 / u * Real.log ((2 : ℕ) / (1 / 100000))) / (1 / u) = u + Real.log 200000 := by
    have : ((2 : ℕ) : ℝ) / (1 / 100000) = 200000 := by norm_num
    rw [this]; field_simp
  rw [ldLaw, sum_ldWeight_twoCounts hr hV hxy ha hb hab.le, e, Real.exp_add, Real.exp_log (by norm_num)]
  simp only [ldWeight, ite_eq_left hy, twoCounts, hxy.symm, ite_false, ite_true, div_div_eq_mul_div, div_one]
  congr 1
  push_cast
  ring

/-- The numerical core: for `u ≥ 1` the two probabilities are close to `1 / 2` and at most `1 / (e^(2 u) + 1)`. -/
private theorem example_bounds {u : ℝ} (hu : 1 ≤ u) :
    1 / 2 - 1 / 100000 ≤ Real.exp ((25 : ℕ) * u) /
        (Real.exp ((25 : ℕ) * u) + Real.exp ((25 : ℕ) * u) + 48 + 200000 * Real.exp u) ∧
      Real.exp ((24 : ℕ) * u) / (Real.exp ((26 : ℕ) * u) + Real.exp ((24 : ℕ) * u) + 48 + 200000 * Real.exp u) ≤
        1 / (Real.exp u ^ 2 + 1) := by
  have hE1 : (2.7 : ℝ) ≤ Real.exp u :=
    (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.2 hu)
  simp only [Real.exp_nat_mul]
  set E := Real.exp u
  have hE0 : 0 < E := by linarith
  have hE24 : (2.7 : ℝ) ^ 24 ≤ E ^ 24 := pow_le_pow_left₀ (by norm_num) hE1 24
  have h24 : (20000000000 : ℝ) ≤ E ^ 24 := le_trans (by norm_num) hE24
  constructor
  · have h25 : 20000000000 * E ≤ E ^ 25 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h24 hE0.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : E ^ 26 = E ^ 24 * E ^ 2 := by ring
    rw [this]
    nlinarith

/-- **The counterexample at the noise scale `1 / ε`, for each `ε = u ≥ 1`** (report, Section 3.5). There are `V ≥ 50` tokens, `50`
votes, `k = 50`, and the null threshold has `d = 2` and `δ = 10⁻⁵`. One vote moves from `(25, 25)` to `(26, 24)`. The event is the
release of the second token. The left side is more than `(e^u - 1)² / (2 (1 + e^(2 u))) - 10⁻⁵`. -/
theorem ld_scale_one_event {r : ι → ℕ} (hr : Function.Injective r) (hV : 50 ≤ Fintype.card ι) {x y : ι} (hxy : x ≠ y) {u : ℝ}
    (hu : 1 ≤ u) :
    (Real.exp u - 1) ^ 2 / (2 * (1 + Real.exp u ^ 2)) - 1 / 100000 ≤
      ldLaw r 50 (1 / u) 1 2 (1 / 100000) (twoCounts x y 25 25) (some y) -
        Real.exp u * ldLaw r 50 (1 / u) 1 2 (1 / 100000) (twoCounts x y 26 24) (some y) := by
  rw [ldLaw_second_token hr hV hxy (by norm_num) (by norm_num) rfl (by linarith),
    ldLaw_second_token hr hV hxy (by norm_num) (by norm_num) rfl (by linarith)]
  obtain ⟨h1, h2⟩ := example_bounds hu
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
  have h4 : (Real.exp u - 1) ^ 2 / (2 * (1 + Real.exp u ^ 2)) = 1 / 2 - Real.exp u * (1 / (Real.exp u ^ 2 + 1)) := by
    field_simp; ring
  rw [h4]
  linarith

/-- From one event to the failure of the inequality for all `δ'` below the value of the event. -/
private theorem not_dp_of_event {r : ι → ℕ} (hr : Function.Injective r) (hV : 50 ≤ Fintype.card ι) {u c : ℝ} (hu : 1 ≤ u)
    (hc : c ≤ (Real.exp u - 1) ^ 2 / (2 * (1 + Real.exp u ^ 2)) - 1 / 100000) {δ' : ℝ} (hδ' : δ' < c) :
    ¬ VoteMoveDP (ldLaw r 50 (1 / u) 1 2 (1 / 100000)) 50 u δ' := by
  intro H
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have h1 := H _ _ (sum_twoCounts hxy 25 25) (sum_twoCounts hxy 26 24) (twoCounts_moved hxy 25 24) {some y}
  rw [sum_singleton, sum_singleton] at h1
  have h2 := ld_scale_one_event hr hV hxy hu
  linarith

private theorem gap_le {E c : ℝ} (h : (c + 1 / 100000) * (2 * (1 + E ^ 2)) ≤ (E - 1) ^ 2) :
    c ≤ (E - 1) ^ 2 / (2 * (1 + E ^ 2)) - 1 / 100000 := by
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; exact h

/-- **`ε = 2`, `δ = 10⁻⁵`: the mechanism with the noise scale `1 / ε` of the public code is not `(2, δ')`-DP for any `δ' < 9 / 25`**
when one vote moves. Here `V ≥ 52`, so that `d_* = 2` is the number in the null threshold. -/
theorem ld_scale_one_not_private {r : ι → ℕ} (hr : Function.Injective r) (hV : 52 ≤ Fintype.card ι) {δ' : ℝ} (hδ' : δ' < 9 / 25) :
    ¬ VoteMoveDP (ldLaw r 50 (1 / 2) 1 (ldStar (Fintype.card ι) 50) (1 / 100000)) 50 2 δ' := by
  have : ldStar (Fintype.card ι) 50 = 2 := by unfold ldStar; omega
  rw [this]
  refine not_dp_of_event hr (by omega) (by norm_num) (gap_le ?_) hδ'
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : (7.3 : ℝ) ≤ Real.exp 2 := by rw [h2]; nlinarith
  nlinarith

/-- The same statement for `ε = 1`: not `(1, δ')`-DP for any `δ' < 17 / 100`. -/
theorem ld_scale_one_not_private_one {r : ι → ℕ} (hr : Function.Injective r) (hV : 52 ≤ Fintype.card ι) {δ' : ℝ}
    (hδ' : δ' < 17 / 100) :
    ¬ VoteMoveDP (ldLaw r 50 (1 / 1) 1 (ldStar (Fintype.card ι) 50) (1 / 100000)) 50 1 δ' := by
  have : ldStar (Fintype.card ι) 50 = 2 := by unfold ldStar; omega
  rw [this]
  refine not_dp_of_event hr (by omega) le_rfl (gap_le ?_) hδ'
  have h1 := Real.exp_one_gt_d9
  nlinarith

/-- The same statement for `ε = 5`: not `(5, δ')`-DP for any `δ' < 49 / 100`. -/
theorem ld_scale_one_not_private_five {r : ι → ℕ} (hr : Function.Injective r) (hV : 52 ≤ Fintype.card ι) {δ' : ℝ}
    (hδ' : δ' < 49 / 100) :
    ¬ VoteMoveDP (ldLaw r 50 (1 / 5) 1 (ldStar (Fintype.card ι) 50) (1 / 100000)) 50 5 δ' := by
  have : ldStar (Fintype.card ι) 50 = 2 := by unfold ldStar; omega
  rw [this]
  refine not_dp_of_event hr (by omega) (by norm_num) (gap_le ?_) hδ'
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have h4 : (140 : ℝ) ≤ Real.exp 5 := by rw [h2]; exact le_trans (by norm_num) h3
  nlinarith

omit [Fintype ι] in
/-- The two histograms of the counterexample come from `50` voters when one voter (number `25`) changes the vote. -/
theorem exists_votes_example {x y : ι} (hxy : x ≠ y) :
    ∃ v v' : Fin 50 → ι, (∀ t, t ≠ 25 → v' t = v t) ∧
      voteHist v = twoCounts x y 25 25 ∧ voteHist v' = twoCounts x y 26 24 := by
  have key : ∀ (n a b : ℕ), (univ.filter fun t : Fin 50 => t.val < n).card = a →
      (univ.filter fun t : Fin 50 => ¬ t.val < n).card = b →
      voteHist (fun t : Fin 50 => if t.val < n then x else y) = twoCounts x y a b := by
    intro n a b ha hb
    funext i
    unfold voteHist twoCounts
    by_cases h1 : i = x
    · subst h1
      rw [ite_eq_left rfl, ← ha]
      congr 1; ext t
      by_cases ht : t.val < n <;> simp [ht, hxy.symm]
    · rw [ite_eq_right h1]
      by_cases h2 : i = y
      · subst h2
        rw [ite_eq_left rfl, ← hb]
        congr 1; ext t
        simp [hxy]
      · rw [ite_eq_right h2, card_eq_zero, filter_eq_empty_iff]
        intro t _
        by_cases ht : t.val < n <;> simp [ht, Ne.symm h1, Ne.symm h2]
  refine ⟨fun t => if t.val < 25 then x else y, fun t => if t.val < 26 then x else y, fun t ht => ?_,
    key 25 25 25 (by decide) (by decide), key 26 26 24 (by decide) (by decide)⟩
  have : t.val ≠ 25 := fun h => ht (Fin.ext h)
  have : t.val < 26 ↔ t.val < 25 := by omega
  simp only [this]

/-- **Five steps with the same votes** (report, Section 3.7, the simpler event). The voters ignore the earlier tokens. The event is
"all five released tokens are the second token", so its probability is the fifth power of the one-step probability. For the total
budget `ε = 10 = 5 · 2` the event gives more than `0.031`. The report selects the total target `δ = 10⁻⁴`; this number is not in the
statement. The theorem is about a product of five factors; the step to the probability of an answer is not in Lean. -/
theorem ld_scale_one_five_steps {r : ι → ℕ} (hr : Function.Injective r) (hV : 50 ≤ Fintype.card ι) {x y : ι} (hxy : x ≠ y) :
    Real.exp 10 * (∏ _t : Fin 5, ldLaw r 50 (1 / 2) 1 2 (1 / 100000) (twoCounts x y 26 24) (some y)) + 31 / 1000 <
      ∏ _t : Fin 5, ldLaw r 50 (1 / 2) 1 2 (1 / 100000) (twoCounts x y 25 25) (some y) := by
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [ldLaw_second_token hr hV hxy (by norm_num) (by norm_num) rfl (by norm_num),
    ldLaw_second_token hr hV hxy (by norm_num) (by norm_num) rfl (by norm_num)]
  obtain ⟨h1, h2⟩ := example_bounds (u := 2) (by norm_num)
  have h3 : (7.3 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  have h10 : Real.exp 10 = Real.exp 2 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 := pow_le_pow_left₀ (by norm_num) h1 5
  have h5 : Real.exp 2 * (Real.exp ((24 : ℕ) * 2) / (Real.exp ((26 : ℕ) * 2) + Real.exp ((24 : ℕ) * 2) + 48 +
      200000 * Real.exp 2)) ≤ 0.14 := by
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 2).le).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h6 := pow_le_pow_left₀ (by positivity) h5 5
  rw [h10, ← mul_pow]
  have h7 : (0.14 : ℝ) ^ 5 + 31 / 1000 < (1 / 2 - 1 / 100000) ^ 5 := by norm_num
  linarith

/-! ### The counterexample at the noise scale `2 / ε` with a small limited domain -/

/-- **The scale `2 / ε` alone is not sufficient if the limited domain is smaller than the number of votes** (report, Section 3.11).
Two votes, `k = 1`, null score `h_(2) + 1 + (2 / ε) log (d_* / δ)`. The vote histograms are `(2, 0)` and `(1, 1)`, and the second
token has the better public priority. The offset is `1`. The first token has the probability `e^(ε/2) / (e^(ε/2) + 1 / δ)` under the first
histogram and `0` under the second. -/
theorem ld_scale_two_small_domain {r : ι → ℕ} {x y : ι} (hxy : r y < r x) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ldLaw r 1 (2 / ε) 1 (ldStar (Fintype.card ι) 1) δ (twoCounts x y 2 0) (some x) =
        Real.exp (ε / 2) / (Real.exp (ε / 2) + 1 / δ) ∧
      ldLaw r 1 (2 / ε) 1 (ldStar (Fintype.card ι) 1) δ (twoCounts x y 1 1) (some x) = 0 := by
  have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  have hV : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨x, y, hne⟩
  have hst : ldStar (Fintype.card ι) 1 = 1 := by unfold ldStar; omega
  rw [hst]
  -- the first histogram: the limited domain is `{x}`
  have hD : limitedDomain r 1 (twoCounts x y 2 0) = {x} := by
    ext i
    simp only [limitedDomain, ldRank, mem_filter, mem_univ, true_and, mem_singleton, Nat.lt_one_iff, card_eq_zero,
      filter_eq_empty_iff, true_implies]
    constructor
    · intro h
      by_contra hi
      exact h (x := x) (Or.inl (by simp [twoCounts, hi]))
    · rintro rfl j h
      unfold Ahead twoCounts at h
      by_cases hj : j = i
      · subst hj; simp at h
      · simp [hj] at h
  have hD' : x ∉ limitedDomain r 1 (twoCounts x y 1 1) := by
    simp only [limitedDomain, ldRank, mem_filter, mem_univ, true_and, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff,
      true_implies]
    intro h
    exact h (x := y) (Or.inr (by simp [twoCounts, hxy]))
  constructor
  · have hn : nextCount r 1 (twoCounts x y 2 0) = 0 := by
      refine Nat.le_zero.1 (Finset.sup_le fun i hi => ?_)
      rw [hD, mem_sdiff, mem_singleton] at hi
      simp [twoCounts, hi.2]
    have e1 : (((0 : ℕ) : ℝ) + 1 + 2 / ε * Real.log ((1 : ℕ) / δ)) / (2 / ε) = ε / 2 + Real.log (1 / δ) := by
      push_cast; field_simp; ring
    have e2 : ((2 : ℕ) : ℝ) / (2 / ε) = ε / 2 + ε / 2 := by push_cast; field_simp; ring
    rw [ldLaw, sum_ldWeight, nullScore, hn, e1, hD, sum_singleton]
    simp only [ldWeight, hD, mem_singleton, ite_true]
    have e3 : twoCounts x y 2 0 x = 2 := by simp [twoCounts]
    rw [e3, e2, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
    have := Real.exp_pos (ε / 2)
    field_simp
    ring
  · simp [ldLaw, ldWeight, hD']

/-- So the inequality fails for each `ε > 0` and each `0 < δ < 1 - e^(-ε/2)`. -/
theorem ld_scale_two_not_private {r : ι → ℕ} (hr : Function.Injective r) (hV : 2 ≤ Fintype.card ι) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ < 1 - Real.exp (-(ε / 2))) :
    ¬ VoteMoveDP (ldLaw r 1 (2 / ε) 1 (ldStar (Fintype.card ι) 1) δ) 2 ε δ := by
  intro H
  obtain ⟨x, y, hxy⟩ : ∃ x y : ι, r y < r x := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    rcases lt_or_gt_of_ne (hr.ne hab) with h | h
    · exact ⟨b, a, h⟩
    · exact ⟨a, b, h⟩
  have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  -- one vote moves from `x` to `y`
  have hmove : VoteMoved (twoCounts x y 2 0) (twoCounts x y 1 1) :=
    ⟨y, x, hne.symm, by simp [twoCounts, hne.symm], by simp [twoCounts], fun j h1 h2 => by simp [twoCounts, h1, h2]⟩
  have h1 := H _ _ (sum_twoCounts hne 2 0) (sum_twoCounts hne 1 1) hmove {some x}
  obtain ⟨e1, e2⟩ := ld_scale_two_small_domain hxy hε hδ
  have hE := Real.exp_pos (ε / 2)
  rw [sum_singleton, sum_singleton, e1, e2, mul_zero, zero_add, div_le_iff₀ (by positivity), mul_add,
    mul_one_div_cancel hδ.ne'] at h1
  have h2 : Real.exp (-(ε / 2)) * Real.exp (ε / 2) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- The report's numbers: `ε = 2`, `δ = 10⁻⁵`. The lost mass is more than `2.7 · 10⁻⁵`. -/
theorem ld_scale_two_example {r : ι → ℕ} {x y : ι} (hxy : r y < r x) :
    27 / 1000000 < ldLaw r 1 (2 / 2) 1 (ldStar (Fintype.card ι) 1) (1 / 100000) (twoCounts x y 2 0) (some x) ∧
      ldLaw r 1 (2 / 2) 1 (ldStar (Fintype.card ι) 1) (1 / 100000) (twoCounts x y 1 1) (some x) = 0 := by
  obtain ⟨e1, e2⟩ := ld_scale_two_small_domain hxy (ε := 2) (δ := 1 / 100000) (by norm_num) (by norm_num)
  refine ⟨?_, e2⟩
  have h1 := Real.exp_one_gt_d9
  rw [e1, div_self two_ne_zero, lt_div_iff₀ (by positivity)]
  norm_num
  linarith

/-! ### The Gumbel-max identity -/

/-- The distribution function of the Gumbel law with the scale `s`. -/
noncomputable def gumbelCDF (s x : ℝ) : ℝ := Real.exp (-Real.exp (-x / s))

/-- The density of the Gumbel law with the scale `s`. -/
noncomputable def gumbelPDF (s x : ℝ) : ℝ := 1 / s * Real.exp (-x / s) * gumbelCDF s x

/-- `gumbelPDF` is the derivative of `gumbelCDF`. -/
theorem hasDerivAt_gumbelCDF {s : ℝ} (x : ℝ) : HasDerivAt (gumbelCDF s) (gumbelPDF s x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x / s) (-1 / s) x := ((hasDerivAt_id x).neg).div_const s
  refine (h1.exp.neg.exp).congr_deriv ?_
  simp only [gumbelPDF, gumbelCDF, Pi.neg_apply]
  ring

omit [Fintype ι] in
/-- **The Gumbel-max identity.** Candidate `i` has the score `a i`, and each candidate of the finite set `T` gets independent Gumbel
noise of scale `s`. Given that the noisy score of `i` is `x`, all others are smaller with the probability
`∏ j, gumbelCDF s (x - a j)`. The integral over `x` is the softmax probability. -/
theorem integral_gumbel_win {s : ℝ} (hs : 0 < s) (a : ι → ℝ) {T : Finset ι} {i : ι} (hi : i ∈ T) :
    ∫ x, gumbelPDF s (x - a i) * ∏ j ∈ T.erase i, gumbelCDF s (x - a j) =
      Real.exp (a i / s) / ∑ j ∈ T, Real.exp (a j / s) := by
  set Z := ∑ j ∈ T, Real.exp (a j / s) with hZ
  have hZ0 : 0 < Z := sum_pos (fun _ _ => Real.exp_pos _) ⟨i, hi⟩
  let G : ℝ → ℝ := fun x => Real.exp (a i / s) / Z * Real.exp (-(Z * Real.exp (-x / s)))
  let g : ℝ → ℝ := fun x => gumbelPDF s (x - a i) * ∏ j ∈ T.erase i, gumbelCDF s (x - a j)
  have hsplit : ∀ x b : ℝ, Real.exp (-(x - b) / s) = Real.exp (b / s) * Real.exp (-x / s) := by
    intro x b; rw [← Real.exp_add]; congr 1; ring
  have hg : ∀ x, g x = 1 / s * (Real.exp (a i / s) * Real.exp (-x / s)) * Real.exp (-(Z * Real.exp (-x / s))) := by
    intro x
    change gumbelPDF s (x - a i) * ∏ j ∈ T.erase i, gumbelCDF s (x - a j) = _
    rw [gumbelPDF, mul_assoc, mul_prod_erase T (fun j => gumbelCDF s (x - a j)) hi, hsplit]
    congr 1
    simp only [gumbelCDF]
    rw [← Real.exp_sum, sum_neg_distrib, hZ, sum_mul]
    simp only [hsplit]
  have hd : ∀ x, HasDerivAt G (g x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -x / s) (-1 / s) x := ((hasDerivAt_id x).neg).div_const s
    refine (((h1.exp.const_mul Z).neg.exp).const_mul (Real.exp (a i / s) / Z)).congr_deriv ?_
    rw [hg]
    simp only [Pi.neg_apply]
    field_simp
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; positivity
  have htop : Filter.Tendsto G Filter.atTop (nhds (Real.exp (a i / s) / Z)) := by
    have h1 : Filter.Tendsto (fun x : ℝ => -x / s) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atBot_div_const hs Filter.tendsto_neg_atTop_atBot
    have h2 := (((Real.tendsto_exp_atBot.comp h1).const_mul Z).neg.rexp).const_mul (Real.exp (a i / s) / Z)
    simpa [G] using h2
  have hbot : Filter.Tendsto G Filter.atBot (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => -x / s) Filter.atBot Filter.atTop :=
      Filter.Tendsto.atTop_div_const hs Filter.tendsto_neg_atBot_atTop
    have h2 := Filter.tendsto_neg_atTop_atBot.comp ((Real.tendsto_exp_atTop.comp h1).const_mul_atTop hZ0)
    have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul (Real.exp (a i / s) / Z)
    simpa [G, Function.comp_def] using h3
  have hint : MeasureTheory.Integrable g := by
    have h1 : MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) (fun x _ => hg0 x) htop
    have h2 : MeasureTheory.IntegrableOn (fun x => g (-x)) (Set.Ioi 0) := by
      refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (g := fun x => -G (-x)) (l := -0) (fun x _ => ?_)
        (fun x _ => hg0 _) (hbot.comp Filter.tendsto_neg_atTop_atBot).neg
      exact ((hd (-x)).comp x (hasDerivAt_neg x)).fun_neg.congr_deriv (by ring)
    have h3 : MeasureTheory.IntegrableOn g (Set.Iio 0) := by
      have := h2.comp_neg
      simpa using this
    have h4 : MeasureTheory.IntegrableOn g (Set.Iic 0) := by
      rwa [integrableOn_Iic_iff_integrableOn_Iio]
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h4.union h1
  have := MeasureTheory.integral_of_hasDerivAt_of_tendsto hd hint hbot htop
  rw [sub_zero] at this
  exact this

/-- The law `ldLaw` is the law of the winner: for each output `o` with a positive weight, `ldLaw` is the probability that the
noisy score of `o` is the largest one among the null output and the tokens of the limited domain. -/
theorem ldLaw_eq_integral (r : ι → ℕ) (k : ℕ) {s : ℝ} (hs : 0 < s) (off : ℝ) (d : ℕ) (δ : ℝ) (h : ι → ℕ) {o : Option ι}
    (ho : o ∈ insertNone (limitedDomain r k h)) :
    ldLaw r k s off d δ h o =
      ∫ x, gumbelPDF s (x - o.elim (nullScore r k s off d δ h) fun i => (h i : ℝ)) *
        ∏ j ∈ (insertNone (limitedDomain r k h)).erase o,
          gumbelCDF s (x - j.elim (nullScore r k s off d δ h) fun i => (h i : ℝ)) := by
  rw [integral_gumbel_win hs (fun j : Option ι => j.elim (nullScore r k s off d δ h) fun i => (h i : ℝ)) ho, ldLaw,
    sum_ldWeight, sum_insertNone]
  congr 1
  cases o with
  | none => rfl
  | some i => simp only [ldWeight, ite_eq_left (some_mem_insertNone.1 ho), Option.elim]

end DPLean
