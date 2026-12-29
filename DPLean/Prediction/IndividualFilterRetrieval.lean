import DPLean.Prediction.FusionBound
import DPLean.Selection.GaussianWinnerSup

/-!
# Individual privacy filters for retrieval

## A remark with an exact example

Not in Lean (reading of the source). For version 1 of arXiv 2511.04332, the (α, ε_max)-RDP claim
for Algorithm 1 in the sentence after Theorem 1 fails as printed for these parameters
(k = M = 1, two classes, T = 2, α = 2, ε_max = log(7/3), δ_max = 0, Gaussian noise of scale
σ = 1/(√2 · probit (3/4)) on each count, the four records below) and the reading that line 5 uses the
current active set and line 8 the updated one. Theorem 1 is not affected.

Not in Lean (scope). The failure probabilities are zero. Theorem 1 is about a filter that halts the whole computation.
Its proof uses charges determined by past outputs. Taking the supremum also over all background
data sets is valid here. Every active record then pays at every query. The parameters here are
for the mathematical example alone. The scores give the order of the cosine similarities for
the two coordinate queries and records e₁, −e₁, e₂, (e₁ + e₂)/√2. We do not formalize embeddings,
the general filter theorem, or other orders of Rényi divergence.

## Choices in the construction

| Choice | Definition |
| :--- | :--- |
| Adjacency | Substitute one of three rows. The four possible records are a, a′, b, z. |
| Observer | The transcript consists of two winning classes. The active sets are hidden. |
| Sampling | Scan all active rows. Take the nearest row and copy its label as one vote. |
| Release | Use a fresh bit with probability p of reporting the voted class. |
| Construction | Compare (a,b,z) with (a′,b,z) on two fixed public queries in order. |

## Results and proof

For `1/2 < p < 1`, put `m = flipMoment p = p²/(1-p) + (1-p)²/p`. The budget is `log m`.

* `retained_budget` bounds the cumulative charge of every retained row after any number of
  updates, for any three rows and any sequence of the two queries. `answerKernel_history`
  proves independence from the history for fixed queries. `pairTranscript_law` gives full support.
* `two_query_filter` gives moment `m² > exp (log m)` in both directions for the pair above.
  For `p = 3/4`, `three_quarters_filter` gives `49/9` against `7/3`.
  For each row we check all substitutions. A possible vote change costs `log m`.
  At query one only a pays on the left and all rows pay on the right. At query two only b
  pays on either side. The update removes b on the right (`ledger_two`). Thus both votes
  are true on the left and false on the right. The two conditional moments multiply.
* `gaussian_vote_law` gives the bit law for either vote and either output, with any measurable
  choice of a largest noisy count. The two independent Gaussian noises have scale `σ > 0`.
  By `gaussianAccuracy_bounds`, `p = Phi (1 / (√2 * σ))` lies in `(1/2, 1)`.
  By `calibratedScale_spec`, `σ = 1 / (√2 * probit (3/4))` is positive and gives `p = 3/4`.
* `single_use_filter` concerns a separate rule, not Algorithm 1. Lean has the queue, not
  a charge. Only the nearest row pays and it retires
  after voting. For any natural `T`, repeat one query on lists of `T+1` distinct rows.
  Substitute rank `T+1` for rank zero (`ranked_substitution`). Each removal takes the tail.
  The two runs use ranks `t` and `t+1` at time `t < T`, without repetition. For any Boolean
  labels alternating from rank zero through rank `T`, the moments are `m^T` both ways.
  `adaptive_vote_bound` bounds the moment for every pair of adaptive votes over `T` steps,
  including a fair bit for an absent vote. `one_vote_greatest`: `m^T` is the greatest moment over all pairs of adaptive vote rules, with
  no adjacency condition. By `single_use_filter` the lists above, which differ in one row,
  attain it.

## Prior work (not in Lean)

The mechanism of the failure is KNOWN. Individual Privacy Accounting via a Rényi Filter
(arXiv 2008.11193v4, after Theorem 4.5) explains how charges on the current data can lead to
different active sets. Ind-KNN (arXiv 2306.07381v1, Section 3, text on Algorithm 3) explains the problem
with choosing the top k. In Private-RAG (arXiv 2511.07637v1) the method MuRAG charges by a fixed relevance threshold.
arXiv 2612.17559 names the condition that is missing here: the active set must be
deletion-stable.
This exact example and its numbers were NOT FOUND in the search of 29 December 2026.
-/

open Finset

namespace DPLean.IndividualFilter

open DPFusion

noncomputable section

/-! ### One vote and the law of a transcript -/

def flipMoment (p : ℝ) : ℝ := p ^ 2 / (1 - p) + (1 - p) ^ 2 / p

def voteProb (p : ℝ) (v : Bool) : ℝ := if v then p else 1 - p

variable {p : ℝ}

private lemma flipFormula (hp : 1 / 2 < p) (hu : p < 1) :
    flipMoment p = 1 + (2 * p - 1) ^ 2 / (p * (1 - p)) := by
  have h : 0 < p := by linarith
  have h' := sub_pos.mpr hu
  unfold flipMoment
  field_simp
  ring

lemma flipMoment_gt_one (hp : 1 / 2 < p) (hu : p < 1) : 1 < flipMoment p := by
  rw [flipFormula hp hu]
  have : 0 < 2 * p - 1 := by linarith
  have : 0 < 1 - p := by linarith
  have : 0 < p := by linarith
  exact lt_add_of_pos_right _ (by positivity)

private lemma voteMoment (hp : 1 / 2 < p) (hu : p < 1) (v w : Bool) :
    renyiMoment 2 (bern (voteProb p v)) (bern (voteProb p w)) =
      if v = w then 1 else flipMoment p := by
  have h₀ : 0 < voteProb p w := by cases w <;> simp [voteProb] <;> linarith
  have h₁ : voteProb p w < 1 := by cases w <;> simp [voteProb] <;> linarith
  rw [renyiMoment_two_bern h₀ h₁, flipFormula hp hu]
  cases v <;> cases w <;> simp [voteProb] <;> ring

private lemma snoc_history {t : ℕ} (x : Fin t → Bool) (y : Bool) :
    Fin.init (Fin.snocEquiv (fun _ : Fin (t + 1) => Bool) (y, x)) = x := by
  ext i
  simp [Fin.init]

private lemma bitTranscriptLaw {K : ∀ k : ℕ, (Fin k → Bool) → Bool → ℝ}
    (h : ∀ k x, ∃ a, 0 < a ∧ a < 1 ∧ K k x = bern a) (T : ℕ) :
    IsLaw (run K T) ∧ ∀ x, 0 < run K T x := by
  induction T with
  | zero => simp [IsLaw, run]
  | succ t ih =>
    have hp : ∀ x, 0 < run K (t + 1) x := by
      intro x
      obtain ⟨a, ha, hb, hk⟩ := h t (Fin.init x)
      rw [run, hk]
      refine mul_pos (ih.2 _) ?_
      unfold bern
      split <;> linarith
    refine ⟨⟨fun x => (hp x).le, ?_⟩, hp⟩
    rw [← (Fin.snocEquiv fun _ : Fin (t + 1) => Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine Eq.trans ?_ ih.1.2
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨a, _, _, hk⟩ := h t x
    simp [run, snoc_history, hk, bern]
    ring

private lemma constant_step_moment {K L : ∀ k : ℕ, (Fin k → Bool) → Bool → ℝ} {B : ℝ}
    (T : ℕ) (h : ∀ k < T, ∀ x, renyiMoment 2 (K k x) (L k x) = B) :
    renyiMoment 2 (run K T) (run L T) = B ^ T := by
  induction T with
  | zero => simp [renyiMoment, finDiv, run]
  | succ t ih =>
    rw [pow_succ, ← ih (fun k hk => h k (by omega))]
    unfold renyiMoment finDiv
    rw [← (Fin.snocEquiv fun _ : Fin (t + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      sum_comm, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← h t (by omega) x, renyiMoment, finDiv, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hl : Fin.snocEquiv (fun _ : Fin (t + 1) => Bool) (y, x) (Fin.last t) = y := by simp
    simp only [run, snoc_history, hl, Real.rpow_two, mul_div_mul_comm, mul_pow]
    ring

/-! ### The individual filter on three rows -/

abbrev Demo := Fin 4
abbrev DemoRows := Fin 3 → Demo

def leftRows : DemoRows := ![0, 2, 3]
def rightRows : DemoRows := ![1, 2, 3]

def demoLabel : Demo → Bool := ![true, false, true, false]

def demoScore (q : Fin 2) : Demo → ℕ :=
  if q = 0 then ![3, 0, 1, 2] else ![1, 1, 3, 2]

/-- Find the least active index with a highest score. The empty set gives false. -/
def nearestVote (q : Fin 2) (D : DemoRows) (S : Finset (Fin 3)) : Bool :=
  let top := fun i => decide (i ∈ S ∧ ∀ j ∈ S, demoScore q (D j) ≤ demoScore q (D i))
  if top 0 then demoLabel (D 0) else if top 1 then demoLabel (D 1)
  else if top 2 then demoLabel (D 2) else false

/-- Line 5 takes the directional divergence from the current input to each substitution. -/
def retrievalLoss (p : ℝ) (q : Fin 2) (D : DemoRows) (S : Finset (Fin 3)) (i : Fin 3) : ℝ :=
  univ.sup' univ_nonempty fun r : Demo =>
    Real.log (renyiMoment 2 (bern (voteProb p (nearestVote q D S)))
      (bern (voteProb p (nearestVote q (Function.update D i r) S))))

private def changesVote (q : Fin 2) (D : DemoRows) (i : Fin 3) : Bool :=
  decide (∃ r : Demo, nearestVote q D univ ≠ nearestVote q (Function.update D i r) univ)

private lemma retrievalLoss_full (hp : 1 / 2 < p) (hu : p < 1) (q : Fin 2) (D : DemoRows) (i : Fin 3) :
    retrievalLoss p q D univ i = if changesVote q D i then Real.log (flipMoment p) else 0 := by
  unfold retrievalLoss
  simp only [voteMoment hp hu, changesVote, decide_eq_true_eq]
  split
  · next he =>
      refine le_antisymm ((sup'_le_iff ..).2 ?_) ((le_sup'_iff ..).2 ?_)
      · intro r _
        split
        · rw [Real.log_one]
          exact (Real.log_pos (flipMoment_gt_one hp hu)).le
        · exact le_rfl
      · obtain ⟨r, hr⟩ := he
        exact ⟨r, mem_univ _, by simp [hr]⟩
  · next hn =>
      push Not at hn
      exact sup'_eq_of_forall _ _ fun r _ => by simp [hn r]

private lemma chargeTable (q : Fin 2) (i : Fin 3) :
    changesVote q leftRows i = decide (i.val = q.val) ∧
    changesVote q rightRows i = decide (q = 0 ∨ i = 1) := by
  fin_cases q <;> fin_cases i <;> decide

structure FilterLedger where
  active : Finset (Fin 3)
  spent : Fin 3 → ℝ

/-- Lines 5 and 7. Charge active rows on the same set, then update membership. -/
def billQuery (p : ℝ) (D : DemoRows) (q : Fin 2) (s : FilterLedger) : FilterLedger :=
  let total := fun i => s.spent i + if i ∈ s.active then retrievalLoss p q D s.active i else 0
  ⟨s.active.filter (fun i => total i ≤ Real.log (flipMoment p)), total⟩

def ledger (p : ℝ) (D : DemoRows) (qs : ℕ → Fin 2) : ℕ → FilterLedger
  | 0 => ⟨univ, fun _ => 0⟩
  | t + 1 => billQuery p D (qs t) (ledger p D qs t)

theorem retained_budget (hp : 1 / 2 < p) (hu : p < 1) (D : DemoRows) (qs : ℕ → Fin 2)
    (t : ℕ) (i : Fin 3) (hi : i ∈ (ledger p D qs t).active) :
    (ledger p D qs t).spent i ≤ Real.log (flipMoment p) := by
  cases t with
  | zero => exact (Real.log_pos (flipMoment_gt_one hp hu)).le
  | succ t => exact (mem_filter.mp hi).2

/-- Line 8. The vote at time t uses the set after t + 1 updates. -/
def answerKernel (p : ℝ) (D : DemoRows) (qs : ℕ → Fin 2) (t : ℕ) (_ : Fin t → Bool) : Bool → ℝ :=
  bern (voteProb p (nearestVote (qs t) D (ledger p D qs (t + 1)).active))

theorem answerKernel_history (p : ℝ) (D : DemoRows) (qs : ℕ → Fin 2) (t : ℕ)
    (h h' : Fin t → Bool) : answerKernel p D qs t h = answerKernel p D qs t h' := rfl

def queryPair (t : ℕ) : Fin 2 := if t = 0 then 0 else 1

def pairTranscript (p : ℝ) (D : DemoRows) := run (answerKernel p D queryPair) 2

theorem pairTranscript_law (hp : 1 / 2 < p) (hu : p < 1) (D : DemoRows) :
    IsLaw (pairTranscript p D) ∧ ∀ x, 0 < pairTranscript p D x := by
  apply bitTranscriptLaw
  intro t h
  refine ⟨voteProb p (nearestVote (queryPair t) D (ledger p D queryPair (t + 1)).active),
    ?_, ?_, rfl⟩ <;> unfold voteProb <;> split <;> linarith

private lemma ledger_one (hp : 1 / 2 < p) (hu : p < 1) (D : DemoRows) :
    ledger p D queryPair 1 =
      ⟨univ, fun i => if changesVote 0 D i then Real.log (flipMoment p) else 0⟩ := by
  have hc := Real.log_pos (flipMoment_gt_one hp hu)
  simp only [ledger, billQuery, queryPair, ite_true, mem_univ, zero_add, retrievalLoss_full hp hu]
  congr 1
  apply filter_true_of_mem
  intro i _
  split <;> linarith

theorem ledger_two (hp : 1 / 2 < p) (hu : p < 1) :
    (ledger p leftRows queryPair 2).active = univ ∧
    (ledger p rightRows queryPair 2).active = ({0, 2} : Finset (Fin 3)) := by
  have hc := Real.log_pos (flipMoment_gt_one hp hu)
  have hl := fun q i => (chargeTable q i).1
  have hr := fun q i => (chargeTable q i).2
  constructor
  · rw [ledger, ledger_one hp hu]
    apply filter_true_of_mem
    intro i _
    simp only [mem_univ, ite_true, retrievalLoss_full hp hu, hl]
    fin_cases i <;> norm_num [queryPair]
    linarith
  · rw [ledger, ledger_one hp hu]
    ext i
    simp only [billQuery, mem_filter, mem_univ, true_and, ite_true, retrievalLoss_full hp hu, hr]
    fin_cases i <;> norm_num [queryPair]
    linarith

private lemma pairAnswers (hp : 1 / 2 < p) (hu : p < 1) (t : ℕ) (ht : t < 2) (x : Fin t → Bool) :
    answerKernel p leftRows queryPair t x = bern (voteProb p true) ∧
    answerKernel p rightRows queryPair t x = bern (voteProb p false) := by
  have h := ledger_two hp hu
  interval_cases t
  · simp only [answerKernel, Nat.zero_add, ledger_one hp hu]
    exact ⟨rfl, rfl⟩
  · simp only [answerKernel, Nat.reduceAdd, h.1, h.2]
    exact ⟨rfl, rfl⟩

theorem two_query_filter (hp : 1 / 2 < p) (hu : p < 1) :
    (∃! i, leftRows i ≠ rightRows i) ∧
    renyiMoment 2 (pairTranscript p leftRows) (pairTranscript p rightRows) = flipMoment p ^ 2 ∧
    renyiMoment 2 (pairTranscript p rightRows) (pairTranscript p leftRows) = flipMoment p ^ 2 ∧
    Real.exp (Real.log (flipMoment p)) < flipMoment p ^ 2 := by
  refine ⟨?_, constant_step_moment 2 ?_, constant_step_moment 2 ?_, ?_⟩
  · refine ⟨0, by decide, ?_⟩
    intro i hi
    fin_cases i <;> revert hi <;> decide
  · intro k hk x
    obtain ⟨hl, hr⟩ := pairAnswers hp hu k hk x
    rw [hl, hr, voteMoment hp hu]
    rfl
  · intro k hk x
    obtain ⟨hl, hr⟩ := pairAnswers hp hu k hk x
    rw [hl, hr, voteMoment hp hu]
    rfl
  · have h := flipMoment_gt_one hp hu
    rw [Real.exp_log (by linarith)]
    nlinarith

theorem three_quarters_filter :
    flipMoment (3 / 4) = 7 / 3 ∧
    renyiMoment 2 (pairTranscript (3 / 4) leftRows) (pairTranscript (3 / 4) rightRows) = 49 / 9 ∧
    renyiMoment 2 (pairTranscript (3 / 4) rightRows) (pairTranscript (3 / 4) leftRows) = 49 / 9 ∧
    Real.exp (Real.log (7 / 3)) < 49 / 9 := by
  obtain ⟨_, hl, hr, _⟩ := two_query_filter (p := 3 / 4) (by norm_num) (by norm_num)
  have hm : flipMoment (3 / 4) = 7 / 3 := by norm_num [flipMoment]
  rw [hl, hr, hm, Real.exp_log (by norm_num)]
  norm_num

/-! ### One vote with Gaussian noise on the two counts -/

open MeasureTheory ProbabilityTheory

def gaussianAccuracy (σ : ℝ) : ℝ := Phi (1 / (√2 * σ))

def singleVoteCounts (v : Bool) : Fin 2 → ℝ := if v then ![0, 1] else ![1, 0]

theorem gaussian_vote_law {σ : ℝ} (hσ : 0 < σ) {sel : (Fin 2 → ℝ) → Fin 2}
    (hs : Measurable sel) (hm : ∀ (y : Fin 2 → ℝ) i, y i ≤ y (sel y)) (v b : Bool) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real
        {z | sel (fun i => singleVoteCounts v i + σ * z i) = if b then 1 else 0} =
      bern (voteProb (gaussianAccuracy σ) v) b := by
  rw [argmax_law_eq_winProb (by decide) hσ hs hm]
  cases v <;> cases b <;>
    simp [singleVoteCounts, winProb_two_one hσ, winProb_two_zero hσ, neg_div, Phi_neg,
      bern, voteProb, gaussianAccuracy]

private lemma half_at_origin : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

theorem gaussianAccuracy_bounds {σ : ℝ} (hσ : 0 < σ) :
    1 / 2 < gaussianAccuracy σ ∧ gaussianAccuracy σ < 1 := by
  unfold gaussianAccuracy
  rw [← half_at_origin]
  exact ⟨Phi_strictMono (by positivity), Phi_lt_one _⟩

def calibratedScale : ℝ := 1 / (√2 * probit (3 / 4))

theorem calibratedScale_spec : 0 < calibratedScale ∧ gaussianAccuracy calibratedScale = 3 / 4 := by
  have h := Phi_probit (p := 3 / 4) (by norm_num) (by norm_num)
  have hq : 0 < probit (3 / 4) := Phi_strictMono.lt_iff_lt.mp (by rw [half_at_origin, h]; norm_num)
  unfold gaussianAccuracy calibratedScale
  refine ⟨by positivity, ?_⟩
  have he : 1 / (√2 * (1 / (√2 * probit (3 / 4)))) = probit (3 / 4) := by field_simp
  rw [he, h]

/-! ### A separate rule that retires each row after one use -/

/-- A query gives one vote, or no vote when the list is empty. -/
abbrev AdaptiveVote := ∀ k : ℕ, (Fin k → Bool) → Option Bool

def releaseProb (p : ℝ) : Option Bool → ℝ
  | some v => voteProb p v
  | none => 1 / 2

def perVoteKernel (p : ℝ) (V : AdaptiveVote) (t : ℕ) (h : Fin t → Bool) :=
  bern (releaseProb p (V t h))

def voteTranscript (p : ℝ) (T : ℕ) (V : AdaptiveVote) := run (perVoteKernel p V) T

private lemma releaseProb_bounds (hp : 1 / 2 < p) (v : Option Bool) :
    1 - p ≤ releaseProb p v ∧ releaseProb p v ≤ p := by
  rcases v with _ | (_ | _) <;> constructor <;> simp [releaseProb, voteProb] <;> linarith

theorem voteTranscript_law (hp : 1 / 2 < p) (hu : p < 1) (T : ℕ) (V : AdaptiveVote) :
    IsLaw (voteTranscript p T V) ∧ ∀ x, 0 < voteTranscript p T V x := by
  apply bitTranscriptLaw
  intro t h
  obtain ⟨ha, hb⟩ := releaseProb_bounds hp (V t h)
  exact ⟨_, lt_of_lt_of_le (sub_pos.mpr hu) ha, hb.trans_lt hu, rfl⟩

private lemma one_vote_step_le (hp : 1 / 2 < p) (hu : p < 1) {x y : ℝ}
    (hx : 1 - p ≤ x ∧ x ≤ p) (hy : 1 - p ≤ y ∧ y ≤ p) :
    renyiMoment 2 (bern x) (bern y) ≤ flipMoment p := by
  rw [renyiMoment_two_bern ((sub_pos.mpr hu).trans_le hy.1) (hy.2.trans_lt hu), flipFormula hp hu]
  have hd : 0 < p * (1 - p) := mul_pos (by linarith) (sub_pos.mpr hu)
  refine add_le_add_right (div_le_div₀ (sq_nonneg _) ?_ hd ?_) _
  · nlinarith [mul_nonneg (show 0 ≤ 2 * p - 1 + (x - y) by linarith)
      (show 0 ≤ 2 * p - 1 - (x - y) by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]

theorem adaptive_vote_bound (hp : 1 / 2 < p) (hu : p < 1) (T : ℕ) (V W : AdaptiveVote) :
    renyiMoment 2 (voteTranscript p T V) (voteTranscript p T W) ≤ flipMoment p ^ T := by
  have hn : ∀ (U : AdaptiveVote) t h y, 0 ≤ perVoteKernel p U t h y := by
    intro U t h y
    obtain ⟨ha, hb⟩ := releaseProb_bounds hp (U t h)
    unfold perVoteKernel bern
    split <;> linarith
  apply renyiMoment_run_le (hn V) (hn W) (le_trans zero_le_one (flipMoment_gt_one hp hu).le)
  exact fun t h => one_vote_step_le hp hu (releaseProb_bounds hp (V t h)) (releaseProb_bounds hp (W t h))

/-- The row number is its rank in a common order for the repeated query. -/
def rankedRows (T s : ℕ) := List.range' s (T + 1)

theorem ranked_substitution (T : ℕ) :
    (rankedRows T 0).Nodup ∧ (rankedRows T 1).Nodup ∧
    (rankedRows T 0).toFinset \ (rankedRows T 1).toFinset = {0} ∧
    (rankedRows T 1).toFinset \ (rankedRows T 0).toFinset = {T + 1} := by
  refine ⟨List.nodup_range', List.nodup_range', ?_, ?_⟩ <;> ext i <;>
    simp only [mem_sdiff, List.mem_toFinset, rankedRows, List.mem_range'_1, mem_singleton] <;> omega

/-- Only the selected row pays. Its charge spends its entire budget. -/
def unspentRows (rows : List ℕ) : ℕ → List ℕ
  | 0 => rows
  | t + 1 => (unspentRows rows t).tail

def queueVotes (T s : ℕ) (ℓ : ℕ → Bool) : AdaptiveVote :=
  fun t _ => (unspentRows (rankedRows T s) t).head?.map ℓ

private lemma unspent_suffix (s t n : ℕ) :
    unspentRows (List.range' s (t + n)) t = List.range' (s + t) n := by
  induction t generalizing n with
  | zero => simp [unspentRows]
  | succ t ih =>
    rw [Nat.succ_add, ← Nat.add_succ, unspentRows, ih, List.range'_succ]
    simp [Nat.add_assoc]

theorem retrieved_once (T s t : ℕ) (ht : t < T) :
    (unspentRows (rankedRows T s) t).head? = some (s + t) := by
  unfold rankedRows
  rw [show T + 1 = t + (T - t + 1) by omega, unspent_suffix, List.range'_succ]
  rfl

theorem ranked_retrieval_injective (T s : ℕ) :
    Function.Injective (fun t : Fin T => (unspentRows (rankedRows T s) t.val).head?) := by
  intro i j h
  simp only [retrieved_once T s i.val i.isLt, retrieved_once T s j.val j.isLt,
    Option.some.injEq, add_right_inj] at h
  exact Fin.ext h

def queueLaw (p : ℝ) (T s : ℕ) (ℓ : ℕ → Bool) := voteTranscript p T (queueVotes T s ℓ)

theorem single_use_filter (hp : 1 / 2 < p) (hu : p < 1) (T : ℕ) (ℓ : ℕ → Bool)
    (ha : ∀ t < T, ℓ (t + 1) = !ℓ t) :
    renyiMoment 2 (queueLaw p T 0 ℓ) (queueLaw p T 1 ℓ) = flipMoment p ^ T ∧
    renyiMoment 2 (queueLaw p T 1 ℓ) (queueLaw p T 0 ℓ) = flipMoment p ^ T := by
  constructor <;> apply constant_step_moment <;> intro t ht x <;>
    simp [perVoteKernel, queueVotes, retrieved_once T _ t ht, releaseProb, Nat.add_comm 1 t,
      ha t ht, voteMoment hp hu]

def oneVoteMoments (p : ℝ) (T : ℕ) : Set ℝ :=
  {r | ∃ V W : AdaptiveVote, r = renyiMoment 2 (voteTranscript p T V) (voteTranscript p T W)}

theorem one_vote_greatest (hp : 1 / 2 < p) (hu : p < 1) (T : ℕ) :
    IsGreatest (oneVoteMoments p T) (flipMoment p ^ T) := by
  let ℓ := fun t : ℕ => decide (t % 2 = 0)
  have ha : ∀ t < T, ℓ (t + 1) = !ℓ t := by
    intro t _
    rw [Bool.eq_iff_iff]
    simp [ℓ]
    omega
  refine ⟨⟨queueVotes T 0 ℓ, queueVotes T 1 ℓ, (single_use_filter hp hu T ℓ ha).1.symm⟩, ?_⟩
  rintro _ ⟨V, W, rfl⟩
  exact adaptive_vote_bound hp hu T V W

end

end DPLean.IndividualFilter
