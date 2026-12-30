import DPLean.Auditing.FixedCountAudit

/-!
# Perfect guesses in one run of a privacy audit

| Choice | Meaning |
| --- | --- |
| Candidates | A finite set of n patients. One membership bit covers all records of a patient. |
| Sampling | A uniform subset of size h, one fair choice from each of h pairs, or n independent fair inclusion bits. |
| Adjacency | Exchange an included and an excluded patient, change the choice in a pair, or add or remove one patient. |
| Observer | The auditor sees one release and reports a set of names or guesses the bits. |
| Success | The names recover the entire included set, or every bit is correct. |
| Construction | Reveal the vector with probability δ. Otherwise apply randomized response independently to each bit. |

## Comparisons

The two comparisons use the closed forms `fixedCount_perfect` and `auditBound_all` of
the library. Both hold for every real ε. Each bound is a ceiling for the probability that
all guesses are correct when the privacy claim holds. A smaller ceiling is a stronger test.

* `splitBound_le_pairs` assumes 0 < h, 2h ≤ n and 0 ≤ δ ≤ 1. Under exchange privacy,
  the bound for a uniform split is at most the bound for h pairs.
* `bits_le_converted` assumes 0 < h < n, 0 ≤ δ and (1 + exp ε)δ ≤ 1. The bound for n
  independent bits is at most the split bound at (2ε, (1 + exp ε)δ).
* `splitBound_growth` assumes 0 < h < n and 0 ≤ δ < α < 1. Let D = h(n − h) and
  A = (1 − δ)/(α − δ). The exchange bound is at most α if exp ε ≤ D/(A − 1).
  It is at least α if D/log A ≤ exp ε. These implications hold for every real ε.

## Audit statements

The release has an arbitrary measurable output space. Auditors have measurable fibres.
The event inequalities hold for every measurable event. For a split, the auditor names
at most h patients almost surely on every input of size h. Success requires h correct
names. For bits, an abstention prevents perfect recovery.

* `splitAudit_le_pairs` assumes the conditions of `splitBound_le_pairs`, probability
  laws on the subsets of size h and `ExchangeDP h ε δ`. It bounds success by the pair bound.
* `exchange_of_secretDP` converts `SecretDP ε δ` on all membership vectors to exchange
  inequalities at (2ε, (1 + exp ε)δ) for every h and real ε, δ.
* With `SecretDP ε δ` and probability laws on every vector, `splitAudit_converted`
  bounds split success for 0 < h < n by the converted split bound. `uniformBits_upper`
  bounds fair bit success by `auditBound n n 2 n ε δ` for every n. Both allow real ε, δ.
  Under the additional conditions of `bits_le_converted`, `bitAudit_converted` bounds
  fair bit success by the converted split bound as well.
* `bits_every_prior` assumes ε ≥ 0 and 0 ≤ δ ≤ 1. For every n, including zero, a single
  private release reaches the fair bit bound on each vector and under every nonnegative
  prior of total mass one. Together with `uniformBits_upper` this shows that no prior
  gives a smaller ceiling for perfect guesses under add/remove privacy. The uniform law on
  the vectors with h ones is one of these priors. So a uniform split of the same n patients
  has at least the ceiling of the fair bits, without any conversion.

## Proof

Write S(z) for the sum of C(h,t) C(n − h,t) z^t over 0 ≤ t ≤ h. For z ≥ 0 and
2h ≤ n, the second binomial coefficient is at least one, so (1 + z)^h ≤ S(z).
For 0 < h < n and x ≥ 0, S(x²) uses the equal indices in the product of the two
binomial sums for (1 + x)^h and (1 + x)^(n − h). Increasing δ increases the
bound weakly. The terms at zero and one and the exponential series give
1 + Dz ≤ S(z) ≤ exp(Dz) for z ≥ 0. For the constructed release, changing one
input bit affects only one factor of the randomized response probability.

## Interpretation (not in Lean)

The planning rule for perfect guesses selects a uniform split of fixed size for an
exchange claim and independent inclusion for an add/remove claim. The exchange part rests
on `splitBound_le_pairs`. It compares a split with h pairs, not with every design. The
add/remove part rests on `bits_every_prior` and `uniformBits_upper`, for ε ≥ 0 and
0 ≤ δ ≤ 1. For a uniform split, `split_ge_bits` states the consequence: some private
release and some auditor reach at least the fair bit bound. The inequality `bits_le_converted` alone would not justify it, because the
converted bound is only sufficient. Its attainment is not proved here. These comparisons
say nothing about the power of a real attack or about imperfect guesses.

Numerical, not in Lean. Linear programs over all channels for n ≤ 5, exp ε between 1.5
and exp 3, and δ = 0 or 0.02 give the exact ceiling of a uniform split under add/remove
privacy. The converted bound is between 1 and 1.27 times this ceiling. The ceiling is
between 1.07 and 3.86 times the fair bit bound.

Numerical, not in Lean. These are the smallest designs whose bound for perfect guesses is
at most 5%, at ε = 3 and δ = 10⁻⁶. With fewer candidates even perfect guesses do not
reject the claim at level 5% by this bound. For an exchange claim they are 23 candidates
with 11 included by a uniform split, and 124 candidates in 62 pairs. The pair bound uses
only exchanges inside a pair. If the claim covers every exchange on the subsets of size h
of the 2h candidates, a linear program with δ = 0 gives 61 pairs. For an add/remove claim
they are 62 independent fair bits, and 96 candidates with 48 included by a uniform split
after conversion. A linear program without the conversion gives 95 candidates with 47
included, among splits into two nearly equal parts.

## Prior work (not in Lean)

Appendix A of arXiv 2305.08846v1 gives the pair design and the conversion.
Section 4 of arXiv 2507.15836v1 uses a random half split in its experiments.
Theorem 9 of arXiv 2410.22235v1 studies uniform product secrets. Theorems 6.1
and 6.2 of arXiv 1109.6761v1 give the pure privacy formula for a uniform secret on
distance regular graphs. The cube of the n bits is one of them. Theorem 1 of arXiv
1103.5188 bounds the pure privacy leakage about the whole vector for every prior, as a
ratio of success probabilities. It does not state which prior has the smallest success.
Definition 1 of arXiv 2501.13278v1 uses exchanges for subset retrieval.
The comparisons follow easily from the library's formulas. We did not find them
in this form in the search of 30 December 2026.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean.AuditDesigns

open FixedCountAudit

variable {n h : ℕ} {ε δ α : ℝ}

private noncomputable def exchangeSum (h m : ℕ) (z : ℝ) : ℝ :=
  ∑ t ∈ range (h+1), (h.choose t : ℝ) * m.choose t * z ^ t

private lemma binomialRow (m : ℕ) (x : ℝ) :
    (1+x)^m = ∑ t ∈ range (m+1), (m.choose t : ℝ) * x^t := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, mul_comm]

private lemma bitFormula (hk : 1 ≤ n) (ε δ : ℝ) :
    auditBound n n 2 n ε δ = δ + (1-δ) / (1+Real.exp (-ε))^n := by
  have hp : guessProb ε 2 = 1 / (1+Real.exp (-ε)) := by
    rw [guessProb, Real.exp_neg, Nat.cast_ofNat,
      show Real.exp ε + 2 - 1 = Real.exp ε + 1 by ring]
    have := Real.exp_pos ε
    field_simp
  rw [auditBound_all hk le_rfl, hp, div_pow, one_pow, ← mul_div_assoc, mul_one]

private lemma pairs_le_exchangeSum (hm : h ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^h ≤ exchangeSum h n x := by
  rw [binomialRow, exchangeSum]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx t)
  have ht' : t ≤ n := (Nat.le_of_lt_succ (mem_range.mp ht)).trans hm
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Nat.choose_pos ht')

/-- For any real ε, perfect recovery on a uniform split has at most the bound for h pairs. -/
theorem splitBound_le_pairs (hh : 0 < h) (hn : 2*h ≤ n) (ε : ℝ) (hd : δ ∈ Set.Icc (0 : ℝ) 1) :
    splitBound n h h h ε δ ≤ auditBound h h 2 h ε δ := by
  rw [fixedCount_perfect hh (by omega) ε hd.2, bitFormula hh]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr hd.2)
    (by positivity) (pairs_le_exchangeSum (by omega) (Real.exp_pos _).le))

private lemma exchangeSum_one (h m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ exchangeSum h m x := by
  unfold exchangeSum
  calc
    1 = (h.choose 0 : ℝ) * m.choose 0 * x^0 := by simp
    _ ≤ _ := single_le_sum (f := fun t => (h.choose t : ℝ) * m.choose t * x^t)
      (fun t _ => by positivity) (mem_range.mpr (Nat.succ_pos h))

private lemma exchangeSum_le_bits (hn : h ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    exchangeSum h (n-h) (x*x) ≤ (1+x)^n := by
  have term : ∀ t, ((n-h).choose t : ℝ) * x^t ≤ (1+x)^(n-h) := by
    intro t
    rcases le_or_gt t (n-h) with ht | ht
    · rw [binomialRow]
      exact single_le_sum (f := fun i => ((n-h).choose i : ℝ) * x^i)
        (fun i _ => by positivity) (mem_range.mpr (by omega))
    · rw [Nat.choose_eq_zero_of_lt ht, Nat.cast_zero, zero_mul]
      positivity
  calc
    _ ≤ (1+x)^h * (1+x)^(n-h) := by
      rw [binomialRow h, sum_mul, exchangeSum]
      refine sum_le_sum fun t _ => ?_
      rw [mul_pow, mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (term t) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hn]

/-- The bound for fair inclusion bits is at most the split bound after conversion to exchange.
This compares two formulas. The converted bound need not be attained under add/remove privacy. -/
theorem bits_le_converted (hh : 0 < h) (hn : h < n) (ε : ℝ) (hd : 0 ≤ δ)
    (hc : (1+Real.exp ε)*δ ≤ 1) :
    auditBound n n 2 n ε δ ≤ splitBound n h h h (2*ε) ((1+Real.exp ε)*δ) := by
  have he : Real.exp (-(2*ε)) = Real.exp (-ε) * Real.exp (-ε) := by
    rw [two_mul, neg_add, Real.exp_add]
  rw [bitFormula (by omega), fixedCount_perfect hh hn _ hc, he]
  let S := exchangeSum h (n-h) (Real.exp (-ε) * Real.exp (-ε))
  have hs : 1 ≤ S := exchangeSum_one _ _ (by positivity)
  have hp : 0 < S := zero_lt_one.trans_le hs
  have hd' : δ ≤ (1+Real.exp ε)*δ :=
    le_mul_of_one_le_left hd (le_add_of_nonneg_right (Real.exp_pos ε).le)
  calc
    _ ≤ δ + (1-δ) / S :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr (hd'.trans hc)) hp
        (exchangeSum_le_bits hn.le (Real.exp_pos _).le))
    _ ≤ (1+Real.exp ε)*δ + (1-(1+Real.exp ε)*δ) / S := by
      rw [add_div' _ _ _ hp.ne', add_div' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hs)]

/-! ### One release and perfect guesses -/

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Each bit records the presence of one patient. -/
def membershipBits (S : Finset ι) (i : ι) : Bool := decide (i ∈ S)

omit [Fintype ι] in
/-- An exchange removes a patient and then adds another. Only the event inequalities
are needed for the conversion. -/
theorem exchange_of_secretDP (h : ℕ) {M : (ι → Bool) → Measure Ω} (hp : SecretDP ε δ M) :
    ExchangeDP h (2*ε) ((1+Real.exp ε)*δ) (M ∘ membershipBits) := by
  intro S _ i _ l _ A hA
  have herase : Function.update (membershipBits S) i false = membershipBits (S.erase i) := by
    funext j
    by_cases hj : j = i <;> simp [membershipBits, hj]
  have hins : Function.update (membershipBits (S.erase i)) l true =
      membershipBits (insert l (S.erase i)) := by
    funext j
    by_cases hj : j = l <;> simp [membershipBits, hj]
  have h₁ := hp (membershipBits S) i false A hA
  have h₂ := hp (membershipBits (S.erase i)) l true A hA
  rw [herase] at h₁
  rw [hins] at h₂
  simp only [Function.comp_apply, two_mul, Real.exp_add]
  exact h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos ε).le)
    (le_refl δ)).trans_eq (by ring))

/-- Under exchange privacy, at most h names must recover all h included patients. -/
theorem splitAudit_le_pairs (hh : 0 < h) (hn : 2*h ≤ Fintype.card ι) (hd : δ ∈ Set.Icc (0 : ℝ) 1)
    (M : Finset ι → Measure Ω) (hP : ∀ S, #S = h → IsProbabilityMeasure (M S))
    (hM : ExchangeDP h ε δ M) (G : Ω → Finset ι) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hg : ∀ S, #S = h → ∀ᵐ ω ∂M S, #(G ω) ≤ h) :
    splitPower h M G (fun _ => h) ≤ auditBound h h 2 h ε δ := by
  exact (fixedCount_upper (by omega) (by omega) (by unfold InteriorCut; omega)
    M hP hM G hG hg).trans (splitBound_le_pairs hh hn ε hd)

/-- Under add/remove privacy on all membership vectors, the converted bound applies
to uniform inputs of size h. -/
theorem splitAudit_converted (hh : 0 < h) (hn : h < Fintype.card ι)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε δ M)
    (G : Ω → Finset ι) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hg : ∀ S, #S = h → ∀ᵐ ω ∂M (membershipBits S), #(G ω) ≤ h) :
    splitPower h (M ∘ membershipBits) G (fun _ => h) ≤
      splitBound (Fintype.card ι) h h h (2*ε) ((1+Real.exp ε)*δ) :=
  fixedCount_upper hn.le hn.le (by unfold InteriorCut; omega) _
    (fun S _ => inferInstanceAs (IsProbabilityMeasure (M (membershipBits S))))
    (exchange_of_secretDP h hM) G hG hg

/-- An auditor must guess every independent fair bit correctly. -/
theorem uniformBits_upper (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hM : SecretDP ε δ M) (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    let n := Fintype.card ι
    auditPower M G n ≤ auditBound n n 2 n ε δ := by
  intro n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, auditPower]
    have h0 : 0 < (Fintype.card (ι → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ h0]
    simp [auditBound, binTail, binPoint]
  · have hr : ∀ u, ∀ᵐ ω ∂M u, guessCount (G ω) ≤ n :=
      fun _ => Filter.Eventually.of_forall fun _ => card_le_univ _
    simpa only [Fintype.card_bool] using
      oneRun_audit_upper (by simp) M hM G hG hr le_rfl hn le_rfl

/-- Independent inclusion under add/remove privacy also satisfies the converted split bound. -/
theorem bitAudit_converted (hh : 0 < h) (hn : h < Fintype.card ι) (hd : 0 ≤ δ)
    (hc : (1+Real.exp ε)*δ ≤ 1)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε δ M)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditPower M G (Fintype.card ι) ≤
      splitBound (Fintype.card ι) h h h (2*ε) ((1+Real.exp ε)*δ) :=
  (uniformBits_upper M hM G hG).trans (bits_le_converted hh hn ε hd hc)

/-! ### Exchange parameters at a given significance level -/

private lemma exchangeSum_linear (hh : 0 < h) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 + h * (m : ℝ) * x ≤ exchangeSum h m x := by
  calc
    _ = ∑ t ∈ range 2, (h.choose t : ℝ) * m.choose t * x^t := by
      simp [sum_range_succ]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun t _ _ => by positivity)

private lemma exchangeSum_exp (h m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    exchangeSum h m x ≤ Real.exp (h * (m : ℝ) * x) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity) (h+1))
  refine sum_le_sum fun t _ => ?_
  calc
    _ ≤ (h : ℝ)^t * ((m : ℝ)^t / t.factorial) * x^t := by
      have hc : (h.choose t : ℝ) ≤ (h : ℝ)^t := by exact_mod_cast Nat.choose_le_pow h t
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hc (Nat.choose_le_pow_div t m) (Nat.cast_nonneg _) (by positivity))
        (pow_nonneg hx t)
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- For any real ε, these two implications bound the exchange parameter for perfect
recovery at level α, with 0 < h < n and 0 ≤ δ < α < 1. -/
theorem splitBound_growth (hh : 0 < h) (hn : h < n) (ε : ℝ)
    (hd : δ ∈ Set.Ico (0 : ℝ) α) (ha : α < 1) :
    let A := (1-δ)/(α-δ)
    let D := h * ((n-h : ℕ) : ℝ)
    (Real.exp ε ≤ D/(A-1) → splitBound n h h h ε δ ≤ α) ∧
    (D/Real.log A ≤ Real.exp ε → α ≤ splitBound n h h h ε δ) := by
  intro A D
  have hp : 0 < α-δ := sub_pos.mpr hd.2
  have hA : 1 < A := (one_lt_div₀ hp).mpr (by linarith only [ha])
  let S := exchangeSum h (n-h) (Real.exp (-ε))
  have hs : 0 < S := zero_lt_one.trans_le (exchangeSum_one _ _ (Real.exp_pos _).le)
  have he := Real.exp_pos ε
  rw [fixedCount_perfect hh hn ε (hd.2.trans ha).le]
  change (Real.exp ε ≤ D/(A-1) → δ + (1-δ)/S ≤ α) ∧
    (D/Real.log A ≤ Real.exp ε → α ≤ δ + (1-δ)/S)
  constructor
  · intro hε
    have hlow : A-1 ≤ D * Real.exp (-ε) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' he]
      exact (le_div_iff₀ (sub_pos.mpr hA)).mp hε
    have hb : A ≤ S := calc
      A ≤ 1 + D * Real.exp (-ε) := by linarith
      _ ≤ S := exchangeSum_linear hh _ (Real.exp_pos _).le
    have hq : (1-δ)/S ≤ α-δ := (div_le_iff₀' hs).mpr ((div_le_iff₀ hp).mp hb)
    linarith only [hq]
  · intro hε
    have hhigh : D * Real.exp (-ε) ≤ Real.log A := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀' he]
      exact (div_le_iff₀ (Real.log_pos hA)).mp hε
    have hb : S ≤ A := (exchangeSum_exp h (n-h) (Real.exp_pos (-ε)).le).trans
      ((Real.le_log_iff_exp_le (zero_lt_one.trans hA)).mp hhigh)
    have hq : α-δ ≤ (1-δ)/S := (le_div_iff₀' hs).mpr ((le_div_iff₀ hp).mp hb)
    linarith only [hq]

/-! ### A release with the same success probability on every input -/

private noncomputable def bitResponse (ε : ℝ) (b c : Bool) : ℝ :=
  (if c = b then Real.exp ε else 1) / (Real.exp ε + 1)

private lemma bitResponse_nonneg (ε : ℝ) (b c : Bool) : 0 ≤ bitResponse ε b c := by
  unfold bitResponse
  split_ifs <;> positivity

private lemma bitResponse_ratio (hε : 0 ≤ ε) (b a c : Bool) :
    bitResponse ε b c ≤ Real.exp ε * bitResponse ε a c := by
  have he := Real.one_le_exp hε
  unfold bitResponse
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
  apply le_trans (b := Real.exp ε)
  · split
    exacts [le_rfl, he]
  · apply le_mul_of_one_le_right (Real.exp_pos _).le
    split
    exacts [he, le_rfl]

private noncomputable def vectorResponse (ε : ℝ) (u g : ι → Bool) : ℝ :=
  ∏ i, bitResponse ε (u i) (g i)

omit [DecidableEq ι] in
private lemma vectorResponse_nonneg (ε : ℝ) (u g : ι → Bool) : 0 ≤ vectorResponse ε u g :=
  prod_nonneg fun _ _ => bitResponse_nonneg _ _ _

private lemma vectorResponse_total (ε : ℝ) (u : ι → Bool) : ∑ g, vectorResponse ε u g = 1 := by
  have hb : ∀ b : Bool, ∑ c, bitResponse ε b c = 1 := by
    intro b
    have hp : Real.exp ε + 1 ≠ 0 := by positivity
    cases b <;> rw [Fintype.sum_bool, bitResponse, bitResponse, ← add_div, div_eq_iff hp] <;>
      simp [add_comm]
  unfold vectorResponse
  rw [← Fintype.prod_sum (fun i c => bitResponse ε (u i) c)]
  simp only [hb, prod_const_one]

private lemma vectorResponse_ratio (hε : 0 ≤ ε) (u g : ι → Bool) (i : ι) (a : Bool) :
    vectorResponse ε u g ≤ Real.exp ε * vectorResponse ε (Function.update u i a) g := by
  have he : (∏ j ∈ univ.erase i, bitResponse ε (Function.update u i a j) (g j)) =
      ∏ j ∈ univ.erase i, bitResponse ε (u j) (g j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold vectorResponse
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j =>
    bitResponse ε (Function.update u i a j) (g j)) (mem_univ i), he, Function.update_self,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bitResponse_ratio hε _ _ _)
    (prod_nonneg fun _ _ => bitResponse_nonneg _ _ _)

omit [DecidableEq ι] in
private lemma vectorResponse_success (ε δ : ℝ) (u : ι → Bool) :
    let n := Fintype.card ι
    δ + (1-δ) * vectorResponse ε u u = auditBound n n 2 n ε δ := by
  intro n
  have hb : ∀ b, bitResponse ε b b = guessProb ε 2 := by
    intro b
    simp only [bitResponse, ite_true, guessProb, Nat.cast_ofNat]
    rw [show Real.exp ε + 2 - 1 = Real.exp ε + 1 by ring]
  simp only [vectorResponse, hb, prod_const, card_univ]
  change δ + (1-δ) * guessProb ε 2 ^ n = _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]
    simp [auditBound, binTail, binPoint]
  · exact (auditBound_all hn le_rfl ε δ).symm

private noncomputable def releaseWeight (ε δ : ℝ) (u g : ι → Bool) : ℝ :=
  (if g = u then δ else 0) + (1-δ) * vectorResponse ε u g

omit [DecidableEq ι] in
private lemma releaseWeight_sum (ε δ : ℝ) (u : ι → Bool) (T : Finset (ι → Bool)) :
    ∑ g ∈ T, releaseWeight ε δ u g =
      (if u ∈ T then δ else 0) + (1-δ) * ∑ g ∈ T, vectorResponse ε u g := by
  simp [releaseWeight, sum_add_distrib, ← mul_sum]

private lemma releaseWeight_private (hε : 0 ≤ ε) (hd : δ ∈ Set.Icc (0 : ℝ) 1)
    (u : ι → Bool) (i : ι) (a : Bool) (T : Finset (ι → Bool)) :
    ∑ g ∈ T, releaseWeight ε δ u g ≤
      Real.exp ε * ∑ g ∈ T, releaseWeight ε δ (Function.update u i a) g + δ := by
  rw [releaseWeight_sum, releaseWeight_sum]
  have h₁ : (if u ∈ T then δ else 0) ≤ δ := by
    split
    exacts [le_rfl, hd.1]
  have h₂ : 0 ≤ (if Function.update u i a ∈ T then δ else 0) := by
    split
    exacts [hd.1, le_rfl]
  have hr := sum_le_sum fun g (_ : g ∈ T) => vectorResponse_ratio hε u g i a
  rw [← mul_sum] at hr
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hd.2))).trans ?_
  linarith only [mul_nonneg (Real.exp_pos ε).le h₂]

private lemma release_real {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {w : X → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set X) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S =
      ∑ g ∈ univ.filter (· ∈ S), w g := by
  rw [sum_filter, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases hg : g ∈ S <;> simp [hg, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases hg : g ∈ S <;> simp [hg]

omit [DecidableEq ι] in
private lemma perfectBitEvent (u : ι → Bool) :
    {g : ι → Bool | Fintype.card ι ≤ correctGuesses u (fun i => some (g i))} = {u} := by
  ext g
  change Fintype.card ι ≤ correctGuesses u (fun i => some (g i)) ↔ g = u
  constructor
  · intro hs
    have hc : #(univ.filter fun i => some (g i) = some (u i)) = #(univ : Finset ι) := by
      rw [card_univ]
      exact le_antisymm (card_le_univ _) hs
    exact funext fun i => Option.some.inj (card_filter_eq_iff.mp hc i (mem_univ i))
  · rintro rfl
    simp [correctGuesses]

/-- One private release attains the fair bit bound for each secret and each prior.
This includes the empty vector. The observer reports the output vector itself. -/
theorem bits_every_prior (hε : 0 ≤ ε) (hd : δ ∈ Set.Icc (0 : ℝ) 1) :
    let n := Fintype.card ι
    let B := auditBound n n 2 n ε δ
    letI : MeasurableSpace (ι → Bool) := ⊤
    ∃ M : (ι → Bool) → Measure (ι → Bool), (∀ u, IsProbabilityMeasure (M u)) ∧
      SecretDP ε δ M ∧ (∀ u, (M u).real {u} = B) ∧
      auditPower M (fun g i => some (g i)) n = B ∧
      ∀ π : (ι → Bool) → ℝ, (∀ u, 0 ≤ π u) → (∑ u, π u) = 1 →
        ∑ u, π u * (M u).real {u} = B := by
  classical
  let _ : MeasurableSpace (ι → Bool) := ⊤
  have : DiscreteMeasurableSpace (ι → Bool) := ⟨fun _ => trivial⟩
  let B := auditBound (Fintype.card ι) (Fintype.card ι) 2 (Fintype.card ι) ε δ
  let w := releaseWeight (ι := ι) ε δ
  have hw : ∀ u g, 0 ≤ w u g := by
    intro u g
    refine add_nonneg ?_ (mul_nonneg (sub_nonneg.mpr hd.2) (vectorResponse_nonneg _ _ _))
    split
    exacts [hd.1, le_rfl]
  let M := fun u => ∑ g, ENNReal.ofReal (w u g) • Measure.dirac g
  have hm : ∀ u A, (M u).real A = ∑ g ∈ univ.filter (· ∈ A), w u g :=
    fun u A => release_real (hw u) A
  have hs : ∀ u, (M u).real {u} = B := by
    intro u
    rw [hm, sum_filter]
    simpa [w, releaseWeight, B] using vectorResponse_success ε δ u
  refine ⟨M, ?_, ?_, hs, ?_, ?_⟩
  · intro u
    constructor
    have hsum : ∑ g, w u g = 1 := by
      rw [show w = releaseWeight ε δ from rfl, releaseWeight_sum, vectorResponse_total]
      simp
    rw [show M u = ∑ g, ENNReal.ofReal (w u g) • Measure.dirac g from rfl,
      Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => hw u g, hsum, ENNReal.ofReal_one]
  · intro u i a A _
    rw [hm, hm]
    exact releaseWeight_private hε hd u i a _
  · have hN : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [auditPower, perfectBitEvent, hs, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ B hN
  · intro π _ hπ
    simp only [hs, ← sum_mul, hπ, one_mul, B]

/-- Under add/remove privacy a uniform split of size h has no smaller ceiling for perfect
guesses than fair bits. Some private release, and an auditor who names at most h patients,
reach at least the fair bit bound on uniform inputs of size h. The release is the one of
`bits_every_prior`. This theorem was added by the independent audit of this file. -/
theorem split_ge_bits (hε : 0 ≤ ε) (hd : δ ∈ Set.Icc (0 : ℝ) 1) (hh : h ≤ Fintype.card ι) :
    letI : MeasurableSpace (ι → Bool) := ⊤
    ∃ M : (ι → Bool) → Measure (ι → Bool), (∀ u, IsProbabilityMeasure (M u)) ∧
      SecretDP ε δ M ∧ ∃ G : (ι → Bool) → Finset ι, (∀ g, #(G g) ≤ h) ∧
      auditBound (Fintype.card ι) (Fintype.card ι) 2 (Fintype.card ι) ε δ ≤
        splitPower h (M ∘ membershipBits) G (fun _ => h) := by
  let _ : MeasurableSpace (ι → Bool) := ⊤
  obtain ⟨M, hP, hM, hs, -, -⟩ := bits_every_prior (ι := ι) hε hd
  refine ⟨M, hP, hM, fun g => if #(univ.filter fun i => g i = true) ≤ h then
    univ.filter fun i => g i = true else ∅, ?_, ?_⟩
  · intro g
    by_cases hg : #(univ.filter fun i => g i = true) ≤ h <;> simp [hg]
  · rw [splitPower, le_div_iff₀ (by exact_mod_cast Nat.choose_pos hh), mul_comm,
      show ((Fintype.card ι).choose h : ℝ) = #(powersetCard h (univ : Finset ι)) by
        rw [card_powersetCard, card_univ], ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun S hS => ?_
    have hc := (mem_powersetCard.mp hS).2
    rw [← hs (membershipBits S)]
    have := hP (membershipBits S)
    refine measureReal_mono ?_
    rintro _ rfl
    simp [membershipBits, hc]

end DPLean.AuditDesigns
