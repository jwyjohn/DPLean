import DPLean.Core.Indist

/-!
# Selection among hidden candidates: the exact privacy curve without noise

## The setting

A public language model with a public prompt draws `n` independent candidate texts from a public law `π`. A judge selects one
candidate. The judge can depend on private data, for example a reward model trained on patient data, or the rating of a clinician.
Only the selected text is released. The index and the other candidates are not released. Theorems A to C need no noise in the
selection, and they also hold for a randomised judge. Theorem D is about softmax selection. It is the same as this rule: add
independent Gumbel noise of scale `1` to each score (reward divided by the temperature) and take the largest (known, not in Lean
here). The question is: how much does one released text reveal about the private data?

| Object | Model in this file |
|---|---|
| base law | any probability measure `π` on a measurable space; public; the same for the two data sets |
| candidates | `n` independent draws from `π` (`Measure.pi`); `n` is public and fixed |
| selection rule | a measurable index `J (candidates, ω)`; `ω` is extra randomness that is independent of the candidates |
| private data | they change the rule `J`, not `π` and not `n` |
| neighbouring data | two arbitrary rules; so the bound holds for each relation on data sets (`dp_selectLaw`; if the law of `ω` also changes, `indist_selectLaw`) |
| observer | sees one released text only (`selectLaw`) |
| softmax selection | a finite set of texts; scores in `[0, a]`; `a` is the range of the reward divided by the temperature |

The model does not cover candidates that depend on each other (beam search, sampling without replacement), a private prompt, a
private base model, or more than one released text.

## The results

All results are for one released text. Put `s = π(S)` and `δ_n(ε) = 1 - (1 + e^(-ε/(n-1)))^(-(n-1))` (`hiddenDelta`).

* **Theorem A** (`selectLaw_mem_Icc`), each `n ≥ 1`, each rule, each measurable event `S`: `s^n ≤ P(text ∈ S) ≤ 1 - (1-s)^n`.
* **Theorem B** (`selectLaw_le_exp_mul_add`, `indist_selectLaw`, `dp_selectLaw`), `n ≥ 2`, any two rules, each real `ε`:
  `P₁(S) ≤ e^ε P₂(S) + δ_n(ε)`.
* **Theorem C** (`isLeast_hiddenDelta`), `n ≥ 2`, each real `ε`: `δ_n(ε)` is the least `δ` that is valid for all base laws and all
  pairs of rules. A base law on two texts attains it (`exists_twoTexts_eq`). This base law depends on `ε`.
* *One given base law*, `n ≥ 1`, each real `ε`. `validFor_iff`: `δ` is valid for all pairs of rules if and only if
  `1 - (1-π(S))^n - e^ε π(S)^n ≤ δ` for each measurable event `S`. `isLeast_validFor_finite`: for a finite set of texts, the least
  valid `δ` is the maximum of this expression over the events.
* *Trade-off form* (`one_le_tradeoff`), `n ≥ 1`: `α = P₂(S)` and `β = 1 - P₁(S)` satisfy `α^(1/n) + β^(1/n) ≥ 1`. The two extreme
  rules for `S` give equality (`tradeoff_pickIn`).
* *Two candidates* (`isLeast_two`): the least valid `δ` is `1 / (1 + e^ε)`.
* *Total variation*, `n ≥ 2` (`abs_selectLaw_sub_le`, `exists_twoTexts_totalVariation`): at most `1 - 2^(-(n-1))`, and attained.
* *No pure DP*, `n ≥ 2` (`hiddenDelta_pos`, `not_validForAll_pure`): `δ_n(ε) > 0` for each real `ε`, so no real `ε` is a valid
  pure-DP parameter for the class.
* *Example: the index is also released* (`indist_withIndex_iff`). Two constant rules with different indices do not look at the
  texts, but only `δ ≥ 1` is valid for them, for each base law and each real `ε`.
* **Theorem D** (`softLaw_sub_le`, `softLaw_sub_eq`, `isLeast_softLaw`), a finite set of texts, `n ≥ 1`, scores `r, r'` with values
  in `[0, a]`, each real `ε`. The candidate `i` is selected with probability proportional to `e^(r(Y_i))`. Then
  `P_r(S) - e^ε P_r'(S) ≤ U(s) - e^ε L(s)`. Here `U` and `L` are the averages of `j / (j + (n-j) e^(-a))` and `j / (j + (n-j) e^a)`
  for a binomial number `j` with the parameters `n` and `s`. Equality holds for `r = a 1_S` and `r' = a 1_(Sᶜ)`. For `a ≥ 0` the
  maximum over the events `S` is the least valid `δ`. `selectLaw_softRule` shows that softmax selection is a selection rule in the
  sense of Theorem A, and `indist_softRule` is the bound in the library form.

## The proof

*Theorem A.* If all candidates are in `S`, the selected text is in `S`. This has the probability `s^n`. Apply the same to the
complement of `S`. *Theorem B.* By Theorem A it is enough that `(1-s)^n + e^ε s^n ≥ 1 - δ_n(ε)`. Add the tangent inequalities of
`x^n` at the points `t = 1 / (1 + e^(-ε/(n-1)))` (for `1-s`) and `1 - t` (for `s`). The linear terms cancel. *Theorem C.* One rule
takes a candidate in `S` if there is one. The other rule takes a candidate outside `S` if there is one. They attain both sides of
Theorem A. Take a base law with `π(S) = 1 - t`. *Theorem D.* Fix the candidates and let `j` of them be in `S`. The total weight in `S`
is between `j` and `j e^a`, and the total weight outside `S` is between `n-j` and `(n-j) e^a`. Average over `j`, which is binomial.

## Limits

* "Exact" is a statement about the class of all rules and all base laws. For one given reward model, or a base law with a large
  atom, the loss can be much smaller. "No pure DP" is also a statement about this class. One given law on a finite set of texts
  has a finite pure parameter for all rules. By hand, not in Lean: `ln 3` for `n = 2` and the uniform law on two texts.
* This is a simple exact answer. The inequality of Theorem A is one line.
* In Theorem D the two score functions are arbitrary inside `[0, a]`. If one record changes each score by at most `d < a`, the bound
  stays valid, but it is not exact in general, and the known pure bound `2d` can be much better.
* Numerical (not in Lean), for the whole class at `δ = 10^(-5)`: one text costs `ε ≈ 11.513` for `n = 2` and `ε ≈ 37.835` for
  `n = 4`. An example for 20 texts, `n = 2`: the candidates are independent uniform numbers in `[0, 1]`, new for each text; one judge
  takes the larger number and the other judge takes the smaller number. These 20 texts cost `ε ≈ 51.31` at the same `δ`.
* Practical rule (advice, not a theorem): "the text comes from the public model" is not a privacy argument. Do not release the
  index: it can separate two judges completely. Here `n` is fixed, so the number of candidates that are not selected is always
  `n - 1`. A number of attempts that depends on private data is another mechanism and needs its own analysis. Use noise in the
  selection.

## Earlier work

* KNOWN: the object "selection rule" and the one-sided bound `P(selected ∈ A) ≤ n π(A)` (Block and Polyanskiy, arXiv 2302.04658v3,
  Lemma 29). The laws of the largest and the smallest of `n` independent draws are textbook material.
* KNOWN: softmax selection among `n` independent candidates (Soft Best-of-n, arXiv 2505.03156, Definition 2). With Gumbel noise of
  scale `σ` on the rewards it is Algorithm 1 of arXiv 2608.26324. Theorem 3.1 there gives pure `2Δ/σ`-DP for a reward with
  sensitivity `Δ`. The proof fixes the candidates, so it does not use that they are hidden. The abstract of that paper says that
  plain best-of-n gives no privacy protection; we found no theorem about this case there.
* PARTLY KNOWN: Theorem A. For a finite set of texts it follows from known conditions in speculative decoding, together with the
  complement of `S`: arXiv 2410.18234v2, Theorem 2 (two drafts), and arXiv 2502.18779v1, equation (8) (each `n`).
* FOLLOWS EASILY from Theorem A: the curve of Theorems B and C, by a maximum over `s`.
* NOT FOUND: we did not find a statement of the exact curve for the class of all judges (Theorems B and C), or of the exact value for softmax
  selection with hidden candidates (Theorem D).
* `DPLean/Selection/BestOfKPatient.lean` studies another object: there the law of one run changes with the data. Here the law of one
  candidate is public, and the selection rule changes.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DPLean

namespace HiddenCandidates

/-! ## The released text -/

section Defs

variable {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω] {n : ℕ}

/-- The law of the released text. The `n` candidates are independent with the law `π`. The rule `J` sees all candidates and the
independent extra randomness `ω` with the law `ν`, and gives the index of the selected candidate. Only the text of the selected
candidate is released. -/
noncomputable def selectLaw (π : Measure 𝒴) (ν : Measure Ω) (J : (Fin n → 𝒴) × Ω → Fin n) : Measure 𝒴 :=
  ((Measure.pi fun _ : Fin n => π).prod ν).map fun p => p.1 (J p)

/-- The law of the pair (index, text), for an observer that also sees the index. -/
noncomputable def selectLawWithIndex (π : Measure 𝒴) (ν : Measure Ω) (J : (Fin n → 𝒴) × Ω → Fin n) :
    Measure (Fin n × 𝒴) :=
  ((Measure.pi fun _ : Fin n => π).prod ν).map fun p => (J p, p.1 (J p))

/-- The number `δ_n(ε) = 1 - (1 + e^(-ε/(n-1)))^(-(n-1))`. It is used for `n ≥ 2`. -/
noncomputable def hiddenDelta (n : ℕ) (ε : ℝ) : ℝ :=
  1 - ((1 + Real.exp (-ε / ((n - 1 : ℕ) : ℝ))) ^ (n - 1))⁻¹

/-- `δ` is valid for the base law `π`: every two selection rules among `n` candidates satisfy the `(ε, δ)` inequality. The two
rules can use different extra randomness. -/
def ValidFor (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞) (π : Measure 𝒴) : Prop :=
  ∀ (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (J₁ : (Fin n → 𝒴) × Ω₁ → Fin n) (J₂ : (Fin n → 𝒴) × Ω₂ → Fin n), Measurable J₁ → Measurable J₂ →
    Indist (Curve.approx ε δ) (selectLaw π ν₂ J₂) (selectLaw π ν₁ J₁)

/-- `δ` is valid for the whole class: all base laws and all pairs of selection rules among `n` candidates. -/
def ValidForAll (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ (𝒴 : Type) [MeasurableSpace 𝒴] (π : Measure 𝒴) [IsProbabilityMeasure π], ValidFor n ε δ π

end Defs

/-! ## Theorem A: the two bounds for one rule -/

section Bounds

variable {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω] {n : ℕ}

theorem measurable_selected {J : (Fin n → 𝒴) × Ω → Fin n} (hJ : Measurable J) :
    Measurable fun p : (Fin n → 𝒴) × Ω => p.1 (J p) := by
  intro S hS
  have h : (fun p : (Fin n → 𝒴) × Ω => p.1 (J p)) ⁻¹' S =
      ⋃ i, J ⁻¹' {i} ∩ (fun p : (Fin n → 𝒴) × Ω => p.1 i) ⁻¹' S := by
    ext p; simp
  rw [h]
  exact MeasurableSet.iUnion fun i => (hJ (measurableSet_singleton i)).inter
    (((measurable_pi_apply i).comp measurable_fst) hS)

variable (π : Measure 𝒴) [IsProbabilityMeasure π] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem isProbabilityMeasure_selectLaw {J : (Fin n → 𝒴) × Ω → Fin n} (hJ : Measurable J) :
    IsProbabilityMeasure (selectLaw π ν J) :=
  ⟨by
    rw [selectLaw, Measure.map_apply (measurable_selected hJ) MeasurableSet.univ]; simp⟩

private theorem real_all_mem (S : Set 𝒴) :
    ((Measure.pi fun _ : Fin n => π).prod ν).real {p | ∀ i, p.1 i ∈ S} = π.real S ^ n := by
  have h : {p : (Fin n → 𝒴) × Ω | ∀ i, p.1 i ∈ S} = (univ.pi fun _ => S) ×ˢ univ := by
    ext p; simp
  rw [h, Measure.real, Measure.prod_prod, Measure.pi_pi]
  simp [Measure.real]

/-- **Theorem A, lower bound.** -/
theorem pow_le_selectLaw {J : (Fin n → 𝒴) × Ω → Fin n} (hJ : Measurable J) {S : Set 𝒴}
    (hS : MeasurableSet S) : π.real S ^ n ≤ (selectLaw π ν J).real S := by
  rw [← real_all_mem π ν S, selectLaw, map_measureReal_apply (measurable_selected hJ) hS]
  exact measureReal_mono fun p hp => hp _

/-- **Theorem A, upper bound.** -/
theorem selectLaw_le {J : (Fin n → 𝒴) × Ω → Fin n} (hJ : Measurable J) {S : Set 𝒴}
    (hS : MeasurableSet S) : (selectLaw π ν J).real S ≤ 1 - (1 - π.real S) ^ n := by
  have := isProbabilityMeasure_selectLaw π ν hJ
  have h := pow_le_selectLaw π ν hJ hS.compl
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at h
  linarith

/-- **Theorem A.** One released text, any `n` (for `n = 0` there is no rule), any measurable selection rule, any measurable event `S`
with `s = π(S)`:
`s^n ≤ P(selected text ∈ S) ≤ 1 - (1 - s)^n`. -/
theorem selectLaw_mem_Icc {J : (Fin n → 𝒴) × Ω → Fin n} (hJ : Measurable J) {S : Set 𝒴}
    (hS : MeasurableSet S) :
    (selectLaw π ν J).real S ∈ Icc (π.real S ^ n) (1 - (1 - π.real S) ^ n) :=
  ⟨pow_le_selectLaw π ν hJ hS, selectLaw_le π ν hJ hS⟩

end Bounds

/-! ## The one-variable inequality -/

private theorem tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (m : ℕ) :
    t ^ (m + 1) + (m + 1) * t ^ m * (x - t) ≤ x ^ (m + 1) := by
  have h := one_add_mul_le_pow (a := x / t - 1) (by have := div_nonneg hx ht.le; linarith) (m + 1)
  have h2 := mul_le_mul_of_nonneg_left h (pow_pos ht (m + 1)).le
  rw [← mul_pow] at h2
  have e1 : t * (1 + (x / t - 1)) = x := by field_simp; ring
  rw [e1] at h2
  refine le_trans (le_of_eq ?_) h2
  push_cast
  field_simp
  ring

/-- The point `a = 1 / (1 + e^(-ε/(n-1)))`, with `b = 1 - a`. -/
private noncomputable def ptA (m : ℕ) (ε : ℝ) : ℝ := (1 + Real.exp (-ε / (m : ℝ)))⁻¹

private theorem ptA_pos (m : ℕ) (ε : ℝ) : 0 < ptA m ε := by unfold ptA; positivity

private theorem one_sub_ptA (m : ℕ) (ε : ℝ) : 1 - ptA m ε = Real.exp (-ε / (m : ℝ)) * ptA m ε := by
  unfold ptA
  have : 0 < 1 + Real.exp (-ε / (m : ℝ)) := by positivity
  field_simp
  ring

private theorem ptA_lt_one (m : ℕ) (ε : ℝ) : 0 < 1 - ptA m ε := by
  rw [one_sub_ptA]; exact mul_pos (Real.exp_pos _) (ptA_pos m ε)

private theorem exp_mul_ptB_pow {m : ℕ} (hm : m ≠ 0) (ε : ℝ) :
    Real.exp ε * (1 - ptA m ε) ^ m = ptA m ε ^ m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [one_sub_ptA, mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm', ← mul_assoc, ← Real.exp_add]
  simp

private theorem hiddenDelta_succ (m : ℕ) (ε : ℝ) : hiddenDelta (m + 1) ε = 1 - ptA m ε ^ m := by
  simp [hiddenDelta, ptA]

/-- For `n ≥ 2`, `0 ≤ s ≤ 1` and each real `ε`: `1 - (1 - s)^n - e^ε s^n ≤ δ_n(ε)`. -/
theorem profile_le_hiddenDelta {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    1 - (1 - s) ^ n - Real.exp ε * s ^ n ≤ hiddenDelta n ε := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  rw [hiddenDelta_succ]
  have ha := tangent (sub_nonneg.2 h1) (ptA_pos m ε) m
  have hb := mul_le_mul_of_nonneg_left (tangent h0 (ptA_lt_one m ε) m) (Real.exp_pos ε).le
  have hab := exp_mul_ptB_pow hm ε
  have e : Real.exp ε * ((1 - ptA m ε) ^ (m + 1) + (m + 1) * (1 - ptA m ε) ^ m * (s - (1 - ptA m ε)))
      = ptA m ε ^ m * ((1 - ptA m ε) + (m + 1) * (s - (1 - ptA m ε))) := by
    rw [← hab]; ring
  rw [e] at hb
  have e2 : ptA m ε ^ (m + 1) = ptA m ε ^ m * ptA m ε := pow_succ _ _
  rw [e2] at ha
  nlinarith [ha, hb]

/-- The inequality `profile_le_hiddenDelta` is an equality at `s = 1 - 1 / (1 + e^(-ε/(n-1)))`, and `0 < s < 1`. -/
theorem exists_profile_eq_hiddenDelta {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 1 - (1 - s) ^ n - Real.exp ε * s ^ n = hiddenDelta n ε := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  refine ⟨1 - ptA m ε, ptA_lt_one m ε, by linarith [ptA_pos m ε], ?_⟩
  rw [hiddenDelta_succ, pow_succ (1 - ptA m ε), ← mul_assoc, exp_mul_ptB_pow hm]
  ring

theorem hiddenDelta_pos {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) : 0 < hiddenDelta n ε := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hiddenDelta_succ, sub_pos]
  exact pow_lt_one₀ (ptA_pos m ε).le (by linarith [ptA_lt_one m ε]) (by omega)

theorem hiddenDelta_lt_one (n : ℕ) (ε : ℝ) : hiddenDelta n ε < 1 := by
  unfold hiddenDelta
  have : 0 < ((1 + Real.exp (-ε / ((n - 1 : ℕ) : ℝ))) ^ (n - 1))⁻¹ := by positivity
  linarith

/-- Two candidates: `δ_2(ε) = 1 / (1 + e^ε)`. -/
theorem hiddenDelta_two (ε : ℝ) : hiddenDelta 2 ε = 1 / (1 + Real.exp ε) := by
  have h := Real.exp_pos ε
  simp only [hiddenDelta, Nat.add_one_sub_one, Nat.cast_one, div_one, pow_one, Real.exp_neg]
  field_simp
  ring

/-- `δ_n(0) = 1 - 2^(-(n-1))`. -/
theorem hiddenDelta_zero (n : ℕ) : hiddenDelta n 0 = 1 - ((2 : ℝ) ^ (n - 1))⁻¹ := by
  simp [hiddenDelta]; norm_num

/-! ## Theorem B: any two rules -/

private theorem indist_iff_real {Z : Type*} [MeasurableSpace Z] {P Q : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε : ℝ} {δ : ℝ≥0∞} :
    Indist (Curve.approx ε δ) P Q ↔
      ∀ S, MeasurableSet S → ENNReal.ofReal (Q.real S - Real.exp ε * P.real S) ≤ δ := by
  rw [indist_approx_iff]
  refine forall_congr' fun S => imp_congr_right fun _ => ?_
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ofReal_measureReal, ofReal_measureReal, tsub_le_iff_left]

section TwoRules

variable {𝒴 Ω₁ Ω₂ : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {n : ℕ}
variable (π : Measure 𝒴) [IsProbabilityMeasure π] (ν₁ : Measure Ω₁) [IsProbabilityMeasure ν₁]
  (ν₂ : Measure Ω₂) [IsProbabilityMeasure ν₂]

/-- The bound for one base law: for any two rules, each real `ε` and each measurable `S` with `s = π(S)`,
`P₁(S) - e^ε P₂(S) ≤ 1 - (1 - s)^n - e^ε s^n`. -/
theorem selectLaw_sub_le {J₁ : (Fin n → 𝒴) × Ω₁ → Fin n} {J₂ : (Fin n → 𝒴) × Ω₂ → Fin n}
    (h₁ : Measurable J₁) (h₂ : Measurable J₂) (ε : ℝ) {S : Set 𝒴} (hS : MeasurableSet S) :
    (selectLaw π ν₁ J₁).real S - Real.exp ε * (selectLaw π ν₂ J₂).real S ≤
      1 - (1 - π.real S) ^ n - Real.exp ε * π.real S ^ n :=
  sub_le_sub (selectLaw_le π ν₁ h₁ hS)
    (mul_le_mul_of_nonneg_left (pow_le_selectLaw π ν₂ h₂ hS) (Real.exp_pos ε).le)

/-- **Theorem B**, with real numbers. One released text, `n ≥ 2` candidates, any two selection rules, each real `ε`:
`P₁(S) ≤ e^ε P₂(S) + δ_n(ε)`. -/
theorem selectLaw_le_exp_mul_add {J₁ : (Fin n → 𝒴) × Ω₁ → Fin n} {J₂ : (Fin n → 𝒴) × Ω₂ → Fin n}
    (hn : 2 ≤ n) (h₁ : Measurable J₁) (h₂ : Measurable J₂) (ε : ℝ) {S : Set 𝒴} (hS : MeasurableSet S) :
    (selectLaw π ν₁ J₁).real S ≤ Real.exp ε * (selectLaw π ν₂ J₂).real S + hiddenDelta n ε := by
  have h := selectLaw_sub_le π ν₁ ν₂ h₁ h₂ ε hS
  have h' := profile_le_hiddenDelta hn ε (measureReal_nonneg (μ := π) (s := S)) measureReal_le_one
  linarith

/-- **Theorem B**, in the library form. The two rules are arbitrary, so the inequality also holds with the two laws exchanged. -/
theorem indist_selectLaw {J₁ : (Fin n → 𝒴) × Ω₁ → Fin n} {J₂ : (Fin n → 𝒴) × Ω₂ → Fin n}
    (hn : 2 ≤ n) (h₁ : Measurable J₁) (h₂ : Measurable J₂) (ε : ℝ) :
    Indist (Curve.approx ε (ENNReal.ofReal (hiddenDelta n ε))) (selectLaw π ν₂ J₂) (selectLaw π ν₁ J₁) := by
  have := isProbabilityMeasure_selectLaw π ν₁ h₁
  have := isProbabilityMeasure_selectLaw π ν₂ h₂
  refine indist_iff_real.2 fun S hS => ENNReal.ofReal_le_ofReal ?_
  linarith [selectLaw_le_exp_mul_add π ν₁ ν₂ hn h₁ h₂ ε hS]

/-- **Theorem B for a mechanism.** The rule `J D` depends on the private data `D`. The base law, `n` and the law of the extra
randomness are public. For **every** relation `Adj` on data sets, the released text satisfies the `(ε, δ_n(ε))` inequality,
for `n ≥ 2` and each real `ε`. For `ε ≥ 0` this is the usual `(ε, δ)`-DP. -/
theorem dp_selectLaw {𝒟 : Type*} (Adj : 𝒟 → 𝒟 → Prop) {J : 𝒟 → (Fin n → 𝒴) × Ω₁ → Fin n} (hn : 2 ≤ n)
    (hJ : ∀ D, Measurable (J D)) (ε : ℝ) :
    DP Adj (Curve.approx ε (ENNReal.ofReal (hiddenDelta n ε))) fun D => selectLaw π ν₁ (J D) :=
  fun a b _ => indist_selectLaw π ν₁ ν₁ hn (hJ b) (hJ a) ε

/-- **Trade-off form.** For `n ≥ 1`, any two rules and any event `S`, the numbers `α = P₂(S)` and `β = 1 - P₁(S)` satisfy
`α^(1/n) + β^(1/n) ≥ 1`. -/
theorem one_le_tradeoff {J₁ : (Fin n → 𝒴) × Ω₁ → Fin n} {J₂ : (Fin n → 𝒴) × Ω₂ → Fin n}
    (hn : 1 ≤ n) (h₁ : Measurable J₁) (h₂ : Measurable J₂) {S : Set 𝒴} (hS : MeasurableSet S) :
    1 ≤ (selectLaw π ν₂ J₂).real S ^ (1 / (n : ℝ)) + (1 - (selectLaw π ν₁ J₁).real S) ^ (1 / (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have key : ∀ {s t : ℝ}, 0 ≤ s → s ^ n ≤ t → s ≤ t ^ (1 / (n : ℝ)) := by
    intro s t hs h
    calc s = (s ^ n) ^ (1 / (n : ℝ)) := by rw [one_div, Real.pow_rpow_inv_natCast hs hn0]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)
  have hs1 : π.real S ≤ 1 := measureReal_le_one
  have a := key measureReal_nonneg (pow_le_selectLaw π ν₂ h₂ hS)
  have b := key (sub_nonneg.2 hs1) (by linarith [selectLaw_le π ν₁ h₁ hS] :
    (1 - π.real S) ^ n ≤ 1 - (selectLaw π ν₁ J₁).real S)
  linarith

end TwoRules

/-! ## The two extreme rules for an event -/

section Extreme

variable {𝒴 : Type*} [MeasurableSpace 𝒴] {n : ℕ}

open Classical in
/-- An index `i` with `b i = true` if there is one, and the index `0` otherwise. -/
private noncomputable def pickTrue (hn : 0 < n) (b : Fin n → Bool) : Fin n :=
  if h : ∃ i, b i = true then h.choose else ⟨0, hn⟩

open Classical in
/-- The rule that selects a candidate in `T` if there is one, and the candidate `0` otherwise. It uses no extra randomness. -/
noncomputable def pickIn (hn : 0 < n) (T : Set 𝒴) (p : (Fin n → 𝒴) × Unit) : Fin n :=
  pickTrue hn fun i => decide (p.1 i ∈ T)

theorem measurable_pickIn (hn : 0 < n) {T : Set 𝒴} (hT : MeasurableSet T) : Measurable (pickIn hn T) := by
  classical
  have h : Measurable fun p : (Fin n → 𝒴) × Unit => fun i => decide (p.1 i ∈ T) := by
    refine Measurable.of_eval fun i => ?_
    refine measurable_to_bool ?_
    have : (fun p : (Fin n → 𝒴) × Unit => decide (p.1 i ∈ T)) ⁻¹' {true} =
        (fun p : (Fin n → 𝒴) × Unit => p.1 i) ⁻¹' T := by ext p; simp
    rw [this]
    exact ((measurable_pi_apply i).comp measurable_fst) hT
  exact (measurable_of_finite (pickTrue hn)).comp h

omit [MeasurableSpace 𝒴] in
theorem pickIn_mem_iff (hn : 0 < n) (T : Set 𝒴) (p : (Fin n → 𝒴) × Unit) :
    p.1 (pickIn hn T p) ∈ T ↔ ∃ i, p.1 i ∈ T := by
  classical
  refine ⟨fun h => ⟨_, h⟩, fun h => ?_⟩
  have h' : ∃ i, decide (p.1 i ∈ T) = true := by simpa using h
  have := h'.choose_spec
  rw [pickIn, pickTrue, dite_eq_left h']
  simpa using this

variable (π : Measure 𝒴) [IsProbabilityMeasure π]

/-- The rule "a candidate in `S` if possible" gives the event `S` the probability `1 - (1 - π(S))^n`. -/
theorem selectLaw_pickIn (hn : 0 < n) {S : Set 𝒴} (hS : MeasurableSet S) :
    (selectLaw π (Measure.dirac ()) (pickIn hn S)).real S = 1 - (1 - π.real S) ^ n := by
  have hm := measurable_pickIn hn hS
  have := isProbabilityMeasure_selectLaw π (Measure.dirac ()) hm
  have h : (selectLaw π (Measure.dirac ()) (pickIn hn S)).real Sᶜ = π.real Sᶜ ^ n := by
    rw [selectLaw, map_measureReal_apply (measurable_selected hm) hS.compl, ← real_all_mem π (Measure.dirac ())]
    congr 1
    ext p
    simp [pickIn_mem_iff]
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at h
  linarith

/-- The rule "a candidate outside `S` if possible" gives the event `S` the probability `π(S)^n`. -/
theorem selectLaw_pickIn_compl (hn : 0 < n) {S : Set 𝒴} (hS : MeasurableSet S) :
    (selectLaw π (Measure.dirac ()) (pickIn hn Sᶜ)).real S = π.real S ^ n := by
  have := isProbabilityMeasure_selectLaw π (Measure.dirac ()) (measurable_pickIn hn hS.compl)
  have h := selectLaw_pickIn π hn hS.compl
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS, sub_sub_cancel] at h
  linarith

/-- The two extreme rules for `S` attain the bound `selectLaw_sub_le`. -/
theorem selectLaw_pickIn_sub (hn : 0 < n) (ε : ℝ) {S : Set 𝒴} (hS : MeasurableSet S) :
    (selectLaw π (Measure.dirac ()) (pickIn hn S)).real S -
        Real.exp ε * (selectLaw π (Measure.dirac ()) (pickIn hn Sᶜ)).real S =
      1 - (1 - π.real S) ^ n - Real.exp ε * π.real S ^ n := by
  rw [selectLaw_pickIn π hn hS, selectLaw_pickIn_compl π hn hS]

/-- The two extreme rules for `S` give equality in `one_le_tradeoff`. -/
theorem tradeoff_pickIn (hn : 0 < n) {S : Set 𝒴} (hS : MeasurableSet S) :
    (selectLaw π (Measure.dirac ()) (pickIn hn Sᶜ)).real S ^ (1 / (n : ℝ)) +
      (1 - (selectLaw π (Measure.dirac ()) (pickIn hn S)).real S) ^ (1 / (n : ℝ)) = 1 := by
  have hs1 : π.real S ≤ 1 := measureReal_le_one
  rw [selectLaw_pickIn π hn hS, selectLaw_pickIn_compl π hn hS, sub_sub_cancel, one_div,
    Real.pow_rpow_inv_natCast measureReal_nonneg hn.ne', Real.pow_rpow_inv_natCast (sub_nonneg.2 hs1) hn.ne']
  ring

/-- **The exact condition for one base law**, any measurable space, `n ≥ 1`, each real `ε`: `δ` is valid for all pairs of rules
if and only if `1 - (1 - π(S))^n - e^ε π(S)^n ≤ δ` for each measurable event `S`. -/
theorem validFor_iff (hn : 0 < n) (ε : ℝ) (δ : ℝ≥0∞) :
    ValidFor n ε δ π ↔ ∀ S, MeasurableSet S →
      ENNReal.ofReal (1 - (1 - π.real S) ^ n - Real.exp ε * π.real S ^ n) ≤ δ := by
  constructor
  · intro h S hS
    have m₁ := measurable_pickIn hn hS
    have m₂ := measurable_pickIn hn hS.compl
    have := isProbabilityMeasure_selectLaw π (Measure.dirac ()) m₁
    have := isProbabilityMeasure_selectLaw π (Measure.dirac ()) m₂
    have := indist_iff_real.1 (h Unit Unit (Measure.dirac ()) (Measure.dirac ()) _ _ m₁ m₂) S hS
    rwa [selectLaw_pickIn_sub π hn ε hS] at this
  · intro h Ω₁ Ω₂ _ _ ν₁ ν₂ _ _ J₁ J₂ h₁ h₂
    have := isProbabilityMeasure_selectLaw π ν₁ h₁
    have := isProbabilityMeasure_selectLaw π ν₂ h₂
    exact indist_iff_real.2 fun S hS =>
      (ENNReal.ofReal_le_ofReal (selectLaw_sub_le π ν₁ ν₂ h₁ h₂ ε hS)).trans (h S hS)

/-- **The exact value for a finite set of texts**, `n ≥ 1`, each real `ε`: the least valid `δ` for the base law `π` is the maximum
of `1 - (1 - π(S))^n - e^ε π(S)^n` over the events `S`. -/
theorem isLeast_validFor_finite [Fintype 𝒴] [MeasurableSingletonClass 𝒴] (hn : 0 < n) (ε : ℝ) :
    IsLeast {δ | ValidFor n ε δ π} (ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
      fun S : Finset 𝒴 => 1 - (1 - π.real S) ^ n - Real.exp ε * π.real S ^ n)) := by
  classical
  constructor
  · refine (validFor_iff π hn ε _).2 fun S _ => ENNReal.ofReal_le_ofReal ?_
    have := Finset.le_sup' (fun S : Finset 𝒴 => 1 - (1 - π.real S) ^ n - Real.exp ε * π.real S ^ n)
      (Finset.mem_univ S.toFinite.toFinset)
    rwa [Set.Finite.coe_toFinset] at this
  · intro δ hδ
    obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Finset 𝒴))
      fun S : Finset 𝒴 => 1 - (1 - π.real S) ^ n - Real.exp ε * π.real S ^ n
    rw [hS]
    exact (validFor_iff π hn ε δ).1 hδ S S.measurableSet

end Extreme

/-! ## Theorem C: the exact value for the class -/

/-- The base law on two texts with the mass `s` at `true`. -/
noncomputable def twoTexts (s : ℝ) : Measure Bool :=
  ENNReal.ofReal s • Measure.dirac true + ENNReal.ofReal (1 - s) • Measure.dirac false

theorem isProbabilityMeasure_twoTexts {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : IsProbabilityMeasure (twoTexts s) :=
  ⟨by simp [twoTexts, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]⟩

theorem twoTexts_true {s : ℝ} (h0 : 0 ≤ s) : (twoTexts s).real {true} = s := by
  simp [twoTexts, Measure.real, h0]

/-- **Theorem C, the pair that attains the bound.** For each `n ≥ 2` and each real `ε` there is a base law on two texts such that
the two extreme rules for the event `{true}` satisfy `P₁(S) = e^ε P₂(S) + δ_n(ε)`. The base law depends on `ε`. -/
theorem exists_twoTexts_eq {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (selectLaw (twoTexts s) (Measure.dirac ()) (pickIn (n := n) (by omega) {true})).real {true} =
        Real.exp ε * (selectLaw (twoTexts s) (Measure.dirac ()) (pickIn (n := n) (by omega) {true}ᶜ)).real {true} +
          hiddenDelta n ε := by
  obtain ⟨s, h0, h1, h⟩ := exists_profile_eq_hiddenDelta hn ε
  refine ⟨s, h0, h1, ?_⟩
  have := isProbabilityMeasure_twoTexts h0.le h1.le
  have e := selectLaw_pickIn_sub (n := n) (twoTexts s) (by omega) ε (measurableSet_singleton true)
  rw [twoTexts_true h0.le, h] at e
  linarith

/-- **Theorem C.** For each `n ≥ 2` and each real `ε`, the number `δ_n(ε)` is the least `δ` that is valid for all base laws and
all pairs of selection rules. -/
theorem isLeast_hiddenDelta {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    IsLeast {δ | ValidForAll n ε δ} (ENNReal.ofReal (hiddenDelta n ε)) := by
  constructor
  · intro 𝒴 _ π _ Ω₁ Ω₂ _ _ ν₁ ν₂ _ _ J₁ J₂ h₁ h₂
    exact indist_selectLaw π ν₁ ν₂ hn h₁ h₂ ε
  · intro δ hδ
    obtain ⟨s, h0, h1, h⟩ := exists_profile_eq_hiddenDelta hn ε
    have := isProbabilityMeasure_twoTexts h0.le h1.le
    have := (validFor_iff (twoTexts s) (by omega) ε δ).1 (hδ Bool (twoTexts s)) {true} (measurableSet_singleton true)
    rwa [twoTexts_true h0.le, h] at this

/-! ## Corollaries -/

/-- Two candidates: the least valid `δ` is `1 / (1 + e^ε)`, for each real `ε`. -/
theorem isLeast_two (ε : ℝ) : IsLeast {δ | ValidForAll 2 ε δ} (ENNReal.ofReal (1 / (1 + Real.exp ε))) := by
  rw [← hiddenDelta_two]; exact isLeast_hiddenDelta le_rfl ε

/-- Total variation, upper bound: for `n ≥ 2` and any two rules, `|P₁(S) - P₂(S)| ≤ 1 - 2^(-(n-1))`. -/
theorem abs_selectLaw_sub_le {𝒴 Ω₁ Ω₂ : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {n : ℕ}
    (π : Measure 𝒴) [IsProbabilityMeasure π] (ν₁ : Measure Ω₁) [IsProbabilityMeasure ν₁]
    (ν₂ : Measure Ω₂) [IsProbabilityMeasure ν₂] {J₁ : (Fin n → 𝒴) × Ω₁ → Fin n} {J₂ : (Fin n → 𝒴) × Ω₂ → Fin n}
    (hn : 2 ≤ n) (h₁ : Measurable J₁) (h₂ : Measurable J₂) {S : Set 𝒴} (hS : MeasurableSet S) :
    |(selectLaw π ν₁ J₁).real S - (selectLaw π ν₂ J₂).real S| ≤ 1 - ((2 : ℝ) ^ (n - 1))⁻¹ := by
  have a := selectLaw_le_exp_mul_add π ν₁ ν₂ hn h₁ h₂ 0 hS
  have b := selectLaw_le_exp_mul_add π ν₂ ν₁ hn h₂ h₁ 0 hS
  rw [hiddenDelta_zero, Real.exp_zero] at a b
  rw [abs_le]; constructor <;> linarith

/-- Total variation, attained: for `n ≥ 2` there are a base law on two texts and two rules with
`P₁(S) - P₂(S) = 1 - 2^(-(n-1))` for the event `S = {true}`. -/
theorem exists_twoTexts_totalVariation {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (selectLaw (twoTexts s) (Measure.dirac ()) (pickIn (n := n) (by omega) {true})).real {true} -
        (selectLaw (twoTexts s) (Measure.dirac ()) (pickIn (n := n) (by omega) {true}ᶜ)).real {true} =
          1 - ((2 : ℝ) ^ (n - 1))⁻¹ := by
  obtain ⟨s, h0, h1, h⟩ := exists_twoTexts_eq hn 0
  refine ⟨s, h0, h1, ?_⟩
  rw [hiddenDelta_zero, Real.exp_zero] at h
  linarith

/-- No real number `ε` is a valid pure-DP parameter for the class, for each `n ≥ 2`. The base law in the proof depends on `ε`. -/
theorem not_validForAll_pure {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) : ¬ ValidForAll n ε 0 := fun h => by
  have := (isLeast_hiddenDelta hn ε).2 h
  exact absurd (hiddenDelta_pos hn ε) (not_lt.2 (ENNReal.ofReal_eq_zero.1 (le_antisymm this bot_le)))

/-- **Example: the index is also released.** The rules "always candidate `i`" and "always candidate `j`", with `i ≠ j`, do not look
at the texts. For an observer of the pair (index, text), only `δ ≥ 1` is valid, for each base law and each real `ε`. -/
theorem indist_withIndex_iff {𝒴 : Type*} [MeasurableSpace 𝒴] {n : ℕ} (π : Measure 𝒴) [IsProbabilityMeasure π]
    {i j : Fin n} (hij : i ≠ j) (ε : ℝ) (δ : ℝ≥0∞) :
    Indist (Curve.approx ε δ) (selectLawWithIndex π (Measure.dirac ()) fun _ => j)
      (selectLawWithIndex π (Measure.dirac ()) fun _ => i) ↔ 1 ≤ δ := by
  have hm : ∀ k : Fin n, Measurable fun p : (Fin n → 𝒴) × Unit => (k, p.1 k) := fun k =>
    measurable_const.prodMk ((measurable_pi_apply k).comp measurable_fst)
  constructor
  · intro h
    have hS : MeasurableSet ((Prod.fst : Fin n × 𝒴 → Fin n) ⁻¹' {i}) := measurable_fst (measurableSet_singleton i)
    have := h hS
    rw [Curve.approx_apply, selectLawWithIndex, selectLawWithIndex, Measure.map_apply (hm i) hS,
      Measure.map_apply (hm j) hS] at this
    simpa [preimage_preimage, hij.symm] using this
  · intro h S hS
    rw [Curve.approx_apply, selectLawWithIndex, selectLawWithIndex, Measure.map_apply (hm i) hS]
    exact prob_le_one.trans (h.trans le_add_self)

/-! ## Theorem D: softmax selection for a finite set of texts -/

section Softmax

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {n : ℕ}

/-- The law of the released text for softmax selection. The candidates `x_1, …, x_n` are independent with the mass function `p`,
and the candidate `i` is selected with probability `e^(r(x_i)) / ∑_k e^(r(x_k))`. -/
noncomputable def softLaw (n : ℕ) (p r : 𝒴 → ℝ) (y : 𝒴) : ℝ :=
  ∑ x : Fin n → 𝒴, (∏ i, p (x i)) *
    ((∑ i, if x i = y then Real.exp (r (x i)) else 0) / ∑ i, Real.exp (r (x i)))

/-- The average `∑_j C(n,j) s^j (1-s)^(n-j) · j / (j + (n-j) c)` over the binomial law with the parameters `n` and `s`. -/
noncomputable def softAvg (n : ℕ) (c s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (s ^ j * (1 - s) ^ (n - j) * (j / (j + (n - j) * c)))

/-- `U(s)`: the binomial average of `j / (j + (n-j) e^(-a))`. -/
noncomputable def softUpper (n : ℕ) (a s : ℝ) : ℝ := softAvg n (Real.exp (-a)) s

/-- `L(s)`: the binomial average of `j / (j + (n-j) e^a)`. -/
noncomputable def softLower (n : ℕ) (a s : ℝ) : ℝ := softAvg n (Real.exp a) s

/-- The number of candidates in `S`. -/
private def cnt (S : Finset 𝒴) (x : Fin n → 𝒴) : ℕ := (Finset.univ.filter fun i => x i ∈ S).card

private theorem sum_softLaw (p r : 𝒴 → ℝ) (S : Finset 𝒴) :
    ∑ y ∈ S, softLaw n p r y = ∑ x : Fin n → 𝒴, (∏ i, p (x i)) *
      ((∑ i, if x i ∈ S then Real.exp (r (x i)) else 0) / ∑ i, Real.exp (r (x i))) := by
  unfold softLaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
  simp

/-- The mass of the tuples with `j` entries in `S` is binomial. -/
private theorem sum_prod_mul_cnt {p : 𝒴 → ℝ} (hp : ∑ y, p y = 1) (S : Finset 𝒴) (f : ℕ → ℝ) :
    ∑ x : Fin n → 𝒴, (∏ i, p (x i)) * f (cnt S x) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        ((∑ y ∈ S, p y) ^ j * (1 - ∑ y ∈ S, p y) ^ (n - j) * f j) := by
  have hc : ∑ y ∈ Sᶜ, p y = 1 - ∑ y ∈ S, p y := by
    rw [← hp, ← Finset.sum_add_sum_compl S p]; ring
  have fib : ∀ T : Finset (Fin n),
      ∑ x : Fin n → 𝒴 with (Finset.univ.filter fun i => x i ∈ S) = T, (∏ i, p (x i)) =
        (∑ y ∈ S, p y) ^ T.card * (1 - ∑ y ∈ S, p y) ^ (n - T.card) := by
    intro T
    have h1 : (Finset.univ.filter fun x : Fin n → 𝒴 => (Finset.univ.filter fun i => x i ∈ S) = T) =
        Fintype.piFinset fun i => if i ∈ T then S else Sᶜ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
      refine forall_congr' fun i => ?_
      by_cases h : i ∈ T <;> simp [h]
    rw [h1, ← Finset.prod_univ_sum (fun i => if i ∈ T then S else Sᶜ) fun _ y => p y]
    have h2 : ∀ i, ∑ y ∈ (if i ∈ T then S else Sᶜ), p y =
        if i ∈ T then ∑ y ∈ S, p y else 1 - ∑ y ∈ S, p y := by
      intro i; split_ifs <;> simp [hc]
    simp_rw [h2]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · simp
    · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; simp
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun x : Fin n → 𝒴 => Finset.univ.filter fun i => x i ∈ S)]
  have h3 : ∀ T : Finset (Fin n),
      ∑ x : Fin n → 𝒴 with (Finset.univ.filter fun i => x i ∈ S) = T, (∏ i, p (x i)) * f (cnt S x) =
        (fun j => (∑ y ∈ S, p y) ^ j * (1 - ∑ y ∈ S, p y) ^ (n - j) * f j) T.card := by
    intro T
    simp only
    rw [← fib T, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [cnt, (Finset.mem_filter.1 hx).2]
  simp_rw [h3]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun j => (∑ y ∈ S, p y) ^ j * (1 - ∑ y ∈ S, p y) ^ (n - j) * f j)]
  simp

private theorem sum_prod_mul_ratio {p : 𝒴 → ℝ} (hp : ∑ y, p y = 1) (S : Finset 𝒴) (c : ℝ) :
    ∑ x : Fin n → 𝒴, (∏ i, p (x i)) * ((cnt S x : ℝ) / (cnt S x + (n - cnt S x) * c)) =
      softAvg n c (∑ y ∈ S, p y) :=
  sum_prod_mul_cnt hp S fun j => (j : ℝ) / (j + (n - j) * c)

omit [Fintype 𝒴] in
private theorem cnt_le (S : Finset 𝒴) (x : Fin n → 𝒴) : cnt S x ≤ n := by
  simpa [cnt] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i => x i ∈ S

omit [Fintype 𝒴] in
private theorem sum_in (S : Finset 𝒴) (x : Fin n → 𝒴) (c : ℝ) :
    (∑ i, if x i ∈ S then c else 0) = cnt S x * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt]

omit [Fintype 𝒴] in
private theorem sum_out (S : Finset 𝒴) (x : Fin n → 𝒴) (c : ℝ) :
    (∑ i, if x i ∈ S then 0 else c) = (n - cnt S x) * c := by
  have h : ∀ i, (if x i ∈ S then 0 else c) = c - if x i ∈ S then c else 0 := by
    intro i; split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_sub_distrib, sum_in]
  simp; ring

omit [Fintype 𝒴] in
private theorem sum_split (S : Finset 𝒴) (x : Fin n → 𝒴) (r : 𝒴 → ℝ) :
    ∑ i, Real.exp (r (x i)) = (∑ i, if x i ∈ S then Real.exp (r (x i)) else 0) +
      ∑ i, if x i ∈ S then 0 else Real.exp (r (x i)) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

omit [Fintype 𝒴] in
private theorem den_pos (hn : 1 ≤ n) (S : Finset 𝒴) (x : Fin n → 𝒴) {c : ℝ} (hc : 0 < c) :
    0 < (cnt S x : ℝ) + (n - cnt S x) * c := by
  have h : (cnt S x : ℝ) ≤ n := by exact_mod_cast cnt_le S x
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases (Nat.cast_nonneg (α := ℝ) (cnt S x)).eq_or_lt with h0 | h0
  · rw [← h0]; nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hc.le]

omit [Fintype 𝒴] in
/-- The pointwise bounds: for fixed candidates, the number of candidates in `S` gives two bounds on the selection probability of `S`. -/
private theorem ratio_bounds (hn : 1 ≤ n) {a : ℝ} {r : 𝒴 → ℝ} (h0 : ∀ y, 0 ≤ r y) (h1 : ∀ y, r y ≤ a)
    (S : Finset 𝒴) (x : Fin n → 𝒴) :
    (∑ i, if x i ∈ S then Real.exp (r (x i)) else 0) / ∑ i, Real.exp (r (x i)) ≤
        (cnt S x : ℝ) / (cnt S x + (n - cnt S x) * Real.exp (-a)) ∧
      (cnt S x : ℝ) / (cnt S x + (n - cnt S x) * Real.exp a) ≤
        (∑ i, if x i ∈ S then Real.exp (r (x i)) else 0) / ∑ i, Real.exp (r (x i)) := by
  have hT : 0 < ∑ i, Real.exp (r (x i)) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have dm := den_pos hn S x (Real.exp_pos (-a))
  have dp := den_pos hn S x (Real.exp_pos a)
  have e1 : ∀ y, 1 ≤ Real.exp (r y) := fun y => Real.one_le_exp (h0 y)
  have e2 : ∀ y, Real.exp (r y) ≤ Real.exp a := fun y => Real.exp_le_exp.2 (h1 y)
  have A1 : (cnt S x : ℝ) * 1 ≤ ∑ i, if x i ∈ S then Real.exp (r (x i)) else 0 := by
    rw [← sum_in]; exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp [e1]
  have A2 : (∑ i, if x i ∈ S then Real.exp (r (x i)) else 0) ≤ cnt S x * Real.exp a := by
    rw [← sum_in]; exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp [h1]
  have B1 : ((n : ℝ) - cnt S x) * 1 ≤ ∑ i, if x i ∈ S then 0 else Real.exp (r (x i)) := by
    rw [← sum_out]; exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp [e1]
  have B2 : (∑ i, if x i ∈ S then 0 else Real.exp (r (x i))) ≤ (n - cnt S x) * Real.exp a := by
    rw [← sum_out]; exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp [h1]
  rw [sum_split S x r] at hT ⊢
  set A := ∑ i, if x i ∈ S then Real.exp (r (x i)) else 0
  set B := ∑ i, if x i ∈ S then 0 else Real.exp (r (x i))
  have hj : (0 : ℝ) ≤ cnt S x := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ n - cnt S x := sub_nonneg.2 (by exact_mod_cast cnt_le S x)
  constructor
  · rw [div_le_div_iff₀ hT dm]
    have t1 : A * Real.exp (-a) ≤ cnt S x := by
      calc A * Real.exp (-a) ≤ cnt S x * Real.exp a * Real.exp (-a) := by gcongr
        _ = cnt S x := by rw [mul_assoc, ← Real.exp_add]; simp
    have t2 := mul_le_mul_of_nonneg_right t1 hk
    have t3 := mul_le_mul_of_nonneg_left B1 hj
    nlinarith
  · rw [div_le_div_iff₀ dp hT]
    have t2 := mul_le_mul_of_nonneg_left B2 hj
    have t3 := mul_le_mul_of_nonneg_right A1 (mul_nonneg hk (Real.exp_pos a).le)
    nlinarith

/-- One rule: for `n ≥ 1` and scores with values in `[0, a]`, `L(s) ≤ P(S) ≤ U(s)` with `s = π(S)`. -/
theorem softLaw_mem_Icc (hn : 1 ≤ n) {p : 𝒴 → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) {a : ℝ} {r : 𝒴 → ℝ}
    (h0 : ∀ y, 0 ≤ r y) (h1 : ∀ y, r y ≤ a) (S : Finset 𝒴) :
    ∑ y ∈ S, softLaw n p r y ∈ Icc (softLower n a (∑ y ∈ S, p y)) (softUpper n a (∑ y ∈ S, p y)) := by
  rw [sum_softLaw, softLower, softUpper, ← sum_prod_mul_ratio hp, ← sum_prod_mul_ratio hp]
  have hw : ∀ x : Fin n → 𝒴, 0 ≤ ∏ i, p (x i) := fun x => Finset.prod_nonneg fun i _ => hp0 _
  exact ⟨Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ratio_bounds hn h0 h1 S x).2 (hw x),
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ratio_bounds hn h0 h1 S x).1 (hw x)⟩

/-- **Theorem D, the bound.** One released text, a finite set of texts, `n ≥ 1`, scores `r, r'` with values in `[0, a]`, any event
`S`, each real `ε`. -/
theorem softLaw_sub_le (hn : 1 ≤ n) {p : 𝒴 → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) {a : ℝ} {r r' : 𝒴 → ℝ}
    (h0 : ∀ y, 0 ≤ r y) (h1 : ∀ y, r y ≤ a) (h0' : ∀ y, 0 ≤ r' y) (h1' : ∀ y, r' y ≤ a) (S : Finset 𝒴) (ε : ℝ) :
    ∑ y ∈ S, softLaw n p r y - Real.exp ε * ∑ y ∈ S, softLaw n p r' y ≤
      softUpper n a (∑ y ∈ S, p y) - Real.exp ε * softLower n a (∑ y ∈ S, p y) :=
  sub_le_sub (softLaw_mem_Icc hn hp0 hp h0 h1 S).2
    (mul_le_mul_of_nonneg_left (softLaw_mem_Icc hn hp0 hp h0' h1' S).1 (Real.exp_pos ε).le)

/-- The score `a` on `S` and `0` outside `S` gives `P(S) = U(π(S))`. -/
theorem sum_softLaw_indicator {p : 𝒴 → ℝ} (hp : ∑ y, p y = 1) (a : ℝ) (S : Finset 𝒴) :
    ∑ y ∈ S, softLaw n p (fun y => if y ∈ S then a else 0) y = softUpper n a (∑ y ∈ S, p y) := by
  rw [sum_softLaw, softUpper, ← sum_prod_mul_ratio hp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have es := sum_split S x fun y => if y ∈ S then a else 0
  have e1 : (∑ i, if x i ∈ S then Real.exp (if x i ∈ S then a else 0) else 0) = cnt S x * Real.exp a := by
    rw [← sum_in]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  have e2 : (∑ i, if x i ∈ S then 0 else Real.exp (if x i ∈ S then a else 0)) = (n - cnt S x) * 1 := by
    rw [← sum_out]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [es, e1, e2, Real.exp_neg]
  congr 1
  rw [← mul_div_mul_right (cnt S x : ℝ) _ (Real.exp_pos a).ne']
  congr 1
  have := (Real.exp_pos a).ne'
  field_simp

/-- The score `0` on `S` and `a` outside `S` gives `P(S) = L(π(S))`. -/
theorem sum_softLaw_indicator_compl {p : 𝒴 → ℝ} (hp : ∑ y, p y = 1) (a : ℝ) (S : Finset 𝒴) :
    ∑ y ∈ S, softLaw n p (fun y => if y ∈ S then 0 else a) y = softLower n a (∑ y ∈ S, p y) := by
  rw [sum_softLaw, softLower, ← sum_prod_mul_ratio hp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have es := sum_split S x fun y => if y ∈ S then 0 else a
  have e1 : (∑ i, if x i ∈ S then Real.exp (if x i ∈ S then 0 else a) else 0) = cnt S x * 1 := by
    rw [← sum_in]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have e2 : (∑ i, if x i ∈ S then 0 else Real.exp (if x i ∈ S then 0 else a)) =
      (n - cnt S x) * Real.exp a := by
    rw [← sum_out]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  rw [es, e1, e2, mul_one]

/-- **Theorem D, equality** for `r = a 1_S` and `r' = a 1_(Sᶜ)`. -/
theorem softLaw_sub_eq {p : 𝒴 → ℝ} (hp : ∑ y, p y = 1) (a : ℝ) (S : Finset 𝒴) (ε : ℝ) :
    ∑ y ∈ S, softLaw n p (fun y => if y ∈ S then a else 0) y -
        Real.exp ε * ∑ y ∈ S, softLaw n p (fun y => if y ∈ S then 0 else a) y =
      softUpper n a (∑ y ∈ S, p y) - Real.exp ε * softLower n a (∑ y ∈ S, p y) := by
  rw [sum_softLaw_indicator hp, sum_softLaw_indicator_compl hp]

/-- **Theorem D, exact value.** For a mass function `p` on a finite set of texts, `n ≥ 1`, `a ≥ 0` and each real `ε`, the maximum of
`U(π(S)) - e^ε L(π(S))` over the events `S` is the least `δ` such that `P_r(S) ≤ e^ε P_r'(S) + δ` for all scores `r, r'` with
values in `[0, a]` and all events `S`. -/
theorem isLeast_softLaw (hn : 1 ≤ n) {p : 𝒴 → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) {a : ℝ} (ha : 0 ≤ a) (ε : ℝ) :
    IsLeast {δ : ℝ | ∀ r r' : 𝒴 → ℝ, (∀ y, r y ∈ Icc 0 a) → (∀ y, r' y ∈ Icc 0 a) → ∀ S : Finset 𝒴,
        ∑ y ∈ S, softLaw n p r y ≤ Real.exp ε * ∑ y ∈ S, softLaw n p r' y + δ}
      (Finset.univ.sup' Finset.univ_nonempty fun S : Finset 𝒴 =>
        softUpper n a (∑ y ∈ S, p y) - Real.exp ε * softLower n a (∑ y ∈ S, p y)) := by
  constructor
  · intro r r' h h' S
    have a1 := softLaw_sub_le hn hp0 hp (fun y => (h y).1) (fun y => (h y).2) (fun y => (h' y).1)
      (fun y => (h' y).2) S ε
    have a2 := Finset.le_sup' (fun S : Finset 𝒴 =>
      softUpper n a (∑ y ∈ S, p y) - Real.exp ε * softLower n a (∑ y ∈ S, p y)) (Finset.mem_univ S)
    linarith
  · intro δ hδ
    refine Finset.sup'_le _ _ fun S _ => ?_
    rw [← softLaw_sub_eq hp a S ε]
    have := hδ (fun y => if y ∈ S then a else 0) (fun y => if y ∈ S then 0 else a)
      (fun y => by split_ifs <;> simp [ha]) (fun y => by split_ifs <;> simp [ha]) S
    linarith

end Softmax

/-! ## Softmax selection is a selection rule -/

section SoftRule

variable {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {n : ℕ}

/-- The softmax law of the index for the candidates `x`. -/
noncomputable def softIndex (r : 𝒴 → ℝ) (x : Fin n → 𝒴) : Measure (Fin n) :=
  ∑ i, ENNReal.ofReal (Real.exp (r (x i)) / ∑ k, Real.exp (r (x k))) • Measure.dirac i

/-- The extra randomness of softmax selection: for each possible tuple `x` of candidates, one independent index with the softmax
law for `x`. -/
noncomputable def softNoise (r : 𝒴 → ℝ) : Measure ((Fin n → 𝒴) → Fin n) := by
  classical exact Measure.pi fun x => softIndex r x

/-- The softmax rule: read the index that belongs to the candidates. -/
def softRule (p : (Fin n → 𝒴) × ((Fin n → 𝒴) → Fin n)) : Fin n := p.2 p.1

omit [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] in
theorem isProbabilityMeasure_softIndex (hn : 1 ≤ n) (r : 𝒴 → ℝ) (x : Fin n → 𝒴) :
    IsProbabilityMeasure (softIndex r x) := by
  have hT : 0 < ∑ i, Real.exp (r (x i)) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  constructor
  simp only [softIndex, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.sum_div, div_self hT.ne', ENNReal.ofReal_one]

omit [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] in
theorem isProbabilityMeasure_softNoise (hn : 1 ≤ n) (r : 𝒴 → ℝ) :
    IsProbabilityMeasure (softNoise (n := n) r) := by
  have := isProbabilityMeasure_softIndex hn r
  unfold softNoise
  infer_instance

theorem measurable_softRule : Measurable (softRule : (Fin n → 𝒴) × ((Fin n → 𝒴) → Fin n) → Fin n) := by
  classical exact measurable_of_finite _

/-- `softLaw` is the law `selectLaw` of a selection rule in the sense of Theorems A and B. -/
theorem selectLaw_softRule [DecidableEq 𝒴] (hn : 1 ≤ n) (π : Measure 𝒴) [IsProbabilityMeasure π] (r : 𝒴 → ℝ)
    (S : Finset 𝒴) :
    (selectLaw π (softNoise r) (softRule (n := n))).real S = ∑ y ∈ S, softLaw n (fun y => π.real {y}) r y := by
  have := isProbabilityMeasure_softIndex hn r
  have := isProbabilityMeasure_softNoise hn r
  have hS : MeasurableSet (S : Set 𝒴) := S.measurableSet
  have hm := measurable_selected (measurable_softRule (𝒴 := 𝒴) (n := n))
  rw [sum_softLaw, Measure.real, selectLaw, Measure.map_apply hm hS, Measure.prod_apply (hm hS), lintegral_fintype,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, mul_comm]
  congr 1
  · rw [Measure.pi_singleton, ENNReal.toReal_prod]; rfl
  · have h1 : Prod.mk x ⁻¹' ((fun p : (Fin n → 𝒴) × ((Fin n → 𝒴) → Fin n) => p.1 (softRule p)) ⁻¹' (S : Set 𝒴)) =
        Function.eval x ⁻¹' {i | x i ∈ S} := by ext ω; simp [softRule]
    have h2 : softNoise r (Function.eval x ⁻¹' {i | x i ∈ S}) = softIndex r x {i | x i ∈ S} := by
      unfold softNoise
      exact (measurePreserving_eval (fun x : Fin n → 𝒴 => softIndex r x) x).measure_preimage
        (Set.toFinite _).measurableSet.nullMeasurableSet
    rw [h1, h2]
    simp only [softIndex, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : 0 ≤ Real.exp (r (x i)) / ∑ k, Real.exp (r (x k)) := by positivity
    by_cases h : x i ∈ S <;> simp [h, this]

/-- **Theorem D in the library form.** A finite set of texts, `n ≥ 1`, scores `r, r'` with values in `[0, a]`, each real `ε`, and any
`δ` with `U(π(S)) - e^ε L(π(S)) ≤ δ` for each event `S`. -/
theorem indist_softRule (hn : 1 ≤ n) (π : Measure 𝒴) [IsProbabilityMeasure π] {a : ℝ} {r r' : 𝒴 → ℝ}
    (h : ∀ y, r y ∈ Icc 0 a) (h' : ∀ y, r' y ∈ Icc 0 a) (ε : ℝ) {δ : ℝ}
    (hδ : ∀ S : Finset 𝒴, softUpper n a (π.real S) - Real.exp ε * softLower n a (π.real S) ≤ δ) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (selectLaw π (softNoise r') (softRule (n := n)))
      (selectLaw π (softNoise r) (softRule (n := n))) := by
  classical
  have := isProbabilityMeasure_softNoise (n := n) hn r
  have := isProbabilityMeasure_softNoise (n := n) hn r'
  have := isProbabilityMeasure_selectLaw π (softNoise r) (measurable_softRule (𝒴 := 𝒴) (n := n))
  have := isProbabilityMeasure_selectLaw π (softNoise r') (measurable_softRule (𝒴 := 𝒴) (n := n))
  refine indist_iff_real.2 fun S _ => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨T, rfl⟩ : ∃ T : Finset 𝒴, (T : Set 𝒴) = S := ⟨S.toFinite.toFinset, by simp⟩
  rw [selectLaw_softRule hn, selectLaw_softRule hn]
  have hs : ∀ T : Finset 𝒴, ∑ y ∈ T, π.real {y} = π.real T := fun T => by simp
  have hp : ∑ y, π.real {y} = 1 := by rw [hs]; simp
  have := softLaw_sub_le hn (p := fun y => π.real {y}) (fun _ => measureReal_nonneg) hp (fun y => (h y).1)
    (fun y => (h y).2) (fun y => (h' y).1) (fun y => (h' y).2) T ε
  rw [hs] at this
  exact this.trans (hδ T)

end SoftRule

end HiddenCandidates

end DPLean
