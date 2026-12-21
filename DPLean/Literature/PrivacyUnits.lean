import DPLean.Core.GaussianTight
import DPLean.Paper.Result6Gauss

/-!
# Literature: results about the privacy unit

This file fits published results about the *privacy unit* (record, user, attribute,
silo) into the library. Each result is a corollary of a library theorem. Each docstring
cites the paper and says how the Lean statement differs from it.

Conventions. The noise is `N(0, σ² I)` on a finite-dimensional inner product space `E`
(`isoGaussian E σ`), so `σ` is the absolute noise scale. A paper that writes the noise
as `N(0, σ² C² I)` has our `σ` equal to its `σ · C`. "Zero-out" is the coordinatewise
relation `RecRel.zeroOut` (each record stays, or one side is the null vector `0`);
"remove" is whole-group removal `Grouping.AdjRemove`; "replace" is `RecRel.replace`.

* **U1, example-level clipping (ELS), user-level cost.** Jiang, Luo, Yang, Xiao,
  "Calibrating Noise for Group Privacy in Subsampled Mechanisms", PVLDB 2025, Lemma 4.1;
  the ELS setting of Chua et al., "Mind the Privacy Unit!", COLM 2024, and of Charles
  et al. 2024 (arXiv 2407.07737). `els_sens_user_zeroOut`, `els_sens_user_replace`,
  `els_gdp`, `els_exact`: with at most `k` records per user, one noise gives
  `k C / σ` at user level and `C / σ` at record level (zero-out), and `2 k C / σ` and
  `2 C / σ` (replace). Jiang's Lemma 4.1 is a generic sensitivity upper bound. Lean
  specializes it to clipped sums and adds witnesses. Exactness (`els_exact`) needs: a
  fixed finite record set, a user key `g`, unrestricted vector records in a nontrivial
  finite-dimensional real inner-product space, unweighted clipped sums, isotropic Gaussian
  noise, `C, σ > 0`, and a user that attains the largest size `k ≥ 1`.
* **U2, user-level clipping (ULS).** Same papers. `userClipSum`, `uls_gdp`, `uls_exact`:
  the records of a user are summed BEFORE clipping, and there is no individual record
  clipping. Whole-user removal costs `C / σ`, but the zero-out of one record costs
  `2 C / σ`, and both values are exact. Exactness (`uls_exact`) needs finitely many users
  and records, two distinct records of the same user, the same output space and noise as
  U1, and `C, σ > 0`. The witness is `(2v, -v)` against `(0, -v)` with `‖v‖ = C`. (For a
  user with a single record, the removal of that record is the removal of the user, so it
  costs `C / σ`.) Removal and replacement differ here. There is no user sampling in U1
  and U2. The papers use averaged gradients and sampled training.
* **U3, partial DP.** Ghazi, Kumar, Manurangsi, Steinke, "Algorithms with More Granular
  Differential Privacy Guarantees", ITCS 2023, Theorem 11. `partial_dp_gaussian`,
  `attrAdj_le_recordAdj`, `partial_dp_attrSum`, `partial_dp_attrSum_exact`. The paper
  studies a projected noisy mean and gives whole-record and attribute-level zCDP
  guarantees with an error bound. Lean assumes two sensitivity upper bounds for a raw
  (unprojected) query, with no order between them, and gives the GDP guarantees.
* **U4, user-level DP across silos.** Kato, Xiong, Takagi, Cao, Yoshikawa, "Uldp-FL",
  PVLDB vol. 17 (2024). `weight_byUser`, `weight_bySilo`, `uldp_user_and_silo`,
  `uldp_uniform`. The weight constraint of ULDP-AVG gives the user sensitivity bound `C`.
  Lean proves the user-level `C / σ` and silo-level `C W / σ` GDP guarantees for ONE round
  with central Gaussian noise. The paper's Theorem 5 is a `T`-round accountant. Its
  distributed noise, multi-round accounting and sampling amplification are not formalized.
* **U5, a record-level guarantee when users are sampled (a corollary of known tools).**
  `user_sampling_record_carrier`, `user_sampling_record_carrier_2C`,
  `user_sampling_record_two_hop`, `user_sampling_record_both`. The premises give the other
  users' contribution `b` and the vectors `v`, `v'` directly. There is no data model and
  no sampler over all users.
* **U6, summary of one step.** `user_sampling_step_summary`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DPLean.Literature

/-! ### Weights of key groupings -/

section Weights

variable {ι : Type*} [Fintype ι] {U : Type*}

/-- The weight of a group of a key grouping is the sum of the weights of its records. -/
theorem weight_ofFun [DecidableEq U] (g : ι → U) (w : ι → ℝ) (u : U) :
    (Grouping.ofFun g).weight w u = ∑ i ∈ Finset.univ.filter (fun i => g i = u), w i := by
  rw [Grouping.weight, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : g i = u
  · rw [Set.indicator_of_mem (by simpa using h)]; simp [h]
  · rw [Set.indicator_of_notMem (by simpa using h)]; simp [h]

/-- With weight 1 for each record, the weight of a group is its number of records. -/
theorem weight_ofFun_one [DecidableEq U] (g : ι → U) (u : U) :
    (Grouping.ofFun g).weight (fun _ => (1 : ℝ)) u =
      (Finset.univ.filter (fun i => g i = u)).card := by
  rw [weight_ofFun]; simp

/-- With weight 1 for each record, each record-level group has weight 1. -/
theorem weight_record_one [DecidableEq ι] (u : ι) :
    (Grouping.record ι).weight (fun _ => (1 : ℝ)) u = 1 := by
  rw [Grouping.weight, Finset.sum_eq_single u]
  · simp [Grouping.records]
  · intro b _ hb
    rw [Set.indicator_of_notMem]
    simpa [Grouping.records] using hb
  · simp

end Weights

/-! ### Constant data on one group (witnesses for exactness) -/

section Const

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unweighted clipped sum of data that is `a` on a set of records and `0` elsewhere. -/
theorem clipSum_one_ite (p : ι → Prop) [DecidablePred p] (C : ℝ) (a : E) :
    clipSum (fun _ => (1 : ℝ)) C (fun i => if p i then a else 0) =
      (Finset.univ.filter p).card • clip C a := by
  rw [clipSum, Finset.card_eq_sum_ones, Finset.sum_smul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The distance of two such clipped sums. -/
theorem dist_clipSum_one_ite (p : ι → Prop) [DecidablePred p] (C : ℝ) (a b : E) :
    dist (clipSum (fun _ => (1 : ℝ)) C (fun i => if p i then a else 0))
        (clipSum (fun _ => (1 : ℝ)) C (fun i => if p i then b else 0)) =
      (Finset.univ.filter p).card * ‖clip C a - clip C b‖ := by
  rw [dist_eq_norm, clipSum_one_ite, clipSum_one_ite, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
    norm_smul, Real.norm_natCast]

/-- **A zero-out pair that reaches `(size of the group) · C`.** All records of group `u`
hold one vector of norm `C` in the first data set and `0` in the second. -/
theorem clipSum_attains_zeroOut {U : Type*} (G : Grouping ι U) (u : U)
    [DecidablePred (G.mem · u)] [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) :
    ∃ a b : ι → E, G.Adj (RecRel.zeroOut fun _ : ι => (0 : E)) a b ∧
      dist (clipSum (fun _ => (1 : ℝ)) C a) (clipSum (fun _ => (1 : ℝ)) C b) =
        (Finset.univ.filter (G.mem · u)).card * C := by
  obtain ⟨v, hv⟩ := exists_norm_eq E hC
  refine ⟨fun i => if G.mem i u then v else 0, fun i => if G.mem i u then 0 else 0,
    ⟨u, fun i => Or.inr (Or.inr (ite_self _)), fun i hi => by simp [hi]⟩, ?_⟩
  rw [dist_clipSum_one_ite, clip_zero, sub_zero, clip_of_norm_le hv.le, hv]

/-- **A replace pair that reaches `2 · (size of the group) · C`.** All records of group
`u` hold `v` in the first data set and `-v` in the second, with `‖v‖ = C`. -/
theorem clipSum_attains_replace {U : Type*} (G : Grouping ι U) (u : U)
    [DecidablePred (G.mem · u)] [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) :
    ∃ a b : ι → E, G.Adj (RecRel.replace (α := fun _ : ι => E)) a b ∧
      dist (clipSum (fun _ => (1 : ℝ)) C a) (clipSum (fun _ => (1 : ℝ)) C b) =
        2 * (Finset.univ.filter (G.mem · u)).card * C := by
  obtain ⟨v, hv⟩ := exists_norm_eq E hC
  refine ⟨fun i => if G.mem i u then v else 0, fun i => if G.mem i u then -v else 0,
    ⟨u, fun _ => trivial, fun i hi => by simp [hi]⟩, ?_⟩
  have hv' : ‖-v‖ ≤ C := by rw [norm_neg, hv]
  rw [dist_clipSum_one_ite, clip_of_norm_le hv.le, clip_of_norm_le hv', sub_neg_eq_add,
    ← two_smul ℝ, norm_smul, hv]
  simp; ring

end Const

/-! ### U1. Example-level clipping: the user-level cost -/

section ELSSens

variable {ι : Type*} [Fintype ι] {U : Type*} [DecidableEq U]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Example-level clipping, user level, zero-out** (Jiang et al., PVLDB 2025,
Lemma 4.1: sensitivity at most `C` for one record gives at most `k C` for `k` records).
Each record is clipped to `C` and the clipped records are added (weight 1). If each
user has at most `k` records, a change of any records of one user (each record kept or
set to `0`) changes the sum by at most `k C`.

Difference from the paper: Lemma 4.1 is stated for a general query by the triangle
inequality; here the query is the clipped sum, and the bound comes from the group
weight (`sens_clipSum_zeroOut`). -/
theorem els_sens_user_zeroOut (g : ι → U) {k : ℕ}
    (hk : ∀ u, (Finset.univ.filter (fun i => g i = u)).card ≤ k) {C : ℝ} (hC : 0 ≤ C) :
    Sens ((Grouping.ofFun g).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (k * C)
      (clipSum (fun _ => (1 : ℝ)) C) := by
  have h := sens_clipSum_zeroOut (E := E) (Grouping.ofFun g) (fun _ => zero_le_one) hC
    (W := k) (fun u => by rw [weight_ofFun_one]; exact_mod_cast hk u)
  rwa [mul_comm] at h

/-- **Example-level clipping, user level, replace.** With at most `k` records per user,
a replacement of the records of one user changes the clipped sum by at most `2 k C`. -/
theorem els_sens_user_replace (g : ι → U) {k : ℕ}
    (hk : ∀ u, (Finset.univ.filter (fun i => g i = u)).card ≤ k) {C : ℝ} (hC : 0 ≤ C) :
    Sens ((Grouping.ofFun g).Adj (RecRel.replace (α := fun _ : ι => E))) (2 * k * C)
      (clipSum (fun _ => (1 : ℝ)) C) := by
  have h := sens_clipSum_replace (E := E) (Grouping.ofFun g) (fun _ => zero_le_one) hC
    (W := k) (fun u => by rw [weight_ofFun_one]; exact_mod_cast hk u)
  have e : 2 * C * (k : ℝ) = 2 * k * C := by ring
  rwa [e] at h

/-- Example-level clipping, record level, zero-out: sensitivity at most `C`. -/
theorem els_sens_record_zeroOut [DecidableEq ι] {C : ℝ} (hC : 0 ≤ C) :
    Sens ((Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) C
      (clipSum (fun _ => (1 : ℝ)) C) := by
  have h := sens_clipSum_zeroOut (E := E) (Grouping.record ι) (fun _ => zero_le_one) hC
    (W := 1) (fun u => (weight_record_one u).le)
  rwa [mul_one] at h

/-- Example-level clipping, record level, replace: sensitivity at most `2 C`. -/
theorem els_sens_record_replace [DecidableEq ι] {C : ℝ} (hC : 0 ≤ C) :
    Sens ((Grouping.record ι).Adj (RecRel.replace (α := fun _ : ι => E))) (2 * C)
      (clipSum (fun _ => (1 : ℝ)) C) := by
  have h := sens_clipSum_replace (E := E) (Grouping.record ι) (fun _ => zero_le_one) hC
    (W := 1) (fun u => (weight_record_one u).le)
  rwa [mul_one] at h

end ELSSens

section ELS

variable {ι : Type*} [Fintype ι] {U : Type*} [DecidableEq U]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Example-level clipping (ELS): two units from one noise.** The mechanism is
`Σ_i clip_C (x i) + N(0, σ² I)` (the DP-SGD-ELS step of Charles et al. 2024 and the
"Group Privacy" recipe of Chua et al., COLM 2024, without sampling). If each user has at
most `k` records, the *same* mechanism is

* `(k C / σ)`-GDP at user level and `(C / σ)`-GDP at record level (zero-out), and
* `(2 k C / σ)`-GDP at user level and `(2 C / σ)`-GDP at record level (replace).

Difference from the papers: they account for Poisson sampling of records (a
mixture-of-Gaussians pair with `Binom(k, p)` shifts, Charles et al. Theorem 1). Here we
treat the step without sampling. The proof uses `gaussian_mechanism_gdp_iso`. -/
theorem els_gdp [DecidableEq ι] (g : ι → U) {k : ℕ}
    (hk : ∀ u, (Finset.univ.filter (fun i => g i = u)).card ≤ k) {C σ : ℝ} (hC : 0 ≤ C)
    (hσ : 0 < σ) :
    DP ((Grouping.ofFun g).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp (k * C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) C)) ∧
      DP ((Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp (C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) C)) ∧
      DP ((Grouping.ofFun g).Adj (RecRel.replace (α := fun _ : ι => E)))
        (Curve.gdp (2 * k * C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) C)) ∧
      DP ((Grouping.record ι).Adj (RecRel.replace (α := fun _ : ι => E)))
        (Curve.gdp (2 * C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) C)) :=
  ⟨gaussian_mechanism_gdp_iso hσ (els_sens_user_zeroOut g hk hC),
    gaussian_mechanism_gdp_iso hσ (els_sens_record_zeroOut hC),
    gaussian_mechanism_gdp_iso hσ (els_sens_user_replace g hk hC),
    gaussian_mechanism_gdp_iso hσ (els_sens_record_replace hC)⟩

/-- **Example-level clipping: the two parameters are exact, ratio `k`.** Take a fixed
finite record set, a user key `g`, unweighted clipped sums, isotropic Gaussian noise and
`C, σ > 0`. Assume that one user `u₀` has exactly `k ≥ 1` records, that each user has at
most `k` records, and that the records can hold any vector of a nontrivial
finite-dimensional real inner-product space `E`. Then for each `μ`:

* user level, zero-out: `μ`-GDP holds if and only if `k C / σ ≤ μ`;
* record level, zero-out: `μ`-GDP holds if and only if `C / σ ≤ μ`;
* user level, replace: if and only if `2 k C / σ ≤ μ`;
* record level, replace: if and only if `2 C / σ ≤ μ`.

So for this one mechanism the user-level and the record-level parameters have exactly
the ratio `k`. The witnesses give each record of `u₀` the same vector of norm `C`. -/
theorem els_exact [DecidableEq ι] [Nontrivial E] (g : ι → U) {k : ℕ}
    (hk : ∀ u, (Finset.univ.filter (fun i => g i = u)).card ≤ k) {u₀ : U}
    (hu₀ : (Finset.univ.filter (fun i => g i = u₀)).card = k) (hk0 : 0 < k) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) (μ : ℝ) :
    (DP ((Grouping.ofFun g).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) C)) ↔ k * C / σ ≤ μ) ∧
      (DP ((Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) C)) ↔ C / σ ≤ μ) ∧
      (DP ((Grouping.ofFun g).Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) C)) ↔ 2 * k * C / σ ≤ μ) ∧
      (DP ((Grouping.record ι).Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) C)) ↔ 2 * C / σ ≤ μ) := by
  -- a record of the full user
  obtain ⟨i₀, -⟩ : (Finset.univ.filter (fun i => g i = u₀)).Nonempty := by
    rw [← Finset.card_pos, hu₀]; exact hk0
  have hkC : (0 : ℝ) < k * C := mul_pos (by exact_mod_cast hk0) hC
  let instU : DecidablePred ((Grouping.ofFun g).mem · u₀) :=
    fun i => inferInstanceAs (Decidable (g i = u₀))
  let instR : DecidablePred ((Grouping.record ι).mem · i₀) :=
    fun i => inferInstanceAs (Decidable (i = i₀))
  have cU : ((Finset.univ.filter ((Grouping.ofFun g).mem · u₀)).card : ℝ) = k := by
    have : Finset.univ.filter ((Grouping.ofFun g).mem · u₀) =
        Finset.univ.filter (fun i => g i = u₀) := by
      ext i; simp [Finset.mem_filter]
    rw [this, hu₀]
  have cR : ((Finset.univ.filter ((Grouping.record ι).mem · i₀)).card : ℝ) = 1 := by
    have : Finset.univ.filter ((Grouping.record ι).mem · i₀) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rfl
    rw [this]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab, hd⟩ := clipSum_attains_zeroOut (E := E) (Grouping.ofFun g) u₀ hC.le
    rw [cU] at hd
    exact gaussian_mechanism_gdp_iff hσ hkC (els_sens_user_zeroOut g hk hC.le) ⟨a, b, hab, hd⟩
  · obtain ⟨a, b, hab, hd⟩ := clipSum_attains_zeroOut (E := E) (Grouping.record ι) i₀ hC.le
    rw [cR, one_mul] at hd
    exact gaussian_mechanism_gdp_iff hσ hC (els_sens_record_zeroOut hC.le) ⟨a, b, hab, hd⟩
  · obtain ⟨a, b, hab, hd⟩ := clipSum_attains_replace (E := E) (Grouping.ofFun g) u₀ hC.le
    rw [cU] at hd
    exact gaussian_mechanism_gdp_iff hσ (by linarith) (els_sens_user_replace g hk hC.le)
      ⟨a, b, hab, hd⟩
  · obtain ⟨a, b, hab, hd⟩ := clipSum_attains_replace (E := E) (Grouping.record ι) i₀ hC.le
    rw [cR, mul_one] at hd
    exact gaussian_mechanism_gdp_iff hσ (by linarith) (els_sens_record_replace hC.le)
      ⟨a, b, hab, hd⟩

end ELS

/-! ### U2. User-level clipping -/

section ULSSens

variable {ι : Type*} [Fintype ι] {U : Type*} [Fintype U] [DecidableEq U]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The query of user-level clipping: the records of each user are added, and the sum of
each user is clipped to `C`: `Σ_u clip_C (Σ_{i : g i = u} x i)`.

This is the DP-SGD-ULS query of Charles et al. 2024 (Algorithm 2) and the user-wise
DP-SGD query of Chua et al., COLM 2024 (Algorithm 2), with a sum in place of the
average of the user's gradients and without user sampling. (The library's clip trees,
`Core/Hierarchy.lean`, contain this query for lists of users; this definition uses a
key function `g` instead.) -/
noncomputable def userClipSum (g : ι → U) (C : ℝ) (x : ι → E) : E :=
  ∑ u, clip C (∑ i ∈ Finset.univ.filter (fun i => g i = u), x i)

/-- If two data sets agree outside user `u`, the user-clipped sums differ only in the
term of `u`. -/
theorem userClipSum_sub (g : ι → U) (C : ℝ) {u : U} {x x' : ι → E}
    (h : ∀ i, g i ≠ u → x i = x' i) :
    userClipSum g C x - userClipSum g C x' =
      clip C (∑ i ∈ Finset.univ.filter (fun i => g i = u), x i) -
        clip C (∑ i ∈ Finset.univ.filter (fun i => g i = u), x' i) := by
  rw [userClipSum, userClipSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single u]
  · intro u' _ hu'
    have : ∑ i ∈ Finset.univ.filter (fun i => g i = u'), x i =
        ∑ i ∈ Finset.univ.filter (fun i => g i = u'), x' i :=
      Finset.sum_congr rfl fun i hi => h i (by
        rw [(Finset.mem_filter.mp hi).2]; exact hu')
    rw [this, sub_self]
  · simp

/-- User-level clipping, user level, replace: sensitivity at most `2 C`. -/
theorem uls_sens_user_replace (g : ι → U) {C : ℝ} (hC : 0 ≤ C) :
    Sens ((Grouping.ofFun g).Adj (RecRel.replace (α := fun _ : ι => E))) (2 * C)
      (userClipSum g C) := by
  rintro x x' ⟨u, -, hout⟩
  rw [dist_eq_norm, userClipSum_sub g C (u := u) (fun i hi => hout i hi)]
  exact norm_clip_sub_clip_le_two hC _ _

/-- **User-level clipping, removal of a whole user: sensitivity at most `C`.** This is
the user-level bound of the ULS papers (per-user clip `C`, whatever the number of
records). -/
theorem uls_sens_user_remove (g : ι → U) {C : ℝ} (hC : 0 ≤ C) :
    Sens ((Grouping.ofFun g).AdjRemove (fun _ : ι => (0 : E))) C (userClipSum g C) := by
  rintro x x' ⟨u, hout, hin⟩
  rw [dist_eq_norm, userClipSum_sub g C (u := u) (fun i hi => hout i hi)]
  rcases hin with h0 | h0
  · have : ∑ i ∈ Finset.univ.filter (fun i => g i = u), x' i = 0 :=
      Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_filter.mp hi).2
    rw [this, clip_zero, sub_zero]
    exact norm_clip_le hC _
  · have : ∑ i ∈ Finset.univ.filter (fun i => g i = u), x i = 0 :=
      Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_filter.mp hi).2
    rw [this, clip_zero, zero_sub, norm_neg]
    exact norm_clip_le hC _

/-- **User-level clipping, record level (zero-out): sensitivity at most `2 C`.** The
change of one record moves the clipped sum of its user anywhere in the ball of radius
`C`. -/
theorem uls_sens_record_zeroOut (g : ι → U) {C : ℝ} (hC : 0 ≤ C) :
    Sens ((Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (2 * C)
      (userClipSum g C) := by
  rintro x x' ⟨i, -, hout⟩
  rw [dist_eq_norm, userClipSum_sub g C (u := g i)
    (fun k hk => hout k (fun hki => hk (by rw [Grouping.record_mem] at hki; rw [hki])))]
  exact norm_clip_sub_clip_le_two hC _ _

/-- A whole-user removal that reaches `C`: one record holds a vector of norm `C`. -/
theorem uls_attains_user_remove [Nontrivial E] [DecidableEq ι] (g : ι → U) (i : ι) {C : ℝ}
    (hC : 0 ≤ C) :
    ∃ a b : ι → E, (Grouping.ofFun g).AdjRemove (fun _ : ι => (0 : E)) a b ∧
      dist (userClipSum g C a) (userClipSum g C b) = C := by
  obtain ⟨v, hv⟩ := exists_norm_eq E hC
  refine ⟨fun k => if k = i then v else 0, fun _ => 0,
    ⟨g i, fun k hk => by simp [show k ≠ i from fun h => hk (by rw [h]; rfl)],
      Or.inl fun _ _ => rfl⟩, ?_⟩
  have hout : ∀ k, g k ≠ g i → (if k = i then v else 0) = (fun _ : ι => (0 : E)) k :=
    fun k hk => by simp [show k ≠ i from fun h => hk (by rw [h])]
  rw [dist_eq_norm, userClipSum_sub g C hout]
  simp [clip_of_norm_le hv.le, hv]

/-- **A one-record removal that reaches `2 C`.** One user has two records `i ≠ j`.
In the first data set they hold `2 v` and `-v` (user sum `v`), in the second `0` and `-v`
(user sum `-v`), with `‖v‖ = C`. Compare `Paper.partial_removal_two_C` for clip trees. -/
theorem uls_attains_record_zeroOut [Nontrivial E] [DecidableEq ι] (g : ι → U) {i j : ι}
    (hij : i ≠ j) (hg : g i = g j) {C : ℝ} (hC : 0 ≤ C) :
    ∃ a b : ι → E, (Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E)) a b ∧
      dist (userClipSum g C a) (userClipSum g C b) = 2 * C := by
  obtain ⟨v, hv⟩ := exists_norm_eq E hC
  set a : ι → E := fun k => (if k = i then (2 : ℝ) • v else 0) + (if k = j then -v else 0)
  set b : ι → E := fun k => if k = j then -v else 0
  have hab : ∀ k, k ≠ i → a k = b k := fun k hk => by simp [a, b, hk]
  refine ⟨a, b, ⟨i, fun k => ?_, fun k hk => hab k hk⟩, ?_⟩
  · by_cases hk : k = i
    · subst hk; exact Or.inr (Or.inr (by simp [b, hij]))
    · exact Or.inl (hab k hk)
  · have hout : ∀ k, g k ≠ g i → a k = b k :=
      fun k hk => hab k fun h => hk (by rw [h])
    have hv' : ‖-v‖ ≤ C := by rw [norm_neg, hv]
    have sa : ∑ k ∈ Finset.univ.filter (fun k => g k = g i), a k = v := by
      simp only [a, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
        Finset.mem_univ, true_and, hg, ite_true]
      module
    have sb : ∑ k ∈ Finset.univ.filter (fun k => g k = g i), b k = -v := by
      simp only [b, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, hg,
        ite_true]
    rw [dist_eq_norm, userClipSum_sub g C hout, sa, sb, clip_of_norm_le hv.le,
      clip_of_norm_le hv', sub_neg_eq_add, ← two_smul ℝ, norm_smul, hv]
    norm_num

end ULSSens

section ULS

variable {ι : Type*} [Fintype ι] {U : Type*} [Fintype U] [DecidableEq U]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **User-level clipping (ULS): guarantees of one noise.** The mechanism
`Σ_u clip_C (Σ_{i ∈ u} x i) + N(0, σ² I)` is at the same time

* `(C / σ)`-GDP for the removal of a whole user (the ULS guarantee of Charles et al.
  2024 and Chua et al. 2024, before user sampling),
* `(2 C / σ)`-GDP for the replacement of the records of one user, and
* `(2 C / σ)`-GDP at record level (one record kept or set to `0`).

The record-level parameter is *not* smaller than the user-level one (see `uls_exact`).
The bound `C` needs the removal of the whole user; the coordinatewise zero-out relation
for the user grouping gives only `2 C` (`Paper.partial_removal_two_C`). -/
theorem uls_gdp (g : ι → U) {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) :
    DP ((Grouping.ofFun g).AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp (C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (userClipSum g C)) ∧
      DP ((Grouping.ofFun g).Adj (RecRel.replace (α := fun _ : ι => E)))
        (Curve.gdp (2 * C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (userClipSum g C)) ∧
      DP ((Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E)))
        (Curve.gdp (2 * C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (userClipSum g C)) :=
  ⟨gaussian_mechanism_gdp_iso hσ (uls_sens_user_remove g hC),
    gaussian_mechanism_gdp_iso hσ (uls_sens_user_replace g hC),
    gaussian_mechanism_gdp_iso hσ (uls_sens_record_zeroOut g hC)⟩

/-- **User-level clipping: both parameters are exact.** Take finitely many users and
records, records that hold any vector of a nontrivial finite-dimensional real
inner-product space `E` (no individual record clipping), isotropic Gaussian noise and
`C, σ > 0`. If two distinct records `i ≠ j` belong to the same user, then for each `μ`:

* whole-user removal: `μ`-GDP holds if and only if `C / σ ≤ μ`;
* record level (zero-out): `μ`-GDP holds if and only if `2 C / σ ≤ μ`.

So in this setting user-level clipping alone gives a record-level parameter that is
exactly twice the user-level parameter. The record-level witness is `(2v, -v)` against
`(0, -v)` with `‖v‖ = C`. Compare `Paper.user_clip_no_record_gain` (one example) and the
multi-level clipping in `Paper/Result4.lean`. -/
theorem uls_exact [Nontrivial E] [DecidableEq ι] (g : ι → U) {i j : ι} (hij : i ≠ j)
    (hg : g i = g j) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (μ : ℝ) :
    (DP ((Grouping.ofFun g).AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (userClipSum g C)) ↔ C / σ ≤ μ) ∧
      (DP ((Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (userClipSum g C)) ↔ 2 * C / σ ≤ μ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, hab, hd⟩ := uls_attains_user_remove (E := E) g i hC.le
    exact gaussian_mechanism_gdp_iff hσ hC (uls_sens_user_remove g hC.le) ⟨a, b, hab, hd⟩
  · obtain ⟨a, b, hab, hd⟩ := uls_attains_record_zeroOut (E := E) g hij hg hC.le
    exact gaussian_mechanism_gdp_iff hσ (by linarith) (uls_sens_record_zeroOut g hC.le)
      ⟨a, b, hab, hd⟩

end ULS

/-! ### U3. Partial DP: a whole-record and a per-attribute guarantee at once -/

section Partial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Partial DP, general form** (Ghazi, Kumar, Manurangsi, Steinke, ITCS 2023,
Theorem 11, in GDP form). A query `f` has sensitivity at most `Δ` for one adjacency
relation (change of a whole record) and at most `Δ₀` for another one (change of one
attribute). Then one Gaussian noise gives `(Δ / σ)`-GDP and `(Δ₀ / σ)`-GDP at the same
time. The theorem assumes no order between `Δ` and `Δ₀`.

Differences from the paper: the paper studies a noisy empirical mean with a projection
onto a convex hull. It gives whole-record zCDP, partial (attribute-level) CDP and a
utility (error) bound. Here the output is the raw noisy query, the two sensitivity bounds
are assumptions, and the guarantees are GDP. There is no projection and no utility bound.
This is `ShiftNoise.dp_family` for two relations. -/
theorem partial_dp_gaussian {D : Type*} {AdjRec AdjAttr : D → D → Prop} {Δ Δ₀ σ : ℝ}
    (hσ : 0 < σ) {f : D → E} (hrec : Sens AdjRec Δ f) (hattr : Sens AdjAttr Δ₀ f) :
    DP AdjRec (Curve.gdp (Δ / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f) ∧
      DP AdjAttr (Curve.gdp (Δ₀ / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f) := by
  have h := (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).dp_family
    (Adj := fun b : Bool => if b then AdjRec else AdjAttr) (Δ := fun b => if b then Δ else Δ₀)
    (f := f) (fun b => by cases b <;> simpa)
  exact ⟨by simpa using h true, by simpa using h false⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- A record-level group of the cell model has `d` cells. -/
theorem card_filter_fst (i : ι) :
    (Finset.univ.filter (fun p : ι × Fin d => p.1 = i)).card = d := by
  rw [show Finset.univ.filter (fun p : ι × Fin d => p.1 = i) = ({i} : Finset ι) ×ˢ Finset.univ
    by ext ⟨a, b⟩; simp [eq_comm]]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- **Attribute-adjacent implies record-adjacent.** The data model of partial DP: the
cells `(i, a)` are the attributes `a : Fin d` of the records `i : ι`; a data set gives
a value `x (i, a)` to each cell (a record is the function `a ↦ x (i, a)`).
Attribute-level adjacency changes one cell (`Grouping.record`); record-level adjacency
changes the cells of one record (`Grouping.ofFun Prod.fst`). -/
theorem attrAdj_le_recordAdj {β : Type*} {r : RecRel (fun _ : ι × Fin d => β)}
    {x x' : ι × Fin d → β}
    (h : (Grouping.record (ι × Fin d)).Adj r x x') :
    (Grouping.ofFun (Prod.fst : ι × Fin d → ι)).Adj r x x' :=
  h.of_refines fun p => ⟨p.1, fun q hq => by rw [Grouping.record_mem] at hq; rw [hq]; rfl⟩

/-- **Partial DP for a sum of clipped attribute features.** The query is the sum over
all cells of the clipped cell values, `Σ_{i, a} clip_c (x (i, a))`. With replace
adjacency it has sensitivity at most `2 c d` for a record and at most `2 c` for an
attribute, so one
Gaussian noise gives `(2 c d / σ)`-GDP per record and `(2 c / σ)`-GDP per attribute.

(The paper's Theorem 11 is for a general vector query `Q` with sensitivities `Δ`, `Δ₀`;
this is one concrete query.) -/
theorem partial_dp_attrSum {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) :
    DP ((Grouping.ofFun (Prod.fst : ι × Fin d → ι)).Adj
          (RecRel.replace (α := fun _ : ι × Fin d => E))) (Curve.gdp (2 * d * c / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) c)) ∧
      DP ((Grouping.record (ι × Fin d)).Adj (RecRel.replace (α := fun _ : ι × Fin d => E)))
        (Curve.gdp (2 * c / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) c)) :=
  partial_dp_gaussian hσ (els_sens_user_replace Prod.fst (fun i => (card_filter_fst i).le) hc)
    (els_sens_record_replace hc)

/-- **Partial DP: the two parameters are exact and differ by the factor `d`.** Take
replacement adjacency, a nonempty finite record set, `d ≥ 1` attributes, cells that hold
any vector, `c, σ > 0`, and a nontrivial finite-dimensional output space `E`. Then for
each `μ`: record level `μ`-GDP holds iff `2 c d / σ ≤ μ`, and attribute level iff
`2 c / σ ≤ μ`. The two values differ strictly only for `d > 1`. -/
theorem partial_dp_attrSum_exact [Nonempty ι] [Nontrivial E] (hd : 0 < d) {c σ : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) (μ : ℝ) :
    (DP ((Grouping.ofFun (Prod.fst : ι × Fin d → ι)).Adj
          (RecRel.replace (α := fun _ : ι × Fin d => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) c)) ↔ 2 * d * c / σ ≤ μ) ∧
      (DP ((Grouping.record (ι × Fin d)).Adj (RecRel.replace (α := fun _ : ι × Fin d => E)))
        (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => (1 : ℝ)) c)) ↔ 2 * c / σ ≤ μ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := els_exact (E := E) (Prod.fst : ι × Fin d → ι) (fun i => (card_filter_fst i).le)
    (card_filter_fst i₀) hd hc hσ μ
  exact ⟨h.2.2.1, h.2.2.2⟩

end Partial

/-! ### U4. User-level DP across silos (Uldp-FL) -/

section Silos

variable {S U : Type*} [Fintype S] [Fintype U]

omit [Fintype S] in
/-- The weight of a user in the grouping by user: the sum of its weights over silos. -/
theorem weight_byUser [Fintype S] [DecidableEq U] (w : S × U → ℝ) (u : U) :
    (Grouping.ofFun (Prod.snd : S × U → U)).weight w u = ∑ s, w (s, u) := by
  rw [weight_ofFun, Finset.sum_filter, Fintype.sum_prod_type]
  simp

/-- The weight of a silo in the grouping by silo: the sum of its weights over users. -/
theorem weight_bySilo [DecidableEq S] (w : S × U → ℝ) (s : S) :
    (Grouping.ofFun (Prod.fst : S × U → S)).weight w s = ∑ u, w (s, u) := by
  rw [weight_ofFun, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp

variable [DecidableEq S] [DecidableEq U]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uldp-FL: user level and silo level from one noise** (Kato, Xiong, Takagi, Cao,
Yoshikawa, PVLDB vol. 17, 2024, ULDP-AVG). The records are the pairs (silo, user); the
cell `(s, u)` holds the model update of user `u` in silo `s`. The query is
`Σ_{s,u} w (s, u) · clip_C (x (s, u))`. If the weights of each user sum to at most 1
over the silos (the paper uses `Σ_s w_{s,u} = 1`) and the weights of each silo sum to at
most `W`, then the same mechanism is

* `(C / σ)`-GDP at user level (a user's cells in all silos kept or set to `0`), and
* `(C W / σ)`-GDP at silo level.

The theorem needs fixed (silo, user) cells, coordinatewise zero-out, nonnegative weights,
user sums at most `1`, silo sums at most `W`, `C ≥ 0` and `σ > 0`.

Differences from the paper: the paper's Theorem 5 is a `T`-round privacy accountant. It
uses Rényi composition and a conversion, with noise `N(0, σ² C² I)` (our `σ` is its
`σ C`) that the silos generate in a distributed way. The sensitivity calculation belongs
to ULDP-AVG. Here it is one round in GDP form, with one central Gaussian noise. The
distributed noise, the multi-round accounting and the sampling amplification are not
formalized. The silo-level guarantee is not in the paper. -/
theorem uldp_user_and_silo {w : S × U → ℝ} (hw : ∀ p, 0 ≤ w p)
    (huser : ∀ u, ∑ s, w (s, u) ≤ 1) {W : ℝ} (hsilo : ∀ s, ∑ u, w (s, u) ≤ W) {C σ : ℝ}
    (hC : 0 ≤ C) (hσ : 0 < σ) :
    DP ((Grouping.ofFun (Prod.snd : S × U → U)).Adj
          (RecRel.zeroOut fun _ : S × U => (0 : E))) (Curve.gdp (C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum w C)) ∧
      DP ((Grouping.ofFun (Prod.fst : S × U → S)).Adj
          (RecRel.zeroOut fun _ : S × U => (0 : E))) (Curve.gdp (C * W / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum w C)) := by
  have h1 := sens_clipSum_zeroOut (E := E) (Grouping.ofFun (Prod.snd : S × U → U)) hw hC
    (W := 1) (fun u => by rw [weight_byUser]; exact huser u)
  have h2 := sens_clipSum_zeroOut (E := E) (Grouping.ofFun (Prod.fst : S × U → S)) hw hC
    (W := W) (fun s => by rw [weight_bySilo]; exact hsilo s)
  rw [mul_one] at h1
  exact ⟨gaussian_mechanism_gdp_iso hσ h1, gaussian_mechanism_gdp_iso hσ h2⟩

/-- **Uldp-FL with uniform weights** `w (s, u) = 1 / |S|`, for a nonempty silo set `S`.
The mechanism is `(C / σ)`-GDP at user level and `(|U| C / (|S| σ))`-GDP at silo level
(this is `W = |U| / |S|`). Here `σ` is the absolute noise scale. -/
theorem uldp_uniform [Nonempty S] {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) :
    DP ((Grouping.ofFun (Prod.snd : S × U → U)).Adj
          (RecRel.zeroOut fun _ : S × U => (0 : E))) (Curve.gdp (C / σ))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => ((Fintype.card S : ℝ))⁻¹) C)) ∧
      DP ((Grouping.ofFun (Prod.fst : S × U → S)).Adj
          (RecRel.zeroOut fun _ : S × U => (0 : E)))
        (Curve.gdp (Fintype.card U * C / (Fintype.card S * σ)))
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (clipSum (fun _ => ((Fintype.card S : ℝ))⁻¹) C)) := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h := uldp_user_and_silo (S := S) (U := U) (E := E) (w := fun _ => ((Fintype.card S : ℝ))⁻¹)
    (fun _ => by positivity) (fun u => by simp [hS.ne'])
    (W := Fintype.card U / Fintype.card S) (fun s => by simp [div_eq_mul_inv]) hC hσ
  have e : C * (Fintype.card U / Fintype.card S) / σ =
      Fintype.card U * C / (Fintype.card S * σ) := by
    field_simp
  rw [e] at h
  exact h

end Silos

/-! ### U5. Record-level guarantee when users are sampled

The theorems of U5 and U6 are conditional mixture bounds. The premises give the other
users' contribution `b` and the user vectors `v`, `v'` directly. There is no record-level
data model, no gradient computation, no sampler over all users and no quantification over
data sets. They compare two Gaussian mixtures that add the user vector with the same
probability `q`. The bounds need `0 ≤ q ≤ 1`, `σ > 0`, `ε, ε₀ ≥ 0`, and (for the clip
forms) `C > 0` and `‖v‖, ‖v'‖ ≤ C`.

The carrier bound keeps the chosen `ε`. This does NOT show that amplification of `ε` is
impossible for the record change. A sharper known tool is the advanced joint convexity of
Balle, Barthe, Gaboardi, "Privacy Amplification by Subsampling: Tight Analyses via
Couplings and Divergences" (NeurIPS 2018). It amplifies `ε` for this replace-type change.
It is formalized in `DPLean/Literature/ReplaceSampling.lean`. -/

section UserSampling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open DPLean.Paper

/-- **Chain rule for `(ε, δ)`-closeness.** If `A` to `B` is `(ε₁, δ₁)` and `B` to `C'`
is `(ε₂, δ₂)`, then `A` to `C'` is `(ε₁ + ε₂, e^{ε₂} δ₁ + δ₂)`. This is `Indist.trans`
with `Curve.approx_mul_approx`. -/
theorem indist_approx_trans {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ : ℝ} {δ₁ δ₂ : ℝ≥0∞}
    {A B C' : Measure Ω} (h₁ : Indist (Curve.approx ε₁ δ₁) A B)
    (h₂ : Indist (Curve.approx ε₂ δ₂) B C') :
    Indist (Curve.approx (ε₁ + ε₂) (ENNReal.ofReal (Real.exp ε₂) * δ₁ + δ₂)) A C' := by
  have h := h₁.trans h₂
  rwa [Curve.approx_mul_approx, add_comm ε₂] at h

/-- **Record level under user sampling, carrier bound (exact shift).** One step of
user-level DP-SGD from the point of view of one user, with the batch of the other users
fixed (their noisy contribution is the centre `b`). The user is in the batch with
probability `q`. If it is not, the output is `R = N(b, σ² I)`; if it is, the output is
`P = N(b + v, σ² I)` before and `Q = N(b + v', σ² I)` after the change of one of its
records (`v`, `v'` are the clipped user vectors). Then for each `ε ≥ 0` the sampled
outputs are `(ε, q · δ_Gauss(ε; ‖v - v'‖ / σ))`-close.

This bound keeps `ε`: the user is the carrier of the record (`Paper.prop6_upper`). This
does not prove that `ε` cannot be amplified (see the section note above). For `v = v'`
the two outputs are equal. -/
theorem user_sampling_record_carrier {σ : ℝ} (hσ : 0 < σ) {q : ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (b v v' : E) :
    Indist (Curve.approx ε (ENNReal.ofReal q * deltaGauss ε (‖v - v'‖ / σ)))
      (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v)))
      (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v'))) := by
  by_cases hvv : v = v'
  · subst hvv
    exact (Indist.refl _).mono (Curve.approx_inflationary hε _)
  · have hpos : 0 < ‖v - v'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvv)
    refine prop6_upper_gauss hε hpos hσ _ ?_
    rw [dist_add_left, dist_eq_norm]

/-- **Record level under user sampling, carrier bound with the clip radius.** With the
user vector clipped to `C` before and after the change (`‖v‖ ≤ C`, `‖v'‖ ≤ C`), the
sampled outputs are `(ε, q · δ_Gauss(ε; 2 C / σ))`-close for each `ε ≥ 0`. -/
theorem user_sampling_record_carrier_2C {σ : ℝ} (hσ : 0 < σ) {q : ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {C : ℝ} (b : E) {v v' : E} (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C) :
    Indist (Curve.approx ε (ENNReal.ofReal q * deltaGauss ε (2 * C / σ)))
      (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v)))
      (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v'))) := by
  by_cases hvv : v = v'
  · subst hvv
    exact (Indist.refl _).mono (Curve.approx_inflationary hε _)
  · have hpos : 0 < ‖v - v'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvv)
    have hle : ‖v - v'‖ ≤ 2 * C := (norm_sub_le v v').trans (by linarith)
    refine prop6_upper_gauss hε (by linarith) hσ _ ?_
    rw [dist_add_left, dist_eq_norm]
    exact hle

/-- **Record level under user sampling, two-hop bound.** Same setting, with `C > 0`,
`‖v‖ ≤ C`, `‖v'‖ ≤ C`, `0 ≤ q ≤ 1` and `ε₀ ≥ 0`. Put `ε₁ = log (1 + q (e^{ε₀} - 1))`
and `δ₁ = q · δ_Gauss(ε₀; C / σ)`. The user-level amplified guarantee
(`Paper.prop6_no_carrier_gauss_symm`) gives `(ε₁, δ₁)` from the sampled output before
the change to `R` (the output without the user), and from `R` to the sampled output
after the change. The chain rule gives `(2 ε₁, e^{ε₁} δ₁ + δ₁)` for the record change.
This bound amplifies each hop but pays two hops. The total `2 ε₁` can exceed `ε₀`. -/
theorem user_sampling_record_two_hop {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {C : ℝ} (hC : 0 < C) (b : E) {v v' : E}
    (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C) :
    Indist
      (Curve.approx
        (Real.log (1 + q * (Real.exp ε₀ - 1)) + Real.log (1 + q * (Real.exp ε₀ - 1)))
        (ENNReal.ofReal (Real.exp (Real.log (1 + q * (Real.exp ε₀ - 1)))) *
            (ENNReal.ofReal q * deltaGauss ε₀ (C / σ)) +
          ENNReal.ofReal q * deltaGauss ε₀ (C / σ)))
      (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v)))
      (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v'))) := by
  have dv : dist b (b + v) ≤ C := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hv
  have dv' : dist b (b + v') ≤ C := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hv'
  have h1 := (prop6_no_carrier_gauss_symm hq0 hq1 hε₀ hC hσ dv).2
  have h2 := (prop6_no_carrier_gauss_symm hq0 hq1 hε₀ hC hσ dv').1
  exact indist_approx_trans h1 h2

/-- **Record level under user sampling: both bounds hold.** User-level sampling with
user-level clipping gives a record-level guarantee in two ways, for the same noise:
(a) the carrier bound keeps `ε` and multiplies `δ` by `q`; (b) the two-hop bound
amplifies each hop but pays two hops, so its `2 ε₁` can exceed `ε₀`. To compare the two
`δ` values, take matching target values of `ε`.

Status in the literature: the survey for this file found no paper that states a
record-level guarantee for user-sampled DP-SGD. Both inequalities follow from established
tools (joint convexity, Gaussian privacy profiles, Poisson amplification and group
privacy through the absent-user distribution). This theorem does not claim that the
bounds are optimal. The carrier bound does not show that amplification is impossible. The
advanced joint convexity of Balle, Barthe and Gaboardi (NeurIPS 2018) amplifies `ε` for
this replace-type change (see `DPLean/Literature/ReplaceSampling.lean`). -/
theorem user_sampling_record_both {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (hε₀ : 0 ≤ ε₀) {C : ℝ} (hC : 0 < C) (b : E) {v v' : E}
    (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C) :
    Indist (Curve.approx ε (ENNReal.ofReal q * deltaGauss ε (2 * C / σ)))
        (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v)))
        (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v'))) ∧
      Indist
        (Curve.approx
          (Real.log (1 + q * (Real.exp ε₀ - 1)) + Real.log (1 + q * (Real.exp ε₀ - 1)))
          (ENNReal.ofReal (Real.exp (Real.log (1 + q * (Real.exp ε₀ - 1)))) *
              (ENNReal.ofReal q * deltaGauss ε₀ (C / σ)) +
            ENNReal.ofReal q * deltaGauss ε₀ (C / σ)))
        (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v)))
        (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v'))) :=
  ⟨user_sampling_record_carrier_2C hσ hε b hv hv',
    user_sampling_record_two_hop hσ hq0 hq1 hε₀ hC b hv hv'⟩

/-! ### U6. One step, both units -/

/-- **One step of user-sampled, user-clipped DP-SGD: user level and record level.**
Same setting as `user_sampling_record_both` (the batch of the other users fixed in the
centre `b`, user sampled with probability `q`, clipped user vectors `v`, `v'` of norm at
most `C > 0`). For the same noise:

* user level (the user is removed; its output is then `R = N(b, σ² I)`): the amplified
  guarantee `(log (1 + q (e^{ε₀} - 1)), q · δ_Gauss(ε₀; C / σ))` in both directions
  (`Paper.prop6_no_carrier_gauss_symm`);
* record level (one record of the user changes): the carrier bound
  `(ε, q · δ_Gauss(ε; 2 C / σ))` (`user_sampling_record_carrier_2C`).

The user-level part is symmetric (user removal). The record-level part is the forward
carrier bound only. The two-hop bound is in `user_sampling_record_both`.

Difference from the brief: this is stated for the mixture with the other users fixed,
not with the real Poisson sampler of all users (`Indist.sampled_amplify`,
`Indist.sampled_carrier` in `Core/Sampling.lean` are the sampler forms). The premises
give `b`, `v`, `v'` directly; there is no data model. -/
theorem user_sampling_step_summary {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {ε ε₀ : ℝ} (hε : 0 ≤ ε) (hε₀ : 0 ≤ ε₀) {C : ℝ} (hC : 0 < C) (b : E)
    {v v' : E} (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C) :
    SymIndist
        (Curve.approx (Real.log (1 + q * (Real.exp ε₀ - 1)))
          (ENNReal.ofReal q * deltaGauss ε₀ (C / σ)))
        (gaussOut σ hσ b) (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v))) ∧
      Indist (Curve.approx ε (ENNReal.ofReal q * deltaGauss ε (2 * C / σ)))
        (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v)))
        (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v'))) := by
  have dv : dist b (b + v) ≤ C := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hv
  exact ⟨prop6_no_carrier_gauss_symm hq0 hq1 hε₀ hC hσ dv,
    user_sampling_record_carrier_2C hσ hε b hv hv'⟩

end UserSampling

end DPLean.Literature
