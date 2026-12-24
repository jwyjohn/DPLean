import DPLean.Selection.BoxPermuteFlip
import DPLean.Selection.VoteSoftmax

/-!
# Permute-and-flip on vote counts: the exact privacy parameter when one person holds several shards

The setting is that of `DPLean.Selection.VoteSoftmax`. The private data are split into `n` shards, and each shard gives one vote for
the next token. One person controls `m` shards. Write `s = c / τ` for the scaled vote counts, `a = n / τ` and `b = m / τ`. Two
neighbouring vote vectors satisfy `ShardAdj a b s s'`: the entries are nonnegative, both totals are `a`, and half of the `ℓ₁` distance
is at most `b`. The release is one token, and permute-and-flip selects it. Its law is `pfLaw s` of `DPLean.Selection.BoxPermuteFlip`.

Write `J_V(t, h) = ∫_0^h (1 - v) (1 - v e^(-t))^(V - 2) dv` (`votePfInt V t h`). The parameter is
`votePfEps V a b = 2 b + log (J_V(a - b, min(1, e^(a - 2 b))) / J_V(a, 1))`.

* `pfLaw_le_of_shardAdj`: the upper bound `pfLaw s i ≤ exp (votePfEps V a b) * pfLaw s' i` for each neighbouring pair.
* `pfLaw_vote_attains`: one pair attains the bound. All `n` votes are for one token, then `m` of them move to the output token (a
  transfer of `b = m / τ` units of scaled score).
* `pfLaw_vote_iff`: for `V ≥ 2` candidates and `0 ≤ b ≤ a`, `votePfEps V a b` is the smallest pure differential privacy parameter
  that is correct for all neighbouring vote vectors.
* `votePfEps_lt_two_mul`: the parameter is smaller than the usual bound `2 b` for `V ≥ 3` and `0 < b ≤ a`.
* `votePfEps_zero`: the parameter is `0` for `b = 0`.
* `votePfEps_le_pfEps`: the parameter is at most the parameter `pfEps V a b` of the box `[0, a]`.

Proof of the upper bound. The law is an integral of a product with one factor for each competitor. First, a pointwise inequality for
products moves all the transferred score to one competitor. Two comparisons use an inequality for products of two integrals
(`integral_cross_le`). The old score of the output token goes to zero because the integrand vanishes and the interval grows. The last
comparison increases the transfer to `b` (`integral_extremal_mono`).

Limits. The parameter is the worst case over all vote vectors with the fixed total `a`. It is not a data-dependent bound. The result is
for pure differential privacy and for one token.

Earlier work. McKenna and Sheldon (arXiv 2010.12603) for permute-and-flip; Ding et al. (arXiv 2105.07260, Theorem 5) for its
equivalence with report-noisy-max with exponential noise (conditioning on one noise variable gives the integral formula); the box
version is `DPLean.Selection.BoxPermuteFlip`.
-/

open Finset

namespace DPLean

/-- The integral `J_V(t, h) = ∫_0^h (1 - v) (1 - v e^(-t))^(V - 2) dv`. -/
noncomputable def votePfInt (V : ℕ) (t h : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..h, (1 - v) * (1 - v * Real.exp (-t)) ^ (V - 2)

/-- The exact pure differential privacy parameter of permute-and-flip on `V` vote counts with the total `a`, when half of the `ℓ₁`
distance of neighbours is at most `b`. -/
noncomputable def votePfEps (V : ℕ) (a b : ℝ) : ℝ :=
  2 * b + Real.log (votePfInt V (a - b) (min 1 (Real.exp (a - 2 * b))) / votePfInt V a 1)

/-! ### The factor of one competitor -/

/-- The factor `(1 - v x)₊` of a competitor. -/
private noncomputable def fac (x v : ℝ) : ℝ := max (1 - v * x) 0

private theorem fac_nonneg (x v : ℝ) : 0 ≤ fac x v := le_max_right _ _

private theorem fac_cont (x : ℝ) : Continuous (fac x) := by unfold fac; fun_prop

private theorem fac_anti {x y v : ℝ} (hv : 0 ≤ v) (h : x ≤ y) : fac y v ≤ fac x v := by
  have := mul_le_mul_of_nonneg_left h hv
  exact max_le_max_right 0 (by linarith)

private theorem fac_eq_zero {x v : ℝ} (h : 1 ≤ v * x) : fac x v = 0 := max_eq_right (by linarith)

private theorem fac_div (x v c : ℝ) : fac x (v / c) = fac (x / c) v := by
  unfold fac; congr 2; ring

/-- One factor of the monotone likelihood ratio. -/
private theorem fac_cross {x c u v : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hu : 0 ≤ u) (huv : u ≤ v) :
    fac x u * fac c v ≤ fac c u * fac x v := by
  unfold fac
  rcases le_total (1 - v * c) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    positivity
  · have h1 : u * c ≤ v * c := mul_le_mul_of_nonneg_right huv (hx.trans hxc)
    have h2 : u * x ≤ u * c := mul_le_mul_of_nonneg_left hxc hu
    have h3 : v * x ≤ v * c := mul_le_mul_of_nonneg_left hxc (hu.trans huv)
    rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 hxc)]

/-- A gain `q` costs more at the larger score `y`. -/
private theorem fac_concentrate {x y q v : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (hxy : x ≤ y) (hq : 1 ≤ q) :
    fac (y * q) v * fac x v ≤ fac y v * fac (x * q) v := by
  unfold fac
  rcases le_total (1 - v * (y * q)) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    positivity
  · have hy := hx.trans hxy
    have h1 : v * (x * q) ≤ v * (y * q) := by gcongr
    have h2 : v * y ≤ v * (y * q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy hq) hv
    have h3 : v * x ≤ v * y := by gcongr
    rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    have := mul_nonneg hv (mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hxy))
    nlinarith

/-- The product of the factors of the competitors in `T`. -/
private noncomputable def facs {κ : Type*} (T : Finset κ) (x : κ → ℝ) (v : ℝ) : ℝ := ∏ j ∈ T, fac (x j) v

private theorem facs_nonneg {κ : Type*} (T : Finset κ) (x : κ → ℝ) (v : ℝ) : 0 ≤ facs T x v :=
  prod_nonneg fun _ _ => fac_nonneg _ _

private theorem facs_cont {κ : Type*} (T : Finset κ) (x : κ → ℝ) : Continuous (facs T x) :=
  continuous_finsetProd _ fun j _ => fac_cont (x j)

private theorem facs_anti {κ : Type*} (T : Finset κ) {x y : κ → ℝ} (h : ∀ j ∈ T, x j ≤ y j) {v : ℝ} (hv : 0 ≤ v) :
    facs T y v ≤ facs T x v :=
  prod_le_prod₀ (fun _ _ => fac_nonneg _ _) fun j hj => fac_anti hv (h j hj)

private theorem facs_cross {κ : Type*} (T : Finset κ) {x y : κ → ℝ} (hx : ∀ j ∈ T, 0 ≤ x j) (h : ∀ j ∈ T, x j ≤ y j)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : facs T x u * facs T y v ≤ facs T y u * facs T x v := by
  unfold facs
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (fac_nonneg _ _) (fac_nonneg _ _)) fun j hj =>
    fac_cross (hx j hj) (h j hj) hu huv

/-- Move all gains to one competitor with the largest base score. -/
private theorem facs_concentrate {κ : Type*} (S : Finset κ) {z d : κ → ℝ} {t p v : ℝ} (hv : 0 ≤ v)
    (hz : ∀ j ∈ S, z j ≤ t) (hd : ∀ j ∈ S, 0 ≤ d j) (hp : 0 ≤ p) :
    fac (Real.exp (t + p + ∑ j ∈ S, d j)) v * facs S (fun j => Real.exp (z j)) v ≤
      fac (Real.exp (t + p)) v * facs S (fun j => Real.exp (z j + d j)) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [facs]
  | insert j S hj ih =>
    have ih := ih (fun k hk => hz k (mem_insert_of_mem hk)) fun k hk => hd k (mem_insert_of_mem hk)
    have hS : 0 ≤ ∑ k ∈ S, d k := sum_nonneg fun k hk => hd k (mem_insert_of_mem hk)
    have h1 := fac_concentrate (x := Real.exp (z j)) (y := Real.exp (t + p + ∑ k ∈ S, d k)) (q := Real.exp (d j)) hv
      (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith [hz j (mem_insert_self _ _)]))
      (Real.one_le_exp (hd j (mem_insert_self _ _)))
    rw [← Real.exp_add, ← Real.exp_add] at h1
    unfold facs at ih ⊢
    rw [sum_insert hj, prod_insert hj, prod_insert hj, add_comm (d j), ← add_assoc]
    have h2 := mul_le_mul_of_nonneg_right h1 (facs_nonneg S (fun k => Real.exp (z k)) v)
    have h3 := mul_le_mul_of_nonneg_right ih (fac_nonneg (Real.exp (z j + d j)) v)
    unfold facs at h2
    linarith

/-! ### Products of two integrals -/

/-- **The cross-product inequality.** If `d / n` is nonincreasing and `P / P0` is nonincreasing (both in the product form), then
`(∫ n P) (∫ d P0) ≤ (∫ n P0) (∫ d P)`. -/
private theorem integral_cross_le {n d P P0 : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h1 : IntervalIntegrable (fun v => n v * P v) MeasureTheory.volume 0 L)
    (h2 : IntervalIntegrable (fun v => d v * P0 v) MeasureTheory.volume 0 L)
    (h3 : IntervalIntegrable (fun v => n v * P0 v) MeasureTheory.volume 0 L)
    (h4 : IntervalIntegrable (fun v => d v * P v) MeasureTheory.volume 0 L)
    (hnd : ∀ v w, 0 ≤ v → v ≤ w → n v * d w ≤ n w * d v)
    (hP : ∀ v w, 0 ≤ v → v ≤ w → P0 v * P w ≤ P v * P0 w) :
    (∫ v in (0 : ℝ)..L, n v * P v) * ∫ v in (0 : ℝ)..L, d v * P0 v ≤
      (∫ v in (0 : ℝ)..L, n v * P0 v) * ∫ v in (0 : ℝ)..L, d v * P v := by
  have aux : ∀ v w, 0 ≤ v → v ≤ w → n v * P v * (d w * P0 w) + d v * P0 v * (n w * P w) ≤
      n v * P0 v * (d w * P w) + d v * P v * (n w * P0 w) := fun v w hv hvw => by
    have := mul_nonneg (sub_nonneg.2 (hnd v w hv hvw)) (sub_nonneg.2 (hP v w hv hvw))
    linarith
  have key : ∀ v ∈ Set.Icc 0 L, ∀ w ∈ Set.Icc 0 L, n v * P v * (d w * P0 w) + d v * P0 v * (n w * P w) ≤
      n v * P0 v * (d w * P w) + d v * P v * (n w * P0 w) := fun v hv w hw => by
    rcases le_total v w with h | h
    · exact aux v w hv.1 h
    · linarith [aux w v hw.1 h]
  have inner : ∀ v ∈ Set.Icc 0 L,
      n v * P v * (∫ w in (0 : ℝ)..L, d w * P0 w) + d v * P0 v * (∫ w in (0 : ℝ)..L, n w * P w) ≤
      n v * P0 v * (∫ w in (0 : ℝ)..L, d w * P w) + d v * P v * (∫ w in (0 : ℝ)..L, n w * P0 w) := fun v hv => by
    have := intervalIntegral.integral_mono_on hL ((h2.const_mul (n v * P v)).add (h1.const_mul (d v * P0 v)))
      ((h4.const_mul (n v * P0 v)).add (h3.const_mul (d v * P v))) (key v hv)
    rwa [intervalIntegral.integral_add (h2.const_mul _) (h1.const_mul _),
      intervalIntegral.integral_add (h4.const_mul _) (h3.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at this
  have := intervalIntegral.integral_mono_on hL ((h1.mul_const _).add (h2.mul_const _))
    ((h3.mul_const _).add (h4.mul_const _)) inner
  rw [intervalIntegral.integral_add (h1.mul_const _) (h2.mul_const _),
    intervalIntegral.integral_add (h3.mul_const _) (h4.mul_const _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const] at this
  linarith

/-- The indicator of `v ≤ c`. -/
private noncomputable def cut (c v : ℝ) : ℝ := if v ≤ c then 1 else 0

private theorem cut_nonneg (c v : ℝ) : 0 ≤ cut c v := by unfold cut; split_ifs <;> norm_num

private theorem cut_anti (c : ℝ) {v w : ℝ} (h : v ≤ w) : cut c w ≤ cut c v := by
  unfold cut
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h.trans h1) h2
  · norm_num
  · exact le_rfl

private theorem cut_mul_eq (c : ℝ) (f : ℝ → ℝ) : (fun v => cut c v * f v) = Set.indicator {v | v ≤ c} f := by
  funext v
  simp only [cut, Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> simp

private theorem integral_cut {c L : ℝ} (hc : 0 ≤ c) (hcL : c ≤ L) (f : ℝ → ℝ) :
    ∫ v in (0 : ℝ)..L, cut c v * f v = ∫ v in (0 : ℝ)..c, f v := by
  rw [cut_mul_eq]
  exact intervalIntegral.integral_indicator ⟨hc, hcL⟩

private theorem intervalIntegrable_cut {c L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun v => cut c v * f v) MeasureTheory.volume 0 L := by
  rw [cut_mul_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
  exact MeasureTheory.Integrable.indicator
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).1 (hf.intervalIntegrable 0 L)) measurableSet_Iic

/-- Rescale an integral that starts at zero. -/
private theorem integral_scale (f : ℝ → ℝ) {K : ℝ} (hK : 0 < K) (A : ℝ) :
    ∫ v in (0 : ℝ)..A, f (v / K) = K * ∫ v in (0 : ℝ)..(A / K), f v := by
  rw [intervalIntegral.integral_comp_div _ hK.ne', zero_div, smul_eq_mul]

/-! ### The steps of the upper bound -/

/-- **Monotonicity in the largest competing score.** The ratio of the new integral (score factor `X`, range `[0, A / K]`) to the old
integral (score factor `K X`, range `[0, A]`) does not decrease when `X` grows to `Y`. -/
private theorem integral_transfer_le {κ : Type*} (T : Finset κ) {x : κ → ℝ} (hx : ∀ j ∈ T, 0 ≤ x j) {A K X Y : ℝ}
    (hA : 0 ≤ A) (hK : 1 ≤ K) (hX : 0 ≤ X) (hXY : X ≤ Y) :
    (∫ v in (0 : ℝ)..(A / K), facs T x v * fac X v) * ∫ v in (0 : ℝ)..A, facs T x v * fac (K * Y) v ≤
      (∫ v in (0 : ℝ)..(A / K), facs T x v * fac Y v) * ∫ v in (0 : ℝ)..A, facs T x v * fac (K * X) v := by
  have hK0 : 0 < K := by linarith
  have hL : 0 ≤ A * K := by positivity
  have hAK : A / K ≤ A * K := (div_le_self hA hK).trans (le_mul_of_one_le_right hA hK)
  have hG := facs_cont T x
  have hGK : Continuous fun v => facs T x (v / K) := hG.comp (continuous_id.div_const K)
  have hs : ∀ Z, ∫ v in (0 : ℝ)..(A * K), facs T x (v / K) * fac Z v =
      K * ∫ v in (0 : ℝ)..A, facs T x v * fac (K * Z) v := fun Z => by
    have h := integral_scale (fun v => facs T x v * fac (K * Z) v) hK0 (A * K)
    rw [mul_div_cancel_right₀ _ hK0.ne'] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [fac_div, mul_div_cancel_left₀ _ hK0.ne']
  have hc : ∀ Z, ∫ v in (0 : ℝ)..(A * K), cut (A / K) v * facs T x v * fac Z v =
      ∫ v in (0 : ℝ)..(A / K), facs T x v * fac Z v := fun Z => by
    rw [← integral_cut (by positivity) hAK]
    simp only [mul_assoc]
  have hi : ∀ Z, IntervalIntegrable (fun v => cut (A / K) v * facs T x v * fac Z v) MeasureTheory.volume 0 (A * K) :=
    fun Z => by
      simp only [mul_assoc]
      exact intervalIntegrable_cut hL (hG.mul (fac_cont Z))
  have key := integral_cross_le (n := fun v => facs T x (v / K)) (d := fun v => cut (A / K) v * facs T x v)
    (P := fac Y) (P0 := fac X) hL ((hGK.mul (fac_cont Y)).intervalIntegrable _ _) (hi X)
    ((hGK.mul (fac_cont X)).intervalIntegrable _ _) (hi Y) (fun v w hv hvw => ?_)
    (fun v w hv hvw => fac_cross hX hXY hv hvw)
  · rw [hs, hs, hc, hc] at key
    refine le_of_mul_le_mul_left ?_ hK0
    linarith
  · have hxK : ∀ y : ℝ, facs T x (y / K) = facs T (fun j => x j / K) y := fun y =>
      prod_congr rfl fun j _ => fac_div _ _ _
    have h1 := facs_cross T (x := fun j => x j / K) (y := x) (fun j hj => div_nonneg (hx j hj) hK0.le)
      (fun j hj => div_le_self (hx j hj) hK) hv hvw
    have h2 := mul_le_mul (cut_anti (A / K) hvw) h1 (mul_nonneg (facs_nonneg _ _ _) (facs_nonneg _ _ _))
      (cut_nonneg _ _)
    simp only [hxK]
    linarith

/-- **Remove the other competing scores.** -/
private theorem integral_remove_le {κ : Type*} (T : Finset κ) {x : κ → ℝ} (hx : ∀ j ∈ T, 1 ≤ x j) {K E : ℝ}
    (hK : 1 ≤ K) (hE : 1 ≤ E) :
    (∫ v in (0 : ℝ)..(1 / K), fac E v * facs T x v) * ∫ v in (0 : ℝ)..1, fac (K * E) v * facs T (fun _ => 1) v ≤
      (∫ v in (0 : ℝ)..(1 / K), fac E v * facs T (fun _ => 1) v) * ∫ v in (0 : ℝ)..1, fac (K * E) v * facs T x v := by
  have hK0 : 0 < K := by linarith
  have hK1 : 1 / K ≤ 1 := (div_le_one hK0).2 hK
  have hc : ∀ y : κ → ℝ, ∫ v in (0 : ℝ)..1, cut (1 / K) v * fac E v * facs T y v =
      ∫ v in (0 : ℝ)..(1 / K), fac E v * facs T y v := fun y => by
    rw [← integral_cut (by positivity) hK1]
    simp only [mul_assoc]
  have hi : ∀ y : κ → ℝ, IntervalIntegrable (fun v => cut (1 / K) v * fac E v * facs T y v) MeasureTheory.volume 0 1 :=
    fun y => by
      simp only [mul_assoc]
      exact intervalIntegrable_cut zero_le_one ((fac_cont E).mul (facs_cont T y))
  have hj : ∀ y : κ → ℝ, IntervalIntegrable (fun v => fac (K * E) v * facs T y v) MeasureTheory.volume 0 1 :=
    fun y => ((fac_cont _).mul (facs_cont T y)).intervalIntegrable _ _
  have key := integral_cross_le (n := fun v => cut (1 / K) v * fac E v) (d := fac (K * E))
    (P := facs T x) (P0 := facs T fun _ => 1) zero_le_one (hi x) (hj _) (hi _) (hj x) (fun v w hv hvw => ?_)
    (fun v w hv hvw => facs_cross T (fun _ _ => zero_le_one) hx hv hvw)
  · rwa [hc, hc] at key
  · rcases le_or_gt w (1 / K) with h | h
    · have h1 := fac_cross (x := E) (c := K * E) (by linarith) (le_mul_of_one_le_left (by linarith) hK) hv hvw
      simp only [cut, ite_eq_left h, ite_eq_left (hvw.trans h), one_mul]
      linarith
    · have h1 : 1 ≤ w * (K * E) := by
        have h2 : 1 < w * K := (div_lt_iff₀ hK0).1 h
        nlinarith
      rw [fac_eq_zero h1, mul_zero]
      exact mul_nonneg (mul_nonneg (cut_nonneg _ _) (fac_nonneg _ _)) (fac_nonneg _ _)

/-- The range of the integral is cut where one factor vanishes. -/
private theorem integral_eq_of_vanish {f : ℝ → ℝ} (hf : Continuous f) {c L : ℝ} (hcL : c ≤ L)
    (h : ∀ v, c ≤ v → f v = 0) : ∫ v in (0 : ℝ)..L, f v = ∫ v in (0 : ℝ)..c, f v := by
  have h0 : ∫ v in c..L, f v = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_).trans (by simp)
    rw [Set.uIcc_of_le hcL] at hv
    exact h v hv.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 c) (hf.intervalIntegrable c L),
    h0, add_zero]

/-! ### The extremal pair -/

/-- The integral of the extremal pair in terms of `votePfInt`. -/
private theorem integral_extremal {κ : Type*} (T : Finset κ) {V : ℕ} (hT : #T = V - 2) (t : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hc1 : c ≤ 1) : ∫ v in (0 : ℝ)..c, fac (Real.exp t) v * facs T (fun _ => 1) v =
      Real.exp (-t) * votePfInt V t (min 1 (c * Real.exp t)) := by
  have hE := Real.exp_pos t
  have hcont : Continuous fun v => fac (Real.exp t) v * facs T (fun _ => 1) v := (fac_cont _).mul (facs_cont _ _)
  set c' := min c (Real.exp (-t)) with hc'
  have hc'0 : 0 ≤ c' := le_min hc (Real.exp_pos _).le
  have hc'E : c' * Real.exp t = min 1 (c * Real.exp t) := by
    rw [hc', min_mul_of_nonneg _ _ hE.le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, min_comm]
  have h1 : ∫ v in (0 : ℝ)..c, fac (Real.exp t) v * facs T (fun _ => 1) v =
      ∫ v in (0 : ℝ)..c', fac (Real.exp t) v * facs T (fun _ => 1) v := by
    rcases le_total c (Real.exp (-t)) with h | h
    · rw [hc', min_eq_left h]
    · rw [hc', min_eq_right h]
      refine integral_eq_of_vanish hcont h fun v hv => ?_
      have h2 := mul_le_mul_of_nonneg_right hv hE.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      rw [fac_eq_zero h2, zero_mul]
  have h2 := integral_scale (fun v => (1 - v * Real.exp t) * (1 - v) ^ (V - 2)) hE (c' * Real.exp t)
  rw [mul_div_cancel_right₀ _ hE.ne'] at h2
  have h3 : ∫ v in (0 : ℝ)..c', fac (Real.exp t) v * facs T (fun _ => 1) v =
      ∫ v in (0 : ℝ)..c', (1 - v * Real.exp t) * (1 - v) ^ (V - 2) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hc'0] at hv
    have h4 : v * Real.exp t ≤ 1 :=
      (mul_le_mul_of_nonneg_right hv.2 hE.le).trans (hc'E.le.trans (min_le_left _ _))
    have h5 : v ≤ 1 := hv.2.trans ((min_le_left _ _).trans hc1)
    simp only [facs, fac, prod_const, hT, mul_one]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  rw [h1, h3, ← hc'E, votePfInt, ← mul_right_inj' hE.ne', ← h2, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [div_mul_cancel₀ _ hE.ne', Real.exp_neg, div_eq_mul_inv]

/-- An integral of factors over `[0, c]` is positive. -/
private theorem integral_facs_pos {κ : Type*} (T : Finset κ) (x : κ → ℝ) (E : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < ∫ v in (0 : ℝ)..c, fac E v * facs T x v := by
  refine intervalIntegral.integral_pos hc ((fac_cont E).mul (facs_cont T x)).continuousOn
    (fun v _ => mul_nonneg (fac_nonneg _ _) (facs_nonneg _ _ _)) ⟨0, ⟨le_rfl, hc.le⟩, ?_⟩
  simp [fac, facs]

/-- The value `exp (votePfEps V a b)` as a ratio of the two integrals of the extremal pair. -/
private theorem exp_votePfEps_mul {κ : Type*} (T : Finset κ) {V : ℕ} (hT : #T = V - 2) {a b : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) :
    Real.exp (votePfEps V a b) * ∫ v in (0 : ℝ)..1, fac (Real.exp a) v * facs T (fun _ => 1) v =
      Real.exp b * ∫ v in (0 : ℝ)..(1 / Real.exp b), fac (Real.exp (a - b)) v * facs T (fun _ => 1) v := by
  have hB := Real.exp_pos b
  have h1 := integral_extremal T hT a zero_le_one le_rfl
  have h2 := integral_extremal T hT (a - b) (c := 1 / Real.exp b) (by positivity)
    ((div_le_one hB).2 (Real.one_le_exp hb))
  have e1 : 1 / Real.exp b * Real.exp (a - b) = Real.exp (a - 2 * b) := by
    rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have p1 := integral_facs_pos T (fun _ => 1) (Real.exp a) zero_lt_one
  have p2 := integral_facs_pos T (fun _ => 1) (Real.exp (a - b)) (c := 1 / Real.exp b) (by positivity)
  rw [one_mul, min_eq_left (Real.one_le_exp (hb.trans hba))] at h1
  rw [e1] at h2
  rw [h1] at p1 ⊢
  rw [h2] at p2 ⊢
  have q1 := pos_of_mul_pos_right p1 (Real.exp_pos _).le
  have q2 := pos_of_mul_pos_right p2 (Real.exp_pos _).le
  rw [votePfEps, Real.exp_add, Real.exp_log (div_pos q2 q1)]
  have e2 : Real.exp (2 * b) * Real.exp (-a) = Real.exp b * Real.exp (-(a - b)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  field_simp
  linear_combination e2

/-- The new integral of the extremal family does not decrease when the transfer grows from `D` to `b`. -/
private theorem integral_extremal_mono {κ : Type*} (T : Finset κ) {a b D : ℝ} (hDb : D ≤ b) :
    Real.exp D * ∫ v in (0 : ℝ)..(1 / Real.exp D), fac (Real.exp (a - D)) v * facs T (fun _ => 1) v ≤
      Real.exp b * ∫ v in (0 : ℝ)..(1 / Real.exp b), fac (Real.exp (a - b)) v * facs T (fun _ => 1) v := by
  rw [← integral_scale (fun v => fac (Real.exp (a - D)) v * facs T (fun _ => 1) v) (Real.exp_pos D),
    ← integral_scale (fun v => fac (Real.exp (a - b)) v * facs T (fun _ => 1) v) (Real.exp_pos b)]
  have hc : ∀ c E : ℝ, Continuous fun v => fac E (v / c) * facs T (fun _ => 1) (v / c) := fun c E =>
    ((fac_cont E).mul (facs_cont T _)).comp (continuous_id.div_const c)
  refine intervalIntegral.integral_mono_on zero_le_one ((hc _ _).intervalIntegrable _ _)
    ((hc _ _).intervalIntegrable _ _) fun v hv => ?_
  have hDb' := Real.exp_le_exp.2 hDb
  simp only [facs, fac_div]
  refine mul_le_mul (fac_anti hv.1 ?_) (prod_le_prod₀ (fun _ _ => fac_nonneg _ _) fun j _ => fac_anti hv.1 ?_)
    (prod_nonneg fun _ _ => fac_nonneg _ _) (fac_nonneg _ _)
  · rw [← Real.exp_sub, ← Real.exp_sub]
    exact Real.exp_le_exp.2 (by linarith)
  · exact one_div_le_one_div_of_le (Real.exp_pos D) hDb'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem pfLaw_eq_facs (s : ι → ℝ) (i : ι) :
    pfLaw s i = ∫ u in (0 : ℝ)..1, facs (univ.erase i) (fun j => Real.exp (s j - s i)) u := pfLaw_eq_integral s i

private theorem facs_erase {κ : Type*} [DecidableEq κ] {S : Finset κ} {k : κ} (hk : k ∈ S) (x : κ → ℝ) (v : ℝ) :
    facs S x v = fac (x k) v * facs (S.erase k) x v := (mul_prod_erase S _ hk).symm

/-- The common score `c` of the output token as a scale of the integral. -/
private theorem integral_shift {κ : Type*} (S : Finset κ) (w : κ → ℝ) (c : ℝ) :
    ∫ u in (0 : ℝ)..1, facs S (fun j => Real.exp (w j - c)) u =
      Real.exp c * ∫ v in (0 : ℝ)..(1 / Real.exp c), facs S (fun j => Real.exp (w j)) v := by
  rw [← integral_scale _ (Real.exp_pos c)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [facs, fac_div, Real.exp_sub]

/-- **The upper bound** for each neighbouring pair of vote vectors. -/
theorem pfLaw_le_of_shardAdj {a b : ℝ} (hba : b ≤ a) (hV : 2 ≤ Fintype.card ι) {s s' : ι → ℝ} (h : ShardAdj a b s s')
    (i : ι) : pfLaw s i ≤ Real.exp (votePfEps (Fintype.card ι) a b) * pfLaw s' i := by
  obtain ⟨h0, h0', hs, hs', hd⟩ := h
  have hb : 0 ≤ b := by
    have := sum_nonneg fun j (_ : j ∈ univ) => abs_nonneg (s j - s' j)
    linarith
  -- the common part `z`, the losses `d`, and the competitor `k` with the largest common part
  set z : ι → ℝ := fun j => min (s j) (s' j) with hz
  set d : ι → ℝ := fun j => s' j - z j with hdd
  have hz0 : ∀ j, 0 ≤ z j := fun j => le_min (h0 j) (h0' j)
  have hd0 : ∀ j, 0 ≤ d j := fun j => sub_nonneg.2 (min_le_right _ _)
  have hzd : ∀ j, z j + d j = s' j := fun j => by simp only [hdd]; ring
  have hne : (univ.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ]; omega
  obtain ⟨k, hk, hmax⟩ := exists_max_image (univ.erase i) z hne
  set T := (univ.erase i).erase k with hT
  have hTcard : #T = Fintype.card ι - 2 := by
    rw [hT, card_erase_of_mem hk, card_erase_of_mem (mem_univ i), card_univ, Nat.sub_sub]
  set D := ∑ j ∈ univ.erase i, d j with hD
  have hD0 : 0 ≤ D := sum_nonneg fun j _ => hd0 j
  have e1 := add_sum_erase univ s (mem_univ i)
  have e2 := add_sum_erase univ s' (mem_univ i)
  rw [hs] at e1
  rw [hs'] at e2
  have hgain : s i ≤ s' i + D := by
    have : ∑ j ∈ univ.erase i, (s' j - s j) ≤ D := sum_le_sum fun j _ => sub_le_sub_left (min_le_left _ _) _
    rw [sum_sub_distrib] at this
    linarith
  have hDb : D ≤ b := by
    have h1 : D ≤ ∑ j, d j := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => hd0 j
    have h2 : ∑ j, |s j - s' j| = ∑ j, (2 * d j + (s j - s' j)) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [hdd, hz]
      rcases le_total (s j) (s' j) with hj | hj
      · rw [min_eq_left hj, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right hj, abs_of_nonneg (by linarith)]; ring
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib s s', hs, hs'] at h2
    linarith
  have hka : z k + D + s' i ≤ a := by
    have h1 : z k ≤ ∑ j ∈ univ.erase i, z j := single_le_sum (f := z) (fun j _ => hz0 j) hk
    have h2 : D = ∑ j ∈ univ.erase i, s' j - ∑ j ∈ univ.erase i, z j := by rw [hD, ← sum_sub_distrib]
    linarith
  have hua : s' i ≤ a := by linarith [hz0 k]
  -- abbreviations for the integrals
  set u := s' i with hu
  set x : ι → ℝ := fun j => Real.exp (z j) with hx
  have hKpos := Real.exp_pos D
  have hK : 1 ≤ Real.exp D := Real.one_le_exp hD0
  have hU := Real.exp_pos u
  have hKE : Real.exp D * Real.exp (a - D) = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  have hKX : Real.exp D * x k = Real.exp (z k + D) := by rw [hx, ← Real.exp_add, add_comm]
  -- the new probability
  have hnew : pfLaw s i ≤ Real.exp (u + D) *
      ∫ v in (0 : ℝ)..(1 / Real.exp u / Real.exp D), facs T x v * fac (x k) v := by
    have e3 : (1 : ℝ) / Real.exp u / Real.exp D = 1 / Real.exp (u + D) := by rw [Real.exp_add, div_div]
    have e4 : ∀ v, facs T x v * fac (x k) v = facs (univ.erase i) x v := fun v => by rw [facs_erase hk, mul_comm]
    simp only [e3, e4]
    rw [hx, ← integral_shift, pfLaw_eq_facs]
    refine intervalIntegral.integral_mono_on zero_le_one ((facs_cont _ _).intervalIntegrable _ _)
      ((facs_cont _ _).intervalIntegrable _ _) fun v hv => facs_anti _ (fun j _ => Real.exp_le_exp.2 ?_) hv.1
    have : z j ≤ s j := min_le_left _ _
    linarith
  -- the old probability: move all losses to `k`
  have hold : Real.exp u * ∫ v in (0 : ℝ)..(1 / Real.exp u), facs T x v * fac (Real.exp D * x k) v ≤ pfLaw s' i := by
    rw [pfLaw_eq_facs, integral_shift]
    refine mul_le_mul_of_nonneg_left ?_ hU.le
    refine intervalIntegral.integral_mono_on (by positivity)
      (((facs_cont _ _).mul (fac_cont _)).intervalIntegrable _ _)
      ((facs_cont _ _).intervalIntegrable _ _) fun v hv => ?_
    have h1 := facs_concentrate T (z := z) (d := d) (t := z k) (p := d k) hv.1
      (fun j hj => hmax j (mem_of_mem_erase hj)) (fun j _ => hd0 j) (hd0 k)
    rw [add_assoc, add_sum_erase _ _ hk] at h1
    simp only [hzd] at h1
    rw [facs_erase hk, hKX, mul_comm]
    exact h1
  -- the three steps
  have hstep1 := integral_transfer_le T (x := x) (fun j _ => (Real.exp_pos _).le) (A := 1 / Real.exp u)
    (K := Real.exp D) (X := x k) (Y := Real.exp (a - D)) (by positivity) hK (Real.exp_pos _).le
    (Real.exp_le_exp.2 (by linarith [h0' i]))
  have hstep2 := integral_remove_le T (x := x) (fun j _ => Real.one_le_exp (hz0 j)) hK
    (E := Real.exp (a - D)) (Real.one_le_exp (by linarith))
  have hstep3 := integral_extremal_mono T (a := a) hDb
  rw [← exp_votePfEps_mul T hTcard hb hba] at hstep3
  rw [hKE] at hstep1 hstep2
  have hu1 : 1 / Real.exp u ≤ 1 := (div_le_one hU).2 (Real.one_le_exp (h0' i))
  -- the old score `u` of the output token can be replaced by zero
  have hM : ∫ v in (0 : ℝ)..1, fac (Real.exp a) v * facs T x v =
      ∫ v in (0 : ℝ)..(1 / Real.exp u), facs T x v * fac (Real.exp a) v := by
    simp only [mul_comm (facs T x _)]
    refine integral_eq_of_vanish (f := fun v => fac (Real.exp a) v * facs T x v) ((fac_cont _).mul (facs_cont _ _)) hu1 fun v hv => ?_
    have h1 : 1 ≤ v * Real.exp a := by
      have h2 := mul_le_mul hv (Real.exp_le_exp.2 hua) hU.le (le_trans (by positivity) hv)
      rwa [one_div, inv_mul_cancel₀ hU.ne'] at h2
    rw [fac_eq_zero h1, zero_mul]
  have hN : ∫ v in (0 : ℝ)..(1 / Real.exp u / Real.exp D), facs T x v * fac (Real.exp (a - D)) v ≤
      ∫ v in (0 : ℝ)..(1 / Real.exp D), fac (Real.exp (a - D)) v * facs T x v := by
    simp only [mul_comm (facs T x _)]
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) (div_le_div_of_nonneg_right hu1 hKpos.le)
      (Filter.Eventually.of_forall fun v => mul_nonneg (fac_nonneg _ _) (facs_nonneg _ _ _))
      (((fac_cont _).mul (facs_cont _ _)).intervalIntegrable _ _)
  rw [← hM] at hstep1
  have pM := integral_facs_pos T x (Real.exp a) zero_lt_one
  have pM0 := integral_facs_pos T (fun _ => 1) (Real.exp a) zero_lt_one
  have pO : 0 ≤ ∫ v in (0 : ℝ)..(1 / Real.exp u), facs T x v * fac (Real.exp D * x k) v :=
    intervalIntegral.integral_nonneg (by positivity) fun v _ => mul_nonneg (facs_nonneg _ _ _) (fac_nonneg _ _)
  refine hnew.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hold (Real.exp_pos _).le))
  rw [Real.exp_add]
  generalize (∫ v in (0 : ℝ)..(1 / Real.exp u / Real.exp D), facs T x v * fac (x k) v) = N at *
  generalize (∫ v in (0 : ℝ)..(1 / Real.exp u / Real.exp D), facs T x v * fac (Real.exp (a - D)) v) = N' at *
  generalize (∫ v in (0 : ℝ)..(1 / Real.exp D), fac (Real.exp (a - D)) v * facs T x v) = N'' at *
  generalize (∫ v in (0 : ℝ)..(1 / Real.exp D), fac (Real.exp (a - D)) v * facs T (fun _ => 1) v) = N0 at *
  generalize (∫ v in (0 : ℝ)..1, fac (Real.exp a) v * facs T x v) = M at *
  generalize (∫ v in (0 : ℝ)..1, fac (Real.exp a) v * facs T (fun _ => 1) v) = M0 at *
  generalize (∫ v in (0 : ℝ)..(1 / Real.exp u), facs T x v * fac (Real.exp D * x k) v) = O at *
  generalize Real.exp (votePfEps (Fintype.card ι) a b) = Q at *
  -- `N M ≤ N'' O` and `N'' M0 ≤ N0 M`, hence `N M0 ≤ N0 O`
  have k1 : N * M ≤ N'' * O := hstep1.trans (mul_le_mul_of_nonneg_right hN pO)
  have k2 : N * M0 ≤ N0 * O := by
    refine le_of_mul_le_mul_right ?_ pM
    have := mul_le_mul_of_nonneg_right k1 pM0.le
    have := mul_le_mul_of_nonneg_right hstep2 pO
    linarith
  have k3 : Real.exp D * N ≤ Q * O := by
    refine le_of_mul_le_mul_right ?_ pM0
    have := mul_le_mul_of_nonneg_left k2 hKpos.le
    have := mul_le_mul_of_nonneg_right hstep3 pO
    linarith
  have := mul_le_mul_of_nonneg_left k3 hU.le
  linarith

/-- **The bound is attained.** In the old vector `s'` one item has all votes; in the new vector `s` the amount `b` moves from it to
the output item `i₀`. -/
theorem pfLaw_vote_attains {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hV : 2 ≤ Fintype.card ι) (i₀ : ι) :
    ∃ s s' : ι → ℝ, ShardAdj a b s s' ∧ pfLaw s i₀ = Real.exp (votePfEps (Fintype.card ι) a b) * pfLaw s' i₀ := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨i₁, hne⟩ := exists_ne i₀
  have hk : i₁ ∈ univ.erase i₀ := mem_erase.2 ⟨hne, mem_univ _⟩
  have ha : 0 ≤ a := hb.trans hba
  set s : ι → ℝ := fun j => (if j = i₀ then b else 0) + if j = i₁ then a - b else 0 with hs
  set s' : ι → ℝ := fun j => if j = i₁ then a else 0 with hs'
  set T := (univ.erase i₀).erase i₁ with hT
  have hTcard : #T = Fintype.card ι - 2 := by
    rw [hT, card_erase_of_mem hk, card_erase_of_mem (mem_univ i₀), card_univ, Nat.sub_sub]
  have hdiff : ∀ j, |s j - s' j| = (if j = i₀ then b else 0) + if j = i₁ then b else 0 := fun j => by
    simp only [hs, hs']
    by_cases h0 : j = i₀
    · have h1 : j ≠ i₁ := fun h => hne (h.symm.trans h0)
      simp [h0, hne.symm, abs_of_nonneg hb]
    · by_cases h1 : j = i₁
      · simp [h1, hne, abs_of_nonneg hb]
      · simp [h0, h1]
  refine ⟨s, s', ⟨fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [hs]
    split_ifs <;> linarith
  · simp only [hs']
    split_ifs <;> linarith
  · simp [hs, sum_add_distrib]
  · simp [hs']
  · simp only [hdiff, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    linarith
  have hmem : ∀ j ∈ T, j ≠ i₀ ∧ j ≠ i₁ := fun j hj =>
    ⟨ne_of_mem_erase (mem_of_mem_erase hj), ne_of_mem_erase hj⟩
  -- each law is the integral of the extremal pair
  have hlaw : ∀ (w : ι → ℝ) (t : ℝ), w i₁ = t → (∀ j ∈ T, w j = 0) → pfLaw w i₀ = Real.exp (w i₀) *
      ∫ v in (0 : ℝ)..(1 / Real.exp (w i₀)), fac (Real.exp t) v * facs T (fun _ => 1) v := fun w t h1 h2 => by
    rw [pfLaw_eq_facs, integral_shift]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [facs_erase hk, h1]
    congr 1
    exact prod_congr rfl fun j hj => by simp only [h2 j hj, Real.exp_zero]
  have hs0 : s i₀ = b := by simp [hs, hne.symm]
  have hs0' : s' i₀ = 0 := by simp [hs', hne.symm]
  rw [hlaw s (a - b) (by simp [hs, hne]) fun j hj => by simp [hs, hmem j hj],
    hlaw s' a (by simp [hs']) fun j hj => by simp [hs', hmem j hj], hs0, hs0', Real.exp_zero, one_mul, div_one,
    exp_votePfEps_mul T hTcard hb hba]

/-- **The exact pure differential privacy parameter of permute-and-flip on vote counts.** -/
theorem pfLaw_vote_iff {a b ε : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hV : 2 ≤ Fintype.card ι) :
    (∀ s s' : ι → ℝ, ShardAdj a b s s' → ∀ i, pfLaw s i ≤ Real.exp ε * pfLaw s' i) ↔
      votePfEps (Fintype.card ι) a b ≤ ε := by
  constructor
  · intro h
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨s, s', hadj, heq⟩ := pfLaw_vote_attains hb hba hV i₀
    have h1 := h s s' hadj i₀
    rw [heq] at h1
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_right h1 (pfLaw_pos s' i₀))
  · intro h s s' hadj i
    exact (pfLaw_le_of_shardAdj hba hV hadj i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (pfLaw_pos s' i).le)

/-! ### Comparison with other bounds -/

private theorem votePfInt_cont (V : ℕ) (t : ℝ) : Continuous fun v : ℝ => (1 - v) * (1 - v * Real.exp (-t)) ^ (V - 2) := by
  fun_prop

private theorem votePfInt_factor_nonneg {t : ℝ} (ht : 0 ≤ t) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 - v * Real.exp (-t) := by
  have := (mul_le_of_le_one_right hv.1 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans hv.2
  linarith

private theorem votePfInt_pos (V : ℕ) {t h : ℝ} (ht : 0 ≤ t) (h0 : 0 < h) (h1 : h ≤ 1) : 0 < votePfInt V t h := by
  refine intervalIntegral.integral_pos h0 (votePfInt_cont V t).continuousOn (fun v hv => ?_)
    ⟨0, ⟨le_rfl, h0.le⟩, by simp⟩
  exact mul_nonneg (by linarith [hv.2]) (pow_nonneg (votePfInt_factor_nonneg ht ⟨hv.1.le, hv.2.trans h1⟩) _)

/-- For three or more candidates the vote parameter is strictly smaller than the usual bound `2 b`. -/
theorem votePfEps_lt_two_mul {V : ℕ} (hV : 3 ≤ V) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : votePfEps V a b < 2 * b := by
  have hh0 : 0 < min 1 (Real.exp (a - 2 * b)) := lt_min one_pos (Real.exp_pos _)
  have hab : 0 ≤ a - b := sub_nonneg.2 hba
  have p1 := votePfInt_pos V hab hh0 (min_le_left _ _)
  have p2 := votePfInt_pos V (hb.le.trans hba) one_pos le_rfl
  have h1 : votePfInt V (a - b) (min 1 (Real.exp (a - 2 * b))) ≤ votePfInt V (a - b) 1 := by
    refine intervalIntegral.integral_mono_interval le_rfl hh0.le (min_le_left _ _) ?_
      ((votePfInt_cont V _).intervalIntegrable _ _)
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun v hv => ?_)
    exact mul_nonneg (by linarith [hv.2]) (pow_nonneg (votePfInt_factor_nonneg hab ⟨hv.1.le, hv.2⟩) _)
  have hexp : Real.exp (-a) < Real.exp (-(a - b)) := Real.exp_lt_exp.2 (by linarith)
  have h2 : votePfInt V (a - b) 1 < votePfInt V a 1 := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
      (votePfInt_cont V _).continuousOn (votePfInt_cont V _).continuousOn (fun v hv => ?_)
      ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (votePfInt_factor_nonneg hab ⟨hv.1.le, hv.2⟩) ?_ _)
        (by linarith [hv.2])
      have := mul_le_mul_of_nonneg_left hexp.le hv.1.le
      linarith
    · refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith)
        (votePfInt_factor_nonneg hab (by constructor <;> norm_num)) (by omega)) (by norm_num)
  have := Real.log_neg (div_pos p1 p2) ((div_lt_one p2).2 (h1.trans_lt h2))
  rw [votePfEps]
  linarith

/-- Equal vote vectors need no privacy parameter. -/
theorem votePfEps_zero (V : ℕ) {a : ℝ} (ha : 0 ≤ a) : votePfEps V a 0 = 0 := by
  rw [votePfEps, mul_zero, sub_zero, min_eq_left (Real.one_le_exp ha),
    div_self (votePfInt_pos V ha one_pos le_rfl).ne', Real.log_one, add_zero]

/-- The vote parameter is at most the parameter of the box `[0, a]`. -/
theorem votePfEps_le_pfEps {V : ℕ} (hV : 2 ≤ V) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    votePfEps V a b ≤ pfEps V a b := by
  have hc : 2 ≤ Fintype.card (Fin V) := by rwa [Fintype.card_fin]
  have h1 := (pfLaw_box_iff (ι := Fin V) hb hba hc).2 le_rfl
  have h2 := (pfLaw_vote_iff (ι := Fin V) hb hba hc).1 fun s s' h => h1 s s' h.boxAdj
  rwa [Fintype.card_fin] at h2

end DPLean
