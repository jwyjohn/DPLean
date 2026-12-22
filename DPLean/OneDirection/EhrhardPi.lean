import DPLean.OneDirection.EhrhardLine

/-!
# Ehrhard's inequality on `ℝⁿ`, functional form

The step from the line to `ℝⁿ` is an induction on the dimension.

The inequality is due to Ehrhard (1983), Latała (1996) and Borell (2003). Other Lean proofs exist,
for example `EhrhardGaussian` in the repository `LeanPool/lean-pool`. This proof is independent and
short: it covers only the case that the project needs (Lipschitz functions).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The standard Gaussian measure on `ι → ℝ`. -/
noncomputable def stdPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdPi ι) := by
  unfold stdPi; infer_instance

/-- `Fin.cons` is 1-Lipschitz in each variable for the sup metric. -/
private theorem dist_cons_le {n : ℕ} (x x' : ℝ) (z z' : Fin n → ℝ) :
    dist (Fin.cons x z : Fin (n + 1) → ℝ) (Fin.cons x' z') ≤ max (dist x x') (dist z z') := by
  refine (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using Or.inr (dist_le_pi_dist z z' j)

private theorem lipschitz_cons_right {n : ℕ} {Λ : ℝ≥0} {h : (Fin (n + 1) → ℝ) → ℝ}
    (H : LipschitzWith Λ h) (x : ℝ) :
    LipschitzWith Λ (fun z : Fin n → ℝ => h (Fin.cons x z)) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => (H.dist_le_mul _ _).trans ?_
  have := dist_cons_le x x z z'
  rw [dist_self, max_eq_right dist_nonneg] at this
  gcongr

/-- The partial probit mean keeps the Lipschitz constant. -/
private theorem lipschitz_probitMean_cons {n : ℕ} {Λ : ℝ≥0} {h : (Fin (n + 1) → ℝ) → ℝ}
    (H : LipschitzWith Λ h) :
    LipschitzWith Λ (fun x : ℝ => probitMean (stdPi (Fin n)) (fun z => h (Fin.cons x z))) := by
  refine LipschitzWith.of_le_add_mul Λ fun x x' => ?_
  refine probitMean_le_add (lipschitz_cons_right H x').continuous.measurable
    (lipschitz_cons_right H x).continuous.measurable (by positivity) fun z => ?_
  have h1 : h (Fin.cons x z) ≤ h (Fin.cons x' z)
      + Λ * dist (Fin.cons x z : Fin (n + 1) → ℝ) (Fin.cons x' z) := H.le_add_mul _ _
  have h2 := dist_cons_le x x' z z
  rw [dist_self, max_eq_left dist_nonneg] at h2
  have h3 : (Λ : ℝ) * dist (Fin.cons x z : Fin (n + 1) → ℝ) (Fin.cons x' z)
      ≤ Λ * dist x x' := by gcongr
  linarith

/-- Fubini for the probit mean: split off the first coordinate. -/
private theorem probitMean_succ {n : ℕ} {Λ : ℝ≥0} {h : (Fin (n + 1) → ℝ) → ℝ}
    (H : LipschitzWith Λ h) :
    probitMean (gaussianReal 0 1)
        (fun x : ℝ => probitMean (stdPi (Fin n)) (fun z => h (Fin.cons x z)))
      = probitMean (stdPi (Fin (n + 1))) h := by
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      Phi (h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p)))
      ((gaussianReal 0 1).prod (stdPi (Fin n))) :=
    integrable_Phi (H.continuous.measurable.comp (MeasurableEquiv.measurable _))
  have key : ∫ y, Phi (h y) ∂(stdPi (Fin (n + 1)))
      = ∫ x, ∫ z, Phi (h (Fin.cons x z)) ∂(stdPi (Fin n)) ∂(gaussianReal 0 1) := by
    refine (hmp.integral_comp' (g := fun y => Phi (h y))).symm.trans ?_
    refine (integral_prod _ hint).trans ?_
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  unfold probitMean
  rw [key]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Phi_probitMean (lipschitz_cons_right H x).continuous.measurable

/-- Ehrhard's inequality on `Fin n → ℝ`, by induction on `n`. -/
private theorem ehrhard_fin {Λ : ℝ≥0} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) :
    ∀ {h₀ h₁ hₛ : (Fin n → ℝ) → ℝ}, LipschitzWith Λ h₀ → LipschitzWith Λ h₁ →
      LipschitzWith Λ hₛ →
      (∀ x y, (1 - s) * h₀ x + s * h₁ y ≤ hₛ ((1 - s) • x + s • y)) →
      (1 - s) * probitMean (stdPi (Fin n)) h₀ + s * probitMean (stdPi (Fin n)) h₁
        ≤ probitMean (stdPi (Fin n)) hₛ := by
  induction n with
  | zero =>
    intro h₀ h₁ hₛ _ _ _ hle
    -- the space has one point, so each function is constant
    have hc : ∀ h : (Fin 0 → ℝ) → ℝ, probitMean (stdPi (Fin 0)) h = h 0 := fun h => by
      have : h = fun _ => h 0 := funext fun x => by rw [Subsingleton.elim x 0]
      rw [this]
      exact probitMean_const _
    rw [hc, hc, hc]
    simpa using hle 0 0
  | succ n ih =>
    intro h₀ h₁ hₛ H₀ H₁ Hₛ hle
    rw [← probitMean_succ H₀, ← probitMean_succ H₁, ← probitMean_succ Hₛ]
    refine ehrhard_line (lipschitz_probitMean_cons H₀) (lipschitz_probitMean_cons H₁)
      (lipschitz_probitMean_cons Hₛ) hs0 hs1 fun x y => ?_
    refine ih (lipschitz_cons_right H₀ x) (lipschitz_cons_right H₁ y)
      (lipschitz_cons_right Hₛ _) fun z w => ?_
    refine (hle (Fin.cons x z) (Fin.cons y w)).trans_eq (congrArg hₛ ?_)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The probit mean does not change under a relabelling of the coordinates. -/
private theorem probitMean_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (h : (ι → ℝ) → ℝ) :
    probitMean (stdPi κ) (fun z => h (fun i => z (e.symm i))) = probitMean (stdPi ι) h := by
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e
  have hT : ∀ z : κ → ℝ, MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e z
      = fun i => z (e.symm i) := fun z => funext fun i => by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply, e.symm_apply_apply]
  have hI := hmp.integral_comp' (g := fun y => Phi (h y))
  simp only [hT] at hI
  exact congrArg probit hI

private theorem lipschitz_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    {Λ : ℝ≥0} {h : (ι → ℝ) → ℝ} (H : LipschitzWith Λ h) :
    LipschitzWith Λ (fun z : κ → ℝ => h (fun i => z (e.symm i))) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => (H.dist_le_mul _ _).trans ?_
  gcongr
  exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist z z' (e.symm i)

/-- **Ehrhard's inequality on `ℝⁿ`**, for Lipschitz functions. -/
theorem ehrhard_pi {ι : Type*} [Fintype ι] {h₀ h₁ hₛ : (ι → ℝ) → ℝ} {Λ : ℝ≥0}
    (H₀ : LipschitzWith Λ h₀) (H₁ : LipschitzWith Λ h₁) (Hₛ : LipschitzWith Λ hₛ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hle : ∀ x y, (1 - s) * h₀ x + s * h₁ y ≤ hₛ ((1 - s) • x + s • y)) :
    (1 - s) * probitMean (stdPi ι) h₀ + s * probitMean (stdPi ι) h₁
      ≤ probitMean (stdPi ι) hₛ := by
  let e := (Fintype.equivFin ι).symm
  rw [← probitMean_reindex e h₀, ← probitMean_reindex e h₁, ← probitMean_reindex e hₛ]
  exact ehrhard_fin hs0 hs1 _ (lipschitz_reindex e H₀) (lipschitz_reindex e H₁)
    (lipschitz_reindex e Hₛ) fun x y => hle _ _

/-- For a convex Lipschitz `ψ`, the probit of the (smoothed) law of `ψ` is concave. -/
theorem concaveOn_probitMean_gap {ι : Type*} [Fintype ι] {ψ : (ι → ℝ) → ℝ} {Λ : ℝ≥0}
    (hconv : ConvexOn ℝ univ ψ) (hlip : LipschitzWith Λ ψ) {δ : ℝ} (hδ : 0 < δ) (b : ℝ) :
    ConcaveOn ℝ univ (fun k : ℝ => probitMean (stdPi ι) (fun x => (k + b - ψ x) / δ)) := by
  -- the function `x ↦ (k + b - ψ x) / δ` is Lipschitz with a constant independent of `k`
  have hL : ∀ k : ℝ, LipschitzWith (Real.toNNReal δ⁻¹ * Λ) (fun x => (k + b - ψ x) / δ) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hlip.dist_le_mul x y
    have h2 : (k + b - ψ x) / δ - (k + b - ψ y) / δ = -(δ⁻¹ * (ψ x - ψ y)) := by
      field_simp
      ring
    rw [Real.dist_eq] at h1 ⊢
    rw [h2, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hδ), NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_pos.2 hδ).le, mul_assoc]
    gcongr
  refine concaveOn_iff_forall_pos.2 ⟨convex_univ, fun k _ l _ r s hr hs hrs => ?_⟩
  obtain rfl : r = 1 - s := by linarith
  simp only [smul_eq_mul]
  refine ehrhard_pi (hL k) (hL l) (hL _) hs (by linarith) fun x y => ?_
  -- convexity of `ψ` gives the condition on the triple
  have hψ := hconv.2 (mem_univ x) (mem_univ y) hr.le hs.le hrs
  simp only [smul_eq_mul] at hψ
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  gcongr
  linarith

end DPLean
