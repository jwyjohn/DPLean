import Mathlib

/-!
# Balanced random allocation: finite sums

For `k ≥ 1` and `T = 2k`, `balW k z` averages `∏ᵢ (1 + σᵢ zᵢ)` over sign vectors
with exactly `k` positive entries. Its coefficient on each set of `l` coordinates
is `balCoef k l`, which vanishes for odd `l`. Its quadratic part is `balU k z`.
For independent copies of a score `z` with `|z| ≤ 1`, `E[z] = E[z³] = 0`,
`E[z²] = r` and `E[z⁴] = r² + τ`, the functions `balK`, `balM`, `balN` and `balZ`
give the moments in `balanced_moments`. The corrected bound `balL` combines these
moments. The polynomial `balLog` approximates the logarithmic factor in the comparison.
-/

open Finset

namespace DPLean

/-- The coefficient of a product of `l` different scores. -/
noncomputable def balCoef (k l : ℕ) : ℝ :=
  if Even l then (-1) ^ (l / 2) * (k.choose (l / 2) : ℝ) / ((2 * k).choose l : ℝ) else 0

/-- The weight of the degree `l` in the second moment. -/
noncomputable def balA (k l : ℕ) : ℝ := ((2 * k).choose l : ℝ) * balCoef k l ^ 2

/-- The factor of the degree `l` for one multiplication by the quadratic part. -/
noncomputable def balD (k l : ℕ) (r : ℝ) : ℝ :=
  ((l : ℝ) * (2 * k - l + 1) - 2 * l * (2 * k - l) * r + (2 * k - l) * (l + 1) * r ^ 2) / (2 * (2 * k - 1))

/-- The extra term of the degree `l` from the centered squares. -/
noncomputable def balV (k l : ℕ) (r τ : ℝ) : ℝ :=
  (2 * k - l) / (2 * k - 1) ^ 2 * (τ * (l - (l + 1) * r) ^ 2 + τ ^ 2 * (l + 1) ^ 2 / (2 * (2 * k - l - 1)))

/-- The second moment of `balW`. -/
noncomputable def balK (k : ℕ) (r : ℝ) : ℝ := ∑ l ∈ range (2 * k + 1), balA k l * r ^ l

/-- The mixed moment `E W (W - 1) U`. -/
noncomputable def balM (k : ℕ) (r : ℝ) : ℝ := ∑ l ∈ Icc 2 (2 * k), balA k l * r ^ l * balD k l r

/-- The mixed moment `E W U²`. -/
noncomputable def balN (k : ℕ) (r : ℝ) : ℝ := balA k 2 * r ^ 2 * balD k 2 r

/-- The mixed moment `E W² U²`. -/
noncomputable def balZ (k : ℕ) (r τ : ℝ) : ℝ :=
  ∑ l ∈ range (2 * k + 1), balA k l * r ^ l * (balD k l r ^ 2 + balV k l r τ)

/-- Under the score assumptions above and `0 < α < 1`, an upper bound for
`(E[W^(1 + α)] − 1) / ((1 + α) α / 2)`, where `W = balW k z`. -/
noncomputable def balL (k : ℕ) (α r τ : ℝ) : ℝ :=
  balK k r - 1 + (1 - α) / (1 + α)
    * (balK k r - 1 - 2 * balM k r + (1 + α) / 3 * balN k r + (2 - α) / 3 * balZ k r τ)

/-- The start of the series of `-log (1 - r) / r`. -/
noncomputable def balLog (r : ℝ) : ℝ := ∑ j ∈ range 12, r ^ j / (j + 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conditional likelihood ratio of balanced allocation. -/
noncomputable def balW (k : ℕ) (z : ι → ℝ) : ℝ := ∑ S : Finset ι, balCoef k #S * ∏ i ∈ S, z i

/-- The quadratic part of `balW`. -/
noncomputable def balU (k : ℕ) (z : ι → ℝ) : ℝ := -(1 / (2 * k - 1)) * ∑ S ∈ powersetCard 2 (univ : Finset ι), ∏ i ∈ S, z i

end DPLean
