# Replacement text for DPLean/Allocation/Balanced

Line numbers refer to the reviewed sources. Each passage replaces the prose inside the existing comment delimiters.

## Main.lean

### Lines 8 to 11

Fix `k ≥ 1`, `T = 2k` and a positive finite number of independent epochs. In each epoch,
allocation selects a uniform subset of `k` steps. Poisson sampling selects each step
independently with probability `1/2`. The noise coordinates are independent standard
Gaussians, and each selected coordinate has the same shift `a`. The least `r ≥ 1`
such that the allocation remove moment is at most the Poisson remove moment for
every real `p ≥ r` and every `a > 0` is `1 + (T − k)/(2k(T − 1)) = 1 + 1/(2(2k − 1))`.

### Line 107

For measurable odd `f`, symmetry gives `coshMean b p f = 0` under Lean's convention
for the Bochner integral. The score functions used below are bounded.

### Line 116

For `p ≥ 0`, bound `cosh(y)^p` by a sum of two exponentials integrable under a Gaussian law.

### Lines 134 to 135

Factor the balanced likelihood ratio using a common translation of the arguments
of `cosh` and `tanh`. The translation cancels in each exponential term because each
sign vector has exactly `k` entries of each sign.

### Line 193

For `k ≥ 2` and `a > 0`, compare the remove moments of one epoch at order `p = 1 + α`
for `1/(2(2k − 1)) ≤ α ≤ 1/2`, including both endpoints.

### Lines 326 to 327

For every real shift `a`, every finite number of independent epochs and every order
at or above the critical order, the balanced remove moment is at most the Poisson
remove moment at rate `1/2`.

### Lines 386 to 387

For `k ≥ 1`, `T = 2k` and a positive finite number of independent epochs,
`1 + (T − k)/(2k(T − 1))` is the least `r ≥ 1` such that the balanced remove moment
is at most the Poisson remove moment at rate `1/2` for every real `p ≥ r` and every
common shift `a > 0`.

## Polynomial.lean

### Lines 6 to 15

For `k ≥ 2`, let `c = 1/(2(2k − 1))`, `A = balA k 2` and
`B = A r² (balLog r)² (1 − 3c²r²/4)`. For `0 ≤ r ≤ 4/5` and
`0 ≤ τ ≤ min(2r², r(1 − r))`, both `balK k r − 1` and `balL k c r τ` are at most `B`.

Only even degrees of `balW` contribute. The corrected bound is nondecreasing in
`τ`, so it suffices to evaluate it at `τ = r s(r)`, where `s(r) = 2r` for `r < 1/3`
and `s(r) = 1 − r` otherwise. On each interval, write `Δ = B − balL k c r (r s(r))`
and let `s` denote the coefficient list of the corresponding linear polynomial.
For `2 ≤ k ≤ 23`, the polynomial `f` represented by `exN k s` satisfies
`A r² f(r) = (1 + c) Δ`. For `k ≥ 24`, the polynomial `g` represented by `unN s`
satisfies `A r² g(r) ≤ Δ`. These relations also hold at `r = 0`.

The kernel evaluates `ncheck`, which compares integer coefficients after the
substitution `r = (a + b y)/(m(1 + y))` for `y ≥ 0` and clearing denominators.

### Line 129

For fixed `m ≥ 1`, the ratio `balA k (2m) / balA k 2` is nonincreasing for `k ≥ m`.

### Line 447

For `k = m + j`, the polynomial `dN m j` represents the numerator `2(2k − 1) · (balD k (2m) r)`.

### Line 474

The polynomial `balLog r = ∑_{j=0}^{11} r^j/(j + 1)`.

### Line 478

The polynomial `f` satisfying `A r² f(r) = (1 + c) Δ` in the module description.

### Line 505

The polynomial `g` satisfying `A r² g(r) ≤ Δ` for every `k ≥ 24` in the module description.

### Line 731

For `k ≥ 24` and `1 ≤ m < 24`, bound the factor `balG` for degree `2m` by `balUm`.

### Line 1112

Bound the corrected sum at the critical offset `α = 1/(2(2k − 1))` for order `p = 1 + α`.

## Fractional.lean

### Lines 7 to 8

`(α (1 − α) / 2) (y − 1)² / (1 + θ (y − 1))` with `θ = (2 − α) / 3`.
For bounded measurable `W ≥ 0` with `E[W] = 1`, any bounded measurable test function
`U` gives an upper bound for `E[W^(1 + α)]` in terms of mixed moments of `W` and `U`.

### Lines 15 to 16

For `y > 0`, the right side minus the left side is convex in `y`. Its value and
first derivative vanish at `y = 1`.

### Line 133

For `0 < α < 1`, bound `E[W^(1 + α)]` for bounded measurable `W ≥ 0` of mean one
and any bounded measurable test function `U`.

## Tilt.lean

### Lines 6 to 8

Let `b > 0` be the Gaussian variance. Let `X` have density proportional to
`cosh(x)^p` with respect to `N(0,b)`, and set `z = tanh X`. We bound the second
and fourth moments of `z`. For `p = 1 + α` with `0 < α ≤ 1/2`, we also bound
`−log(1 − E[z²])` by an explicit multiple of `b`.

### Line 16

The normalized integral of `f` with weight `cosh(x)^p` under `N(0,b)`.
For `f` integrable under the tilted law, this is its expectation.

### Line 524

The derivative of `tiltZ q` with respect to the positive scale `s`, expressed using
the zeroth and second unnormalized moments.

### Line 601

For `b > 0` and `0 < α ≤ 1/2`, bound `−log(1 − E[tanh² X])` under the
`cosh(x)^(1 + α)` tilt of `N(0,b)` by an explicit multiple of `b`.

## Defs.lean

### Lines 6 to 11

For `k ≥ 1` and `T = 2k`, `balW k z` averages `∏ᵢ (1 + σᵢ zᵢ)` over sign vectors
with exactly `k` positive entries. Its coefficient on each set of `l` coordinates
is `balCoef k l`, which vanishes for odd `l`. Its quadratic part is `balU k z`.
For independent copies of a score `z` with `|z| ≤ 1`, `E[z] = E[z³] = 0`,
`E[z²] = r` and `E[z⁴] = r² + τ`, the functions `balK`, `balM`, `balN` and `balZ`
give the moments in `balanced_moments`. The corrected bound `balL` combines these
moments. The polynomial `balLog` approximates the logarithmic factor in the comparison.

### Line 46

Under the score assumptions above and `0 < α < 1`, an upper bound for
`(E[W^(1 + α)] − 1) / ((1 + α) α / 2)`, where `W = balW k z`.

## Moments.lean

### Lines 6 to 8

For `k ≥ 1` and `2k` steps, the scores are independent copies of a measurable
random variable `z` with `|z| ≤ 1`, `E[z] = E[z³] = 0`, `E[z²] = r` and
`E[z⁴] = r² + τ`. We compute the moments of `balW` and `balU` used in the
fractional moment bound.

### Line 342

The linear functional sending `s^l` to `c l` for `l ≤ N` and to zero for `l > N`.

### Line 363

The linear functional sending `s^l y^j` to `c l` when `l ≤ N` and `j = m`,
and to zero otherwise.

## Core.lean

### Lines 8 to 9

For `0 < r ≤ 4/5`, combine the corrected moment bound, the mixed moment identities
and the polynomial inequalities. For `4/5 ≤ r < 1`, interpolate between the mean
and the second moment of `balW`.

### Line 127

For `4/5 ≤ r < 1`, twice the logarithm of the majorant at `A = 1/2` is at most
`(−log(1 − r))² / 2`.
