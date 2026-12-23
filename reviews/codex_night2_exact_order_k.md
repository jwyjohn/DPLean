> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

**PARTIAL.** I proved the exact threshold
\[
\boxed{p_*(k,T)=1+\frac{T-k}{2k(T-1)}}
\]
for two families.

1. **Every sufficiently large \(T\)**, simultaneously for all \(1\le k\le T/2\).
2. **Every \(T=2k\)**, without any size restriction.

The first result also establishes eventual exact equality for every fixed \(k\), giving
\[
\lim_{T\to\infty}p_*(k,T)=1+\frac1{2k}.
\]

The sixth order coefficient is strictly positive throughout the conjectured range. Its exact necessary condition extends to an upper boundary asymptotic to \(0.7T\).

The balanced proof includes an exact integer certificate. All 8,459 coefficient checks passed.

The remaining gap is that the first proof gives no explicit cutoff. Possible finite exceptions with \(2\le k<T/2\) remain unresolved.

[Full report with proofs, failed approaches, and numerical checks](codex_night2_exact_order_k_full.md) · [Integer certificate](codex_night2_exact_order_k_certificate.py) · Numerical checks