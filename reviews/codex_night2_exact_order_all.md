> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

**PROVED for all.** For every integer \(2\le k<T/2\),
\[
\boxed{p_*(k,T)=1+\frac{T-k}{2k(T-1)}}.
\]

The proof uses the supplied \(p\ge3/2\) theorem. It establishes the entire remaining order interval through scalar differential inequalities, exact mixed moments and integer certificates.

All certificates passed, covering 8,836 individual pairs, 7,790 intervals and 12,118 parameter rectangles.

[Full report and complete proofs](codex_night2_exact_order_all_full.md) · [Integer certificate](codex_night2_exact_order_all_certificate.cpp) · [Bernstein certificate](codex_night2_exact_order_all_barrier.py) · Numerical checks

The stronger local interpolation inequality passed all 60 numerical tests and remains unproved. The threshold proof is independent of that inequality.

All files are confined to `scratch/codex_night2p/`. No project files were edited.