> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Section | Verdict | Audit finding |
|---|---|---|
| 1. Reduction | Correct | The small signal obstruction and change of measure hold. |
| 2. Scalar bounds | Correct | Both maximum principles, boundary extensions, (3) through (6), and the barrier certificate pass. |
| 3. Cost conversion | Correct | All constants, normalizations and remainder estimates in (7) through (9) hold. |
| 4. Large variance | Correct | The count estimate, concavity argument and continuation beyond \(\ell=3\) hold. |
| 5. Mixed moments | Correct | Independent derivation and exact enumeration confirm (12) through (16). |
| 6. Finite certificates | Correct | The retained degrees, omitted terms, Bernstein coefficients and Horner bounds are valid. |
| 7. Coverage and arithmetic | Correct | Every integer pair is covered. The interval arithmetic and elimination (18) are valid. |
| 7.3. Reproduction commands | Gap in documentation | The distributed filenames differ from the stated commands. The audit report supplies reproducible commands. |
| **Exact threshold theorem** | **Proved** | **No mathematical gap or invalid certificate step found.** |

[Full audit report](codex_night2_exact_order_all_audit_full.md)

### Independent verification

| Check | Result |
|---|---:|
| Finite integer pairs certified | 8,836 |
| Fixed \(k\) intervals certified | 7,790 |
| Large parameter rectangles certified | 12,118 |
| Independent rational cases | 1,180 passed |
| Final polynomial coefficients compared | 4,956,000 passed |
| Exact asymmetric discrete law tests | 20 passed |
| High precision final inequality tests | 2,496 passed |

The exact tail bound in (17) is \(0.008467535553730535\), below the certificate cutoff of \(0.03\). The complete C++ run with additional arithmetic sanitizers passed.

The high precision tests covered 48 pairs, including 46 outside the original direct numerical tests. The smallest lower bound on the log moment gap was \(6.63449639\times10^{-20}\), attained at \(k=2,T=1000,a=0.02,p=1+c\).

### Quotable theorem

> Let \(T\ge2\) and \(1\le k\le\lfloor T/2\rfloor\) be integers, let \(G_1,\ldots,G_T\) be independent standard normal variables, and for a common real \(a>0\) set \(\xi_i=\exp(aG_i-a^2/2)\), \(X=e_k(\xi_1,\ldots,\xi_T)/\binom Tk\), where \(e_k\) is the elementary symmetric polynomial, and \(Y=\prod_{i=1}^T(1-k/T+(k/T)\xi_i)\). The smallest real \(r\ge1\) such that \(\mathbb E X^p\le\mathbb E Y^p\) for every real \(p\ge r\) and every \(a>0\) is \(1+(T-k)/(2k(T-1))\). The comparison holds at this order. For every fixed \(p\) strictly between 1 and this order, the reverse inequality is strict for all sufficiently small positive \(a\).

All audit scripts, results and the report are confined to `scratch/codex_night2q/`. No project files were modified.