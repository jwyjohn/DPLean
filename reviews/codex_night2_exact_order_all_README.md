# How to run the certificates of the exact order theorem

Run these commands in this directory (`reviews/`). The C++ program needs the Boost
multiprecision headers. On this machine they are in `/opt/homebrew/include`.

```bash
/usr/bin/clang++ -std=c++20 -O3 -ftrapv -I/opt/homebrew/include codex_night2_exact_order_all_certificate.cpp -o /tmp/exact_order_certificate
/tmp/exact_order_certificate all
uv run --no-project --with sympy python codex_night2_exact_order_all_barrier.py
uv run --no-project --with sympy python codex_night2_exact_order_k_certificate.py
```

Expected minimum of the integer lower bounds in the C++ program: 128887361. The
threshold is `0.03 * 2^32`, about 128849019. The number of checked cases is 8836 pairs,
7790 intervals and 12118 rectangles. The last script checks 8459 coefficients (`T = 2k`).
