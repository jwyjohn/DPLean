"""Numerical table for `patient_allocation_adaptive` (floating point, not machine-checked).

A patient has m records. Each epoch has T steps; each record goes to one uniform step (balls-in-bins). Noise sigma, clipping norm 1.
 * eps_pois : Poisson sampling of the records with the rate 1/T (product of T * E one-dimensional steps, FFT).
 * eps_ours : the bound inf_h E_Q (L_pois - e^eps + h)_+^2 / (4 h).
 * eps_RA   : Monte Carlo estimate of the true value (one epoch only; P-samples of the exact likelihood ratio).
 * eps_grp  : the usual group-privacy conversion (m eps, delta (e^(m eps) - 1) / (e^eps - 1)) of the record-level Poisson curve.
Run: uv run --no-project --with numpy --with scipy python scripts/patient_allocation_bound.py
"""
import numpy as np
from scipy.stats import binom

def step_laws(m, T, sigma, R=12.0, npts=400001):
    q = 1.0 / T
    w = binom.pmf(np.arange(m + 1), m, q)
    y = np.linspace(-R * sigma, m + R * sigma, npts)
    h = y[1] - y[0]
    pdf0 = np.exp(-y**2 / (2 * sigma**2)) / (sigma * np.sqrt(2 * np.pi)) * h
    lr = np.zeros_like(y)
    for j in range(m + 1):
        if w[j] > 0:
            lr += w[j] * np.exp(j * y / sigma**2 - j * j / (2 * sigma**2))
    return pdf0, lr

def compose(m, T, sigma, E, dx=2e-4, logn=20):
    """The laws of the log likelihood ratio under P and under the tilted law L^2 dQ / z."""
    pdf0, lr = step_laws(m, T, sigma)
    n = 1 << logn
    k = np.rint(np.log(lr) / dx).astype(np.int64)
    idx = np.arange(n); idx[idx >= n // 2] -= n
    o = np.argsort(idx)
    out = []
    for w in (pdf0 * lr, pdf0 * lr**2):
        logz = np.log(w.sum())
        mass = np.zeros(n)
        np.add.at(mass, k % n, w / w.sum())
        out += [np.maximum(np.fft.irfft(np.fft.rfft(mass) ** (T * E), n), 0)[o], logz * T * E]
    return idx[o] * dx, out[0], out[2], np.exp(out[3])

def delta(l, p, eps):
    s = l > eps
    return (p[s] * -np.expm1(eps - l[s])).sum()

def bound(l, u, z, eps):
    g = np.exp(eps); best = 1.0
    for h in g * np.logspace(-3.5, 0, 120):
        c = max(g - h, 1e-300)
        s = l > np.log(c)
        best = min(best, z * (u[s] * np.expm1(np.log(c) - l[s]) ** 2).sum() / (4 * h))
    return best

def solve(fn, d, lo=0.0, hi=60.0, it=40):
    for _ in range(it):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if fn(mid) > d else (lo, mid)
    return hi

def ra_losses(m, T, sigma, N, seed=0, batch=500):
    """log likelihood ratio of m records in T bins: m!/T^m [z^m] prod_t sum_c z^c exp(c y/s^2 - c^2/(2 s^2)) / c!."""
    rng = np.random.default_rng(seed)
    fact = np.cumprod(np.concatenate([[1.0], np.arange(1, m + 1)]))
    c = np.arange(m + 1)
    out = []
    for _ in range(N // batch):
        y = rng.standard_normal((batch, T)) * sigma
        a = rng.integers(0, T, (batch, m))
        for i in range(m):
            y[np.arange(batch), a[:, i]] += 1
        f = np.exp(c * y[:, :, None] / sigma**2 - c**2 / (2 * sigma**2)) / fact * (1.0 / T) ** c   # (batch, T, m+1)
        while f.shape[1] > 1:            # product tree of truncated polynomials
            if f.shape[1] % 2:
                one = np.zeros((batch, 1, m + 1)); one[:, :, 0] = 1
                f = np.concatenate([f, one], 1)
            x, w = f[:, ::2], f[:, 1::2]
            g = np.zeros_like(x)
            for i in range(m + 1):
                g[:, :, i:] += x[:, :, i:i + 1] * w[:, :, :m + 1 - i]
            f = g
        out.append(np.log(f[:, 0, m] * fact[m]))
    return np.concatenate(out)

if __name__ == "__main__":
    print("m T E sigma delta | eps_pois eps_ours | eps_RA(MC) | eps_grp")
    for m, T, E, s, d in [(1, 100, 1, 1.0, 1e-3), (5, 100, 1, 2.0, 1e-3), (10, 100, 1, 3.0, 1e-3), (10, 1000, 1, 2.0, 1e-5),
                          (10, 1000, 10, 2.0, 1e-5), (50, 1000, 10, 5.0, 1e-5)]:
        l, p, u, z = compose(m, T, s, E)
        ep = solve(lambda e: delta(l, p, e), d)
        eo = solve(lambda e: bound(l, u, z, e), d)
        l1, p1, *_ = compose(1, T, s, E)
        # first grid point that satisfies the target: for large e the FFT rounding noise times e^(m e) is not reliable
        grid = np.arange(0.002, 12, 0.002)
        ok = [e for e in grid if delta(l1, p1, e) * np.expm1(m * e) / np.expm1(e) <= d]
        eg = m * ok[0] if ok else float("nan")
        mc = float("nan")
        if E == 1 and d >= 1e-3:
            r = ra_losses(m, T, s, 200000)
            mc = solve(lambda e: np.maximum(-np.expm1(e - r), 0).mean(), d)
        print(f"{m:3d} {T:5d} {E:3d} {s:4.1f} {d:.0e} | {ep:7.4f} {eo:7.4f} | {mc:7.4f} | {eg:8.4f}", flush=True)
