"""Numerical table for DPLean/Allocation (floating point, not machine-checked).

One epoch with T steps, noise sigma, sensitivity 1. Poisson sampling with the rate 1/T against balls-in-bins.
 * eps_pois: the exact Poisson epsilon at delta (FFT of the privacy loss, remove direction).
 * eps_ours: the bound of `curve_le_integrated`: delta_RA(eps) <= inf_h E[(L_Pois - e^eps + h)_+^2] / (4h).
 * ratio:    this bound divided by delta, both at eps_pois.
 * eps_RA:   a Monte Carlo estimate of the true value for balls-in-bins (importance sampling under the shifted law).
Run: uv run --no-project --with numpy python scripts/allocation_bound.py
"""
import numpy as np

def poisson_loss(T, sigma, epochs=1, dx=2e-4, R=12.0):
    """Two laws of the log likelihood ratio l of the whole run, on a grid:
    p = the mass under P (= L dQ), and u = the mass of L^2 dQ, scaled to total mass 1; z = E_Q L^2.
    The law u is computed by its own FFT. So the rounding noise of the FFT is not multiplied by L."""
    q = 1.0 / T
    y = np.linspace(-R * sigma, 2 + R * sigma, 800001)
    h = y[1] - y[0]
    pdf0 = np.exp(-y**2 / (2 * sigma**2)) / (sigma * np.sqrt(2 * np.pi)) * h
    lr = 1 - q + q * np.exp(y / sigma**2 - 1 / (2 * sigma**2))
    n = 1 << 19
    k = np.rint(np.log(lr) / dx).astype(np.int64)
    idx = np.arange(n); idx[idx >= n // 2] -= n
    o = np.argsort(idx)
    out = []
    for w in (pdf0 * lr, pdf0 * lr**2):
        z = w.sum()
        m = np.zeros(n)
        np.add.at(m, k % n, w / z)
        out += [np.maximum(np.fft.irfft(np.fft.rfft(m) ** (T * epochs), n), 0)[o], z ** (T * epochs)]
    p, zp, u, z = out
    return idx[o] * dx, p, u, z

def delta(l, p, eps):
    m = l > eps
    return (p[m] * -np.expm1(eps - l[m])).sum()

def bound(l, u, z, eps):
    """inf over h of E_Q (L - e^eps + h)_+^2 / (4 h), with E_Q (L - c)_+^2 = z * sum u (1 - c / L)_+^2."""
    g = np.exp(eps)
    best = 1.0
    for h in g * np.logspace(-4, 0, 200):
        c = g - h
        m = l > np.log(max(c, 1e-300))
        best = min(best, z * (u[m] * np.expm1(np.log(max(c, 1e-300)) - l[m]) ** 2).sum() / (4 * h))
    return best

def solve(fn, d, lo=0.0, hi=30.0):
    for _ in range(60):
        mid = (lo + hi) / 2
        if fn(mid) > d: lo = mid
        else: hi = mid
    return hi

def ra_eps(T, sigma, d, N=400000, seed=0):
    rng = np.random.default_rng(seed)
    out = []
    for i in range(0, N, 20000):
        z = rng.standard_normal((20000, T)) * sigma
        z[:, 0] += 1
        m = z / sigma**2 - 1 / (2 * sigma**2)
        top = m.max(1, keepdims=True)
        out.append((top[:, 0] + np.log(np.exp(m - top).mean(1))))
    l = np.concatenate(out)
    return solve(lambda e: np.maximum(-np.expm1(e - l), 0)[l > e].sum() / N, d)

if __name__ == "__main__":
    print("T sigma delta | eps_pois eps_ours ratio | eps_RA(MC)")
    for T, s, d in [(100, 1.0, 1e-3), (100, 1.0, 1e-5), (256, 1.0, 1e-5), (1000, 1.0, 1e-5), (1000, .6, 1e-5), (1000, .4, 1e-5), (100, .5, 1e-3)]:
        l, p, u, z = poisson_loss(T, s)
        ep = solve(lambda e: delta(l, p, e), d)
        eo = solve(lambda e: bound(l, u, z, e), d)
        mc = ra_eps(T, s, d) if d >= 1e-3 else float("nan")
        print(f"{T:5d} {s:4.2f} {d:.0e} | {ep:7.4f} {eo:7.4f} {bound(l, u, z, ep) / d:6.2f} | {mc:7.4f}   mass {p.sum():.10f}")
