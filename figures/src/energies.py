"""Measure the diffusion constant at several energies: filter a point source in energy, let it evolve, and compare the
mean square displacements at two times.

usage: python energies.py    (about two minutes; writes data/energies.npz)"""
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.special import jv
from model import matrix, norm_bound

N, M, KAPPA, WIDTH, T0, T1 = 44, 4, 1 / 12, 0.15, 30.0, 90.0
ENERGIES = np.array([0.0, 0.4, 0.8, 1.2, 1.6])


def chebyshev(h, a, v, coeff):
    """Sum of coeff[k] T_k(h/a) v; coeff has one row for each k and one column for each column of v."""
    t0, t1 = v, (h @ v) / a
    out = coeff[0] * t0 + coeff[1] * t1
    for c in coeff[2:]:
        t0, t1 = t1, 2 * (h @ t1) / a - t0
        out += c * t1
    return out


def time_step(a, t):
    k = np.arange(int(a * t + 12 + 6 * (a * t) ** (1 / 3)) + 1)
    return ((np.where(k == 0, 1, 2) * (-1j) ** k * jv(k, a * t))[:, None]).astype(np.complex64)


def energy_filter(a, energies, order=160):
    x = np.cos(np.pi * (np.arange(1024) + 0.5) / 1024)
    f = np.exp(-(((a * x[:, None] - energies) / WIDTH) ** 2) / 2)
    k = np.arange(order)[:, None]
    c = 2 / 1024 * np.cos(k * np.arccos(x)[None, :]) @ f
    c[0] /= 2
    return c.astype(np.complex64)


def run(seed):
    h = matrix(N, M, KAPPA, seed)
    a = norm_bound(h, np.random.default_rng(1))
    c = N // 2
    e = np.concatenate([ENERGIES, -ENERGIES[1:]])
    psi = np.zeros((M * N**3, len(e)), dtype=np.complex64)
    psi[((c * N + c) * N + c) * M] = 1
    r2 = sum(np.meshgrid(*[(np.arange(N) - c) ** 2.0] * 3, indexing="ij")).ravel()
    out = []
    psi = chebyshev(h, a, psi, energy_filter(a, e))
    for t in (T0, T1 - T0):
        psi = chebyshev(h, a, psi, time_step(a, t))
        p = (np.abs(psi) ** 2).reshape(N**3, M, len(e)).sum(axis=1)
        out.append(r2 @ p / p.sum(axis=0))
    return (out[1] - out[0]) / (T1 - T0) / 6


if __name__ == "__main__":
    with ProcessPoolExecutor(4) as pool:
        d = np.array(list(pool.map(run, range(300, 312))))
    e = np.concatenate([ENERGIES, -ENERGIES[1:]])
    np.savez("data/energies.npz", d=d, energies=e, kappa=KAPPA, m=M)
    for k, x in enumerate(e):
        print("E = %5.2f  measured %.4f +- %.4f  predicted %.4f" % (x, d[:, k].mean(), d[:, k].std() / len(d) ** 0.5, KAPPA * np.sqrt(4 - x * x)))
