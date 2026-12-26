"""Wegner's orbital model on a periodic box of Z^3: one sample of the matrix, and the exact evolution of a particle in it.

H has independent centred complex Gaussian entries above the diagonal, real ones on it, with E|H_{(x,a),(y,b)}|^2 = S_xy/M,
where S is the lazy walk: S_xy = kappa for neighbours x, y, and S_xx = 1 - 6 kappa.
"""
import numpy as np
import scipy.sparse as sp
from scipy.special import jv


def matrix(n, m, kappa, seed):
    """One sample of H on the box with n^3 sites and m orbitals at each site, as a sparse matrix."""
    rng = np.random.default_rng(seed)
    sites = np.arange(n**3).reshape(n, n, n)
    x = sites.ravel()

    def block_entries(x, y, a, b):
        i = (x[:, None, None] * m + a[None]).ravel()
        j = (y[:, None, None] * m + b[None]).ravel()
        return i, j

    a, b = np.meshgrid(np.arange(m), np.arange(m), indexing="ij")
    parts = []
    s = np.sqrt((1 - 6 * kappa) / m)
    g = rng.standard_normal((n**3, m, m)) + 1j * rng.standard_normal((n**3, m, m))
    g = (g + g.conj().transpose(0, 2, 1)) / 2  # Hermitian blocks, variance one
    i, j = block_entries(x, x, a, b)
    parts.append(sp.coo_matrix((s * g.ravel(), (i, j)), shape=(m * n**3,) * 2))
    for axis in range(3):
        y = np.roll(sites, -1, axis=axis).ravel()
        g = (rng.standard_normal((n**3, m, m)) + 1j * rng.standard_normal((n**3, m, m))) / np.sqrt(2)
        i, j = block_entries(x, y, a, b)
        up = sp.coo_matrix((np.sqrt(kappa / m) * g.ravel(), (i, j)), shape=(m * n**3,) * 2)
        parts += [up, up.conj().T]
    return sum(p.tocsr() for p in parts).tocsr().astype(np.complex64)


def norm_bound(h, rng):
    """A number slightly above the norm of h (power iteration)."""
    v = rng.standard_normal(h.shape[0]).astype(np.complex64)
    for _ in range(60):
        w = h @ (h @ v)
        r = np.sqrt(np.linalg.norm(w) / np.linalg.norm(v))
        v = w / np.linalg.norm(w)
    return 1.08 * r


def evolve(h, psi, dt, steps, a):
    """Yield exp(-i k dt h) psi for k = 0, 1, ..., steps (Chebyshev expansion; a is a bound for the norm of h)."""
    order = int(a * dt + 12 + 6 * (a * dt) ** (1 / 3))
    c = [(1 if k == 0 else 2) * (-1j) ** k * jv(k, a * dt) for k in range(order + 1)]
    yield psi
    for _ in range(steps):
        t0, t1 = psi, (h @ psi) / a
        out = c[0] * t0 + c[1] * t1
        for k in range(2, order + 1):
            t0, t1 = t1, 2 * (h @ t1) / a - t0
            out = out + c[k] * t1
        psi = out.astype(np.complex64)
        yield psi


def positions(psi, n, m):
    """The probability of each site, as an n x n x n array."""
    return (np.abs(psi.reshape(n, n, n, m)) ** 2).sum(axis=3)
