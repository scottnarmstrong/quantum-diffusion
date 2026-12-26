"""Run the model and save the data of the figures: one particle at one site, one fixed matrix.

usage: python spread.py    (about a minute; writes data/spread.npz)"""
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from model import matrix, norm_bound, evolve, positions


def run(job):
    name, n, m, kappa, dt, steps, seed = job
    h = matrix(n, m, kappa, seed)
    a = norm_bound(h, np.random.default_rng(1))
    psi = np.zeros(m * n**3, dtype=np.complex64)
    c = n // 2
    psi[((c * n + c) * n + c) * m] = 1
    r = np.arange(n) - c
    msd, plane, axis = [], [], []
    for v in evolve(h, psi, dt, steps, a):
        p = positions(v, n, m)
        marg = [p.sum(axis=tuple(k for k in range(3) if k != j)) for j in range(3)]
        msd.append([float((q * r**2).sum()) for q in marg] + [float(p.sum())])
        plane.append(p.sum(axis=2).astype(np.float32))
        axis.append(np.array(marg, dtype=np.float32))
    return name, dict(msd=np.array(msd), plane=np.array(plane), axis=np.array(axis), cut=p[:, :, c].astype(np.float32),
                      par=np.array([n, m, kappa, dt, a]))


JOBS = [("diffusive", 56, 4, 1 / 12, 1.0, 100, 11), ("weak", 56, 4, 0.0015, 1.0, 100, 11)]
JOBS += [(f"sample{k}", 44, 4, 1 / 12, 2.0, 30, 100 + k) for k in range(4)]

if __name__ == "__main__":
    out = {}
    with ProcessPoolExecutor(3) as pool:
        for name, d in pool.map(run, JOBS):
            for k, v in d.items():
                out[f"{name}_{k}"] = v
            t = d["par"][3] * (len(d["msd"]) - 1)
            print(name, "norm bound %.2f" % d["par"][4], "mass %.4f" % d["msd"][-1][3], "msd/t %.3f" % (d["msd"][-1][:3].sum() / t))
    np.savez_compressed("data/spread.npz", **out)
