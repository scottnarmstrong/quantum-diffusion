"""The size of the resolvent, site by site, in one sample: a layer of a box with few orbitals.

A dense inverse of a matrix with 14^3 * 2 rows; about ten seconds."""
import sys
import numpy as np
from style import *
from model import matrix

N, M, KAPPA, ETA = 14, 2, 1 / 12, 0.02
fig, ax = plt.subplots(1, 3, figsize=(10.4, 3.9))
for q, E in zip(ax, (0.0, 0.5, 1.0)):
    h = matrix(N, M, KAPPA, 5).toarray().astype(np.complex128)
    g = np.linalg.inv(h - (E + 1j * ETA) * np.eye(len(h)))
    b = np.array([np.linalg.norm(g[M * i : M * i + M, M * i : M * i + M], 2) for i in range(N**3)]).reshape(N, N, N)
    k = np.unravel_index(b.argmax(), b.shape)[2]
    im = q.imshow(b[:, :, k], cmap="Blues", vmin=0, vmax=8)
    print(E, "median %.2f max %.2f" % (np.median(b), b.max()))
    q.set_title(f"E = {E:g}", fontsize=12), q.set_xticks([]), q.set_yticks([])
fig.colorbar(im, ax=ax, shrink=0.85, pad=0.02)
save(fig, sys.argv[1])
