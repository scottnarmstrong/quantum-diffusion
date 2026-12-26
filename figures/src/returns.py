"""What one doubling of the length adds to the square of the relative error, in dimensions two and three.

For the walk killed at rate J^-2, this is J^-2 times the sum of the squares of the Green function (formula (2.8) of the paper).
It is computed exactly by Fourier series."""
import sys
import numpy as np
from style import *

kappa = 1 / 12


def added(d, J):
    n = {2: 2048, 3: 256}[d]
    c = np.cos(2 * np.pi * (np.arange(n) + 0.5) / n)
    lam = sum(2 * kappa * (1 - g) for g in np.meshgrid(*[c] * d, indexing="ij", sparse=True))
    t = J**-2.0
    return t * np.mean(1 / (lam + t) ** 2)


J = 2.0 ** np.arange(0, 6)
v = {d: np.array([added(d, j) for j in J]) for d in (2, 3)}
print(v, v[3] * J)
fig, ax = plt.subplots(figsize=(7.6, 3.9))
for d, c in ((2, ORANGE), (3, BLUE)):
    ax.plot(J, v[d], "o-", color=c, lw=2.2, ms=8, mec="white", mew=1.5)
ax.text(J[-1] * 1.12, v[2][-1], "dimension two", va="center")
ax.text(J[-1] * 1.12, v[3][-1], "dimension three", va="center")
ax.set_xscale("log", base=2), ax.set_yscale("log")
ax.set_xticks(J, [str(int(j)) for j in J])
ax.set_xlim(0.9, 90)
ax.set_xlabel("length $J$"), ax.set_ylabel("$J^{-2}\\,\\sum_x K_J(x)^2$")
bare(ax)
fig.tight_layout()
save(fig, sys.argv[1])
