"""The mean square displacement of one particle in one fixed matrix, in five samples, and with weak coupling."""
import sys
import numpy as np
from style import *

z = np.load("data/spread.npz")
fig, ax = plt.subplots(figsize=(7.8, 4.1))
slope = 6 / 12 * 16 / (3 * np.pi)  # 6 kappa times the mean of sqrt(4 - E^2) for the semicircle law
for name in ("sample0", "sample1", "sample2", "sample3", "diffusive"):
    m, dt = z[name + "_msd"], z[name + "_par"][3]
    t = dt * np.arange(len(m))
    k = t <= 60
    ax.plot(t[k], m[k, :3].sum(1), color=BLUE, lw=1.4, alpha=0.75)
m, dt = z["weak_msd"], z["weak_par"][3]
t = dt * np.arange(len(m))
ax.plot(t[t <= 60], m[t <= 60, :3].sum(1), color=ORANGE, lw=2.2)
ax.plot([0, 60], [0, 60 * slope], color=INK, lw=1.3, ls=(0, (5, 4)))
ax.text(40, 21, "five samples, $\\kappa=1/12$")
ax.text(12, 26, "leading order of the theorem\n(dashed)", color=INK)
ax.text(60, 2.4, "weak coupling, $\\kappa=0.0015$", ha="right")
ax.set_xlim(0, 60), ax.set_ylim(0, 55)
ax.set_xlabel("time $t$"), ax.set_ylabel("mean square displacement")
bare(ax)
fig.tight_layout()
save(fig, sys.argv[1])
