"""Each energy has its own diffusion constant: the leading order kappa sqrt(4 - E^2) and measurements in the model."""
import sys
import numpy as np
from style import *

z = np.load("data/energies.npz")
d, e, kappa = z["d"], z["energies"], float(z["kappa"])
x = np.linspace(-2, 2, 801)
fig, ax = plt.subplots(figsize=(7.8, 4.1))
ax.plot(x, kappa * np.sqrt(4 - x * x), color=BLUE, lw=2.4)
ax.errorbar(e, d.mean(0), 2 * d.std(0, ddof=1) / len(d) ** 0.5, fmt="o", color=ORANGE, ms=7.5, mec="white", mew=1.2, lw=1.6)
ax.text(0, 0.185, "$\\kappa\\,\\sqrt{4-E^2}$", ha="center", fontsize=15)
ax.text(0, 0.120, "dots: measured with M = 4 orbitals,\n12 samples of the matrix", ha="center", color=SOFT, fontsize=11)
ax.set_ylim(0, 0.205), ax.set_xlim(-2.1, 2.1)
ax.set_xlabel("energy $E$"), ax.set_ylabel("diffusion constant")
bare(ax)
fig.tight_layout()
save(fig, sys.argv[1])
