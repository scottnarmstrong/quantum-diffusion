"""The position law at one time: site by site, averaged over blocks, and the marginal in one direction with its limit."""
import sys
import numpy as np
from style import *

z = np.load("data/spread.npz")
P, axis = z["diffusive_cut"], z["diffusive_axis"][-1]
n, m, kappa, dt, _ = z["diffusive_par"]
n, T = int(n), dt * 100
c, R = n // 2, 18
fig, ax = plt.subplots(1, 2, figsize=(10.2, 4.3), gridspec_kw={"width_ratios": [1, 1.35]})
ax[0].imshow(P[c - R : c + R + 1, c - R : c + R + 1], cmap="Blues", vmin=0, vmax=np.quantile(P, 0.998))
ax[0].set_xticks([]), ax[0].set_yticks([])
ax[0].set_title("a slice through the starting point", fontsize=12)
x = np.linspace(-R, R, 601)
e = np.linspace(-2, 2, 4001)[1:-1]
w = np.sqrt(4 - e * e) / (2 * np.pi) * (e[1] - e[0])
var = 2 * T * kappa * np.sqrt(4 - e * e)
mix = (w * np.exp(-x[:, None] ** 2 / (2 * var)) / np.sqrt(2 * np.pi * var)).sum(1)
r = np.arange(n) - c
k = abs(r) <= R
ax[1].bar(r[k], axis.mean(0)[k], width=0.82, color="#c9def8")
ax[1].plot(x, mix, color=BLUE, lw=2.4)
ax[1].set_title("the law of one coordinate, and the limit law", fontsize=12)
ax[1].set_yticks([]), ax[1].set_xlabel("distance from the start")
bare(ax[1]), ax[1].spines["left"].set_visible(False)
fig.tight_layout()
save(fig, sys.argv[1])
