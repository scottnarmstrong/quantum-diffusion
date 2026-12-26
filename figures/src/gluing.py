"""Cutting a slope: the energy of a cut-off ramp, and of the same ramp folded into a triangular wave."""
import sys
import numpy as np
from style import *

x = np.linspace(0, 3, 60001)
dx = x[1] - x[0]


def cutoff(x):
    """A smooth partition: cos(angle) and sin(angle), whose squares add up to one; the two pieces overlap in (1, 2)."""
    s = np.clip(x - 1, 0, 1)
    s = s**3 * (10 - 15 * s + 6 * s * s)
    return np.cos(np.pi * s / 2), np.sin(np.pi * s / 2)


def wave(x, n):
    """Slopes +1 and -1 in alternation, n periods on each unit of length."""
    y = (x * n) % 1
    return np.where(y < 0.5, y, 1 - y) / n - 0.25 / n


a, b = cutoff(x)
cut = (x[1:] > 1) & (x[1:] < 2)  # where the two pieces overlap
energy = lambda f: (np.diff(f)[cut] ** 2).sum() / dx
ramp = x - 1.5
fig, ax = plt.subplots(1, 2, figsize=(10.4, 3.7), sharex=True)
for q, f, t in ((ax[0], ramp, "a slope, cut into two pieces"), (ax[1], wave(x, 6), "the same slope, folded first")):
    q.axvspan(1, 2, color="#f1f3f6", lw=0)
    q.plot(x, f, color=LINE, lw=5, solid_capstyle="round", solid_joinstyle="round")
    q.plot(x, a * f, color=BLUE, lw=1.8)
    q.plot(x, b * f, color=ORANGE, lw=1.8)
    e = (energy(a * f) + energy(b * f)) / energy(f)
    print(t, e)
    q.set_title(t, fontsize=12)
    q.text(0.5, -0.13, f"in the gray zone, the pieces have {100 * (e - 1):.1f}% more energy", transform=q.transAxes, ha="center", fontsize=11.5)
    q.set_xticks([]), q.set_yticks([])
    for s in q.spines.values():
        s.set_visible(False)
ax[1].set_ylim(-0.35, 0.35)
fig.tight_layout()
save(fig, sys.argv[1])
