"""The animation at the top of the README: one particle in one fixed matrix, with strong and with weak coupling."""
import sys
import numpy as np
from matplotlib.colors import LinearSegmentedColormap
from style import *
from PIL import Image

z = np.load("data/spread.npz")
cm = LinearSegmentedColormap.from_list("c", ["#0b1026", "#16307a", "#257de0", "#7cc4f5", "#ffe9c9", "#f47230"])
A, B, dt = z["diffusive_plane"], z["weak_plane"], z["diffusive_par"][3]
n = A.shape[1]
c, R = n // 2, 20
ax_x = z["diffusive_axis"]
r = np.arange(n) - c
ims = []
for k in list(range(0, 20)) + list(range(20, 101, 2)):
    fig = plt.figure(figsize=(8.4, 4.75), dpi=80, facecolor="white")
    for j, (P, t) in enumerate(((A, "coupling $\\kappa=1/12$: it spreads"), (B, "coupling $\\kappa=0.0015$: it stays"))):
        ax = fig.add_axes([0.02 + 0.49 * j, 0.03, 0.47, 0.83])
        q = P[k][c - R : c + R + 1, c - R : c + R + 1]
        ax.imshow(np.sqrt(q / q.max()), cmap=cm, vmin=0, vmax=1, interpolation="nearest")
        s = (z["diffusive_msd"] if j == 0 else z["weak_msd"])[k, :3].sum()
        ax.add_patch(plt.Circle((R, R), np.sqrt(2 * s / 3), fill=False, color="white", lw=1.2, ls=(0, (3, 3))))
        ax.set_xticks([]), ax.set_yticks([])
        for sp in ax.spines.values():
            sp.set_visible(False)
        ax.set_title(t, fontsize=12.5, pad=7)
    fig.text(0.5, 0.945, f"t = {int(k * dt)}", ha="center", fontsize=13)
    fig.canvas.draw()
    ims.append(Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3]))
    plt.close(fig)
pal = ims[-1].quantize(128)
ims = [i.quantize(128, palette=pal, dither=0) for i in ims]
ims[0].save(sys.argv[1], save_all=True, append_images=ims[1:], duration=[110] * (len(ims) - 1) + [2200], loop=0, optimize=True)
if len(sys.argv) > 2:
    ims[-1].convert("RGB").save(sys.argv[2])
