import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

INK, SOFT, LINE, BLUE, ORANGE, AQUA = "#191919", "#666666", "#b9bec7", "#257de0", "#f47230", "#00b894"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 12, "svg.fonttype": "path", "mathtext.fontset": "cm", "axes.edgecolor": LINE,
                     "xtick.color": SOFT, "ytick.color": SOFT, "axes.labelcolor": INK, "text.color": INK})


def bare(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)


def save(fig, name):
    fig.savefig(name, dpi=120, facecolor="white", metadata={"Date": None} if name.endswith("svg") else None)
