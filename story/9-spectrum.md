# Step 9. The spectrum

[Overview](../README.md) · [← Step 8](8-every-state.md) · [Step 10 →](10-theorems.md)

**In the argument** a state which spreads cannot be an eigenvector. This step proves more: the spectrum is absolutely continuous, with infinite multiplicity.

## What is hard

Diffusion does not give the type of the spectrum. It excludes eigenvalues, since an eigenvector does not move. But we do not know how to deduce absolute continuity from the limit law. In the other direction, absolutely continuous spectrum does not give diffusion: the free Laplacian has it, and its waves move ballistically.

One needs the limit of the resolvent $G(E+i\eta)$ as $\eta\to0$, for one infinite matrix and for all energies at once. For a fixed site, the limit $\eta\to0$ is the limit of infinite length.

## What the paper does

**Go down to the real axis.** For $\eta$ between two powers of the length $J_j$, the resolvent at $E+i\eta$ is compared with the resolvent of the flow at the length $J_j$. The change of each block over this range is at most $CJ_j^{-1/4}$, with high probability. These numbers can be summed over $j$, so the limit $G(E+i0)$ exists, and it depends continuously on the energy. The spectral measures then have continuous densities.

**Infinite multiplicity.** Choose $k$ sites far from each other. The blocks of $\mathrm{Im} G(E+i0)$ between different sites are small, and those on the diagonal are bounded from below. So this matrix of blocks is positive definite for every $k$. This means that at each energy there are infinitely many independent states.

**Moments.** Proposition 1.1 bounds all moments of the resolvent at a site and of the inverse of its imaginary part, uniformly down to the real axis, if $M$ is large enough for the moment. It also compares the density of states with the semicircle law.

## Where to read more

- Paper: the end of Section 2.9 for the idea, Proposition 3.4 for the statement, Section 15 for the proof.
- Lean: [`Statements/M10`](../lean/QD/Statements/M10).

---

[← Step 8](8-every-state.md) · [Overview](../README.md) · [Step 10 →](10-theorems.md)
