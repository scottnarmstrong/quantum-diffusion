# Step 8. From averages to every state

[Overview](../README.md) · [← Step 7](7-diffusion-matrix.md) · [Step 9 →](9-spectrum.md)

**In the argument** a walk describes an average over the $M$ orbitals of a site. The theorems speak about every single state, which may be chosen after the matrix.

## What is hard

The matrix $X$ is an average over the orbitals at two sites. A particle starts in one state $\psi$. In principle some states at a site could stay where they are, although the average over all of them spreads. There are infinitely many states, and an adversary may look at the matrix before choosing one.

The theorems also ask for a statement at each fixed time. A resolvent only gives an average over times.

## What the paper does

**Follow one column.** The vector $\psi$ has its own column $G\psi$, and the test of [Step 3](3-three-dimensions.md) was made for every $\psi$. It keeps the noise small in every direction. The result is the same Green function as before, with one change: the total mass is the density of the spectral measure of $\psi$, instead of its average over the orbitals.

**Two energies give a fixed time.** The position at the time $t$ comes from a product of two amplitudes with energies $E_1$ and $E_2$, which carry the phase $e^{-it(E_1-E_2)}$. So one studies products of two resolvents at two different energies, and inverts a Fourier transform in $E_1-E_2$. No average over time is needed. The difference $E_1-E_2$ enters the equation of the walk like an imaginary killing rate, and the Fourier transform turns the Green function into a heat flow, at the time $t$.

**A filter.** No state has exactly one energy. Theorem 3 uses a filter of width $\delta_r$ around $E$, where $\delta_r\to0$ but $r^2\delta_r\to\infty$. If the filter is too narrow, then the state hardly moves during the time $r^2$, by the uncertainty relation. The mass which passes the filter depends strongly on the state. For a single orbital it is of order $\delta_r$, but for states which are prepared cleverly it can be much smaller. The error has to be compared with this mass, for all states at once. Section 19 does this.

![The position of one particle at time 100](../figures/speckle.png)

*Left: the probability of each site in a plane through the starting point, for one particle in one matrix. It is irregular at the scale of single sites. Right: the law of one coordinate, averaged over the three coordinates (bars), is already smooth, and close to the limit law with the leading order of the diffusion constants (curve). The theorem is about the convergence of such averages, not about single sites.*

## Where to read more

- Paper: Section 2.9 for the idea, Propositions 3.7 and 3.8 for the statements, Sections 18 to 22 for the proofs.
- Lean: [`Statements/M13`](../lean/QD/Statements/M13), [`Statements/M14`](../lean/QD/Statements/M14), [`Statements/M15`](../lean/QD/Statements/M15), [`Statements/M16`](../lean/QD/Statements/M16) and [`Statements/M17`](../lean/QD/Statements/M17).

---

[← Step 7](7-diffusion-matrix.md) · [Overview](../README.md) · [Step 9 →](9-spectrum.md)
