# Step 3. What three dimensions give

[Overview](../README.md) · [← Step 2](2-flow.md) · [Step 4 →](4-rare-regions.md)

**In the argument** the flow has noise, and the noise gets weaker at larger lengths. This is the place where the proof uses the dimension.

![The noise of one doubling of the length, in two and three dimensions](../figures/returns.svg)

*The quantity which controls the noise when the length doubles, computed for the walk. In two dimensions it stays of order one. In three dimensions it decreases like 1/J.*

## What is hard

The equation of [Step 2](2-flow.md) leaves out a random term. Its size is governed by the *squares* of the entries of $X$. For the walk, with Green function $K$ at the length $J$ and a fixed site $y$,

$$\sum_x K_{xy}=J^2 ,\qquad\text{but}\qquad \sum_x K_{xy}^2\leq CJ ,$$

because in three dimensions the walk is back at its starting point after $k$ steps with probability at most $Ck^{-3/2}$. When the length doubles, the square of the relative error should therefore change by an amount of order $J^{-2}\cdot J=J^{-1}$. In two dimensions the same computation gives a number of order one at every length, and nothing is gained.

This is the old physical picture: a diffusing particle in three dimensions rarely comes back, so the interference caused by its returns is a small correction.

To make it a proof one needs the second bound for the matrix $H$, and not only for the walk. And one needs it for every direction. The average over the orbitals at a site could look harmless while the column of one particular vector sits on a few sites.

## What the paper does

**A test for every vector.** For each unit vector $\psi$ at a site $y$ the paper follows the sum

$$\sum_x\Vert P_xG_s\psi\Vert^4 .$$

This sum is small if the column of $\psi$ is spread out, and large if it is concentrated. The test is compared with the imaginary part of the resolvent in the direction $\psi$. So the comparison is fair also for vectors for which the resolvent is unusually small.

**Tests which push back.** Each tested quantity is divided by a function of the length which grows slightly faster than the expected bound. The quotient then has a negative drift, and a supermartingale argument shows that it rarely becomes large. The flow is stopped when a test fails. Distances are tested in the same way, with weights which grow with the distance.

**No hierarchy.** The noise contains products of three resolvents. The paper writes no equations for them. They are bounded by the columns of single vectors, with the Cauchy-Schwarz inequality and the conservation of probability.

As a result, the flow adds at most $CJ^{-0.1}$ to the relative error. This bound is weaker than the $J^{-1/2}$ which the heuristics suggests, but any negative power is enough.

## Where to read more

- Paper: Section 2.4 for the computation, Section 7 for the fourth powers, Section 8 for the tests in every direction, and Section 10 for the first lengths.
- Lean: [`Statements/M3`](../lean/QD/Statements/M3), [`Statements/M4`](../lean/QD/Statements/M4) and [`Statements/M6`](../lean/QD/Statements/M6).

---

[← Step 2](2-flow.md) · [Overview](../README.md) · [Step 4 →](4-rare-regions.md)
