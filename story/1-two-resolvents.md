# Step 1. Two resolvents and a random walk

[Overview](../README.md) · [Step 2 →](2-flow.md)

**In the argument** a random walk takes the place of the quantum particle. This step explains where the walk comes from.

## What is hard

The evolution $e^{-itH}$ has no probabilities in it, only amplitudes, and the amplitudes of different paths interfere. A probability is a product of two amplitudes. So the object to study is a product of two resolvents $G(z)=(H-z)^{-1}$, one for each amplitude:

$$X(z_1,z_2)_ {xy}=\frac1M \mathrm{Tr} P_xG(z_1)P_yG(z_2) .$$

Here $P_x$ is the projection onto the $M$ orbitals at the site $x$. If $z_1=E+i\eta$ and $z_2=E-i\eta$, then the entries are nonnegative, and they show where a particle with energy near $E$ is after a time of order $1/\eta$.

One resolvent alone does not see the motion. Its blocks between distant sites are small and have random phases, and they are small for a localized particle too.

## What the paper does

**The computation for large M.** Remove one orbital from the matrix. Its couplings to the others are independent of the rest, so by the law of large numbers the resolvent at this orbital is close to the number $m(z)$ which solves $m+1/m=-z$. This is the Stieltjes transform of the semicircle law. The same computation along a path gives one step of the walk $S$ for each step of the path, and

$$X(z_1,z_2)\approx\Big(\frac{1}{m(z_1)m(z_2)}-S\Big)^{-1} .$$

For $z_1=E+i\eta$ and $z_2=E-i\eta$ this is the Green function of the walk $S$, killed at a rate of order $\eta$. The killed walk travels the distance $J=\eta^{-1/2}$. We call it the *length*.

**What is claimed, and what is not.** The number $M$ is fixed, and a particle which returns to a site meets the same couplings again. Nothing forces $X$ to be the Green function of this walk at large distances, and the paper does not claim it. It shows that at every length $X$ comes from an *elliptic form*, an energy of functions on the lattice, which differs from the energy of the walk by a small relative error.

**The equation for one resolvent.** Before two resolvents can be compared with a walk, one resolvent has to be compared with $m(z)$. Section 5 treats the self-consistent equation for the diagonal blocks and shows that it is stable: a small error in the equation gives a small error in the solution. The walks on cubes with reflecting faces are studied there too.

## Where to read more

- Paper: Section 2.1 for the heuristics, Section 5 for the walks and the equation.
- Lean: [`Statements/M1`](../lean/QD/Statements/M1).

---

[Overview](../README.md) · [Step 2 →](2-flow.md)
