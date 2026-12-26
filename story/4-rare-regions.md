# Step 4. Rare regions, repairs and a count

[Overview](../README.md) · [← Step 3](3-three-dimensions.md) · [Step 5 →](5-gluing.md)

**In the argument** the matrix is atypical at some sites, at every large length. This step repairs the matrix there and shows that the repair can be undone.

![The size of the resolvent at the sites of one layer, at three energies](../figures/resonances.png)

*The norm of the diagonal block of the resolvent, site by site, in one sample with M = 2 orbitals on a box of side 14. Each picture shows the layer with the largest value at its energy. The imaginary part of the energy is 0.02. At most sites the norm is between 1 and 3, and at a few sites it is much larger. These sites depend on the energy.*

## What is hard

With a probability which is tiny but does not depend on the length, all couplings of an orbital are very small, and its diagonal entry is very close to the energy which we study. A particle at this energy sits there for a long time. If the cube is large enough, it contains such sites, and even larger cubes contain even stronger resonances. So there is no bound for the resolvent which is independent of the length and holds at every site.

Most earlier proofs for band matrices and orbital models let $M$ grow with the volume. Then all sites are typical with high probability. Here $M$ is fixed.

## What the paper does

**Repair.** By the previous length, the estimates hold on each small cube with probability larger than $1/4$. The Gaussian isoperimetric inequality says that then *almost every* matrix is close to a matrix for which they hold. The distance grows only like the square root of the logarithm of the length. So, after small changes are discarded, the two matrices differ at relatively few sites, at most a power of $J_j$. The flow is run with the repaired matrix.

**Undo the repair.** The resolvents of the two matrices are related by an exact identity. The correction is small if the original resolvent, at the few changed sites, is at most a small power of the length.

**Why this is true.** Remove a site $x$ from the matrix. The imaginary part of the resolvent of the rest is a positive matrix, and it is independent of the couplings of $x$. Suppose that for the neighbors of $x$ it has more than $(1+c)M$ eigenvalues which are not too small. The orbitals at $x$ are coupled to these neighbors by $M$ Gaussian columns. In a space with more than $M$ good directions, $M$ random columns rarely avoid all of them, and then the resolvent at $x$ is not large.

![A sketch of the repair](../figures/repair.svg)

*The loop for one atypical site: the matrix is changed near it, the flow runs, and the change is undone. The last step needs enough good directions near the site.*

**The count.** It remains to find many eigenvalues near every site. The proof is by contradiction. Suppose that there are too few, with a probability which is larger than allowed. Condition the Brownian motion on this event. This adds a drift, and the drift is small because the probability is not too small. A small drift can move only a few eigenvalues. But the density of states in a whole box is bounded from below, so the box has many good eigenvalues, and a small drift cannot remove them. Determinants of Gaussian matrices then carry the
eigenvalues from the box to the sites near $x$: a determinant is a polynomial in Gaussian variables, and it is rarely much smaller than its coefficients.

As far as we know, this lower bound on the number of eigenvalues is new.

## Where to read more

- Paper: Section 2.6 for the idea, Section 9 for the Gaussian determinants, Section 13 for the count.
- Lean: [`Statements/M5`](../lean/QD/Statements/M5) and [`Statements/M8`](../lean/QD/Statements/M8).

---

[← Step 3](3-three-dimensions.md) · [Overview](../README.md) · [Step 5 →](5-gluing.md)
