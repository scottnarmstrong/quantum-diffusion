# Step 6. The induction over lengths

[Overview](../README.md) · [← Step 5](5-gluing.md) · [Step 7 →](7-diffusion-matrix.md)

**In the argument** this is the renormalization group: a statement at one length implies the same statement at the next length, with the same $M$.

![The induction loop](../figures/induction.svg)

*One turn of the loop. The relative error is inherited with the coefficient one, and two small costs are added.*

## What is hard

The estimates at one length fail with a small probability. On a much larger cube they fail somewhere. So one cannot simply go on from one length to all lengths. And each of the previous steps uses the others: the flow needs a repaired matrix, the repair needs the count, the count needs estimates at the previous length, and the gluing needs all of this on many small cubes at once.

## What the paper does

**The lengths.** The first length is very large, and each length is a power of the previous one:

$$J_0=\exp(M^{0.9}) ,\qquad J_{j+1}=J_j^B .$$

Up to the length $J_0$ the exceptional sites are so rare that the estimates hold at all sites at once, and the flow can be started from nothing. This gives a relative error which is a negative power of $M$.

**The induction hypothesis.** Definitions 3.1 and 3.2 describe a *good* matrix on a cube whose side is a power of $J_j$. The main clause says that the relative error is at most $e_j$. The other clauses are crude bounds for the resolvent, bounds for the diagonal blocks in mean square, and bounds for the antisymmetric part. Theorem 3.3 says that the matrix is good with a probability which tends to one like a power of the length.

**One turn.** Take the statement at the length $J_j$ on all small cubes. Repair the matrix where it fails ([Step 4](4-rare-regions.md)). Run the flow to the length $J_{j+1}$ ([Step 2](2-flow.md)), with noise which is a negative power of the length ([Step 3](3-three-dimensions.md)). Undo the repair. Glue the small cubes to a large one ([Step 5](5-gluing.md)). The probability of failure does not accumulate, since the estimates at the new length have a new small probability of failure. The result is

$$e_{j+1}\leq e_j+C(\log J_{j+1})^{-0.47}+CJ_{j+1}^{-\gamma} .$$

**Why the sum converges.** The cost of the gluing decreases only like a power of a logarithm. But $\log J_j=B^jM^{0.9}$ grows geometrically, because each length is a power of the previous one. So the costs form a geometric series, whose sum is a negative power of $M$. If $M$ is large, then

$$e_j\leq M^{-0.41}\qquad\text{for all }j .$$

This is how one value of $M$ serves all lengths. A factor $1+\varepsilon$ in front of $e_j$ would destroy the argument.

**A remark on the size of M.** The choice of the exponents already requires $M \gt 10^{39}$. The simulations on these pages have two or four orbitals.

## Where to read more

- Paper: Section 2.5 for the idea, Section 3.2 for the statement (Theorem 3.3), Section 12 for the start of each length, and Section 14 for the proof.
- Lean: [`Statements/M9`](../lean/QD/Statements/M9) and [`Statements/M7`](../lean/QD/Statements/M7).

---

[← Step 5](5-gluing.md) · [Overview](../README.md) · [Step 7 →](7-diffusion-matrix.md)
