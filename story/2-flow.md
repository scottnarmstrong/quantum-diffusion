# Step 2. The flow, and the coefficient one

[Overview](../README.md) · [← Step 1](1-two-resolvents.md) · [Step 3 →](3-three-dimensions.md)

**In the argument** the length grows step by step, and an error must not be multiplied on the way. This step shows why it is not.

## What is hard

There are infinitely many lengths and only one $M$. Suppose that passing from one length to the next multiplied the error by $1.01$. After many steps the error would be larger than any bound, however small it was at the start. So the inherited error has to enter with the coefficient *exactly one*.

It also matters how the error is measured. The total probability is conserved. This means that the relevant operator vanishes on a certain function, which is nearly constant. An error which is small as an operator, but does not respect this, is amplified without bound on slowly varying functions.

## What the paper does

**Reveal the matrix slowly.** Replace the Gaussian matrix by a Brownian motion $H_s$ in the space of Hermitian matrices, with $0\leq s\leq1$. At the time $s$ the fraction $s$ of the variance is revealed. The part $\tau=1-s$ which is not yet revealed is replaced by its average effect, a shift of the spectral parameter which depends on the resolvent itself. At the time $s$ the resolvent sees the matrix only up to the length $J=\tau^{-1/2}$. So the flow in $s$ is a flow in the length.

**The leading part is solvable.** With this shift the leading terms cancel, except for

$$\frac{d}{ds}X=XSX .$$

If the noise is ignored, then $X^{-1}+sS$ does not depend on $s$. The Green function of the walk solves the same equation.

**Compare energies.** The matrix $X$ is turned into a form $F$, which for the walk is close to $J^2$ times the Dirichlet energy on functions that vary slowly. The *relative error* is the smallest $e$ such that the form of $H$ and the form of the walk differ by at most $e$ times the latter. Under the flow, both forms change by the same scalar function: $F$ becomes $\varphi(F)$ with

$$\varphi(\lambda)=\frac{\tau\lambda}{\tau'+(\tau-\tau')\lambda} ,$$

if $1-s$ decreases from $\tau$ to $\tau'$. This function is increasing and concave, also as a function of matrices, and $\varphi(0)=0$. For such a function, if $F$ lies between $(1-e)F_\ast$ and $(1+e)F_\ast$, then $\varphi(F)$ lies between $(1-e)\varphi(F_\ast)$ and $(1+e)\varphi(F_\ast)$. This is the coefficient one.

For numbers this is a short exercise: a concave function with $\varphi(0)=0$ satisfies $\varphi((1+e)\lambda)\leq(1+e)\varphi(\lambda)$ and $\varphi((1-e)\lambda)\geq(1-e)\varphi(\lambda)$.

**The form is not symmetric.** The matrix $F$ of the paper is not symmetric, and the paper proves the statement without symmetry. The antisymmetric part is controlled separately, since complex conjugation of the Gaussian entries does not change their law and transposes $X$.

## Where to read more

- Paper: Sections 2.2 and 2.3 for the idea, Section 11 for the estimate along the flow.
- Lean: [`Statements/M7`](../lean/QD/Statements/M7).

---

[← Step 1](1-two-resolvents.md) · [Overview](../README.md) · [Step 3 →](3-three-dimensions.md)
