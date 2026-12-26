# Step 7. The diffusion matrix

[Overview](../README.md) · [← Step 6](6-induction.md) · [Step 8 →](8-every-state.md)

**In the argument** the energy at each length is close to that of the walk. This step shows that it converges, for a fixed $M$, and finds the diffusion constant.

## What is hard

The induction gives an elliptic form at each length, and it says that its coefficients are within $M^{-0.38}$ of those of the walk. But this bound is the same at every length. It does not exclude that the coefficients drift slowly forever, within this margin, and then there would be no diffusion constant. Also, the form is random. It is built from the entries of $H$, and its coefficients change from place to place.

## What the paper does

**Homogenization at one length.** At the length $J$ the form depends only on the matrix entries within a distance which is a power of $J$. On much larger scales it looks like a random medium with a finite range of dependence. By the theory of [homogenization](https://doi.org/10.1007/978-3-030-15545-2) it behaves like a form with constant, deterministic coefficients: a matrix $\mathbf a_J$ and a density $\rho_J$. We call them the *effective coefficients* at the length $J$. The proof uses approximate correctors and a two-scale expansion. It does not use the coarse-grained matrices of the [renormalization group for elliptic equations](https://doi.org/10.1007/s00222-025-01370-9), but the idea to follow coefficients from scale to scale is the same.

**One matrix at two lengths.** Now take a scale $r$ which is large for the length $J_j$ and also for the next length $J_{j+1}$. The complete matrix $X$, at the spectral parameters which belong to the scale $r$, does not know which length was used to describe it. So both descriptions must agree on this scale. This gives

$$\Vert\mathbf a_{J_{j+1}}-\mathbf a_{J_j}\Vert+\vert\rho_{J_{j+1}}-\rho_{J_j}\vert\leq CJ_j^{-c} .$$

These differences are summable, so the effective coefficients converge to $\mathbf a_M(E)$ and $\rho_M(E)$.

**The diffusion matrix.** With these limits,

$$D_M(E)=\sqrt{4-E^2} \frac{\mathbf a_M(E)}{\rho_M(E)} .$$

The number $\rho_M(E)$ is the density of states of $H$ at the energy $E$, divided by that of the semicircle law. So the diffusion matrix times the density of states is a conductivity, as in the Einstein relation.

If all conductances are equal, then the matrix is a multiple of the identity by symmetry, and this multiple is the diffusion constant $d_M(E)$ of Theorem 1. We know no formula for it. The theorem says that it is within $CM^{-1/3}$ of $\kappa\sqrt{4-E^2}$.

![The diffusion constant at nine energies](../figures/energy.svg)

*The leading order, and measurements in the model with M = 4 orbitals.*

## Where to read more

- Paper: Section 2.8 for the idea, Propositions 3.5 and 3.6 for the statements, Sections 16 and 17 for the proofs.
- Lean: [`Statements/M11`](../lean/QD/Statements/M11) and [`Statements/M12`](../lean/QD/Statements/M12).

---

[← Step 6](6-induction.md) · [Overview](../README.md) · [Step 8 →](8-every-state.md)
