# Step 10. The theorems

[Overview](../README.md) · [← Step 9](9-spectrum.md)

This last step puts the pieces together. It is short, and it is Section 4 of the paper.

**Theorem 2** is about the model in which the variances of the couplings are given by random conductances. Its clauses come from Propositions 3.4 to 3.8, the results of the last three steps.

- The spectrum is absolutely continuous, with infinite multiplicity: [Step 9](9-spectrum.md).
- The matrix $D_M(E)$ exists, depends continuously on $E$, and is close to $\sqrt{4-E^2}$ times the homogenized matrix of the conductances: [Step 7](7-diffusion-matrix.md).
- The limit law: [Step 8](8-every-state.md) gives the evolution between two sites after a smooth energy cutoff, outside an event whose probability is at most a constant times $r^{-3}$. These probabilities are summable over the integers $r$. So almost surely the limit holds for all pairs of sites. Finitely supported states follow by linearity. All other states follow by approximation, since the evolution is unitary.

For the mean square displacement one also needs that no mass is far away. This comes from a bound for the fourth moment.

**Theorem 1** is the case of equal conductances. The law of the model does not change if the coordinates are permuted or reflected. So $D_M(E)$ commutes with these symmetries, and it is a multiple of the identity.

**Theorem 3** is about one energy. It follows from the estimate for filtered states. This estimate is uniform in the energy, the state, the width of the filter, and the starting site up to a distance of order $r$.

**The logic of "almost surely".** The matrix $H$ is chosen once. After that, the theorem holds for all states, also for those which depend on $H$, and for all times. This is why the estimates of the previous steps are uniform in the vector, the energy and the time, and not only true for each of them.

## Where to read more

- Paper: Section 4.
- Lean: the theorems are stated in [`Statements/Main.lean`](../lean/QD/Statements/Main.lean) and [`Statements/RandomLocal.lean`](../lean/QD/Statements/RandomLocal.lean), and the last step of the proof is in [`QD/Final`](../lean/QD/Final). The page on [the main theorems](../lean/docs/theorems.md) compares them with the paper.

---

[← Step 9](9-spectrum.md) · [Overview](../README.md)
