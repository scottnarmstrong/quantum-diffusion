# Step 5. Gluing with alternating slopes

[Overview](../README.md) · [← Step 4](4-rare-regions.md) · [Step 6 →](6-induction.md)

**In the argument** the estimates on small cubes must give an estimate on a large cube, again with the coefficient one.

![A slope which is cut into two pieces, directly and after folding](../figures/gluing.svg)

*Left: a function of constant slope is cut into two pieces. In the zone where the pieces overlap, their energies add up to 8% more than the energy of the function, and this does not improve on a larger zone. Right: the function is folded first. It has the same slopes up to sign, and the loss is 0.2%.*

## What is hard

At one length the relative error is known on small cubes. The next length needs it on a much larger cube. The natural way is to cut a function into pieces which live on the small cubes, and to add up their energies.

Take a function with slope $p$ and a cutoff $\zeta$ which varies on the length $a$. Then

$$\nabla(\zeta p\cdot x)=\zeta p+(p\cdot x)\nabla\zeta .$$

On a region of size $a$ the function $p\cdot x$ has the size $a$, and $\nabla\zeta$ has the size $1/a$. So the second term is as large as the first, however large the region is. Cutting costs a fixed percentage of the energy. If this happened at each length, the coefficient would not be one.

## What the paper does

**Fold first.** An energy is quadratic, so it does not see the sign of a slope. Replace $p\cdot x$ by a triangular wave with the slopes $p$ and $-p$ in alternation. If it has $N$ periods on the length $a$, then its values are at most of order $a/N$. Now the second term is smaller by the factor $1/N$, and the cut costs little.

**The turns.** At its turns the wave is not a slope. The proof averages over the position of the turns, so that they do not matter.

**Two parts of a function.** A general function is not a slope. The paper separates it into a slowly varying part, which is folded, and a rapidly varying part, which is multiplied by the sign of the slope. The separation needs a gap between the slow and the fast frequencies. There are many possible gaps, at wavelengths slightly larger than $J$, and in at least one of them the function has little energy.

The cost of a gluing is $C(\log J)^{-0.47}$. It is *added* to the relative error. This is much larger than the noise of the flow, which is a power of the length. But we will see in [Step 6](6-induction.md) that it is small enough.

As far as we know, this way of gluing is new.

## Where to read more

- Paper: Section 2.7 for the idea, and Section 14 for the proof.
- Lean: [`Statements/M9`](../lean/QD/Statements/M9).

---

[← Step 4](4-rare-regions.md) · [Overview](../README.md) · [Step 6 →](6-induction.md)
