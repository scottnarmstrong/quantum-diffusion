# Quantum diffusion in Wegner's orbital model

[![Build and verify](https://github.com/scottnarmstrong/quantum-diffusion/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/quantum-diffusion/actions/workflows/build.yml)
[![Comparator](https://github.com/scottnarmstrong/quantum-diffusion/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/quantum-diffusion/actions/workflows/comparator.yml)

**Authors of this repository: Scott Armstrong, Ahmed Bou-Rabee and Tuomo Kuusi**

This repository contains the paper

> *Quantum diffusion in Wegner's orbital model* ([PDF](paper/quantum-diffusion.pdf)),

a guide to its proof, and a [formalization in Lean](lean/README.md).

![A quantum particle in two random media](figures/particle.gif)

*A quantum particle starts at one site of a three-dimensional lattice. The random medium is chosen once and does not change in time. The brightness shows the square root of the probability of the position, summed over the third coordinate and rescaled in each frame; the dashed circle shows the root mean square distance in the plane. On the left the sites are strongly coupled, and the particle diffuses. On the right they are weakly coupled, and it hardly moves. This page explains the proof that a particle as on the left diffuses.*

## The problem

A classical particle which jumps at random from site to site diffuses: after the time $t$ its distance from the start is of order $\sqrt t$. The reason is simple. At each step it makes a new random choice, independent of the past.

A quantum particle in a random medium is different. The medium is random, but it is chosen only once. If the particle comes back to a site, it finds the same medium as before. Its wave function is a sum over all paths, and the contributions of different paths interfere. [Anderson 1958](https://doi.org/10.1103/PhysRev.109.1492) discovered that this can stop the motion completely: in a strongly disordered medium the particle stays near its starting point forever. [Fröhlich and Spencer 1983](https://doi.org/10.1007/BF01209475) proved the exponential decay of the Green function, which expresses this localization, and [Aizenman and Molchanov 1993](https://doi.org/10.1007/BF02099760) gave a short argument.

In three dimensions and for weak disorder, physicists expect that the particle [diffuses](https://doi.org/10.1103/PhysRevLett.42.673). It should look like a classical random walk on large scales, although nothing in the equation is random after the medium has been chosen. To prove this is an old problem; see [Simon's list](https://doi.org/10.1142/9781848160224_0014). We prove it for a model which was introduced by [Wegner 1979](https://doi.org/10.1103/PhysRevB.19.783).

## The model

At each site of the lattice $\mathbb Z^3$ the particle has $M$ internal states, called *orbitals*. The Hamiltonian $H$ is a random Hermitian matrix. It couples orbitals at the same site and at neighboring sites. Its entries on and above the diagonal are independent Gaussian random variables, complex above the diagonal and real on it. The variance is $\kappa/M$ between neighboring sites and $(1-6\kappa)/M$ inside a site, with $0\lt\kappa\leq\frac1{12}$. The state of the particle at the time $t$ is $e^{-itH}\psi$.

Summed over the orbitals of a site, the variances are the transition probabilities of a random walk $S$ on the lattice, which jumps to each neighbor with probability $\kappa$. If the particle met a new matrix at each step, it would follow this walk. But it meets the same matrix at all times.

The number $M$ is large but *fixed*. Wegner computed the limit $M\to\infty$, in which the particle diffuses. We keep $M$ fixed, choose the matrix once, and let the distance and the time tend to infinity.

## What we prove

- **Theorem 1 (diffusion).** For large $M$ most energies lie in $\lbrack -2,2\rbrack$, with a density close to the semicircle law. Let $I$ be a compact interval inside $(-2,2)$. If $M$ is large enough, then for almost every matrix $H$:
  1. The spectrum of $H$ in $I$ is purely absolutely continuous, with infinite multiplicity. In particular there are no bound states with energies in $I$.
  2. For *every* state $\psi$ with energies in $I$, the law of the position at the time $t$, divided by $\sqrt{\vert t\vert}$, converges as $\vert t\vert\to\infty$ to

$$\int_I N\big(0, 2d_M(E)I_3\big) \mu_\psi(dE) .$$

  Here $N(0,\Sigma)$ is the Gaussian law with covariance $\Sigma$, and $\mu_\psi$ is the distribution of the energy in the state $\psi$.

  3. If the state is localized at finitely many sites, up to a smooth cutoff in the energy, then the mean square displacement, divided by $\vert t\vert$, converges to $6\int d_M d\mu_\psi$.

  So each energy has its own diffusion constant $d_M(E)$. It is deterministic, positive and Hölder continuous, and it satisfies

$$\big\vert d_M(E)-\kappa\sqrt{4-E^2}\big\vert\leq CM^{-1/3} .$$

- **Theorem 2 (random conductances).** The same holds if $\kappa$ is replaced by random conductances on the bonds of the lattice, which are stationary, bounded from above and below, and have a finite range of dependence. The diffusion constant becomes a matrix $D_M(E)$. It is close to $\sqrt{4-E^2}$ times the homogenized matrix of the conductances.

- **Theorem 3 (one energy).** Let the particle start within a fixed distance of one site, and filter its state so that only energies in a window of width $\delta_r$ around $E$ remain, where $\delta_r\to0$ and $r^2\delta_r\to\infty$. As $r\to\infty$, its position on the scale $r$ at the time $r^2t$ is close to one Gaussian with the covariance $2\vert t\vert D_M(E)$. This holds uniformly in the energy, in the state, and in the starting site up to a distance of order $r$. How large $M$ must be depends on the fixed distance and on the filter.

Nothing is averaged over the matrix or over time. The state may be chosen after the matrix, and the limit exists at a fixed $M$. We do not know the smallest $M$: our proof needs $M \gt 10^{39}$.

![The mean square displacement in five samples](figures/displacement.svg)

*The mean square displacement of a particle which starts in one orbital. The simulations have only M = 4 orbitals. The dashed line has the slope which one gets from the leading order of the diffusion constants, averaged over all energies.*

![The diffusion constant as a function of the energy](figures/energy.svg)

*Each energy has its own diffusion constant. The curve is the leading order of Theorem 1, and the dots are measured in the same model.*

## The argument, without rigor

**1. A walk appears.** The probability to find the particle at $x$ is a product of two amplitudes. So we look at a product of two resolvents $G(z)=(H-z)^{-1}$, averaged over the orbitals of two sites:

$$X_{xy}=\frac1M \mathrm{Tr} P_xG(z_1)P_yG(z_2) .$$

Here $P_x$ is the projection onto the orbitals at $x$, and $z_1=E+i\eta$, $z_2=E-i\eta$, where $1/\eta$ is the time which we look at. If $M$ is large, then the law of large numbers suggests that the paths which contribute most are those where both amplitudes follow the same path. Each step of this common path has the probability of a step of the walk $S$. The sum over all paths gives the Green function of the walk,

$$X\approx\Big(\frac{1}{m(z_1)m(z_2)}-S\Big)^{-1} ,$$

where $m$ is the Stieltjes transform of the semicircle law.

**2. This cannot be the end.** The approximation has an error for each $M$, and $M$ is fixed. On short distances the error is small. But we want to know what happens at infinite distance. Will the small error stay small?

**3. Follow the error from length to length.** This is a question for the renormalization group. Reveal the randomness gradually, so that at each stage the particle sees the matrix only up to a length $J$. This is the distance which the walk travels before it is killed. When the length grows, two things happen.

- The old error is transported. We measure it relative to the Dirichlet energy of the walk, the sum of the squared differences of a function between neighboring sites. Then it is transported *with the coefficient one*: it does not grow.
- New noise enters. Its square is of the order

$$J^{-2}\sum_xK_{xy}^2 ,$$

  where $K$ is the Green function of the walk at the length $J$. In three dimensions a walk rarely comes back, and this number is of order $1/J$. So the new noise is small, and smaller at larger lengths. In two dimensions it is of order one at every length.

So the errors form a convergent series. The sum is small if $M$ is large, and one value of $M$ serves all lengths.

**4. The diffusion constant.** At each length the walk is replaced by a slightly different one. As the length grows, the changes become smaller, and there is a limit. This limit has a diffusion constant, which is close to that of $S$ but may be different.

## Why this is not a proof

- **The coefficient must be exactly one.** There are infinitely many lengths. If each of them multiplied the error by $1.01$, then the argument would fail.
- **The matrix is atypical somewhere.** At some sites, all couplings are by chance very small, and a particle whose energy is close to that of the site is trapped there for a long time. This has a tiny probability at a given site, but this probability does not depend on the length. A large cube contains such sites, and larger cubes contain worse ones. So at a fixed $M$ no bound on the resolvent which is independent of the length holds at every site.
- **The walk describes only an average.** The matrix $X$ is an average over the $M$ orbitals of a site. The theorem is about every state, also about a state which somebody has chosen after looking at the matrix.
- **Small cubes must be glued.** The estimates are known on small cubes and are needed on large ones. If one cuts a function into pieces, then the energy grows by a fixed percentage, however large the pieces are. This again would spoil the coefficient one.

## How it becomes a proof

The proof is an induction over the lengths

$$J_0=\exp(M^{0.9}) ,\qquad J_{j+1}=J_j^B .$$

where $B$ is a large fixed number.

**What is renormalized.** At each length $J$ the proof keeps track of one object: an energy form for functions on the lattice, built from the product of two resolvents. It is the effective description of the particle at this length. The form is random. At each length, quantitative homogenization shows that it behaves on large scales like a form with constant coefficients, a matrix $\mathbf a_J$ and a density $\rho_J$. These are the *effective coefficients* at the length $J$. The induction shows that the form stays close to that of the walk at all lengths, and a comparison of successive lengths shows that the effective coefficients converge. Their limit gives the diffusion matrix. This is in the spirit of the [renormalization group for elliptic equations](https://doi.org/10.1007/s00222-025-01370-9), where coarse-grained coefficients are followed from scale to scale. There the equation is given. Here it first has to be found.

**The induction.** The induction hypothesis says that at the length $J_j$, on cubes of a somewhat larger size and with high probability, the energy which is built from $H$ differs from the energy of the walk by a relative error of at most $e_j$. One turn of the loop looks as follows.

![The induction over lengths](figures/induction.svg)

- **Repair.** Where the matrix is atypical, change it at a few sites.
- **Flow.** Reveal more of the randomness, until the length is $J_{j+1}$. The old error is transported with the coefficient one, and the noise adds a negative power of the length.
- **Undo the repair.** This is possible because near each site the imaginary part of the resolvent has more than $M$ eigenvalues which are not too small.
- **Glue.** Fold a function into a triangular wave before it is cut. It has the same slopes up to the sign, but it is small, and now the cut costs little.

The result of one turn is

$$e_{j+1}\leq e_j+C(\log J_{j+1})^{-0.47}+CJ_{j+1}^{-\gamma} .$$

Here $\gamma$ is a small positive number. The logarithms of the lengths grow geometrically, so the sum of all costs is finite, and it is small if $M$ is large.

## The proof, step by step

Each page explains what is hard about the step, what the paper does, and where to read more.

| Step | In the argument | In the proof |
|---|---|---|
| [1. Two resolvents](story/1-two-resolvents.md) | a walk appears | an elliptic form, whose energy is compared with that of the walk |
| [2. The flow](story/2-flow.md) | the error does not grow | a concave function of matrices, which vanishes at zero |
| [3. Three dimensions](story/3-three-dimensions.md) | the noise is of order $1/J$ | fourth powers of the column of every vector |
| [4. Rare regions](story/4-rare-regions.md) | ignored | change the matrix at a few sites, and count eigenvalues to undo the change |
| [5. Gluing](story/5-gluing.md) | ignored | alternating slopes |
| [6. The induction](story/6-induction.md) | a convergent series | one hypothesis for all lengths, with the same $M$ |
| [7. The diffusion matrix](story/7-diffusion-matrix.md) | the changes become smaller | homogenization, and one matrix which is described at two lengths |
| [8. Every state](story/8-every-state.md) | an average over orbitals | the column of each vector, and two different energies |
| [9. The spectrum](story/9-spectrum.md) | a state which spreads is not an eigenvector | boundary values of the resolvent on the real axis |
| [10. The theorems](story/10-theorems.md) | | the steps are put together |

![The structure of the proof](figures/proof-map.svg)

## What was known

**Localization.** For strong disorder, or near the edges of the spectrum, the particle is localized, as described above; see the book by [Aizenman and Warzel](https://doi.org/10.1090/gsm/168). For the model of this paper with a fixed number of orbitals, [Peled, Schenker, Shamis and Sodin 2019](https://doi.org/10.1093/imrn/rnx145) proved localization if the coupling is weak, $\kappa\leq C/M$. Here $\kappa$ is fixed and $M$ is large.

**The spectrum.** On trees, [Klein 1994](https://doi.org/10.4310/MRL.1994.v1.n4.a1) proved that the spectrum is absolutely continuous in the interior of the band for small disorder. On the lattice, three preprints of 2026 state absolutely continuous spectrum in a part of the band for the Anderson model with small fixed disorder: by [OpenAI](https://github.com/openai/math/tree/main/preprints/Absolutely-Continuous-Spectrum-for-Weak-Disorder-Anderson-Models-in-Dimensions-at-Least-Three-September-23-2026), by [Barez and Long](https://hexagonmath.org/2612.00538), and by [Yang and Yin](https://yangf75.github.io/3D-Anderson-delocalization.pdf). The type of the spectrum does not say how the particle moves. On trees, for instance, it moves [ballistically](https://doi.org/10.1063/1.4714617).

**Diffusion in a limit.** [Erdős, Salmhofer and Yau 2007](https://doi.org/10.1007/s00023-006-0318-0) derived a heat equation for the Anderson model when the disorder tends to zero and the time grows as a power of the inverse disorder. [Erdős and Knowles 2011](https://doi.org/10.1007/s00220-011-1204-2) proved diffusion for random band matrices when the width of the band tends to infinity. Recent preprints by [Fu and Wang](https://hexagonmath.org/2612.03607) and by [Goel](https://hexagonmath.org/2612.03662) state limit laws for the position itself, as the disorder tends to zero. In all these results a second parameter tends to its limit together with the time.

**Many orbitals.** If the number of orbitals grows like a power of the volume, then [Dubova, Yang, Yau and Yin](https://arxiv.org/abs/2507.20274) state delocalization and a diffusion profile for the model of this paper on a torus. [Disertori, Spencer and Zirnbauer 2010](https://doi.org/10.1007/s00220-010-1117-5) proved a diffusive phase in three dimensions for a simplified supersymmetric model with fixed parameters.

**Classical particles.** For a random walk in a random environment which is fixed in time, diffusion at small disorder was proved by [Bricmont and Kupiainen 1991](https://doi.org/10.1007/BF02102067), and for diffusion processes by [Sznitman and Zeitouni 2006](https://doi.org/10.1007/s00222-005-0477-5). [Bolthausen and Zeitouni 2007](https://doi.org/10.1007/s00440-006-0032-3) carried estimates on exit distributions through infinitely many scales. Our induction is in the spirit of these works. There the walk is given. Here it must first be found in the product of two resolvents.

The tools for the flow and for the comparison of energies come from the recent works on band matrices and on the Anderson model. Section 2.10 of the paper lists the source of each of them. We have not checked the proofs of the preprints.

## What we do not know

- The diffusion constant $d_M(E)$. We know only its limit as $M\to\infty$.
- The smallest number of orbitals for which the theorem holds.
- What happens near the energies $\pm2$ and beyond them. Far outside $\lbrack -2,2\rbrack$ localized states are expected.
- Two dimensions, where the noise is of order one at every length, and where [localization is expected](https://doi.org/10.1103/PhysRevLett.42.673).
- Real symmetric matrices, or entries which are not Gaussian. We use the Gaussian law and the unitary symmetry.
- A limit law for the position in the Anderson model at a fixed disorder.

## The formalization

Theorems 1, 2 and 3 are proved in Lean 4, together with everything they use. The library has about 475,000 lines in 3,800 files. It contains no `sorry` and uses only the three standard axioms of Lean. The classical theorems which the paper cites are proved as well: among them the Gaussian isoperimetric inequality, the heat kernel bounds of Delmotte, the inequality of Carbery and Wright, Itô's formula, and the functional calculus for unbounded operators.

One does not have to read the library to know what is proved. A single file of about 690 lines, which uses nothing but [Mathlib](https://github.com/leanprover-community/mathlib4), states the theorems with all definitions. A separate program checks that the library proves exactly these statements.

The page [**Lean formalization**](lean/README.md) contains the statements, the correspondence with the paper, the differences, and the instructions for checking. The formal proof has the architecture of the paper, but it is not a translation line by line. The [differences](lean/docs/differences.md) are listed and explained.

## What is in this repository

| | |
|---|---|
| [`paper/`](paper) | the paper, as [PDF](paper/quantum-diffusion.pdf) and LaTeX |
| [`story/`](story) | the ten steps of the proof |
| [`lean/`](lean) | the formalization |
| [`figures/`](figures) | the figures, and the programs which draw them |
| [`formalization.yaml`](formalization.yaml) | data about the formalization in a standard format |

## Use of AI

The proof was developed, and the paper was written, by AI agents. Every statement and every proof was checked by agents other than those which wrote it.

Theorems 1, 2 and 3, with everything they use, have been proved in Lean from the standard library Mathlib. The Lean code was also written by AI agents.

## Authors, citation and license

The authors of this repository are Scott Armstrong, Ahmed Bou-Rabee and Tuomo Kuusi. To cite it, use [`CITATION.cff`](CITATION.cff). The Lean code and the programs are licensed under the [Apache License 2.0](LICENSE). The paper, the texts and the figures are licensed under the [Creative Commons Attribution 4.0 International License](paper/LICENSE) (CC BY 4.0).
