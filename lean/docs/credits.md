# Credits

[Lean formalization](../README.md)

The library uses [Mathlib](https://github.com/leanprover-community/mathlib4). Some proofs of background theorems are adapted from other Lean projects. A comment at the top of each adapted file says so.

| In this library | Adapted from |
|---|---|
| Interlacing of eigenvalues: [`Proofs/CauchyInterlacing.lean`](../QD/Proofs/CauchyInterlacing.lean) | [cslib-frontier](https://github.com/cslib-community/cslib-frontier), by Karn Seth, Apache License 2.0 |
| Construction of Brownian motion: [`Lib/Wiener`](../QD/Lib/Wiener) | [KPZ-directed-landscape](https://github.com/scottnarmstrong/KPZ-directed-landscape), contributed there by Chris Janjigian, Apache License 2.0 |
| Schatten norms: [`Proofs/SchattenInequalities`](../QD/Proofs/SchattenInequalities) | [HighContrastHomogenization](https://github.com/scottnarmstrong/HighContrastHomogenization) |
| Gaussian isoperimetric inequality: [`Proofs/GaussianIsoperimetry`](../QD/Proofs/GaussianIsoperimetry) | an unpublished Lean project of S. Armstrong, which adapted it from [Critical2DKPZ](https://github.com/scottnarmstrong/Critical2DKPZ) |
| Föllmer's drift: [`Proofs/FollmerDrift`](../QD/Proofs/FollmerDrift) | an unpublished Lean project of S. Armstrong; its construction of Wiener measure comes from [elboim-sly](https://github.com/scottnarmstrong/elboim-sly), by S. Armstrong and A. Bou-Rabee |
| Uniqueness of spectral measures: [`UnboundedSpectral/Proofs`](../UnboundedSpectral/Proofs) | an unpublished Lean project of S. Armstrong |
