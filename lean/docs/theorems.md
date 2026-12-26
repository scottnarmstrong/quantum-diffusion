# The main theorems in Lean

[Lean formalization](../README.md)

The Lean text is in [`Statements/Main.lean`](../QD/Statements/Main.lean) for Theorem 1 and in [`Statements/RandomLocal.lean`](../QD/Statements/RandomLocal.lean) for Theorems 2 and 3. The definitions are in [`Defs/Model`](../QD/Defs/Model), [`Defs/Observables`](../QD/Defs/Observables) and [`UnboundedSpectral/Defs`](../UnboundedSpectral/Defs). The same text is in one file in [`Comparator/Main/Challenge.lean`](../Comparator/Main/Challenge.lean), which imports only Mathlib.

## The objects

**The space** (`Hil M`). The square summable functions on ℤ³ × {1, …, M} with complex values. `finSupp M` is the subspace of finitely supported vectors.

**The matrix** (`IsWegnerHamiltonian κ M P H`). `H` is a random matrix on a probability space with the measure `P`. The condition says that its law is the one in (1.1): independent centered Gaussian entries on and above the diagonal, real on the diagonal, with the variances of the paper. In Theorems 2 and 3 the condition `IsConditionalHamiltonian M P c H` says the same conditionally on the conductances `c`, and `IsAdmissibleLaw μc cstar R` is (C1), (C2) and (C3).

**The operator** (`hamOp (H w)`). The matrix `H w` acts on finitely supported vectors. The theorems speak about its closure.

**Functions of the operator** (`IsBorelCalculus`). `Φ F` is the operator F(H), for a bounded Borel function F. The calculus is characterized by its spectral measures, and it is unique. The evolution is `evol Φ t`, and the spectral measure of ψ is the measure B ↦ ‖1_B(H)ψ‖² (`IsSpectralMeasureOfCalculus`).

**The position** (`posMeasure M v r`). The measure which gives the point x/r the mass ‖P_x v‖². `sqDisplacement` is its second moment before the rescaling, and `gaussianMixture μ I D` is the mixture of the laws N(0, 2D(E)) with the weights μ(dE).

## The statements

**Theorem 1** (`QD.Main.Stmt`). For every κ in (0, 1/12] and every interval [a, b] inside (−2, 2) there are M₀ and C such that for every M ≥ M₀ there is a function d with these properties:
- d is positive and Hölder continuous on [a, b], and |d(E) − κ√(4 − E²)| ≤ C M^{−1/3};
- for every probability space and every random matrix with the law of the model, almost surely the operator is essentially self-adjoint, and its closure has a Borel calculus;
- (i) the interval belongs to the spectrum, which is purely absolutely continuous there and has infinite multiplicity at almost every energy;
- (ii) for every unit vector ψ in the range of 1_I(H), the law of the position at the time t, divided by √|t|, converges weakly to the mixture of the laws N(0, 2d(E)I₃);
- (iii) for every smooth F with compact support inside (a, b) and every finitely supported ψ, the mean square displacement of F(H)ψ, divided by |t|, converges to 6∫d dμ.

The function d is chosen before the probability space. This is how Lean says that it is deterministic, and that it depends only on κ, [a, b] and M.

**Theorems 2 and 3** (`QD.RandomLocal.Stmt`). For every law of the conductances which satisfies (C1), (C2) and (C3) and every interval [a, b] there are M₀, C and a function M₁(χ, l) such that for every M ≥ M₀ there is a function D with values in the symmetric 3 × 3 matrices, for which
- D is Hölder continuous, lies between C⁻¹ and C, and is within C M^{−1/3} of √(4 − E²) times the homogenized matrix;
- Theorem 2: the clauses (i), (ii) and (iii) hold with D in place of d;
- Theorem 3: if M ≥ M₁(χ, l), then almost surely, for all C_supp and T and all families of widths δ_r with δ_r → 0 and r²δ_r → ∞, the two limits (1.7) hold, uniformly in the energy, the starting point, the local preparation and the time.

## Choices of reading

| | The paper | The Lean | Effect |
|---|---|---|---|
| 1 | "Theorem 3 … the matrix of Theorem 2" | Theorems 2 and 3 are one statement | None |
| 2 | Infinite multiplicity | The matrix of the spectral densities has infinite rank at almost every energy | Equivalent to the usual definition; this is proved in `UnboundedSpectral.MultiplicityEquivalence` |
| 3 | F(H), 1_B(H) and e^{−itH} | Any Borel calculus of the closure. That there is one is part of the conclusion | The calculus is unique, so this is the usual one |
| 4 | The sums in (iii) and in Theorem 3 | That they are finite is part of the conclusion | The theorems say more |
| 5 | The homogenized matrix | Every symmetric matrix which satisfies (1.3). That there is one is part of the conclusion | There is exactly one |
| 6 | F in clause (iii) | May have complex values | The theorem says more |
| 7 | The limit of a supremum in (1.7) | For every ε > 0, for all large r, all quantities are at most ε | The same |
| 8 | A compact interval | [a, b] with a ≤ b | A single point is allowed |
