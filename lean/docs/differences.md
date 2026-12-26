# Differences from the paper

[Lean formalization](../README.md)

This page lists the places where the Lean text says or proves something in a way that a reader of the paper should know. Numbers such as "Lemma 7.8" are the printed numbers of the paper. A Lean statement is a proposition `QD.X.Stmt`, and its proof is the theorem `QD.X.proof`. The comment above each statement compares it with the paper clause by clause.

Four kinds of difference occur almost everywhere and are not repeated below.

- Dependence of constants is written as an order of quantifiers. "C depends only on I" means that C is chosen after I and before everything else.
- Where the paper uses an inverse, an integral or a sum, Lean also asserts that the matrix is invertible, the function integrable or the sum finite. In Lean a singular matrix has inverse 0 and a divergent integral has value 0, so without this a formula could hold for the wrong reason.
- Null sets and measurability are written out. For a statement which holds outside an event of small probability, Lean bounds the outer probability of the exceptional set.
- Facts which the paper proves inside a proof and uses again later are often added to the statement that they belong to.

## Main theorems

The statements are `QD.Main.Stmt` (Theorem 1) and `QD.RandomLocal.Stmt` (Theorems 2 and 3). They are proved as `QD.Final.theorem1` and `QD.Final.theorems23`.

**V1. Theorems 2 and 3 are one statement.** Theorem 3 speaks of "the matrix of Theorem 2". In Lean the two theorems therefore stand under one existential quantifier over the matrix D_M. The threshold for M in Theorem 3 is the larger of the threshold of Theorem 2 and a number depending on χ and l (and on the law of the conductances and I), as in the paper. Nothing is weakened.

**V2. Infinite multiplicity.** The paper means that almost every fibre of the direct integral over I has infinite dimension. Lean states this through a matrix. For orbitals a, b, the measure B ↦ ⟨e_a, 1_B(H) e_b⟩ has a density on I. The statement is that the infinite matrix of these densities has infinite rank at almost every energy of I. The two forms are equivalent, and this is also proved in Lean. Suppose that a self-adjoint operator has purely absolutely continuous spectrum in I. Then `UnboundedSpectral.MultiplicityEquivalence.Stmt` says that the rank condition holds if and only if the part of the operator in I is unitarily equivalent to multiplication by the energy on L²(I; ℓ²(ℕ)). The equivalence is a separate theorem. The proofs of the main theorems do not need it.

**V3. Functions of H.** Lean's library has no functional calculus for unbounded self-adjoint operators. Here a "Borel calculus" Φ of the closure of H is characterized by its spectral measures, which are determined by the resolvent. The theorems hold for every such Φ, and they also assert that one exists. The calculus is unique (`UnboundedSpectral.BorelCalculusUnique`), so this is the usual F(H), 1_B(H) and e^{-itH}. The spectral measure of ψ is B ↦ ‖1_B(H)ψ‖², as in the paper.

**V4. Added conclusions.** Four facts which the paper takes for granted are part of the Lean conclusions.
- Almost surely every column of H has finitely many nonzero entries, so H acts on the finitely supported vectors.
- In clause (iii) the sum of |x|²‖P_x e^{-itH}φ‖² is finite for all large |t|.
- In Theorem 3 the second moments of the filtered state are finite for |t| ≤ T and large r.
- The homogenized matrix of the conductances exists. The bound in Theorem 2 is stated for every symmetric matrix whose quadratic form is given by the variational formula (there is exactly one, `QD.AhomExists`).

**V5. Readings of the data.** The interval I = [a, b] may be a single point. The function F in clause (iii) may be complex valued. Limits as |t| → ∞ include both signs of t. The suprema in Theorem 3 are written out: for every ε > 0 the bound by ε holds for all large r, uniformly in the energy, the site, the preparation and the time. The distance in the finite range assumption (C2) is the Euclidean one. The probability space is any probability space whose underlying set is a `Type` (Lean's smallest universe), which is enough to realize every law in question.

**V6. What D_M is.** The theorems assert that a matrix D_M with the stated properties exists. They do not say in their text that it is the matrix constructed in Section 3. Lean characterizes that matrix by the limit in Proposition 3.6 (`QD.IsDiffusionMatrix`). It also proves that the limit determines the pair (a_M, ρ_M) at each energy, so the matrix does not depend on the interval (`QD.DMIndepClaim`).

**V7. Symmetry of D_M.** The paper remarks after Theorem 2 that D_M inherits every coordinate symmetry of the law of the conductances. Lean proves this only for constant conductances, where it gives that D_M(E) is a multiple of the identity (`QD.DMScalarClaim`). That is what Theorem 1 needs. The remark for a general symmetric law is not in Lean.

## Statements in another form

**Stronger or more general in Lean**

**V8. Hypotheses that are not needed.** Several lemmas are stated without a hypothesis that their proof does not use.
- Lemma 6.4 holds for matrices with arbitrary finite index sets labelled by sites, and Lemma 6.5 for any matrix in place of the resolvent.
- Lemma 7.11 holds for every site matrix with the stated bounds in place of X⁺.
- Proposition 9.3 holds for every Hermitian matrix with a finite index set, every set of indices and every z in the upper half-plane.
- In Proposition 12.1 the threshold for the length depends only on the constant in the hypothesis, not on I or c_*.
- Lemmas 16.5 and 17.3 use of the error bounds of Theorem 3.3 only that they are at most M^{-0.45} and M^{-0.41}.
- Lemma 18.5(1) includes imaginary parts larger than one.

**V9. "There is a choice" becomes "every choice".** Lemma 13.6 asserts that the truncated matrix can be chosen suitably. Lean proves the bounds for every choice of boxes and corners made as in its proof. The later construction can then use whichever choice it makes.

**V10. Random and fixed conductances.** Proposition 3.4 is stated for fixed conductances. Lean states it also for random conductances, with the same threshold, because Theorem 2 uses it in that form.

**V11. Solutions of the limit equation.** Proposition 16.2 speaks of "the decaying solution". Lean adds that it exists and is unique, and that the derivatives in the proposition exist.

**Narrower in Lean**

**V12. The grid in Lemmas 14.4, 14.6 and 14.7.** The paper allows any grid whose cells have side at most a constant times the current length, single sites included. Lean states Lemmas 14.6 and 14.7 for grids whose cells have the size prescribed at that level (Section 3), and in Lemma 14.4 the grid is found by the proof. In Lemma 14.8 the paper starts from an estimate on single sites. Lean passes from single sites to a grid of the prescribed size by Lemma 5.15, and then applies Lemma 14.7. The main theorems need no other grid.

**V13. The threshold C_emp in Proposition 10.3.** In Lean "C_emp sufficiently large" may depend on ν_0 and b. In Proposition 12.4 it may not, and the paper needs this there. Lean therefore proves Proposition 12.4 from Proposition 10.1 and the first part of Proposition 10.3 only, which contain no C_emp.

**V14. Delmotte's second theorem.** Where the paper cites the parabolic Harnack inequality, Lean states only its consequence for harmonic functions of the walk: the oscillation on a ball is at most a fixed factor θ < 1 times the oscillation on the ball of four times the radius (`QD.DelmotteOscillation`). Lemma 5.6 needs only this.

**V15. Splitting a displacement.** The paper notes in Section 6 that its formula for the displacement of a product holds for any number of factors. Lean has it for two and three factors, which are the only cases used.

**Split, or with constants in another place**

**V16. Lemma 18.6 is stated twice.** `QD.RowsTestConfClaim.Stmt` is the lemma of the paper, with the failure probability C_D r^{-D} for every D. `QD.RowsTest.Stmt` is the case D = 3.

**V17. Statements inside proofs and running text.** Many assertions made between the numbered statements have a Lean statement of their own, with a name ending in `Claim`. Examples are the bounds on the drift after conditioning in Section 13 (`QD.M8LawClaim`) and the ellipticity of the form in Section 16 (`QD.EllipticClaim`).

**Not in Lean**

**V18. Text without a Lean counterpart.**
- The sentences of Section 3 on the order in which the structural parameters are chosen. In Lean this is the order of quantifiers in `QD.Induction.Stmt` (Theorem 3.3).
- The paragraph after Lemma 6.14 on adding up localization errors at two precisions. Nothing in the Lean proofs uses it.
- The estimate after the proof of Proposition 16.2 for the derivatives of the normalized solution in Δ and in the diffusion matrix. Lean uses the bounds of Proposition 16.2 itself.
- The remarks around the main theorems in Section 1. Among them are that the spectrum is the whole real line, that different energies do not interfere, that the bound |x_0| ≤ C_supp r and the condition r²δ_r → ∞ cannot be dropped, and the size of Z_H for particular preparations.
- The heuristic discussion in Section 2.

**V19. Proved but not used by the main theorems.**
- Lemma 7.9 is used neither in the paper nor in Lean.
- Lemma 15.6, on spectral measures in the bulk, is proved. The Lean proofs of the results which cite it take another way (V29).
- Lemma 16.9 is proved, but later proofs use the correctors constructed in its proof, together with Lemma 16.10, and not its statement.
- The case D = 3 of Lemma 18.6 is stated and proved separately (V16).
- Four background theorems are not used: the equivalence in V2, Föllmer's drift (V28), the criterion for absolute continuity by bounded boundary values, and the existence of spectral measures as a separate statement.

## Other proofs

Lean follows the proofs of the paper, except in the following places. In each case the statement proved is the one described above.

**V20. Proposition 5.1, existence of the shifted resolvent.** The paper uses Brouwer's fixed point theorem. Lean multiplies the matrix S in the equation by a coefficient and increases this coefficient from zero. The set of coefficients with a solution is closed by compactness and open by the inverse function theorem. The derivative is invertible by the contraction estimate that the paper uses for uniqueness.

**V21. Lemma 5.5, the reflected walk.** The paper gives a bond crossing a reflecting plane the conductance of the bond which leaves the cube there. Lean gives it the constant conductance c_*. The two walks have the same projection to the cube.

**V22. Propositions 12.1 and 12.3, changes of data.** In Proposition 12.1 the paper bounds the derivative of an iteration map. Lean proves the Lipschitz bound directly. In Proposition 12.3 the paper continues the solution along a segment of matrices. Lean finds the solution at the end point by a contraction.

**V23. Gaussian minors, Section 9.** In Proposition 9.9 the paper selects columns by a Laplace expansion. Lean uses Jacobi's identity for complementary minors and the Cauchy-Binet formula, with a slightly better constant. In Lemma 9.8 the paper shows that a determinant is almost surely nonzero from its leading monomial. Lean uses a negative moment of the determinant.

**V24. The count, Section 13.** In the second step of Lemma 13.14 the paper bounds a coefficient by a distance to a subspace. Lean writes it by Cramer's rule as a quotient of two determinants. Given the other rows, numerator and denominator are the same linear form applied to two independent Gaussian rows.

**V25. The induction step, Section 14.**
- Lemma 14.4: the norm of the matrix is bounded entry by entry, not by nets.
- Lemma 14.10: the paper differentiates along a path of Gaussian matrices. Lean compares neighbouring points of a mesh on that path and uses a contraction.
- Lemma 14.12: the assumption that the event is invariant under complex conjugation is not needed. Lean intersects the event with its conjugate, at the cost of a factor two in the probability.
- Lemma 14.17: to separate a site x from a distant site y, the paper groups the sites of the correction into components. Lean chooses a radius about x at which a wide shell contains no site of the correction.
- Lemma 14.21: the paper starts at the length M^b and propagates the estimates. Lean starts from the second application of Proposition 12.4, which the paper also makes.

**V26. Homogenization, Section 16.**
- Lemma 16.7: the paper truncates matrices to a finite range and expands inverses in a series. Lean uses commutators with slowly varying weights.
- Lemma 16.8: the paper integrates against the Fourier series of a covariance. Lean estimates the averages in position space and uses Plancherel's identity only for the kernel.
- Proposition 16.2: uniqueness of the decaying solution follows from the maximum principle, not from the Fourier multiplier.

**V27. Lemma 19.6, norm of the exterior resolvent.** The paper tests on nets of unit vectors and removes one or two directions. Lean estimates each matrix entry by the same small ball bound for Gaussian vectors and adds the entries. This is enough because the bound is a power of the length while the number of entries is much smaller.

**V28. The drift after conditioning, Section 13.** The paper quotes Föllmer's representation for the law conditioned on a failure event. Lean constructs the drift directly for this event, as a limit of conditional means of the increments over dyadic time steps. It obtains the bound 2 log(1/p) for the energy, which is all that is used; the paper quotes equality. Föllmer's representation for an event that depends on the end point is proved as well, but it is not needed.

**V29. Spectral densities without Lemma 15.6.** The paper cites Lemma 15.6 in the proofs of Propositions 3.4, 15.3, 17.2, 19.4, 20.1, 21.1, 21.4 and 22.3. The Lean proofs do not. For Proposition 3.4 the density is obtained from the boundary values by Stieltjes inversion, sample by sample. The positivity in Proposition 15.3 comes from the lower bound at a single length. The mass bound in Proposition 20.1 comes from covering the energy window by Poisson kernels. The others use the boundary values of the resolvent, Corollary 19.5, or the propositions just named.

**V30. Theorem 1.** The paper deduces Theorem 1 from Theorem 2 by symmetry. In Lean both are proved from one common argument, and the symmetry (V7) is applied to the matrix characterized as in V6. The symmetry itself is proved from the uniqueness of the solution of the limit equation, where the paper reads it from the Fourier multiplier.

## Theorems from the literature

The paper cites or uses these results without proof. All 37 are stated and proved in Lean. "Standard" means that the paper uses the result without a reference.

| Lean name | Result | Reference in the paper | Proof in Lean |
|---|---|---|---|
| `QD.DelmotteHeatKernel` | Gaussian upper bound for the walk with bounded conductances on ℤ³ | Delmotte 1999, Theorems 1.7 and 3.8 | Nash's inequality for the bound on the diagonal; an exponentially weighted walk and induction on time for the decay off the diagonal |
| `QD.DelmotteOscillation` | Decay of oscillation for harmonic functions of the walk | Delmotte 1999, Theorems 3.8 and 3.10 | Without Harnack's inequality: energy estimate for the logarithm, Poincaré inequality, De Giorgi iteration |
| `QD.CarberyWright` | Small values of Gaussian polynomials, degree at most two | Carbery and Wright 2001, Theorem 8 | Only degree two is needed: diagonalize the quadratic form and bound the characteristic function, uniformly in the dimension |
| `QD.GaussianIsoperimetry` | Gaussian isoperimetric inequality | Borell 1975; Sudakov and Tsirelson 1974 | From Ehrhard's inequality, which is also proved, applied to the set and a large ball |
| `QD.FollmerDrift` | Drift of a Brownian motion conditioned on its end point | Lehec 2013, Theorem 2 | Drift given by the gradient of the logarithm of a heat extension; energy at most twice the relative entropy. Not used (V28) |
| `QD.Menger` | Menger's theorem for two sets of vertices | Göring 2002 | Induction on the number of edges, deleting an edge where Göring contracts it |
| `UnboundedSpectral.EssSelfAdjointCriterion` | Criterion for essential self-adjointness by dense ranges | Reed and Simon 1980, corollary to Theorem VIII.3 | The usual proof with the graph of the closure |
| `QD.AhomExists` | Existence, uniqueness and bounds of the homogenized matrix | Defined by its variational formula in Section 1 | The infimum satisfies the parallelogram law, hence is a quadratic form |
| `QD.CauchyBinet` | Cauchy-Binet formula | Standard | Expansion of the determinant |
| `QD.CauchyInterlacing` | Interlacing of eigenvalues of a compression | Standard | Minimax principle |
| `QD.ExteriorPowerFormula` | Products of singular values, minors and determinants | Standard | From the Cauchy-Binet formula |
| `QD.SchattenInequalities` | Hölder and triangle inequalities for Schatten norms | Standard | Singular values and approximation by matrices of low rank; the constant is removed by tensor powers |
| `QD.HermiteOrthogonality` | Orthogonality of products of Hermite polynomials | Standard | Gaussian integration by parts |
| `QD.BrownianFamilyExists` | Independent Brownian motions next to a given random element | Standard | Kolmogorov's extension and continuity theorems, then a product space |
| `QD.BrownianRightCont` | Brownian motions remain so for the right-continuous filtration | Standard | Continuity of paths and dominated convergence |
| `QD.ItoIntegralExists` | Existence, uniqueness and linearity of the Itô integral | Standard | Approximation by step functions and stopping |
| `QD.ItoIsometry` | Itô isometry and Doob's inequality in L² | Standard | Stopping and Doob's inequality on dyadic times |
| `QD.ItoFormula` | Itô's formula on an open set up to a stopping time | Standard | Taylor expansion along dyadic times |
| `QD.SupermartingaleMaximal` | Maximal inequality for nonnegative processes with nonpositive drift | Standard | Optional stopping on finite time grids |
| `QD.WeakMomentConvergence` | Convergence of moments under weak convergence with a bounded higher moment | Standard | Truncation |
| `UnboundedSpectral.SymmetricClosure` | Closure of a symmetric operator | Standard | Properties of adjoints |
| `UnboundedSpectral.SelfAdjointResolvent` | Resolvent of a self-adjoint operator, its bound and identities | Standard | Norm identity for A - z and closed range |
| `UnboundedSpectral.BorelCalculusExists` | Existence of the Borel functional calculus | Standard | Cayley transform and the calculus of a unitary operator |
| `UnboundedSpectral.BorelCalculusUnique` | Uniqueness of the calculus | Standard | Uniqueness of spectral measures and polarization |
| `UnboundedSpectral.BorelCalculusAlgebra` | The calculus respects products and adjoints and does not increase norms | Standard | Transfer from the Cayley transform |
| `UnboundedSpectral.BorelCalculusConvergence` | Bounded pointwise convergence gives strong convergence | Standard | Dominated convergence for spectral measures |
| `UnboundedSpectral.BorelCalculusFourier` | Integrals of the unitary group as functions of the operator | Standard | Fubini's theorem on quadratic forms |
| `UnboundedSpectral.BorelCalculusMeasures` | Relation of the calculus to projections, resolvents and spectral measures | Standard | From the product rule |
| `UnboundedSpectral.SpectralMeasureExists` | Existence of spectral measures | Standard | From the calculus. Not used |
| `UnboundedSpectral.SpectralMeasureUnique` | Uniqueness of spectral measures | Standard | Uniqueness of the Stieltjes transform |
| `UnboundedSpectral.SpectralSupport` | Spectral measures vanish near real points of the resolvent set | Standard | Bound for the operator on a small spectral window |
| `UnboundedSpectral.StieltjesInversion` | Density from uniform boundary values of the Stieltjes transform | Standard | Poisson kernel |
| `UnboundedSpectral.StoneFormula` | Stone's formula for matrix elements | Standard | Stieltjes inversion and polarization |
| `UnboundedSpectral.PurelyACCriterion` | Absolute continuity can be tested on a set with dense span | Standard | The kernel of a spectral projection is closed |
| `UnboundedSpectral.PurelyACOfBoundedResolvent` | Bounded boundary values give absolute continuity | Standard | Covering of a null set by small intervals. Not used |
| `UnboundedSpectral.UnitaryGroup` | e^{-itA} is a strongly continuous unitary group with generator -iA | Standard | From the calculus |
| `UnboundedSpectral.MultiplicityEquivalence` | The two forms of infinite multiplicity agree (V2) | Standard | Measurable Cholesky factorization of the density matrix. Not used |
