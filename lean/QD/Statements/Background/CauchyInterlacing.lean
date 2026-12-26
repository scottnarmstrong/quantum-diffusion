module

public import QD.Defs.M5.Linear

/-!
# Cauchy interlacing for compressions of Hermitian matrices (Poincaré separation theorem)
-/

@[expose] public section

open scoped Matrix

namespace QD.CauchyInterlacing

/-- **Interlacing: for a Hermitian `A` on `ι` and a compression to `k` orthonormal directions (in particular a principal
submatrix on `k` coordinates), `λ_{j + (|ι| - k)}(A) ≤ λ_j(compression) ≤ λ_j(A)` for `1 ≤ j ≤ k`.**

Source: Cauchy's interlacing theorem and its isometric form, Poincaré's separation theorem; R. A. Horn and C. R. Johnson,
*Matrix Analysis* (2nd ed., CUP 2013), §4.3 (interlacing for principal submatrices, and Poincaré's separation theorem:
`λ_{j+n-k}(A) ≤ λ_j(U^*AU) ≤ λ_j(A)` for `U ∈ ℂ^{n×k}` with `U^*U = I_k`, eigenvalues in decreasing order); R. Bhatia,
*Matrix Analysis* (Springer GTM 169, 1997), §III.1 (consequences of the minimax principle).

The paper's sentences: (§9.1) "By interlacing it suffices to have the count on a single compression";
(proof of Lemma 9.10) "By interlacing at least `k - 2.25M ≥ 0.2M` eigenvalues on `𝓘` would be below `e^{-100b}`"; (§9.7) "By
interlacing,
taking a principal submatrix of `Im 𝒴` reduces the count above a given threshold by at most the number of deleted orbitals";
(proof of Proposition 9.2) "project orthogonally to its span. This loses at most one covariance direction by interlacing";
(proof of Proposition 13.3)
"By interlacing the product of those above one is at most `ς(Im Y₀)`"; (proof of Lemma 19.6) "By interlacing and Proposition
9.3, the eigenvalues above one in this compression have product at most `J^{ν_* M}`".

Clause map (source clause; Lean form; difference and reason):
* "`λ_j` in decreasing order, counting multiplicity" (§9.1): `QD.eigDesc A j` (meaningful for Hermitian `A` and
  `1 ≤ j ≤ card`, which the statement asserts: `A.IsHermitian`, `1 ≤ j ≤ card κ`, and `j + (card ι - card κ) ≤ card ι`
  follows). The compressions are Hermitian.
* "compression to orthonormal directions": `U : Matrix ι κ ℂ` with `Uᴴ U = 1` (orthonormal columns, so `card κ ≤ card ι`), and
  the compression `Uᴴ A U`; both inequalities. Covers the projections of the proof of Proposition 9.2 (`κ` of codimension one).
* "principal submatrix" (§9.7, the compression to the orbitals `𝓘`): `QD.compress A I` (`A_{𝓘𝓘}`); stated
  separately (it is the case `U` = the coordinate inclusion of `I`) because that is how the paper's compressions are written.
* "reduces the count above a threshold by at most the number of deleted orbitals", "the product of those above one is at most
  `ς`": consequences of the two inequalities (left and right) and not stated.

Uses: §9.1, proof of Lemma 9.10, proof of Proposition 13.3, proof of Lemma 19.6.

Satisfiable hypotheses: `U = 1` (`κ = ι`), any Hermitian `A` (e.g. `0`). Not vacuous: `eigDesc` is read only at Hermitian
matrices and indices in range, where it is the `j`-th largest eigenvalue. -/
def Stmt : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ), A.IsHermitian →
    (∀ U : Matrix ι κ ℂ, Uᴴ * U = 1 → ∀ j : ℕ, 1 ≤ j → j ≤ Fintype.card κ →
      eigDesc A (j + (Fintype.card ι - Fintype.card κ)) ≤ eigDesc (Uᴴ * A * U) j ∧
        eigDesc (Uᴴ * A * U) j ≤ eigDesc A j) ∧
    ∀ I : Finset ι, ∀ j : ℕ, 1 ≤ j → j ≤ I.card →
      eigDesc A (j + (Fintype.card ι - I.card)) ≤ eigDesc (compress A I) j ∧ eigDesc (compress A I) j ≤ eigDesc A j

/-- The hypotheses are satisfiable: `0` is Hermitian and the identity has orthonormal columns. -/
example : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 := by
  simp

end QD.CauchyInterlacing
