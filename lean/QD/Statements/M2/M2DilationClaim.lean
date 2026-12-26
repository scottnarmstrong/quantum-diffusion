module

public import QD.Defs.M2.Displacement

/-!
# Claim `M2DilationClaim` (the Hermitian dilation): the exact statement

`‖·‖` on rectangular matrices is the operator norm on Euclidean spaces (Mathlib's scoped instance
`Matrix.Norms.L2Operator`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M2DilationClaim

/-- **Claim `M2DilationClaim`**, §6.5.

Clause map (paper clause; Lean form; difference and reason):

* "For a rectangular matrix `Z` let `𝒟(Z)` be the Hermitian matrix with zero diagonal blocks and off-diagonal blocks `Z, Z^*`":
  `QD.dilation Z` (`Matrix.fromBlocks 0 Z Zᴴ 0`); that it is Hermitian is the first clause.
* "Its largest eigenvalue is `‖Z‖`": for the Hermitian matrix `𝒟(Z)`, `⨆ᵢ λᵢ(𝒟(Z)) = ‖Z‖` (eigenvalues from
  `Matrix.IsHermitian.eigenvalues`; stated for every proof of Hermiticity, which is unique; the real `⨆` over the finite index
  `m ⊕ n` is the maximum, and both sides are `0` when `m ⊕ n` is empty).
* "and `‖∑_ι 𝒟(B_ι)²‖ = 𝒱(B)` by ((6.16))": `QD.matOpNorm (∑ᵢ 𝒟(Bᵢ) 𝒟(Bᵢ)) = QD.familyVariance B`.

Satisfiable and not vacuous: identities for every matrix and every finite family.

Uses: Lemma 6.6 (proof, `Y` the dilation of the stochastic integral; `∑ 𝒟(B_ι)² ⪯ b`), Lemma 6.7
(proof, `F_q(Z) = ½ Tr 𝒟(Z)^{2q}`).

Words of the paper's justification: none beyond the statement (`𝒟(Z)² = diag(ZZ^*, Z^*Z)`). -/
def Stmt : Prop :=
  ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n],
    (∀ Z : Matrix m n ℂ, (dilation Z).IsHermitian ∧
      ∀ h : (dilation Z).IsHermitian, (⨆ i, h.eigenvalues i) = ‖Z‖) ∧
    ∀ (ι : Type) [Fintype ι] (B : ι → Matrix m n ℂ),
      matOpNorm (∑ i, dilation (B i) * dilation (B i)) = familyVariance B

end QD.M2DilationClaim
