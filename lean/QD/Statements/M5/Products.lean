module

public import QD.Defs.M5.Linear
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Proposition 9.3 (Products of imaginary parts): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Products

/-- **Proposition 9.3**.

Setting (§9, §9.1): `H'` Hermitian on a finite index set `ι` (the orbitals), a scalar spectral parameter `z` with
`Im z > 0`, a set `𝓘 = Ω` of coordinates; `Y = QD.compressedResolvent H' z 𝓘`, `𝒦 = Y⁻¹`, `Γ = -Im 𝒦 = QD.compressionGamma H' z 𝓘`
((9.1)). The paper takes `𝓘` the orbitals of a set of sites; any finite `ι` and `𝓘` is more general (the users apply
it to compressions of resolvents of deleted matrices, §13, §19). The bound `|z| ≤ C_z` of the section is not used and is
not assumed.

Clause map (paper clause; Lean form; difference and reason):

* "If `Im Z ⪰ 0`, then `ς(Im Z) ≤ ς(Z)`": for every square complex matrix `Z` on a finite type with `(QD.matImPart Z).PosSemidef`,
  `QD.varsigma (QD.matImPart Z) ≤ QD.varsigma Z`.
* "For every `1 ≤ k ≤ k_Ω`, `∏_{j=1}^k λ_j(Im Y) ≤ ς(Y)² ∏_{j=1}^k λ_j(Γ)`" ((9.9)): `k_Ω = |𝓘|`; the products over
  `j ∈ [1, k]` of `QD.eigDesc` (decreasing eigenvalues, counting multiplicity; both matrices are Hermitian and `1 ≤ j ≤ |𝓘|`, so
  no junk value is read).

Satisfiable and not vacuous: `H' = 0`, `z = i`, any `𝓘` (examples: `Y = i⁻¹ Id`, `Γ = Id`).

Uses: Lemma 9.8, Lemma 9.10, Proposition 9.1 (proof of Lemma 9.8 the exterior power formula), Proposition 13.3 (§13),
Lemma 19.6 (§19); and `M5PositiveClaim` (§9.2). `Y` is invertible here (`M5ImaginaryClaim`), so `𝒦` is the inverse.

Words of the paper's proof: `‖⋀^k Z‖ = ∏_{j ≤ k} s_j(Z)`; exterior power of (9.8) and submultiplicativity; for the
first assertion an isometry `Υ` onto the spectral subspace of `Im Z` above one, `Φ = Υ^*(Im Z)Υ`, `|det(Υ^*ZΥ)| ≥ det Φ`. -/
def Stmt : Prop :=
  (∀ (n : Type) [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ), (matImPart Z).PosSemidef →
    varsigma (matImPart Z) ≤ varsigma Z) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ), H.IsHermitian → ∀ z : ℂ, 0 < z.im →
    ∀ (I : Finset ι) (k : ℕ), 1 ≤ k → k ≤ I.card →
      ∏ j ∈ Finset.Icc 1 k, eigDesc (matImPart (compressedResolvent H z I)) j ≤
        varsigma (compressedResolvent H z I) ^ 2 * ∏ j ∈ Finset.Icc 1 k, eigDesc (compressionGamma H z I) j

end QD.Products
