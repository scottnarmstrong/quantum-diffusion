module

public import QD.Defs.M1.Walk
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Displacements, variances of families and dilations (§6)

Sources: §6.3 (multi-indices, `Z^{[k]}`, `Z^{(k)}`, the split coefficients of (6.13), `V_ι^{(j)}`),
§6.4 (`𝒱(B)`, (6.16)), §6.5 (the dilation `𝒟(Z)`).

A multi-index is `k : Fin 3 → ℕ` (`k ∈ ℕ₀³`); a denominator sequence is `γ : ℕ → ℝ`.
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `|k| = ∑ᵢ kᵢ` (§6.3). -/
def multiIndexAbs (k : Fin 3 → ℕ) : ℕ :=
  ∑ i, k i

/-- `k! = ∏ᵢ kᵢ!` (§6.3). -/
def multiIndexFact (k : Fin 3 → ℕ) : ℕ :=
  ∏ i, (k i).factorial

/-- `d^k = ∏ᵢ dᵢ^{kᵢ}` for a displacement `d = x - y` (§6.3). -/
def displacementMonomial (k : Fin 3 → ℕ) (d : Fin 3 → ℤ) : ℤ :=
  ∏ i, d i ^ k i

/-- A sequence of positive denominators `(γ_j)` with `γ₀ = 1` (§6.3). -/
def IsDenominatorSeq (γ : ℕ → ℝ) : Prop :=
  (∀ j, 0 < γ j) ∧ γ 0 = 1

/-- The displacement `Z^{[k]}_{xy} = (x - y)^k Z_{xy}` of a site matrix (§6.3). -/
def siteDisplace (k : Fin 3 → ℕ) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  fun x y => (displacementMonomial k (x.1 - y.1) : ℂ) * Z x y

/-- The displacement `Z^{[k]}` of an orbital matrix, acting on the site indices of its blocks (§6.3). -/
def orbDisplace (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  fun p q => (displacementMonomial k (p.1.1 - q.1.1) : ℂ) * Z p q

/-- The normalized displacement `Z^{(k)} = γ_{|k|}⁻¹ Z^{[k]}` of a site matrix (§6.3). -/
noncomputable def siteDisplaceNorm (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  ((γ (multiIndexAbs k))⁻¹ : ℂ) • siteDisplace k Z

/-- The normalized displacement `Z^{(k)} = γ_{|k|}⁻¹ Z^{[k]}` of an orbital matrix (§6.3); for a modified direction it is
`V_ι^{(j)} = γ_{|j|}⁻¹ (V'_ι)^{[j]}`. -/
noncomputable def orbDisplaceNorm (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ((γ (multiIndexAbs k))⁻¹ : ℂ) • orbDisplace k Z

/-- The coefficient `c(k₁, k₂, k₃) = k!/(k₁! k₂! k₃!) · γ_{|k₁|} γ_{|k₂|} γ_{|k₃|} / γ_{|k|}` of the product rule (6.13), with
`k = k₁ + k₂ + k₃` (§6.3). -/
noncomputable def splitCoeff (γ : ℕ → ℝ) (k₁ k₂ k₃ : Fin 3 → ℕ) : ℝ :=
  (multiIndexFact (k₁ + k₂ + k₃) : ℝ) / (multiIndexFact k₁ * multiIndexFact k₂ * multiIndexFact k₃) *
    (γ (multiIndexAbs k₁) * γ (multiIndexAbs k₂) * γ (multiIndexAbs k₃) / γ (multiIndexAbs (k₁ + k₂ + k₃)))

/-- A split `k₁ + k₂ + k₃ = k` is pure if one of the indices equals `k` (§6.3). -/
def IsPureSplit (k₁ k₂ k₃ : Fin 3 → ℕ) : Prop :=
  k₁ = k₁ + k₂ + k₃ ∨ k₂ = k₁ + k₂ + k₃ ∨ k₃ = k₁ + k₂ + k₃

/-- `𝒱(B) = max(‖∑_ι B_ι B_ι^*‖, ‖∑_ι B_ι^* B_ι‖)` for a finite family of rectangular matrices (§6.4). -/
noncomputable def familyVariance {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : ι → Matrix m n ℂ) : ℝ :=
  max (matOpNorm (∑ i, B i * (B i)ᴴ)) (matOpNorm (∑ i, (B i)ᴴ * B i))

/-- The dilation `𝒟(Z)`: the Hermitian matrix with zero diagonal blocks and off-diagonal blocks `Z, Z^*` (§6.5). -/
def dilation {m n : Type*} (Z : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks 0 Z Zᴴ 0

end QD
