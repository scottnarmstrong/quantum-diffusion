module

public import QD.Lib.FourthTools
public import QD.Lib.Resolvent
public import QD.Defs.M4.Bounds

/-!
# Lemma 8.19: the terms `Ψ` and their weights

Source: proof of Lemma 8.18, §8.5.
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `Ψ(k₁, k₂, k₃)` written with the normalized squared block norms. -/
lemma psiTerm_eq (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ)
    (γ : ℕ → ℝ) (k₁ k₂ k₃ : Fin 3 → ℕ) :
    M4.psiTerm S g₀ G x₀ ψ γ k₁ k₂ k₃ = ∑ x, ∑ y, ∑ y', M4.weightField S g₀ x * blockSq G x y * S y y' *
      M3.columnWeight G x₀ ψ y' *
      ((displacementMonomial k₁ (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k₁) ^ 2) *
      ((displacementMonomial k₂ (y.1 - y'.1) : ℝ) ^ 2 / γ (multiIndexAbs k₂) ^ 2) *
      ((displacementMonomial k₃ (y'.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k₃) ^ 2) := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [twoRes_conjTranspose, Complex.ofReal_re]
  rfl

/-- `Ψ(k₁, 0, k₃)`, the middle factor being `1`. -/
lemma psiTerm_zero_eq (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ)
    {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) (k₁ k₃ : Fin 3 → ℕ) :
    M4.psiTerm S g₀ G x₀ ψ γ k₁ 0 k₃ = ∑ x, ∑ y, ∑ y', M4.weightField S g₀ x * blockSq G x y * S y y' *
      M3.columnWeight G x₀ ψ y' *
      ((displacementMonomial k₁ (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k₁) ^ 2) *
      ((displacementMonomial k₃ (y'.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k₃) ^ 2) := by
  rw [psiTerm_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  have e : (displacementMonomial (0 : Fin 3 → ℕ) (y.1 - y'.1) : ℝ) ^ 2 / γ (multiIndexAbs (0 : Fin 3 → ℕ)) ^ 2 = 1 := by
    simp [displacementMonomial, multiIndexAbs, hγ0]
  rw [e, mul_one]

end QD.Column
