module

public import QD.Defs.M1.Matrices
public import QD.Defs.M2.Displacement
public import QD.Defs.M3.Columns
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Displacements: column weights of displaced resolvents and pure displacement monomials

Sources: §6.3 (displacements) and the proof of Lemma 8.13 (displaced columns).
-/

public section

open scoped Matrix

namespace QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squared Euclidean norm of §7 is the square of the norm of `EuclideanSpace`. -/
lemma euclidNormSq_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    M3.euclidNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- The column weights of a displaced matrix are the column weights times `|(x - x₀)^k|² / γ_{|k|}²`. -/
lemma columnWeight_displace (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ x : Λ)
    (ψ : Fin M → ℂ) :
    M3.columnWeight (orbDisplaceNorm γ k G) x₀ ψ x =
      (displacementMonomial k (x.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2 * M3.columnWeight G x₀ ψ x := by
  have hb : block (orbDisplaceNorm γ k G) x x₀ =
      (((γ (multiIndexAbs k))⁻¹ * (displacementMonomial k (x.1 - x₀.1) : ℝ) : ℝ) : ℂ) • block G x x₀ := by
    ext a b
    simp only [block, orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [M3.columnWeight, M3.columnWeight, hb, Matrix.smul_mulVec, euclidNormSq_eq, euclidNormSq_eq,
    WithLp.toLp_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    div_eq_inv_mul]

/-- The displacement monomial of the pure multi-index `q eᵢ` is `dᵢ^q`. -/
lemma displacementMonomial_single (i : Fin 3) (q : ℕ) (d : Fin 3 → ℤ) :
    displacementMonomial (Pi.single i q) d = d i ^ q := by
  rw [displacementMonomial, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, pow_zero]
  · simp

end QD.Lib
