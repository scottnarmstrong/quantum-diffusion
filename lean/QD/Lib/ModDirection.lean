module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Library: the coefficients of the differentials at the adjoint resolvent

The trace coefficients and the modified directions at `G^*` are the adjoints of those at `G` (Lemma 6.1).
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A real matrix read as a complex one is fixed by entrywise conjugation. -/
lemma map_star_cplx {m n : Type*} (A : Matrix m n ℝ) : (cplx A).map star = cplx A := by
  ext i j
  simp [cplx]

/-- Entrywise conjugation is multiplicative. -/
lemma map_star_mul {m n k : Type*} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

/-- Entrywise conjugation commutes with the matrix inverse. -/
lemma map_star_inv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : (A.map star)⁻¹ = A⁻¹.map star := by
  have h : ∀ B : Matrix n n ℂ, B.map star = Bᴴᵀ := fun B => by ext; simp
  rw [h, h, ← Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_nonsing_inv]

/-- Conjugation of a matrix-vector product. -/
lemma mulVec_star_map {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    A.map star *ᵥ star v = star (A *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, star_sum, star_mul']

/-- A real matrix commutes with conjugation of vectors. -/
lemma cplx_mulVec_star {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (v : n → ℂ) :
    cplx A *ᵥ star v = star (cplx A *ᵥ v) := by
  rw [← mulVec_star_map, map_star_cplx]

/-- `𝒳` of the adjoints is the entrywise conjugate of `𝒳` in the reverse order. -/
lemma twoRes_conjTranspose (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes Aᴴ Bᴴ = (twoRes B A).map star := by
  ext x y
  change (M : ℂ)⁻¹ * ∑ a, ∑ b, Aᴴ (x, a) (y, b) * Bᴴ (y, b) (x, a) =
    star ((M : ℂ)⁻¹ * ∑ a, ∑ b, B (x, a) (y, b) * A (y, b) (x, a))
  simp only [Matrix.conjTranspose_apply, star_mul', star_sum, star_inv₀, star_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Site traces of the adjoint. -/
lemma siteTraces_conjTranspose (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : siteTraces Aᴴ = star (siteTraces A) := by
  funext x
  change (M : ℂ)⁻¹ * ∑ a, Aᴴ (x, a) (x, a) = star ((M : ℂ)⁻¹ * ∑ a, A (x, a) (x, a))
  simp only [Matrix.conjTranspose_apply, star_mul', star_sum, star_inv₀, star_natCast]

/-- The adjoint of an orbital diagonal. -/
lemma orbDiag_star (f : Λ → ℂ) : (orbDiag (star f) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = (orbDiag f)ᴴ := by
  rw [orbDiag, orbDiag, Matrix.diagonal_conjTranspose]
  rfl

/-- Entrywise conjugation of `1 - c X S`. -/
lemma one_sub_map_star (c : ℝ) (X : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℝ) :
    (1 - (c : ℂ) • (X * cplx S)).map star = 1 - (c : ℂ) • (X.map star * cplx S) := by
  have h : X.map star * cplx S = (X * cplx S).map star := by rw [map_star_mul, map_star_cplx]
  have e : (1 - (c : ℂ) • (X * cplx S)).map star = 1 - (c : ℂ) • (X * cplx S).map star := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  rw [e, h]

variable (S : Matrix Λ Λ ℝ) (s : ℝ) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)

/-- `𝓘` at the adjoint resolvent is the conjugate of `𝓘`. -/
lemma traceSolve_conjTranspose : traceSolve S s Gᴴ = (traceSolve S s G).map star := by
  rw [traceSolve, traceSolve, twoRes_conjTranspose, ← one_sub_map_star, map_star_inv]

/-- `G^* V G^* = (G V G)^*` for Hermitian `V`. -/
lemma sandwich_conjTranspose (hV : Vᴴ = V) : Gᴴ * V * Gᴴ = (G * V * G)ᴴ := by
  simp only [Matrix.conjTranspose_mul, hV, Matrix.mul_assoc]

/-- The trace coefficient at the adjoint resolvent is the conjugate one. -/
lemma traceCoeff_conjTranspose (hV : Vᴴ = V) : traceCoeff S s Gᴴ V = star (traceCoeff S s G V) := by
  rw [traceCoeff, traceCoeff, traceSolve_conjTranspose, sandwich_conjTranspose _ _ hV, siteTraces_conjTranspose,
    mulVec_star_map, star_neg]

/-- The adjoint of `V - c diag(S f)` for Hermitian `V` and real `c`. -/
lemma sub_smul_orbDiag_conjTranspose (c : ℝ) (f : Λ → ℂ) (hV : Vᴴ = V) :
    V - (c : ℂ) • orbDiag (cplx S *ᵥ star f) = (V - (c : ℂ) • orbDiag (cplx S *ᵥ f))ᴴ := by
  rw [cplx_mulVec_star, orbDiag_star, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hV, Complex.star_def,
    Complex.conj_ofReal]

/-- The modified direction at the adjoint resolvent is the adjoint modified direction. -/
lemma modDirection_conjTranspose (hV : Vᴴ = V) : modDirection S s Gᴴ V = (modDirection S s G V)ᴴ := by
  rw [modDirection, modDirection, traceCoeff_conjTranspose S s G V hV, sub_smul_orbDiag_conjTranspose S V _ _ hV]

end QD.Lib
