module

public import QD.Defs.M4.Tests
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import QD.Lib.PersistShared2

/-!
# Positivity of `U(ψ)` at an upper solution (Definition 8.5, used at §13.5)

The thresholds `h² U(ψ)` of the column tests are positive. If `g` is an upper solution, then
`Im G = G^* (Im z + τ diag(S Im g)) G` is positive definite, and so is each diagonal block of it. This turns the tests with
factor `3/4` into the strict clauses of the stopping rule.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `-Im` of the argument of the shifted resolvent is the diagonal `Im z + τ (S Im g)`. -/
lemma neg_matImPart_shiftedArg {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ)
    (t : ℝ) (z : ℂ) (g : Λ → ℂ) :
    -matImPart (shiftedArg H S t z g) =
      Matrix.diagonal fun p => (((z.im + (1 - t) * (S *ᵥ fun y => (g y).im) p.1 : ℝ)) : ℂ) := by
  ext p q
  have hpq : H p q = star (H q p) := by
    have := congrFun (congrFun hH.eq p) q
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have hS : (cplx S *ᵥ g) p.1 = ∑ y, (S p.1 y : ℂ) * g y := rfl
  have hSim : ((cplx S *ᵥ g) p.1).im = (S *ᵥ fun y => (g y).im) p.1 := by
    rw [hS, Complex.im_sum]
    simp [Matrix.mulVec, dotProduct]
  by_cases h : p = q
  · subst h
    simp only [matImPart, shiftedArg, orbDiag, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
    rw [Complex.ext_iff] at hpq
    apply Complex.ext
    · simp [hSim] at hpq ⊢
      linarith
    · simp [hSim] at hpq ⊢
  · simp only [matImPart, shiftedArg, orbDiag, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h),
      Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), smul_eq_mul, mul_zero, sub_zero]
    rw [hpq, sub_self, mul_zero, neg_zero]

/-- At an upper solution (`τ ≥ 0`, `S ≥ 0`), `Im G_t(z)` is positive definite. -/
theorem posDef_matImPart_shiftedResolvent {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht : t ≤ 1) {z : ℂ} {g : Λ → ℂ}
    (hg : IsUpperSolution H S t z g) : (matImPart (shiftedResolvent H S t z g)).PosDef := by
  have hA : IsUnit (shiftedArg H S t z g) := hg.2.1.1
  unfold shiftedResolvent
  rw [QD.Lib.PersistShared2.matImPart_inv hA, neg_matImPart_shiftedArg hH]
  refine Matrix.PosDef.conjTranspose_mul_mul_same (Matrix.posDef_diagonal_iff.2 fun p => ?_)
    (Matrix.mulVec_injective_iff_isUnit.2 (Matrix.isUnit_nonsing_inv_iff.2 hA))
  have hSg : 0 ≤ (S *ᵥ fun y => (g y).im) p.1 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hS _ _) (hg.2.2 y)
  have hz := hg.1
  have hτ : 0 ≤ 1 - t := by linarith
  exact Complex.zero_lt_real.2 (by positivity)

/-- At an upper solution, `U(ψ) = ⟨ψ, Im (G_t(z))_{x₀x₀} ψ⟩ > 0` for unit vectors `ψ`. -/
theorem testU_pos {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht : t ≤ 1) {z : ℂ} {g : Λ → ℂ}
    (hg : IsUpperSolution H S t z g) (x₀ : Λ) {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) :
    0 < M4.testU (shiftedResolvent H S t z g) x₀ ψ := by
  have hP := (posDef_matImPart_shiftedResolvent hH hS ht hg).submatrix
    (e := fun a : Fin M => (x₀, a)) (fun a b h => by simpa using h)
  have e : matImPart (block (shiftedResolvent H S t z g) x₀ x₀) =
      (matImPart (shiftedResolvent H S t z g)).submatrix (fun a : Fin M => (x₀, a)) (fun a => (x₀, a)) := by
    ext a b; rfl
  have hψ0 : ψ ≠ 0 := by
    rintro rfl
    simp [M3.IsUnitVec, M3.euclidNormSq] at hψ
  have hpos := hP.dotProduct_mulVec_pos hψ0
  unfold M4.testU
  rw [e]
  exact (Complex.pos_iff.1 hpos).1

end QD.M8PersistClaim
