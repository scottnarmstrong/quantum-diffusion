module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Library: the eigenvalues of `Zᴴ Z` are the squared singular values of `Z`

Mathlib's ordered eigenvalues `eigenvalues₀` of `Zᴴ Z` and the singular values of `toEuclideanLin Z` are both in decreasing order.
-/

public section

open scoped Matrix
open Module

namespace QD.Lib.SingularEig

variable {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]

/-- Equal symmetric operators have equal ordered eigenvalues. -/
lemma isSymmetric_eigenvalues_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S S' : E →ₗ[ℂ] E} (h : S = S') (hS : S.IsSymmetric) (hS' : S'.IsSymmetric) {n : ℕ} (hn : finrank ℂ E = n) :
    hS.eigenvalues hn = hS'.eigenvalues hn := by
  subst h
  rfl

/-- Mathlib's ordered eigenvalues of `Zᴴ Z` are the squared singular values of `Z`. -/
lemma eigenvalues₀_eq_sq (Z : Matrix l m ℂ) (j : Fin (Fintype.card m)) :
    (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues₀ j = (Matrix.toEuclideanLin Z).singularValues j ^ 2 := by
  rw [LinearMap.sq_singularValues_fin _ finrank_euclideanSpace]
  have hop : Matrix.toEuclideanLin (Zᴴ * Z) =
      LinearMap.adjoint (Matrix.toEuclideanLin Z) ∘ₗ Matrix.toEuclideanLin Z := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2), ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  unfold Matrix.IsHermitian.eigenvalues₀
  rw [isSymmetric_eigenvalues_congr hop _ (LinearMap.isSymmetric_adjoint_comp_self _)]

end QD.Lib.SingularEig
