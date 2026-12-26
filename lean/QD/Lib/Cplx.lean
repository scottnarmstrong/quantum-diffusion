module

public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Library: real matrices inside complex matrices

The algebra of `QD.cplx`, the quadratic form of a real matrix at a real vector, the passage from real to complex positive
semidefiniteness, and the symmetry of the bilinear form of a symmetric real matrix.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder

namespace QD.Lib.Cplx

variable {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ)

omit [DecidableEq n] in
lemma cplx_mul : cplx (A * B) = cplx A * cplx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype n] in
lemma cplx_one : cplx (1 : Matrix n n ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

omit [Fintype n] [DecidableEq n] in
lemma cplx_add : cplx (A + B) = cplx A + cplx B :=
  Matrix.map_add _ Complex.ofReal_add _ _

omit [Fintype n] [DecidableEq n] in
lemma cplx_sub : cplx (A - B) = cplx A - cplx B :=
  Matrix.map_sub _ Complex.ofReal_sub _ _

omit [Fintype n] [DecidableEq n] in
lemma cplx_smul (t : ℝ) : cplx (t • A) = (t : ℂ) • cplx A := by
  ext
  simp [cplx]

omit [Fintype n] [DecidableEq n] in
lemma cplx_transpose : cplx Aᵀ = (cplx A)ᵀ :=
  Matrix.transpose_map

/-- Mathlib's total inverse commutes with the embedding, singular matrices included. -/
lemma cplx_inv : (cplx A)⁻¹ = cplx A⁻¹ := by
  have hdet : (cplx A).det = (A.det : ℂ) := (Complex.ofRealHom.map_det A).symm
  have hadj : (cplx A).adjugate = cplx A.adjugate := (Complex.ofRealHom.map_adjugate A).symm
  rw [Matrix.inv_def, Matrix.inv_def, hdet, hadj, Ring.inverse_eq_inv', Ring.inverse_eq_inv', cplx_smul,
    Complex.ofReal_inv]

lemma isUnit_cplx {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit (cplx A) :=
  hA.map Complex.ofRealHom.mapMatrix

omit [DecidableEq n] in
lemma cplx_mulVec (f : n → ℝ) : cplx A *ᵥ (fun x => (f x : ℂ)) = fun x => ((A *ᵥ f) x : ℂ) := by
  funext x
  exact (RingHom.map_mulVec Complex.ofRealHom A f x).symm

omit [DecidableEq n] in
/-- The quadratic form of a real matrix at a real vector, computed in `ℂ`. -/
lemma cplx_form (f : n → ℝ) :
    (fun x => (f x : ℂ)) ⬝ᵥ (cplx A *ᵥ fun x => (f x : ℂ)) = ((f ⬝ᵥ (A *ᵥ f) : ℝ) : ℂ) := by
  rw [cplx_mulVec]
  exact (RingHom.map_dotProduct Complex.ofRealHom f (A *ᵥ f)).symm

/-- A real positive semidefinite matrix is positive semidefinite as a complex matrix. -/
lemma posSemidef_cplx {A : Matrix n n ℝ} (hA : A.PosSemidef) : (cplx A).PosSemidef := by
  set B := CFC.sqrt A with hB
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hBt : Bᵀ = B := by
    have h : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h
  have h : (cplx B)ᴴ = cplx B := by
    ext i j
    have := congrFun (congrFun hBt i) j
    simp only [Matrix.transpose_apply] at this
    simp [cplx, this]
  have := Matrix.posSemidef_conjTranspose_mul_self (cplx B)
  rwa [h, ← cplx_mul, hBB] at this

omit [DecidableEq n] in
/-- The bilinear form of a symmetric real matrix is symmetric. -/
lemma dot_symm {A : Matrix n n ℝ} (hA : Aᵀ = A) (u v : n → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

end QD.Lib.Cplx
