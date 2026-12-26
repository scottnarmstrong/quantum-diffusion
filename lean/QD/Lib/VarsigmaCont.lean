module

public import QD.Defs.M5.Linear
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Continuity of `ς`

`ς(Z) = ∏_j max(1, s_j(Z))` (§9.1) is a continuous function of `Z`. Used by Proposition 9.1 and
Lemma 9.10.
-/

@[expose] public section

namespace QD.Lib.VarsigmaCont

section Eigenvalues

open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
lemma one_le_vs (Z : Matrix m n ℂ) : 1 ≤ varsigma Z := by
  unfold varsigma
  exact Finset.one_le_prod₀ fun _ _ => le_max_left _ _

omit [DecidableEq m] in
lemma vs_nonneg (Z : Matrix m n ℂ) : 0 ≤ varsigma Z := zero_le_one.trans (one_le_vs Z)

/-- The eigenvalues of `ZᴴZ`. -/
noncomputable def sq (Z : Matrix m n ℂ) : n → ℝ := (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues

omit [DecidableEq m] in
lemma sq_nonneg' (Z : Matrix m n ℂ) (i : n) : 0 ≤ sq Z i :=
  (Matrix.posSemidef_conjTranspose_mul_self Z).eigenvalues_nonneg i

omit [DecidableEq m] in
lemma vs_sq (Z : Matrix m n ℂ) : varsigma Z ^ 2 = ∏ i, max 1 (sq Z i) := by
  rw [varsigma, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  change max 1 √(sq Z i) ^ 2 = max 1 (sq Z i)
  have h := sq_nonneg' Z i
  rcases le_total (sq Z i) 1 with h1 | h1
  · rw [max_eq_left h1, max_eq_left (Real.sqrt_le_one.2 h1), one_pow]
  · rw [max_eq_right h1, max_eq_right (Real.one_le_sqrt.2 h1), Real.sq_sqrt h]

end Eigenvalues

section Continuity

open scoped Matrix ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

lemma cfc_max_one {B : Matrix n n ℂ} (hB : IsSelfAdjoint B) :
    cfc (fun x : ℝ => max 1 x) B = (2⁻¹ : ℝ) • (B + 1 + CFC.abs (B - 1)) := by
  have hf : (fun x : ℝ => max 1 x) = fun x => (2⁻¹ : ℝ) • (x + 1 + ‖x - 1‖) := by
    funext x
    rw [smul_eq_mul, Real.norm_eq_abs, max_def]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  have h1 : cfc (fun x : ℝ => ‖x - 1‖) B = CFC.abs (B - 1) := by
    rw [CFC.abs_eq_cfc_norm (B - 1) (hB.sub (.one _)),
      cfc_comp' (fun x : ℝ => ‖x‖) (fun x : ℝ => x - 1) B, cfc_sub (fun x : ℝ => x) (fun _ : ℝ => 1) B,
      cfc_id' ℝ B, cfc_const_one ℝ B]
  rw [hf, cfc_smul (2⁻¹ : ℝ) (fun x : ℝ => x + 1 + ‖x - 1‖) B,
    cfc_add B (fun x : ℝ => x + 1) (fun x : ℝ => ‖x - 1‖), cfc_add B (fun x : ℝ => x) (fun _ : ℝ => 1), cfc_id' ℝ B,
    cfc_const_one ℝ B, h1]

lemma vs_sq_eq_det (Z : Matrix m n ℂ) :
    varsigma Z ^ 2 = (((2⁻¹ : ℝ) • (Zᴴ * Z + 1 + CFC.abs (Zᴴ * Z - 1))).det).re := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self Z
  rw [← cfc_max_one (B := Zᴴ * Z) hH, hH.cfc_eq, vs_sq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.det_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.det_diagonal]
  simp only [Function.comp_apply, Complex.coe_algebraMap]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rfl

lemma continuous_vs : Continuous fun Z : Matrix m n ℂ => varsigma Z := by
  have hB : Continuous fun Z : Matrix m n ℂ => Zᴴ * Z :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_id
  have h1 : Continuous fun Z : Matrix m n ℂ => (2⁻¹ : ℝ) • (Zᴴ * Z + 1 + CFC.abs (Zᴴ * Z - 1)) :=
    Continuous.const_smul (c := (2⁻¹ : ℝ))
      (Continuous.add (hB.add (continuous_const (y := (1 : Matrix n n ℂ))))
        (Continuous.comp (CFC.continuous_abs (A := Matrix n n ℂ))
          (hB.sub (continuous_const (y := (1 : Matrix n n ℂ))))))
  have h2 := (Complex.continuous_re.comp h1.matrix_det).sqrt
  refine h2.congr fun Z => ?_
  rw [Function.comp_apply, ← vs_sq_eq_det, Real.sqrt_sq (vs_nonneg _)]

end Continuity

end QD.Lib.VarsigmaCont
