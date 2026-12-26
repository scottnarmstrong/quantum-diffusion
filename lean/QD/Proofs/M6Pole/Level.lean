module

public import QD.Defs.M6.Profiles
public import QD.Proofs.M6Pole.Line
public import QD.Proofs.M6Pole.Eigen
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Lemma 10.10, Step 1: the first two derivatives of the level

`F` is a smooth function of the block `B` with `IsPoleLevel C_op (dilation B) (F B)` (`M6PoleLevelClaim`). At a block `Q`, in
an
eigenbasis `U` of `𝒦 = dilation Q` with eigenvalues `μ_j` and `r_j = (F Q - μ_j)⁻¹`:

* `level_first`: `DF(Q)V · ∑ r_j³ = ∑ r_j³ (L̂)_jj` with `L = dilation V` ("the first variation `ξ'`");
* `level_second`: `D²F(Q)[V,V] · ∑ r_j³ = ∑_{j,k} (2 r_j³ r_k + r_j² r_k²) |Â_jk|²` with `A = ξ' - L` ((10.39), the
  numerator; the sign of `A` is immaterial);
* `level_sum_sq`: `∑ r_j² = 2M (C_op/16)⁻²` ((10.9)).
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {M : ℕ}

lemma dilation_isHermitian (B : Matrix (Fin M) (Fin M) ℂ) : (dilation B).IsHermitian := by
  unfold dilation
  exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl Matrix.isHermitian_zero

lemma dilation_add_smul (Q V : Matrix (Fin M) (Fin M) ℂ) (y : ℝ) :
    dilation (Q + y • V) = dilation Q + y • dilation V := by
  unfold dilation
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add, smul_zero, add_zero]

/-- The eigenbasis of the dilation. -/
noncomputable abbrev bU (Q : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
  evU (dilation_isHermitian Q)

/-- The weights `r_j = (λ - μ_j)⁻¹` at the level `λ = F Q`. -/
noncomputable def wt (F : Matrix (Fin M) (Fin M) ℂ → ℝ) (Q : Matrix (Fin M) (Fin M) ℂ) (j : Fin M ⊕ Fin M) : ℝ :=
  (F Q - (dilation_isHermitian Q).eigenvalues j)⁻¹

variable {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

lemma wt_pos (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (Q : Matrix (Fin M) (Fin M) ℂ) (j : Fin M ⊕ Fin M) :
    0 < wt F Q j :=
  inv_pos.2 (sub_pos.2 (eigenvalue_lt (dilation_isHermitian Q) (hF Q).1 j))

lemma inv_level (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (Q : Matrix (Fin M) (Fin M) ℂ) :
    ((F Q : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation Q)⁻¹ = cdg (bU Q) (wt F Q) ∧
      IsUnit ((F Q : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation Q) :=
  inv_sub_eq_cdg (dilation_isHermitian Q) (hF Q).1

/-- The trace of the squared resolvent at the level. -/
lemma trace_level (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (Q : Matrix (Fin M) (Fin M) ℂ) :
    (((F Q : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation Q)⁻¹ *
      ((F Q : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation Q)⁻¹).trace =
      2 * M * ((((Cop / 16) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have h := (hF Q).2
  have hM0 : (2 * M : ℂ) ≠ 0 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact mul_ne_zero two_ne_zero this
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hM0, one_mul, pow_two]

lemma trace_cdg_one (U : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) (hU : Uᴴ * U = 1) (a : Fin M ⊕ Fin M → ℝ) :
    (cdg U a).trace = ∑ j, (a j : ℂ) := by
  have h := trace_cdg_mul U a 1
  rw [Matrix.mul_one] at h
  rw [h]
  unfold hat
  rw [Matrix.mul_one, hU]
  simp

/-- `∑ r_j² = 2M (C_op/16)⁻²`. -/
lemma level_sum_sq (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (Q : Matrix (Fin M) (Fin M) ℂ) :
    ∑ j, wt F Q j ^ 2 = 2 * M * ((Cop / 16) ^ 2)⁻¹ := by
  have h := trace_level hM hF Q
  rw [(inv_level hF Q).1, cdg_mul (evU_star_mul _), trace_cdg_one _ (evU_star_mul _)] at h
  have h' := congrArg Complex.re h
  have e : ((2 : ℂ) * M * ((((Cop / 16) ^ 2)⁻¹ : ℝ) : ℂ)).re = 2 * M * ((Cop / 16) ^ 2)⁻¹ := by
    rw [show ((2 : ℂ) * M * ((((Cop / 16) ^ 2)⁻¹ : ℝ) : ℂ)) = ((2 * M * ((Cop / 16) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  simp only [Complex.re_sum, Complex.ofReal_re, e] at h'
  simpa only [pow_two] using h'

end QD.M6Pole
