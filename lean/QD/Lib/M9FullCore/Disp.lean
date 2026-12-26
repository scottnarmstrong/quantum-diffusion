module

public import QD.Lib.M9FullCore.Tiled
public import QD.Lib.MomentKernel

/-!
# Lemma 14.20: displacement errors as weighted errors (Step 2)

The displacement estimates of the full cube at `z₀` come from those of the subcubes through the
weighted tiling `Full0.norm_wt_full_le`. The displacement error is `h^{-2}‖wt ω (X - K)‖` with the weight
`ω(v) = (v_i/h)^{200}`, truncated at `|v_i| ≤ R` (`dispW`) so that it is bounded by `(R/h)^{200}` on all of `ℤ³`; on a cube of side
`n` (any `R ≥ n`) the truncation does not change it (`displacementError_eq`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The displacement weight `(v_i/h)^{200}`, truncated at `|v_i| ≤ R`. -/
noncomputable def dispW (h : ℝ) (i : Fin 3) (R : ℤ) : (Fin 3 → ℤ) → ℂ := fun v =>
  if |v i| ≤ R then ((((v i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower) else 0

/-- The truncated weight is bounded by `(R/h)^{200}`. -/
lemma norm_dispW_le {h : ℝ} (hh : 0 < h) (i : Fin 3) (R : ℤ) (v : Fin 3 → ℤ) :
    ‖dispW h i R v‖ ≤ ((R : ℝ) / h) ^ Numbers.displacementPower := by
  unfold dispW
  split_ifs with hv
  · rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.norm_intCast]
    have hR : (|v i| : ℝ) ≤ R := by exact_mod_cast hv
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hh.le) (div_le_div_of_nonneg_right hR hh.le) _
  · rw [norm_zero, show Numbers.displacementPower = 2 * 100 from rfl, pow_mul]
    positivity

/-- **The displacement error as a weighted error**, when all coordinate differences in `Λ` are at most `R`. -/
lemma displacementError_eq {τ η : ℝ} (i : Fin 3) {R : ℤ} (hR : ∀ x y : Λ, |x.1 i - y.1 i| ≤ R) (X K : Matrix Λ Λ ℂ) :
    displacementError τ η i X K = heightLength τ η ^ (-2 : ℝ) * ‖wt (dispW (heightLength τ η) i R) (X - K)‖ := by
  unfold displacementError
  congr 1
  rw [QD.Lib.Moment.matOpNorm_eq_norm]
  congr 1
  ext x y
  rw [wt_apply, Matrix.of_apply, dispW]
  split_ifs with hxy
  · simp only [Pi.sub_apply, Int.cast_sub]
  · exact absurd (by simpa using hR x y) hxy

end QD.Lib.M9FullCore
