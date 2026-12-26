module

public import Mathlib.Analysis.Complex.Basic

/-!
# Library: the inverse of a non-real number

`‖w⁻¹‖ ≤ |Im w|⁻¹` for `w ∉ ℝ`; with `w = s - z` this bounds the Cauchy kernel of a resolvent. Used by the proof of
`LagEventClaim`.
-/

public section

namespace QD.Lib.CauchyKernel

/-- The inverse of a non-real number is bounded by the inverse of the size of its imaginary part. -/
lemma norm_inv_le_inv_abs_im {w : ℂ} (hw : w.im ≠ 0) : ‖w⁻¹‖ ≤ |w.im|⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.2 hw) (Complex.abs_im_le_norm w)

end QD.Lib.CauchyKernel
