module

public import Mathlib.Analysis.Complex.Basic

/-!
# Library: the bound `‖(s - E - iη)⁻¹‖ ≤ η⁻¹`

The function `s ↦ (s - (E + iη))⁻¹` of the resolvent `G(E + iη)` is bounded by `η⁻¹` on the real line for `η > 0`.
-/

@[expose] public section

namespace QD.Lib.ResolventFnBound

lemma norm_res_le (E : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ‖((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹‖ ≤ η⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hη ?_
  have k := Complex.abs_im_le_norm ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, zero_add, zero_sub, abs_neg, add_zero] at k
  rwa [abs_of_pos hη] at k

end QD.Lib.ResolventFnBound
