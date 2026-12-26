module

public import QD.Lib.PhaseNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The phase `e^{-ias}` is Lipschitz in `a`
-/

@[expose] public section

namespace QD.Lib.PhaseLipschitz

/-- `|e^{-ias} - e^{-ibs}| ≤ |a - b| |s|` for real `a`, `b`, `s`. -/
lemma norm_phase_sub_le (a b s : ℝ) :
    ‖Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ))) - Complex.exp (-(Complex.I * (b : ℂ) * (s : ℂ)))‖ ≤
      |a - b| * |s| := by
  have e : Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ))) - Complex.exp (-(Complex.I * (b : ℂ) * (s : ℂ))) =
      Complex.exp (-(Complex.I * (b : ℂ) * (s : ℂ))) *
        (Complex.exp (Complex.I * ((-((a - b) * s) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, QD.Lib.PhaseNorm.norm_phase, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [norm_neg, Real.norm_eq_abs, abs_mul]

end QD.Lib.PhaseLipschitz
