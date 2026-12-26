module

public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The unimodularity of the phase `e^{-ias}`
-/

@[expose] public section

namespace QD.Lib.PhaseNorm

/-- `|e^{-ias}| = 1` for real `a`, `s`. -/
lemma norm_phase (a s : ℝ) : ‖Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ)))‖ = 1 := by
  have e : -(Complex.I * (a : ℂ) * (s : ℂ)) = ((-(a * s) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

end QD.Lib.PhaseNorm
