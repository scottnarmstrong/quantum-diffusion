module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The symbol `s ↦ e^{-its}` of the unitary group
-/

@[expose] public section

namespace QD.Lib.ESym

/-- The symbol of `e^{-itH}`. -/
noncomputable def esym (t s : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (t : ℂ) * (s : ℂ)))

lemma continuous_esym (t : ℝ) : Continuous (esym t) := by
  unfold esym
  fun_prop

lemma esym_comm (t s : ℝ) : esym t s = esym s t := by
  rw [esym, esym]
  congr 1
  ring

/-- The group law `e^{-its} e^{-it's} = e^{-i(t+t')s}`. -/
lemma esym_add (t t' s : ℝ) : esym t s * esym t' s = esym (t + t') s := by
  rw [esym, esym, esym, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end QD.Lib.ESym
