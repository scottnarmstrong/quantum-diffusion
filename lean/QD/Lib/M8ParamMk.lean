module

public import QD.Defs.M8.Setup

/-!
# Library: the spectral parameters of the count as pairs

`z_j = √(s_fin) E + i η_j` ((13.2), §13.1) with its real and imaginary parts.
-/

public section

namespace QD.Lib.M8ParamMk

lemma param_eq_mk (E ℓ : ℝ) (j : ℕ) : M8.param E ℓ j = ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ := by
  apply Complex.ext <;> simp [M8.param]

end QD.Lib.M8ParamMk
