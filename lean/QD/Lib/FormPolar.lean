module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import UnboundedSpectral.Proofs.BorelCalculusMeasures.Resolvent

/-!
# Library: complex polarization through quadratic forms

`inner_eq_polar` moved from `QD.Freeze` (`Freeze/Calculus.lean`), also used by `QD.Narrow`. The bound on `(s - z)⁻¹`
(`UnboundedSpectral.BorelCalculusMeasures.norm_inv_sub_le`, `bounded_inv_sub`) is re-exported by importing the module
`UnboundedSpectral.Proofs.BorelCalculusMeasures.Resolvent`.
-/

@[expose] public section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace QD.Lib.FormPolar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Complex polarization, with the operator on the right. -/
lemma inner_eq_polar (T : E →L[ℂ] E) (x y : E) :
    ⟪x, T y⟫_ℂ = (⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ - I * ⟪x + I • y, T (x + I • y)⟫_ℂ +
      I * ⟪x - I • y, T (x - I • y)⟫_ℂ) / 4 := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

end QD.Lib.FormPolar
