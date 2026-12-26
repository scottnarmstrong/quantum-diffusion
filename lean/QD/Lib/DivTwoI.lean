module

public import UnboundedSpectral.Proofs.StoneFormula.Polarization

/-!
# The real part of `w / (2i)`

Re-export of `UnboundedSpectral.StoneFormula.re_div_two_I` (`UnboundedSpectral.StoneFormula`), for proofs of the statements,
which may not import `UnboundedSpectral.Proofs.*`: `Re(w / (2i)) = Im w / 2`.
-/

@[expose] public section

namespace QD.Lib.DivTwoI

/-- `Re(w / (2i)) = Im w / 2`. -/
theorem re_div_two_I (w : ℂ) : (w / (2 * Complex.I)).re = w.im / 2 :=
  UnboundedSpectral.StoneFormula.re_div_two_I w

end QD.Lib.DivTwoI
