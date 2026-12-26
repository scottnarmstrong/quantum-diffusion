module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Library: the derivative along an affine line
-/

public section

namespace QD.Lib.LineDeriv

/-- `d/ds (Z + sH) = H`. -/
lemma hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z H : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Z + s • H) H t := by
  have h := ((hasDerivAt_id t).smul_const H).const_add Z
  rwa [one_smul] at h

end QD.Lib.LineDeriv
