module

public import QD.Defs.M1.Shifted

/-!
# Library: the length `h = (τ + η)^{-1/2}` (§5.2)
-/

public section

namespace QD.Lib.HeightLength

/-- `h² = (τ + η)⁻¹`. -/
lemma heightLength_sq {τ η : ℝ} (h : 0 < τ + η) : heightLength τ η ^ 2 = (τ + η)⁻¹ := by
  rw [heightLength, ← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_neg_one]
  norm_num

end QD.Lib.HeightLength
