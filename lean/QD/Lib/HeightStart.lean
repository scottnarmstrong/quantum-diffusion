module

public import QD.Defs.M1.Shifted
public import QD.Defs.Setting.Lengths

/-!
# Library: `h(s_J) ≤ J`
-/

public section

namespace QD.Lib

/-- `h(s_J) ≤ J` at every height `η ≥ 0`. -/
lemma heightLength_start_le {J η : ℝ} (hJ0 : 0 < J) (hη : 0 ≤ η) : heightLength (1 - timeOf J) η ≤ J := by
  have h1 : J ^ (-2 : ℝ) ≤ 1 - timeOf J + η := by
    rw [timeOf]
    linarith
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) h1 (by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul hJ0.le]
  norm_num

end QD.Lib
