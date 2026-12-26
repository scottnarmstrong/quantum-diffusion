module

public import QD.Lib.MomentKernel

/-!
# Library: `msc` is Lipschitz on the bulk of the closed upper half-plane

The "bounded derivative of `msc` in the bulk" (proof of Lemma 14.3) in integrated form, from the equation
`m² + zm + 1 = 0` at the two parameters: `(m - n)(m + n + z) = -(z - w) n` and `Im (m + n + z)` is bounded below.
-/

public section

namespace QD.Lib.MscLipschitz

/-- The semicircle values `QD.Lib.Moment.mval` at two bulk parameters of the closed upper half-plane differ by at most a
constant times the distance of the parameters. -/
lemma norm_mval_sub_le {A E η E' η' : ℝ} (hE : |E| ≤ A) (hE' : |E'| ≤ A) (hA : A < 2) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hη' : 0 ≤ η') (hη1' : η' ≤ 1) :
    ‖QD.Lib.Moment.mval E η - QD.Lib.Moment.mval E' η'‖ ≤
      ‖(⟨E, η⟩ : ℂ) - ⟨E', η'⟩‖ / (2 * √((4 - A ^ 2) / 64)) := by
  obtain ⟨hm, hmpos, -, -, hmsq⟩ := QD.Lib.Moment.mval_facts hE hA hη hη1
  obtain ⟨hn, hnpos, hn1, -, hnsq⟩ := QD.Lib.Moment.mval_facts hE' hA hη' hη1'
  set m := QD.Lib.Moment.mval E η
  set n := QD.Lib.Moment.mval E' η'
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have hD : 0 < (4 - A ^ 2) / 64 := by
    have : A ^ 2 < 4 := by nlinarith
    linarith
  have hfl : 0 < √((4 - A ^ 2) / 64) := Real.sqrt_pos.2 hD
  have hmfl : √((4 - A ^ 2) / 64) ≤ m.im := (Real.sqrt_le_left hmpos.le).2 hmsq
  have hnfl : √((4 - A ^ 2) / 64) ≤ n.im := (Real.sqrt_le_left hnpos.le).2 hnsq
  have him : 2 * √((4 - A ^ 2) / 64) ≤ (m + n + ⟨E, η⟩).im := by
    change _ ≤ m.im + n.im + η
    linarith
  have hprod : (m - n) * (m + n + ⟨E, η⟩) = -(((⟨E, η⟩ : ℂ) - ⟨E', η'⟩) * n) := by linear_combination hm - hn
  rw [le_div_iff₀ (by positivity)]
  calc ‖m - n‖ * (2 * √((4 - A ^ 2) / 64)) ≤ ‖m - n‖ * ‖m + n + ⟨E, η⟩‖ :=
        mul_le_mul_of_nonneg_left (him.trans (Complex.im_le_norm _)) (norm_nonneg _)
    _ = ‖(⟨E, η⟩ : ℂ) - ⟨E', η'⟩‖ * ‖n‖ := by rw [← norm_mul, hprod, norm_neg, norm_mul]
    _ ≤ ‖(⟨E, η⟩ : ℂ) - ⟨E', η'⟩‖ := mul_le_of_le_one_right (norm_nonneg _) hn1

end QD.Lib.MscLipschitz
