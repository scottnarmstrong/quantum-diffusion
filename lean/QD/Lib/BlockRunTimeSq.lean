module

public import QD.Lib.BlockRunFarIntegral
public import QD.Defs.M2.ItoIntegral

/-!
# Library: the time integral of `c h²` with the times in `ℝ≥0` (proof of Lemma 10.9, proof of Lemma 10.10)

`far_integral_le` read through `timeIntegral` (times in `ℝ≥0`): integrability, the value as an interval integral, and the bound
`c (1 + 2b)(1 + log M)`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.BlockRun

/-- The time integral of `c h²` from zero, with the times in `ℝ≥0`. -/
lemma far_time_integral {c η L b Mr : ℝ} {t : ℝ≥0} (hc : 0 ≤ c) (hb : 0 < 1 - t + η) (hη : η ≤ 1) (hL : 0 < L)
    (htL : heightLength (1 - t) η ≤ L) (hb0 : 0 ≤ b) (hM : 1 ≤ Mr) (hLM : L ≤ Mr ^ b) :
    IntervalIntegrable (fun r : ℝ => c * heightLength (1 - (r.toNNReal : ℝ)) η ^ 2) volume ((0 : ℝ≥0) : ℝ) t ∧
      timeIntegral (fun s : ℝ≥0 => c * heightLength (1 - (s : ℝ)) η ^ 2) 0 t =
        ∫ s in (0 : ℝ)..t, c * heightLength (1 - s) η ^ 2 ∧
      timeIntegral (fun s : ℝ≥0 => c * heightLength (1 - (s : ℝ)) η ^ 2) 0 t ≤ c * ((1 + 2 * b) * (1 + Real.log Mr)) := by
  obtain ⟨hi, hle⟩ := far_integral_le hc t.coe_nonneg hb hη hL htL hb0 hM hLM
  have heq : Set.EqOn (fun r : ℝ => c * heightLength (1 - (r.toNNReal : ℝ)) η ^ 2)
      (fun s => c * heightLength (1 - s) η ^ 2) (Set.uIcc 0 t) := by
    intro r hr
    rw [Set.uIcc_of_le t.coe_nonneg] at hr
    simp only [Real.coe_toNNReal r hr.1]
  have hint : timeIntegral (fun s : ℝ≥0 => c * heightLength (1 - (s : ℝ)) η ^ 2) 0 t =
      ∫ s in (0 : ℝ)..t, c * heightLength (1 - s) η ^ 2 := by
    unfold timeIntegral
    rw [NNReal.coe_zero]
    exact intervalIntegral.integral_congr heq
  refine ⟨?_, hint, hint ▸ hle⟩
  rw [NNReal.coe_zero]
  exact hi.congr fun r hr => (heq (Set.uIoc_subset_uIcc hr)).symm

end QD.Lib.BlockRun
