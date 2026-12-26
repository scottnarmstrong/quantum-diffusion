module

public import QD.Lib.BlockRunIntegral

/-!
# Library: the integrated far bracket (proof of Lemma 10.9)

`∫₀ᵗ c h(s)² ds ≤ c (1 + 2b)(1 + log M)` when `h(t) ≤ L ≤ M^b` ("the integrated bracket by a fixed multiple of
`(1 + log M)/M`").
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.BlockRun

lemma eqOn_heightLength_sq {η t : ℝ} (ht0 : 0 ≤ t) (hb : 0 < 1 - t + η) :
    Set.EqOn (fun s => heightLength (1 - s) η ^ 2) (fun s => (1 - s + η)⁻¹) (Set.uIcc 0 t) := by
  intro s hs
  rw [Set.uIcc_of_le ht0] at hs
  exact heightLength_sq (by linarith [hs.2])

lemma continuousOn_inv_base {η t : ℝ} (ht0 : 0 ≤ t) (hb : 0 < 1 - t + η) :
    ContinuousOn (fun s : ℝ => (1 - s + η)⁻¹) (Set.uIcc 0 t) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
  rw [Set.uIcc_of_le ht0] at hs
  linarith [hs.2]

/-- The far bracket integrand is integrable, and its integral is at most `c (1 + 2b)(1 + log M)`. -/
lemma far_integral_le {c η t L b Mr : ℝ} (hc : 0 ≤ c) (ht0 : 0 ≤ t) (hb : 0 < 1 - t + η) (hη : η ≤ 1)
    (hL : 0 < L) (htL : heightLength (1 - t) η ≤ L) (hb0 : 0 ≤ b) (hM : 1 ≤ Mr) (hLM : L ≤ Mr ^ b) :
    IntervalIntegrable (fun s => c * heightLength (1 - s) η ^ 2) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, c * heightLength (1 - s) η ^ 2 ≤ c * ((1 + 2 * b) * (1 + Real.log Mr)) := by
  have hEq := eqOn_heightLength_sq ht0 hb
  have hcont : ContinuousOn (fun s => c * heightLength (1 - s) η ^ 2) (Set.uIcc 0 t) :=
    continuousOn_const.mul ((continuousOn_inv_base ht0 hb).congr hEq)
  refine ⟨hcont.intervalIntegrable, ?_⟩
  have e : ∫ s in (0 : ℝ)..t, c * heightLength (1 - s) η ^ 2 = c * ∫ s in (0 : ℝ)..t, (1 - s + η)⁻¹ := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr hEq
  rw [e]
  exact mul_le_mul_of_nonneg_left ((integral_inv_base_le ht0 hb hη hL htL).trans (log_bound_le hL hb0 hM hLM)) hc

end QD.Lib.BlockRun
