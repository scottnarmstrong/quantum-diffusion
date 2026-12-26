module

public import QD.Lib.MomentDuhamel

/-!
# Lemma 7.13: integration by parts for the damped equation, on one path

"integration by parts bounds the damped martingale by twice the maximum of the undamped one and the
drift by its integrated norm". On one path and an interval `[s₀, s₁]`: if `y = M + ∫_{s₀}(-b y + R)` entrywise (Lean's integral,
`0` when not integrable), with `b ≥ 0`, `R` continuous, `M` continuous, `M(s₀) = 0` and `‖M‖ ≤ m`, then
`‖y(u)‖ ≤ 2m + ∫_{s₀}^{s₁} ‖R‖` on `[s₀, s₁]`. By `QD.Lib.Moment.damped_solution` (with `Z = M`, `F = b M - R`), each entry is
integrable and `e^{B(u)} (M(u) - y(u)) = ∫_{s₀}^u e^{B} (b M - R)`, `B = ∫_{s₀} b`.
-/

public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M3Cutoff

variable {Λ : Finset (Fin 3 → ℤ)}

lemma continuousOn_primitive_Icc {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc s₀ s₁)) :
    ContinuousOn (fun v => ∫ r in s₀..v, b r) (Icc s₀ s₁) := by
  have := intervalIntegral.continuousOn_primitive_interval' (hb.intervalIntegrable_of_Icc (μ := volume) hs) left_mem_uIcc
  rwa [uIcc_of_le hs] at this

/-- The Duhamel identity of the damped equation, as matrices: `e^{B(u)} (M(u) - y(u)) = ∫_{s₀}^u e^{B} (b M - R)`. -/
lemma damped_identity {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc s₀ s₁))
    {M y R : ℝ → Matrix Λ Λ ℂ} (hM : ContinuousOn M (Icc s₀ s₁)) (hM0 : M s₀ = 0) (hR : ContinuousOn R (Icc s₀ s₁))
    (hy : ∀ u ∈ Icc s₀ s₁, ∀ p q, y u p q = M u p q + ∫ v in s₀..u, (-b v) • y v p q + R v p q) :
    ∀ u ∈ Icc s₀ s₁, Real.exp (∫ v in s₀..u, b v) • (M u - y u) =
      ∫ v in s₀..u, Real.exp (∫ r in s₀..v, b r) • (b v • M v - R v) := by
  intro u hu
  have hΦ : ContinuousOn (fun v => Real.exp (∫ r in s₀..v, b r) • (b v • M v - R v)) (uIcc s₀ u) := by
    rw [uIcc_of_le hu.1]
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_primitive_Icc hs hb)).smul
      ((hb.smul hM).sub hR)).mono (Icc_subset_Icc le_rfl hu.2)
  ext p q
  rw [QD.Lib.Moment.integral_apply hΦ p q]
  have hMe := QD.Lib.Moment.entry_of_continuousOn hM p q
  have hRe := QD.Lib.Moment.entry_of_continuousOn hR p q
  have hd := (QD.Lib.Moment.damped_solution (E := ℂ) (F := fun v => b v • M v p q - R v p q) hs hb hMe (by simp [hM0]) hMe (hRe.intervalIntegrable_of_Icc hs)
    ((hb.smul hMe).sub hRe) (fun u hu => hy u hu p q) (fun u hu => ?_)).2 u hu
  · simp only [hM0, Matrix.zero_apply, zero_add] at hd
    simp only [Matrix.smul_apply, Matrix.sub_apply]
    rw [hd]
  · have e : (fun v => (-b v) • M v p q + R v p q + (b v • M v p q - R v p q)) = fun _ => (0 : ℂ) := by
      funext v
      rw [neg_smul]
      abel
    simp only [e, intervalIntegral.integral_zero, add_zero, hM0, Matrix.zero_apply, zero_add]

/-- **The pathwise bound**: `‖y(u)‖ ≤ 2m + ∫_{s₀}^{s₁} ‖R‖` on `[s₀, s₁]`. -/
lemma path_bound {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc s₀ s₁)) (hb0 : ∀ v ∈ Icc s₀ s₁, 0 ≤ b v)
    {M y R : ℝ → Matrix Λ Λ ℂ} (hM : ContinuousOn M (Icc s₀ s₁)) (hM0 : M s₀ = 0) (hR : ContinuousOn R (Icc s₀ s₁))
    (hy : ∀ u ∈ Icc s₀ s₁, ∀ p q, y u p q = M u p q + ∫ v in s₀..u, (-b v) • y v p q + R v p q) {m : ℝ}
    (hm : ∀ u ∈ Icc s₀ s₁, ‖M u‖ ≤ m) :
    ∀ u ∈ Icc s₀ s₁, ‖y u‖ ≤ 2 * m + ∫ v in s₀..s₁, ‖R v‖ := by
  intro u hu
  have hsub : Icc s₀ u ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hu.2
  set B : ℝ → ℝ := fun v => ∫ r in s₀..v, b r with hBdef
  have hBc : ContinuousOn B (Icc s₀ s₁) := continuousOn_primitive_Icc hs hb
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm s₀ (left_mem_Icc.2 hs))
  have hbi : ∀ v w, v ∈ Icc s₀ s₁ → w ∈ Icc s₀ s₁ → IntervalIntegrable b volume v w := fun v w hv hw =>
    (hb.mono (uIcc_subset_Icc hv hw)).intervalIntegrable
  -- `B` is increasing
  have hBmono : ∀ v ∈ Icc s₀ u, B v ≤ B u := by
    intro v hv
    have hv' := hsub hv
    have e : B u = B v + ∫ r in v..u, b r :=
      (intervalIntegral.integral_add_adjacent_intervals (hbi _ _ (left_mem_Icc.2 hs) hv') (hbi _ _ hv' hu)).symm
    have : 0 ≤ ∫ r in v..u, b r :=
      intervalIntegral.integral_nonneg hv.2 fun r hr => hb0 r ⟨hv'.1.trans hr.1, hr.2.trans hu.2⟩
    linarith
  have hid := damped_identity hs hb hM hM0 hR hy u hu
  set I := ∫ v in s₀..u, Real.exp (B v) • (b v • M v - R v) with hI
  have hyu : y u = M u - Real.exp (-B u) • I := by
    rw [← hid, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sub_sub_cancel]
  have hRi : IntervalIntegrable (fun v => ‖R v‖) volume s₀ s₁ := hR.norm.intervalIntegrable_of_Icc hs
  have hRu : IntervalIntegrable (fun v => ‖R v‖) volume s₀ u := (hR.norm.mono hsub).intervalIntegrable_of_Icc hu.1
  have hEb : IntervalIntegrable (fun v => Real.exp (B v) * b v) volume s₀ u :=
    (((Real.continuous_exp.comp_continuousOn hBc).mul hb).mono hsub).intervalIntegrable_of_Icc hu.1
  have hint : ‖I‖ ≤ ∫ v in s₀..u, (m * (Real.exp (B v) * b v) + Real.exp (B u) * ‖R v‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hu.1 (Filter.Eventually.of_forall fun v hv => ?_)
      ((hEb.const_mul m).add (hRu.const_mul _))
    have hv' : v ∈ Icc s₀ u := Ioc_subset_Icc_self hv
    have hb' := hb0 v (hsub hv')
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : ‖b v • M v - R v‖ ≤ b v * m + ‖R v‖ := by
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_smul, Real.norm_of_nonneg hb']
      exact mul_le_mul_of_nonneg_left (hm v (hsub hv')) hb'
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hBmono v hv')) (norm_nonneg (R v))
    calc Real.exp (B v) * ‖b v • M v - R v‖ ≤ Real.exp (B v) * (b v * m + ‖R v‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = m * (Real.exp (B v) * b v) + Real.exp (B v) * ‖R v‖ := by ring
      _ ≤ m * (Real.exp (B v) * b v) + Real.exp (B u) * ‖R v‖ := add_le_add_right h2 _
  have hsplit : ∫ v in s₀..u, (m * (Real.exp (B v) * b v) + Real.exp (B u) * ‖R v‖) =
      m * (Real.exp (B u) - 1) + Real.exp (B u) * ∫ v in s₀..u, ‖R v‖ := by
    rw [intervalIntegral.integral_add (hEb.const_mul m) (hRu.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, QD.Lib.Moment.exp_primitive_integral hu.1 (hb.mono hsub)]
  have hRmono : ∫ v in s₀..u, ‖R v‖ ≤ ∫ v in s₀..s₁, ‖R v‖ :=
    intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 (Filter.Eventually.of_forall fun v => norm_nonneg _) hRi
  have hE := Real.exp_pos (B u)
  have hE' := Real.exp_pos (-B u)
  have hEE : Real.exp (-B u) * Real.exp (B u) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hI' : ‖I‖ ≤ m * (Real.exp (B u) - 1) + Real.exp (B u) * ∫ v in s₀..s₁, ‖R v‖ :=
    hint.trans (hsplit.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left hRmono hE.le) _))
  rw [hyu]
  calc ‖M u - Real.exp (-B u) • I‖ ≤ ‖M u‖ + Real.exp (-B u) * ‖I‖ := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, Real.norm_of_nonneg hE'.le]
    _ ≤ m + Real.exp (-B u) * (m * (Real.exp (B u) - 1) + Real.exp (B u) * ∫ v in s₀..s₁, ‖R v‖) :=
        add_le_add (hm u hu) (mul_le_mul_of_nonneg_left hI' hE'.le)
    _ = m + m * (1 - Real.exp (-B u)) + ∫ v in s₀..s₁, ‖R v‖ := by
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-B u)) m, mul_assoc, mul_sub, hEE, ← mul_assoc, hEE]
        ring
    _ ≤ 2 * m + ∫ v in s₀..s₁, ‖R v‖ := by nlinarith

end QD.M3Cutoff
