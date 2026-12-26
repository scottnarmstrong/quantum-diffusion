module

public import QD.Lib.MomentDuhamel

/-!
# `QD.Lib.FContState` (from Proposition 11.5), part (c): the damped integral by the undamped one

Source: ("Integration by parts bounds the damped integral by twice the supremum of the undamped
integrals"). Pathwise: if `y = M + ∫(-b y + R)` entrywise (Lean's integral, `0` where not integrable) with `b ≥ 0` continuous,
`M` continuous from `0` and `R` continuous, then with the undamped integral `U = M + ∫ R`, Duhamel's formula gives
`e^{B}(U - y) = ∫ e^{B} b U`, so `‖U - y‖ ≤ sup ‖U‖` and `‖y‖ ≤ 2 sup ‖U‖ ≤ 2 (sup ‖M‖ + r (s₁ - s₀))` for `‖R‖ ≤ r`
(`damped_le`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.FContState

open QD.Lib.Moment

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The damped integral is at most twice the undamped one.** -/
theorem damped_le {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc s₀ s₁))
    (hb0 : ∀ v ∈ Icc s₀ s₁, 0 ≤ b v) {M R y : ℝ → Matrix Λ Λ ℂ} (hM : ContinuousOn M (Icc s₀ s₁)) (hM0 : M s₀ = 0)
    (hR : ContinuousOn R (Icc s₀ s₁))
    (hy : ∀ u ∈ Icc s₀ s₁, ∀ p q, y u p q = M u p q + ∫ v in s₀..u, (-b v) • y v p q + R v p q)
    {a r : ℝ} (ha : ∀ u ∈ Icc s₀ s₁, ‖M u‖ ≤ a) (hr : ∀ v ∈ Icc s₀ s₁, ‖R v‖ ≤ r) :
    ‖y s₁‖ ≤ 2 * (a + r * (s₁ - s₀)) := by
  have : CompleteSpace (Matrix Λ Λ ℂ) := FiniteDimensional.complete ℝ _
  have hsub : ∀ u ∈ Icc s₀ s₁, Icc s₀ u ⊆ Icc s₀ s₁ := fun u hu => Icc_subset_Icc le_rfl hu.2
  have hRi : ∀ u ∈ Icc s₀ s₁, ContinuousOn R (uIcc s₀ u) := fun u hu => by
    rw [uIcc_of_le hu.1]
    exact hR.mono (hsub u hu)
  -- the undamped integral
  set U : ℝ → Matrix Λ Λ ℂ := fun u => M u + ∫ v in s₀..u, R v with hU
  have hUc : ContinuousOn U (Icc s₀ s₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hR.intervalIntegrable_of_Icc (μ := volume) hs)
      left_mem_uIcc
    rw [uIcc_of_le hs] at h
    exact hM.add h
  have hU0 : U s₀ = 0 := by simp [hU, hM0]
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr s₀ ⟨le_rfl, hs⟩)
  have hUb : ∀ u ∈ Icc s₀ s₁, ‖U u‖ ≤ a + r * (s₁ - s₀) := by
    intro u hu
    have hI : ‖∫ v in s₀..u, R v‖ ≤ r * |u - s₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
        rw [uIoc_of_le hu.1] at hv
        exact hr v ⟨hv.1.le, hv.2.trans hu.2⟩
    rw [abs_of_nonneg (by linarith [hu.1])] at hI
    calc ‖U u‖ ≤ ‖M u‖ + ‖∫ v in s₀..u, R v‖ := norm_add_le _ _
      _ ≤ a + r * (s₁ - s₀) := add_le_add (ha u hu)
          (hI.trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hr0))
  -- Duhamel's formula in each entry
  have hent : ∀ p q, Real.exp (∫ v in s₀..s₁, b v) • (U s₁ p q - y s₁ p q) =
      ∫ v in s₀..s₁, Real.exp (∫ r in s₀..v, b r) • (b v • U v p q) := by
    intro p q
    have hMe : ContinuousOn (fun v => M v p q) (Icc s₀ s₁) := entry_of_continuousOn hM p q
    have hUe : ContinuousOn (fun v => U v p q) (Icc s₀ s₁) := entry_of_continuousOn hUc p q
    have hRe : ContinuousOn (fun v => R v p q) (Icc s₀ s₁) := entry_of_continuousOn hR p q
    obtain ⟨-, h⟩ := damped_solution (E := ℂ) hs hb hMe (by simp [hM0]) hUe
      (hRe.intervalIntegrable_of_Icc hs) (hb.smul hUe) (fun u hu => hy u hu p q) fun u hu => by
        have e1 : U s₀ p q = 0 := by rw [hU0]; rfl
        have e2 : U u p q = M u p q + ∫ v in s₀..u, R v p q := by
          simp only [hU, Matrix.add_apply]
          rw [integral_apply (hRi u hu)]
        rw [e1, e2, zero_add]
        congr 1
        refine intervalIntegral.integral_congr fun v _ => ?_
        change R v p q = -b v • U v p q + R v p q + b v • U v p q
        rw [neg_smul]
        abel
    have e := h s₁ ⟨hs, le_rfl⟩
    rw [show U s₀ p q = 0 by rw [hU0]; rfl, zero_add] at e
    exact e
  -- the matrix form
  have hΦ : ContinuousOn (fun v => Real.exp (∫ r in s₀..v, b r) • (b v • U v)) (uIcc s₀ s₁) := by
    rw [uIcc_of_le hs]
    have hB : ContinuousOn (fun v => ∫ r in s₀..v, b r) (Icc s₀ s₁) := by
      have := intervalIntegral.continuousOn_primitive_interval' (hb.intervalIntegrable_of_Icc (μ := volume) hs)
        left_mem_uIcc
      rwa [uIcc_of_le hs] at this
    exact (Real.continuous_exp.comp_continuousOn hB).smul (hb.smul hUc)
  have hmat : Real.exp (∫ v in s₀..s₁, b v) • (U s₁ - y s₁) =
      0 + ∫ v in s₀..s₁, Real.exp (∫ r in s₀..v, b r) • (b v • U v) := by
    ext p q
    rw [zero_add, integral_apply hΦ p q]
    exact hent p q
  have hD := duhamel_norm_bound hs hb (κ := a + r * (s₁ - s₀)) (Φ := fun v => b v • U v)
    (fun v hv => by
      rw [norm_smul, Real.norm_of_nonneg (hb0 v hv), mul_comm]
      exact mul_le_mul_of_nonneg_right (hUb v hv) (hb0 v hv)) hmat
  have hB0 : 0 ≤ ∫ v in s₀..s₁, b v := intervalIntegral.integral_nonneg hs hb0
  have hE : Real.exp (-∫ v in s₀..s₁, b v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hK0 : 0 ≤ a + r * (s₁ - s₀) := (norm_nonneg _).trans (hUb s₀ ⟨le_rfl, hs⟩)
  have hdiff : ‖U s₁ - y s₁‖ ≤ a + r * (s₁ - s₀) := by
    rw [norm_zero, mul_zero, zero_add] at hD
    refine hD.trans ?_
    have : 0 ≤ Real.exp (-∫ v in s₀..s₁, b v) := (Real.exp_pos _).le
    nlinarith
  calc ‖y s₁‖ = ‖U s₁ - (U s₁ - y s₁)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖U s₁‖ + ‖U s₁ - y s₁‖ := norm_sub_le _ _
    _ ≤ 2 * (a + r * (s₁ - s₀)) := by linarith [hUb s₁ ⟨hs, le_rfl⟩]

end QD.Lib.FContState
