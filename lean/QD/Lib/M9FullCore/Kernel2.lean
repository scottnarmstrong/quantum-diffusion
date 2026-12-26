module

public import QD.Lib.M9FullCore.Kernel
public import QD.Lib.M9FullCore.Agree
public import QD.Lib.WalkKernelSame

/-!
# Lemma 14.20: the repeated kernel at the real energy

Source: ("The repeated inverse bound follows from the first assertion of Lemma 14.2") needs
`‖τX⁺⁺S‖ ≤ 1/2`, which follows from the small normalized repeated error and `τ‖K⁺⁺‖ → 0`. `QD.Lib.WalkKernelSame` bounds
`‖K⁺⁺‖` at upper parameters in the bulk; at `E + i0` we pass to the limit with the kernel change of `QD.Lib.M9FullCore.Kernel`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `‖K⁺⁺‖` at `E + i0` in the bulk. -/
lemma norm_walkKernel_same_real_le {A : ℝ} (hA : A < 2) {E : ℝ} (hE : |E| ≤ A) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {t : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t < 1) :
    ‖walkKernel (walkMatrix cf Λ) t (mscBoundary E) (mscBoundary E)‖ ≤ 2 * (256 / (4 - A ^ 2)) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have h4 : 0 < 4 - A ^ 2 := by nlinarith
  set κ : ℝ := 2 * √((4 - A ^ 2) / 64) with hκ
  have hκ0 : 0 < κ := by positivity
  set η : ℝ := min 1 (κ * (1 - t) / 32) with hη
  have hη0 : 0 < η := lt_min one_pos (by nlinarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hΔ : η / κ ≤ (1 - t) / 32 := by
    rw [div_le_iff₀ hκ0]
    have := min_le_right 1 (κ * (1 - t) / 32)
    linarith
  set z : ℂ := ⟨E, η⟩
  have hd := norm_scStieltjes_sub_msc_le hE hA hη0 hη1
  obtain ⟨-, -, hm1, -, -⟩ := QD.Lib.Moment.mval_facts hE hA hη0.le hη1
  rw [QD.Lib.Moment.mval_eq, ite_eq_left hη0] at hm1
  have hE2 : |E| ≤ 2 := hE.trans hA.le
  have hmE := norm_mscBoundary_eq_one hE2
  have hd' : ‖scStieltjes z - mscBoundary E‖ ≤ (1 - t) / 32 := hd.trans hΔ
  have hmz : 1 / 2 ≤ ‖scStieltjes z‖ := by
    have := norm_sub_norm_le (mscBoundary E) (scStieltjes z)
    rw [norm_sub_rev] at this
    linarith
  have hS := norm_cplx_walk_le cf hcf hdeg Λ
  obtain ⟨hK1, hK2, hK⟩ := walkKernel_change hS (by linarith) ht1 (m₁ := mscBoundary E) (m₂ := mscBoundary E)
    (m₁' := scStieltjes z) (m₂' := scStieltjes z) (by rw [hmE]; norm_num) (by rw [hmE]; norm_num) hmz hmz hmE.le hmE.le
    hm1 hm1
  have hB := QD.Lib.WalkKernelSame.norm_walkKernel_same_le (Λ := Λ) hA (z := z) hE hη0 hη1 hcf hdeg ht ht1.le
  set KE := walkKernel (walkMatrix cf Λ) t (mscBoundary E) (mscBoundary E)
  set Kz := walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes z)
  have hst : 0 < 1 - t := by linarith
  have h1 : ‖KE‖ ≤ ‖Kz‖ + ‖KE - Kz‖ := by
    have := norm_add_le (KE - Kz) Kz
    rw [sub_add_cancel] at this
    linarith
  have h2 : ‖KE - Kz‖ ≤ ‖Kz‖ := by
    refine hK.trans ?_
    have e1 : 16 * (‖scStieltjes z - mscBoundary E‖ + ‖scStieltjes z - mscBoundary E‖) ≤ (1 - t) := by linarith
    have e2 : ‖KE‖ * (1 - t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hK1 hst.le
      rwa [inv_mul_cancel₀ hst.ne'] at this
    calc 16 * (‖scStieltjes z - mscBoundary E‖ + ‖scStieltjes z - mscBoundary E‖) * (‖KE‖ * ‖Kz‖)
        ≤ (1 - t) * (‖KE‖ * ‖Kz‖) := mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = (‖KE‖ * (1 - t)) * ‖Kz‖ := by ring
      _ ≤ 1 * ‖Kz‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
      _ = ‖Kz‖ := one_mul _
  linarith

/-- `‖τX⁺⁺S‖ ≤ 1/2` from the normalized repeated error and the kernel bound. -/
lemma norm_tau_twoRes_walk_le {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) (X K : Matrix Λ Λ ℂ)
    {εX B : ℝ} (hX : τ * ‖X - K‖ ≤ εX) (hK : ‖K‖ ≤ B) (hsmall : εX + τ * B ≤ 1 / 2) :
    ‖((τ : ℝ) : ℂ) • (X * cplx S)‖ ≤ 1 / 2 := by
  have h1 : ‖X‖ ≤ ‖X - K‖ + ‖K‖ := by
    have := norm_add_le (X - K) K
    rwa [sub_add_cancel] at this
  calc ‖((τ : ℝ) : ℂ) • (X * cplx S)‖ ≤ τ * (‖X‖ * ‖cplx S‖) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
        exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hτ
    _ ≤ τ * (‖X‖ * 1) := by gcongr
    _ ≤ τ * ‖X - K‖ + τ * B := by nlinarith
    _ ≤ 1 / 2 := by linarith

end QD.Lib.M9FullCore
