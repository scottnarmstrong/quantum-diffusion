module

public import QD.Lib.WalkKernelSame
public import QD.Lib.MscLipschitz
public import QD.Lib.M9FullCore.Kernel

/-!
# Proposition 17.1: the walk kernel at two upper parameters with common `Im z` (Step 3, equal signs)

proof of Proposition 17.1: "for two upper parameters the product of the semicircle transforms is within `CJ^{ν-400}` of
`msc(E + i0)²`, which stays a positive distance from `[0, 1]` in the bulk. Thus `‖K_{s_J}‖ ≤ C` by the spectral theorem."

`norm_walkKernel_two_le`: for `zᵢ = Eᵢ + iη` in the bulk `|Eᵢ| ≤ A < 2`, `0 < η ≤ √((4 - A²)/64)`, `½ ≤ t < 1`, and
`16 δ (1 - t)⁻¹ k ≤ ½` with `δ = |E₁ - E₂|/(2√((4 - A²)/64))` and `k = 256/(4 - A²)` (the bound at `z₁ = z₂`,
`QD.Lib.WalkKernelSame`), `‖K_t(z₁, z₂)‖ ≤ k + ½` (by the resolvent identity, `QD.Lib.M9FullCore.walkKernel_change`, and the
Lipschitz bound `QD.Lib.MscLipschitz.norm_mval_sub_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.PResponse

variable {Λ : Finset Site}

/-- In the bulk, `|msc(E + iη)| ≥ ½` for `0 < η ≤ √((4 - A²)/64)`. -/
lemma half_le_norm_mval {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηA : η ≤ √((4 - A ^ 2) / 64)) : 1 / 2 ≤ ‖QD.Lib.Moment.mval E η‖ := by
  obtain ⟨-, hpos, -, hinv, hsq⟩ := QD.Lib.Moment.mval_facts hE hA hη.le hη1
  set m := QD.Lib.Moment.mval E η
  have hm : √((4 - A ^ 2) / 64) ≤ m.im := by
    rw [Real.sqrt_le_left hpos.le]
    exact hsq
  have hq : η / m.im ≤ 1 := (div_le_one hpos).2 (hηA.trans hm)
  have h2 : (‖m‖ ^ 2)⁻¹ ≤ 2 := by rw [hinv]; linarith
  have hn : 0 < ‖m‖ := by
    rcases (norm_nonneg m).eq_or_lt with h | h
    · rw [← h] at hinv
      have : (0 : ℝ) < 1 + η / m.im := by positivity
      simp at hinv
      linarith
    · exact h
  have h3 : 1 / 2 ≤ ‖m‖ ^ 2 := by
    rw [inv_le_comm₀ (pow_pos hn 2) (by norm_num)] at h2
    linarith
  nlinarith [norm_nonneg m]

/-- **`‖K_t(z₁, z₂)‖ ≤ C`** for two upper bulk parameters with common imaginary part (proof of
Proposition 17.1). -/
theorem norm_walkKernel_two_le {A : ℝ} (hA : A < 2) {E₁ E₂ η : ℝ} (h₁ : |E₁| ≤ A) (h₂ : |E₂| ≤ A) (hη : 0 < η)
    (hη1 : η ≤ 1) (hηA : η ≤ √((4 - A ^ 2) / 64)) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {t : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t < 1)
    (hsmall : 16 * (|E₁ - E₂| / (2 * √((4 - A ^ 2) / 64))) * (1 - t)⁻¹ * (256 / (4 - A ^ 2)) ≤ 1 / 2) :
    ‖walkKernel (walkMatrix cf Λ) t (scStieltjes ⟨E₁, η⟩) (scStieltjes ⟨E₂, η⟩)‖ ≤ 256 / (4 - A ^ 2) + 1 / 2 := by
  obtain ⟨-, -, -, hS, -, -, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcf hdeg
  have e₁ : QD.Lib.Moment.mval E₁ η = scStieltjes ⟨E₁, η⟩ := by rw [QD.Lib.Moment.mval_eq]; simp only [hη, ↓reduceIte]
  have e₂ : QD.Lib.Moment.mval E₂ η = scStieltjes ⟨E₂, η⟩ := by rw [QD.Lib.Moment.mval_eq]; simp only [hη, ↓reduceIte]
  have l₁ := half_le_norm_mval h₁ hA hη hη1 hηA
  have l₂ := half_le_norm_mval h₂ hA hη hη1 hηA
  have u₁ := (QD.Lib.Moment.mval_facts h₁ hA hη.le hη1).2.2.1
  have u₂ := (QD.Lib.Moment.mval_facts h₂ hA hη.le hη1).2.2.1
  rw [e₁] at l₁ u₁
  rw [e₂] at l₂ u₂
  have hd := QD.Lib.MscLipschitz.norm_mval_sub_le h₂ h₁ hA hη.le hη1 hη.le hη1
  rw [e₁, e₂] at hd
  have hdist : ‖(⟨E₂, η⟩ : ℂ) - ⟨E₁, η⟩‖ = |E₁ - E₂| := by
    rw [← Complex.re_add_im ((⟨E₂, η⟩ : ℂ) - ⟨E₁, η⟩)]
    have hre : ((⟨E₂, η⟩ : ℂ) - ⟨E₁, η⟩).re = E₂ - E₁ := by simp
    have him : ((⟨E₂, η⟩ : ℂ) - ⟨E₁, η⟩).im = 0 := by simp
    rw [hre, him, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [hdist] at hd
  obtain ⟨hK12, -, hch⟩ := QD.Lib.M9FullCore.walkKernel_change hS (by linarith) ht1 l₁ l₂ l₁ l₁ u₁ u₂ u₁ u₁
  have hK11 := QD.Lib.WalkKernelSame.norm_walkKernel_same_le (Λ := Λ) hA (z := ⟨E₁, η⟩) h₁ hη hη1 hcf hdeg ht ht1.le
  set K12 := walkKernel (walkMatrix cf Λ) t (scStieltjes ⟨E₁, η⟩) (scStieltjes ⟨E₂, η⟩)
  set K11 := walkKernel (walkMatrix cf Λ) t (scStieltjes ⟨E₁, η⟩) (scStieltjes ⟨E₁, η⟩)
  rw [sub_self, norm_zero, zero_add] at hch
  have hk0 : 0 ≤ 256 / (4 - A ^ 2) := (norm_nonneg _).trans hK11
  have hinv0 : 0 ≤ (1 - t)⁻¹ := inv_nonneg.2 (by linarith)
  have hprod : ‖K12‖ * ‖K11‖ ≤ (1 - t)⁻¹ * (256 / (4 - A ^ 2)) :=
    mul_le_mul hK12 hK11 (norm_nonneg _) hinv0
  have hnorm : ‖scStieltjes ⟨E₁, η⟩ - scStieltjes ⟨E₂, η⟩‖ ≤ |E₁ - E₂| / (2 * √((4 - A ^ 2) / 64)) := by
    rw [norm_sub_rev]
    exact hd
  have hstep : 16 * ‖scStieltjes ⟨E₁, η⟩ - scStieltjes ⟨E₂, η⟩‖ * (‖K12‖ * ‖K11‖) ≤ 1 / 2 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 16)) hprod
      (by positivity) (by positivity)
    calc 16 * ‖scStieltjes ⟨E₁, η⟩ - scStieltjes ⟨E₂, η⟩‖ * (‖K12‖ * ‖K11‖)
        ≤ 16 * (|E₁ - E₂| / (2 * √((4 - A ^ 2) / 64))) * ((1 - t)⁻¹ * (256 / (4 - A ^ 2))) := h
      _ = 16 * (|E₁ - E₂| / (2 * √((4 - A ^ 2) / 64))) * (1 - t)⁻¹ * (256 / (4 - A ^ 2)) := by ring
      _ ≤ 1 / 2 := hsmall
  have htri : ‖K12‖ ≤ ‖K11‖ + ‖K12 - K11‖ := by
    have := norm_add_le K11 (K12 - K11)
    rwa [add_sub_cancel] at this
  have hsym : ‖K12 - K11‖ = ‖K11 - K12‖ := norm_sub_rev _ _
  linarith

end QD.PResponse
