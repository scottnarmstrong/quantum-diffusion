module

public import QD.Proofs.PResponse.Normalize

/-!
# Proposition 17.1: passing both lines from `𝒴` to `X_1` (Step 4)

"`‖X_1 - 𝒴‖ ≤ CJ^{-0.1}/η`. After normalization the two test estimates change by at most
`CJ^{-0.1+6ν}`". `lines_transfer`: if `‖Y - Y'‖ ≤ δ` and both lines hold for `Y'` with errors `P`, `V`, they hold for `Y` with
errors `P + r^{-2}δF²` and `V + 2r^{-2}δF` (test norms `≤ F`). With `ū = 0` (`w = 0`, `target = 0`) this covers equal signs.
-/

@[expose] public section

open scoped Matrix

namespace QD.PResponse

variable {Λ : Finset Site}

/-- **Both lines pass from `Y'` to `Y`** (proof of Proposition 17.1). -/
theorem lines_transfer {r δ P V F : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ) {Y Y' : Matrix Λ Λ ℂ} (hδ : matOpNorm (Y - Y') ≤ δ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {target : ℂ} {w : Λ → ℂ}
    (hP : ‖testPairing r f₂ Y' f₁ - target‖ ≤ P)
    (hV : scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y' *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w) +
        scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y'ᵀ *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w) ≤ V)
    (hf₁ : scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F)
    (hf₂ : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F) :
    ‖testPairing r f₂ Y f₁ - target‖ ≤ P + r ^ (-2 : ℤ) * δ * F * F ∧
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w) +
          scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w) ≤
        V + 2 * (r ^ (-2 : ℤ) * δ * F) := by
  have h0 : 0 ≤ r ^ (-2 : ℤ) := zpow_nonneg hr.le _
  have hn1 := scaledNorm_nonneg hr.le (fun x : Λ => sampleScaled r f₁ x.1)
  have hn2 := scaledNorm_nonneg hr.le (fun x : Λ => sampleScaled r f₂ x.1)
  have hrd : 0 ≤ r ^ (-2 : ℤ) * δ := mul_nonneg h0 hδ0
  have hδT : matOpNorm (Yᵀ - Y'ᵀ) ≤ δ := by rw [matOpNorm_transpose_sub]; exact hδ
  have l1 := norm_testPairing_sub_le_of hr hδ hP
  have l2 := scaledNorm_smul_mulVec_sub_le_of (w := w) (φ := fun x : Λ => sampleScaled r f₁ x.1) hr hδ
  have l3 := scaledNorm_smul_mulVec_sub_le_of (w := w) (φ := fun x : Λ => sampleScaled r f₁ x.1) hr hδT
  have k1 : r ^ (-2 : ℤ) * δ * scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) *
      scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ r ^ (-2 : ℤ) * δ * F * F :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf₂ hrd) hf₁ hn1 (mul_nonneg hrd (hn2.trans hf₂))
  have k2 : r ^ (-2 : ℤ) * δ * scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ r ^ (-2 : ℤ) * δ * F :=
    mul_le_mul_of_nonneg_left hf₁ hrd
  exact ⟨by linarith, by linarith⟩

end QD.PResponse
