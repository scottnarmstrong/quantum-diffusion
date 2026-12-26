module

public import QD.Proofs.PResponse.RespLines

/-!
# Proposition 17.1: both lines of (17.4) at opposite signs from the vector estimate (Step 3)

proof of Proposition 17.1. If `‖r^{-2}Yf_{1,r} - Tu‖₂ ≤ β‖f_{1,r}‖₂` and the same for `Yᵗ` (`mixed_vec_bound`),
`‖Tu - υū_r‖_{(r)} ≤ γ` and `|r^{-3}∑ υ f_{2,r}ū_r - ρ∫f₂ū| ≤ γ` (Proposition 16.3), and both sampled tests have
`‖f_{i,r}‖_{(r)} ≤ F`, then (`mixed_resp_of`)

* `|⟨f₂, Yf₁⟩_r - ρ∫f₂ū| ≤ F(βF + γ) + γ`,
* `‖r^{-2}Yf_{1,r} - υū_r‖_{(r)} + ‖r^{-2}Yᵗf_{1,r} - υū_r‖_{(r)} ≤ 2(βF + γ)`.
-/

@[expose] public section

open scoped Matrix

namespace QD.PResponse

variable {Λ : Finset Site}

/-- An `ℓ²` bound `‖v‖₂ ≤ β‖f‖₂` is the same bound in `‖·‖_{(r)}`. -/
lemma scaledNorm_le_of_l2 {r β : ℝ} (hr : 0 < r) {v f : Λ → ℂ}
    (h : √(∑ x, ‖v x‖ ^ 2) ≤ β * √(∑ x, ‖f x‖ ^ 2)) : scaledNorm r v ≤ β * scaledNorm r f := by
  unfold scaledNorm
  have := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le (-(3 / 2 : ℝ)))
  linarith

/-- The vector estimate for `Y` gives the second-line bound against `υū_r`. -/
lemma scaledNorm_resp_le {r β γ F : ℝ} (hr : 0 < r) (hβ : 0 ≤ β) {Y T : Matrix Λ Λ ℂ} {u w f : Λ → ℂ}
    (hvec : √(∑ x, ‖(((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f) - T *ᵥ u) x‖ ^ 2) ≤ β * √(∑ x, ‖f x‖ ^ 2))
    (hhom : scaledNorm r (T *ᵥ u - w) ≤ γ) (hf : scaledNorm r f ≤ F) :
    scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f) - w) ≤ β * F + γ := by
  have h1 := scaledNorm_le_of_l2 hr hvec
  have h2 := scaledNorm_sub_le hr.le (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f)) (T *ᵥ u) w
  have := mul_le_mul_of_nonneg_left hf hβ
  linarith

/-- **Both lines at opposite signs** (proof of Proposition 17.1). -/
theorem mixed_resp_of {r β γ F : ℝ} (hr : 0 < r) (hβ : 0 ≤ β) {f₁ f₂ ubar : EuclideanSpace ℝ (Fin 3) → ℂ}
    {Y T : Matrix Λ Λ ℂ} {u : Λ → ℂ} {υ : Λ → ℝ} {target : ℂ}
    (hvec : √(∑ x, ‖(((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun y : Λ => sampleScaled r f₁ y.1) - T *ᵥ u) x‖ ^ 2) ≤
      β * √(∑ x : Λ, ‖sampleScaled r f₁ x.1‖ ^ 2))
    (hvecT : √(∑ x, ‖(((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun y : Λ => sampleScaled r f₁ y.1) - T *ᵥ u) x‖ ^ 2) ≤
      β * √(∑ x : Λ, ‖sampleScaled r f₁ x.1‖ ^ 2))
    (hhom : scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * sampleScaled r ubar x.1) ≤ γ)
    (havg : ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 - target‖ ≤ γ)
    (hf₁ : scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F)
    (hf₂ : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F) :
    ‖testPairing r f₂ Y f₁ - target‖ ≤ F * (β * F + γ) + γ ∧
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun y : Λ => sampleScaled r f₁ y.1) -
          fun x => (υ x : ℂ) * sampleScaled r ubar x.1) +
        scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun y : Λ => sampleScaled r f₁ y.1) -
          fun x => (υ x : ℂ) * sampleScaled r ubar x.1) ≤ 2 * (β * F + γ) := by
  set w : Λ → ℂ := fun x => (υ x : ℂ) * sampleScaled r ubar x.1 with hw
  have s1 := scaledNorm_resp_le hr hβ hvec hhom hf₁
  have s2 := scaledNorm_resp_le hr hβ hvecT hhom hf₁
  refine ⟨?_, by linarith⟩
  have hp := norm_testPairing_sub_le hr f₂ f₁ Y w
  have e : ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, sampleScaled r f₂ x.1 * w x =
      ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 := by
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hw, sampleScaled]
    ring
  rw [e] at hp
  have h0 : 0 ≤ scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) := scaledNorm_nonneg hr.le _
  have h3 : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) *
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun y : Λ => sampleScaled r f₁ y.1) - w) ≤ F * (β * F + γ) :=
    mul_le_mul hf₂ s1 (scaledNorm_nonneg hr.le _) (h0.trans hf₂)
  calc ‖testPairing r f₂ Y f₁ - target‖
      ≤ ‖testPairing r f₂ Y f₁ - ((r ^ (-3 : ℤ) : ℝ) : ℂ) *
          ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1‖ +
        ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 - target‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ F * (β * F + γ) + γ := by linarith

end QD.PResponse
