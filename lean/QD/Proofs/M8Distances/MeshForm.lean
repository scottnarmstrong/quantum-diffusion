module

public import QD.Defs.M1.Transforms
public import QD.Lib.EnergyForm
public import QD.Lib.RelNormForms

/-!
# Lemma 13.8: the relative norm at two horizons

"Thus a sufficiently fine polynomial mesh leaves an error below `ℓ_in^{-100}` in the distance, including the variation of the
relative norm by spectral calculus."

The energy forms `ℰ_{τ,a} = φ_τ(1 - S)`, `φ_τ(x) = (x + a)/(x + a + τ)`, at two horizons `τ₁ ≤ τ₂` (with `a ≥ 0`,
`a + τ₁ > 0`) satisfy `ℰ_{τ₁,a} ⪯ κℰ_{τ₂,a}` for `κ = (a + τ₂)/(a + τ₁)` (`energyForm_le_ratio`; on the spectrum,
`(x + a)(x + a + τ₂) ≤ κ(x + a)(x + a + τ₁)` for `x ≥ 0`). Hence `‖Y‖_{τ₂,a} ≤ κ‖Y‖_{τ₁,a}` (`relNorm_energyForm_le_ratio`).
For a polynomial mesh `κ - 1 ≤ (τ₂ - τ₁)/a` is polynomially small since `a = η_j ≥ ℓ^{-2}`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace QD.M8Distances

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral inequality behind the comparison of energy forms. -/
lemma phi_le_ratio {a τ₁ τ₂ x κ : ℝ} (ha : 0 ≤ a) (h₁ : 0 < a + τ₁) (h₁₂ : τ₁ ≤ τ₂) (hx : 0 ≤ x)
    (hκ : κ * (a + τ₁) = a + τ₂) (hκ1 : 1 ≤ κ) :
    (x + a) / (x + (a + τ₁)) ≤ κ * ((x + a) / (x + (a + τ₂))) := by
  rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (add_nonneg hx ha) (sub_nonneg.2 hκ1)) hx]

/-- **The energy forms at two horizons**: `ℰ_{τ₁,a} ⪯ κℰ_{τ₂,a}`, as quadratic forms. -/
lemma energyForm_le_ratio {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {a τ₁ τ₂ : ℝ} (ha : 0 ≤ a)
    (h₁ : 0 < a + τ₁) (h₁₂ : τ₁ ≤ τ₂) (f : n → ℂ) :
    (star f ⬝ᵥ (energyForm S τ₁ a *ᵥ f)).re ≤ (a + τ₂) / (a + τ₁) * (star f ⬝ᵥ (energyForm S τ₂ a *ᵥ f)).re := by
  set κ := (a + τ₂) / (a + τ₁) with hκdef
  have hκ : κ * (a + τ₁) = a + τ₂ := div_mul_cancel₀ _ h₁.ne'
  have hκ1 : 1 ≤ κ := by rw [hκdef, le_div_iff₀ h₁]; linarith
  have hsa : IsSelfAdjoint (1 - cplx S) := hL.isHermitian
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ (1 - cplx S)) := fun g =>
    (Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn g
  have e : ∀ τ : ℝ, 0 < a + τ → energyForm S τ a = cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S) := by
    intro τ hτ
    rw [energyForm, (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a hτ).2]
  have hle : energyForm S τ₁ a ≤ κ • energyForm S τ₂ a := by
    rw [e τ₁ h₁, e τ₂ (by linarith), ← cfc_const_mul κ _ _ (hc _)]
    refine cfc_mono (fun x hx => ?_) (hc _) (hc _)
    exact phi_le_ratio ha h₁ h₁₂ (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx) hκ hκ1
  have h := (Matrix.le_iff.1 hle).re_dotProduct_nonneg f
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, Matrix.smul_mulVec, dotProduct_smul,
    RCLike.smul_re] at h
  exact h

open QD.Lib.RelNormForms in
/-- **The relative norm at two horizons**: `‖Y‖_{τ₂,a} ≤ (a + τ₂)/(a + τ₁) · ‖Y‖_{τ₁,a}`. -/
lemma relNorm_energyForm_le_ratio {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {a τ₁ τ₂ R : ℝ} (ha : 0 ≤ a)
    (h₁ : 0 < a + τ₁) (h₁₂ : τ₁ ≤ τ₂) (hR : 0 ≤ R) {Y : Matrix n n ℂ}
    (hY : relNorm (energyForm S τ₁ a) Y ≤ ENNReal.ofReal R) :
    relNorm (energyForm S τ₂ a) Y ≤ ENNReal.ofReal ((a + τ₂) / (a + τ₁) * R) := by
  have hκ0 : 0 ≤ (a + τ₂) / (a + τ₁) := div_nonneg (by linarith) h₁.le
  have hlen : ∀ f : n → ℂ, formLen (energyForm S τ₁ a) f ≤
      √((a + τ₂) / (a + τ₁)) * formLen (energyForm S τ₂ a) f := by
    intro f
    rw [formLen, formLen, ← Real.sqrt_mul hκ0]
    exact Real.sqrt_le_sqrt (energyForm_le_ratio hL ha h₁ h₁₂ f)
  refine relNorm_le_of_norm_form_le (mul_nonneg hκ0 hR) fun f w => ?_
  refine (norm_form_le_of_relNorm_le hR hY f w).trans ?_
  have hs : √((a + τ₂) / (a + τ₁)) * √((a + τ₂) / (a + τ₁)) = (a + τ₂) / (a + τ₁) := Real.mul_self_sqrt hκ0
  calc R * formLen (energyForm S τ₁ a) f * formLen (energyForm S τ₁ a) w
      ≤ R * (√((a + τ₂) / (a + τ₁)) * formLen (energyForm S τ₂ a) f) *
          (√((a + τ₂) / (a + τ₁)) * formLen (energyForm S τ₂ a) w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hlen f) hR) (hlen w) (formLen_nonneg _ _)
          (mul_nonneg hR (mul_nonneg (Real.sqrt_nonneg _) (formLen_nonneg _ _)))
    _ = (√((a + τ₂) / (a + τ₁)) * √((a + τ₂) / (a + τ₁))) * R * formLen (energyForm S τ₂ a) f *
          formLen (energyForm S τ₂ a) w := by ring
    _ = (a + τ₂) / (a + τ₁) * R * formLen (energyForm S τ₂ a) f * formLen (energyForm S τ₂ a) w := by
        rw [hs]

end QD.M8Distances
