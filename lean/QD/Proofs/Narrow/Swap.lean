module

public import QD.Proofs.Narrow.Gauss
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proposition 21.4, Step 2: dropping the damping and replacing the diffusion matrix

proof of Proposition 21.4. In `∫ e^{-a|t - ω/ℓ|} u₁(ω) conj(χ̂₁)χ̂₂ dω` (`a = 2r²η`, `ℓ = r²δ`) the factor
`e^{-a|·|}` is dropped at the cost `a(|t| + |ω|/ℓ)` (first moment of `χ̂₂`), and the heat flow `u₁` of `𝒟_{M,J}` is replaced by
the heat flow `u₂` of `𝒟_M` at the cost `sup|u₁ - u₂|`.
-/

@[expose] public section

open MeasureTheory

namespace QD.Narrow

/-- **The two replacements of Step 2.** -/
lemma norm_integral_damped_sub_le {F₁ F₂ : ℝ → ℂ} {K a t ℓ εD : ℝ} (hK : ∀ s, ‖F₁ s‖ ≤ K) (ha : 0 ≤ a) (hℓ : 0 < ℓ)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ∀ s, |u₁ s| ≤ 1) (hu : ∀ s, |u₁ s - u₂ s| ≤ εD)
    (hF₂ : Integrable F₂) (hm : Integrable fun s => |s| * ‖F₂ s‖)
    (hi₁ : Integrable fun s => ((Real.exp (-(a * |t - s / ℓ|)) * u₁ s : ℝ) : ℂ) * (star (F₁ s) * F₂ s))
    (hi₂ : Integrable fun s => ((u₂ s : ℝ) : ℂ) * (star (F₁ s) * F₂ s)) :
    ‖(∫ s, ((Real.exp (-(a * |t - s / ℓ|)) * u₁ s : ℝ) : ℂ) * (star (F₁ s) * F₂ s)) -
        ∫ s, ((u₂ s : ℝ) : ℂ) * (star (F₁ s) * F₂ s)‖ ≤
      K * (a * (|t| * ∫ s, ‖F₂ s‖) + a * ℓ⁻¹ * (∫ s, |s| * ‖F₂ s‖) + εD * ∫ s, ‖F₂ s‖) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set G : ℝ → ℝ := fun s => K * (a * |t| * ‖F₂ s‖ + a * ℓ⁻¹ * (|s| * ‖F₂ s‖) + εD * ‖F₂ s‖) with hG
  have hGi : Integrable G :=
    (((hF₂.norm.const_mul (a * |t|)).add (hm.const_mul (a * ℓ⁻¹))).add (hF₂.norm.const_mul εD)).const_mul K
  rw [← integral_sub hi₁ hi₂]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ s, ‖((Real.exp (-(a * |t - s / ℓ|)) * u₁ s : ℝ) : ℂ) * (star (F₁ s) * F₂ s) -
      ((u₂ s : ℝ) : ℂ) * (star (F₁ s) * F₂ s)‖ ≤ G s := by
    intro s
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    have hx : 0 ≤ a * |t - s / ℓ| := mul_nonneg ha (abs_nonneg _)
    have h1 : |Real.exp (-(a * |t - s / ℓ|)) * u₁ s - u₂ s| ≤ a * |t| + a * ℓ⁻¹ * |s| + εD := by
      have e : Real.exp (-(a * |t - s / ℓ|)) * u₁ s - u₂ s =
          -((1 - Real.exp (-(a * |t - s / ℓ|))) * u₁ s) + (u₁ s - u₂ s) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hu s))
      rw [abs_neg, abs_mul]
      have h2 : |t - s / ℓ| ≤ |t| + ℓ⁻¹ * |s| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_div, abs_of_pos hℓ, div_eq_inv_mul]
      calc |1 - Real.exp (-(a * |t - s / ℓ|))| * |u₁ s| ≤ (a * |t - s / ℓ|) * 1 :=
            mul_le_mul (abs_one_sub_exp_neg_le hx) (hu₁ s) (abs_nonneg _) hx
        _ ≤ a * |t| + a * ℓ⁻¹ * |s| := by nlinarith only [mul_le_mul_of_nonneg_left h2 ha]
    calc |Real.exp (-(a * |t - s / ℓ|)) * u₁ s - u₂ s| * (‖F₁ s‖ * ‖F₂ s‖) ≤
          (a * |t| + a * ℓ⁻¹ * |s| + εD) * (K * ‖F₂ s‖) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right (hK s) (norm_nonneg _)) (by positivity)
          ((abs_nonneg _).trans h1)
      _ = G s := by rw [hG]; ring
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hGi (ae_of_all _ hpt)).trans (le_of_eq ?_)
  have e1 : ∫ s, G s = K * ((a * |t|) * (∫ s, ‖F₂ s‖) + (a * ℓ⁻¹) * (∫ s, |s| * ‖F₂ s‖) + εD * ∫ s, ‖F₂ s‖) := by
    rw [hG, integral_const_mul]
    congr 1
    have i1 : Integrable fun s => a * |t| * ‖F₂ s‖ := hF₂.norm.const_mul _
    have i2 : Integrable fun s => a * ℓ⁻¹ * (|s| * ‖F₂ s‖) := hm.const_mul _
    have i3 : Integrable fun s => εD * ‖F₂ s‖ := hF₂.norm.const_mul _
    have i12 : Integrable fun s => a * |t| * ‖F₂ s‖ + a * ℓ⁻¹ * (|s| * ‖F₂ s‖) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [e1]
  ring

/-- Integrability of a bounded multiple of `conj(χ̂₁)χ̂₂`. -/
lemma integrable_of_le_mul {F₁ F₂ : ℝ → ℂ} {K : ℝ} (hK : ∀ s, ‖F₁ s‖ ≤ K) (hF₂ : Integrable F₂) {u : ℝ → ℝ}
    (hu : ∀ s, |u s| ≤ 1) (hmeas : AEStronglyMeasurable fun s => star (F₁ s) * F₂ s * ((u s : ℝ) : ℂ)) :
    Integrable fun s => star (F₁ s) * F₂ s * ((u s : ℝ) : ℂ) := by
  refine (hF₂.norm.const_mul K).mono' hmeas (ae_of_all _ fun s => ?_)
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  calc ‖F₁ s‖ * ‖F₂ s‖ * |u s| ≤ K * ‖F₂ s‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hK s) (norm_nonneg _)) (hu s) (abs_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans (hK s)) (norm_nonneg _))
    _ = K * ‖F₂ s‖ := mul_one _

end QD.Narrow
