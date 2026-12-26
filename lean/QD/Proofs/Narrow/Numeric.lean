module

public import QD.Proofs.Narrow.Poisson
public import QD.Proofs.Narrow.PoissonInput
public import QD.Proofs.Narrow.Inversion

/-!
# Proposition 21.4: the Poisson constants and the powers of `J`

The Poisson approximations of `χ_i e^{-iaθ}` (Lipschitz `L + B|a|`) and of `χ₁χ₂` (Lipschitz `2BL`) at `ε = η/δ`, with the
constant `poissonE`. With `|a| ≤ X`, `ε ≤ Y ≤ 1 ≤ X` the constant is at most `Ke √(XY)`.
-/

@[expose] public section

open MeasureTheory Complex

namespace QD.Narrow

/-- The constant `∫ (1 + u²)⁻¹ √(1 + |u|) du` of the Poisson bound. -/
noncomputable def poissonK : ℝ :=
  ∫ u : ℝ, (1 + u ^ 2)⁻¹ * √(1 + |u|)

/-- The Poisson constant `5(π⁻¹ K √(2BLε) + 8Bε)`. -/
noncomputable def poissonE (B L ε : ℝ) : ℝ :=
  5 * (Real.pi⁻¹ * (poissonK * √(2 * B * L * ε)) + 8 * B * ε)

lemma poissonK_nonneg : 0 ≤ poissonK :=
  integral_nonneg fun u => mul_nonneg (inv_nonneg.2 (by positivity)) (Real.sqrt_nonneg _)

lemma poissonE_nonneg {B L ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) : 0 ≤ poissonE B L ε := by
  have := poissonK_nonneg
  unfold poissonE
  positivity

/-- The Poisson approximation of `χ e^{-iaθ}`. -/
lemma poisson_phased {χ : ℝ → ℝ} (hχ : Continuous χ) (hs : tsupport χ ⊆ Set.Ioo (-1) 1) {B L : ℝ}
    (hB : ∀ s, |χ s| ≤ B) (hL0 : 0 ≤ L) (hL : ∀ s t, |χ s - χ t| ≤ L * |s - t|) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (θ : ℝ) : ‖phased χ a θ - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • phased χ a (θ + ε * u)‖ ≤
      poissonE B (L + B * |a|) ε / (1 + θ ^ 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  exact norm_sub_poisson_le_sq (continuous_phased hχ a) (fun s => (norm_phased χ a s).trans_le (hB s))
    (by positivity) (norm_phased_sub_le hB hL a) (fun s h => phased_eq_zero hs a h) hε θ

/-- The Poisson approximation of `χ₁χ₂`. -/
lemma poisson_prod {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) (hs : tsupport χ₁ ⊆ Set.Ioo (-1) 1)
    {B L : ℝ} (hB₁ : ∀ s, |χ₁ s| ≤ B) (hB₂ : ∀ s, |χ₂ s| ≤ B) (hL0 : 0 ≤ L)
    (hL₁ : ∀ s t, |χ₁ s - χ₁ t| ≤ L * |s - t|) (hL₂ : ∀ s t, |χ₂ s - χ₂ t| ≤ L * |s - t|) {ε : ℝ} (hε : 0 < ε)
    (θ : ℝ) : ‖((χ₁ θ * χ₂ θ : ℝ) : ℂ) - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ •
      ((χ₁ (θ + ε * u) * χ₂ (θ + ε * u) : ℝ) : ℂ)‖ ≤ poissonE (B * B) (2 * B * L) ε / (1 + θ ^ 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  have hc : Continuous fun s => ((χ₁ s * χ₂ s : ℝ) : ℂ) := Complex.continuous_ofReal.comp (hχ₁.mul hχ₂)
  refine norm_sub_poisson_le_sq (f := fun s => ((χ₁ s * χ₂ s : ℝ) : ℂ)) hc (fun s => ?_) (by positivity)
    (norm_prod_sub_le hB₁ hB₂ hL₁ hL₂) (fun s h => ?_) hε θ
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB₁ s) (hB₂ s) (abs_nonneg _) hB0
  · rw [eq_zero_of_one_le_abs hs h.le, zero_mul, Complex.ofReal_zero]

/-- The Poisson constant from `|a| ≤ X`, `ε ≤ Y ≤ 1 ≤ X`. -/
lemma poissonE_le {B L A ε X Y : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hA : A ≤ X) (hX : 1 ≤ X) (hε0 : 0 ≤ ε)
    (hε : ε ≤ Y) (hY : Y ≤ 1) :
    poissonE B (L + B * A) ε ≤ 5 * (Real.pi⁻¹ * (poissonK * √(2 * B * (L + B))) + 8 * B) * √(X * Y) := by
  have hK := poissonK_nonneg
  have hY0 : 0 ≤ Y := hε0.trans hε
  have h1 : 2 * B * (L + B * A) * ε ≤ (2 * B * (L + B)) * (X * Y) := by
    have h2 : L + B * A ≤ (L + B) * X := by nlinarith only [hB, hL, hA, hX]
    have h3 : 2 * B * (L + B * A) ≤ 2 * B * ((L + B) * X) := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc 2 * B * (L + B * A) * ε ≤ 2 * B * ((L + B) * X) * Y :=
          mul_le_mul h3 hε hε0 (by positivity)
      _ = _ := by ring
  have hs : √(2 * B * (L + B * A) * ε) ≤ √(2 * B * (L + B)) * √(X * Y) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h1
  have hεs : ε ≤ √(X * Y) := by
    refine hε.trans ?_
    rw [Real.le_sqrt hY0 (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (hY.trans hX) hY0
  unfold poissonE
  have hπ : 0 ≤ Real.pi⁻¹ := inv_nonneg.2 Real.pi_pos.le
  have h4 : Real.pi⁻¹ * (poissonK * √(2 * B * (L + B * A) * ε)) ≤
      Real.pi⁻¹ * (poissonK * √(2 * B * (L + B))) * √(X * Y) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hK) hπ).trans_eq ?_
    ring
  have h5 : 8 * B * ε ≤ 8 * B * √(X * Y) := mul_le_mul_of_nonneg_left hεs (by positivity)
  nlinarith only [h4, h5]

end QD.Narrow
