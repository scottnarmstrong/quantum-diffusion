module

public import QD.Proofs.Critical.Core
public import QD.Proofs.Critical.Algebra

/-!
# Proposition 22.2, Step 3: the two sides as integrals against `π_t` and `ρ_t`

`⟨φ_t, f_r φ_t⟩ = Z_H ∫ f dπ_t` ((1.6); `π_t` is a probability measure since
`e^{-ir²tH}` is unitary), the main term is `𝒵 ∫ f dρ_t` (Parseval for `f = 1`, the Gaussian mixture otherwise), whence
`𝒵 > 0`, `|Z_H/𝒵 - 1| ≤ 2ε` and `|∫ f dπ_t - ∫ f dρ_t| ≤ 2ε`.
-/

@[expose] public section

open MeasureTheory Filter Real UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate ContDiff ComplexOrder

namespace QD.Critical

open QD.Lib.BlockForm QD.Lib.SpreadPlancherel

variable {M : ℕ} {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {E δ : ℝ} {χ : ℝ → ℝ}

lemma norm_filteredState (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ) (r t : ℝ)
    (ψ : Hil M) : ‖filteredState Φ χ E δ r t ψ‖ ^ 2 = filterMass Φ χ E δ ψ := by
  rw [filteredState, QD.Lib.CalcEvol.norm_evol hAlg hΦ, filterMass]

/-- `π_t` is a probability measure. -/
lemma isProbabilityMeasure_positionLaw (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    {r t : ℝ} {ψ : Hil M} (hZ : 0 < filterMass Φ χ E δ ψ) : IsProbabilityMeasure (positionLaw Φ χ E δ r t ψ) := by
  constructor
  rw [positionLaw, Measure.smul_apply, QD.Lib.RandomTwo.posMeasure_univ, norm_filteredState hAlg hΦ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hZ) ENNReal.ofReal_ne_top

/-- `∫ f dπ_t = Z_H⁻¹ ∫ f d(∑_x ‖P_xφ_t‖²δ_{x/r})`. -/
lemma integral_positionLaw {r t : ℝ} {ψ : Hil M} (hZ : 0 < filterMass Φ χ E δ ψ) (f : R3 → ℝ) :
    ∫ x, f x ∂positionLaw Φ χ E δ r t ψ =
      (filterMass Φ χ E δ ψ)⁻¹ * ∫ x, f x ∂posMeasure M (filteredState Φ χ E δ r t ψ) r := by
  rw [positionLaw, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul]

/-- `⟨φ_t, f_r φ_t⟩ = Z_H ∫ f dπ_t` for a measurable `0 ≤ f ≤ 1`. -/
lemma inner_testOp_eq {r t : ℝ} {ψ : Hil M} (hZ : 0 < filterMass Φ χ E δ ψ) {f : R3 → ℝ} (hf : Measurable f)
    (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) :
    ⟪filteredState Φ χ E δ r t ψ, testOp M r f (filteredState Φ χ E δ r t ψ)⟫_ℂ =
      ((filterMass Φ χ E δ ψ * ∫ x, f x ∂positionLaw Φ χ E δ r t ψ : ℝ) : ℂ) := by
  rw [integral_positionLaw hZ, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  exact inner_siteMultiplier_eq_integral _ r hf h0 h1

/-- For `f = 1` the main term is `𝒵` (Parseval). -/
lemma mainTerm_one (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (D : Matrix (Fin 3) (Fin 3) ℝ) (r t : ℝ) (ψ : Hil M)
    (Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ) :
    mainTerm H x₀ l E δ ψ χ Y₀ (heatWeight D (fun _ => 1) r δ t x₀) = spreadMass H x₀ l E δ ψ χ Y₀ := by
  have h1 : ∀ s, heatWeight D (fun _ => 1) r δ t x₀ s = 1 := fun s => QD.Lib.HeatFlowBasics.heatFlow_one D _ _
  simp only [mainTerm, h1, mul_one]
  rw [spreadMass, spreadTransform_eq, spreadPoly_eq]
  exact integral_re_quad hχ hc _ _ _ δ

/-- For `𝒵 > 0` the main term is `𝒵 ∫ f dρ_t`. -/
lemma mainTerm_eq (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (D : Matrix (Fin 3) (Fin 3) ℝ) {r t : ℝ}
    (ψ : Hil M) {Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ} (hY : Y₀.PosSemidef)
    (hδ : 0 ≤ δ) (hZ : 0 < spreadMass H x₀ l E δ ψ χ Y₀) [IsFiniteMeasure (spreadLaw H x₀ l E δ ψ χ Y₀)]
    {f : R3 → ℝ} (hf : Measurable f) (hf1 : ∀ u, |f u| ≤ 1) :
    mainTerm H x₀ l E δ ψ χ Y₀ (heatWeight D f r δ t x₀) =
      spreadMass H x₀ l E δ ψ χ Y₀ * ∫ x, f x ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t := by
  rw [QD.Lib.HeatFlowGauss.integral_spreadComparison H x₀ l E δ ψ χ Y₀ D r t hf hf1,
    integral_spreadLaw H x₀ l E δ ψ hχ hc hY hδ hZ.le, mainTerm]
  have hπ : 0 < π := Real.pi_pos
  field_simp
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [heatWeight, one_div, mul_comm δ (r ^ 2)]

end QD.Critical
