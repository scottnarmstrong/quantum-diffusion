module

public import QD.Defs.Observables.Position
public import QD.Defs.Setting.Boundary
public import QD.Lib.RandomTwo.PosMeasure
public import QD.Lib.CalcEvol
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Proposition 22.3: the position law `π_t` is a probability measure, and its characteristic function

proof of Proposition 22.2 ("The characteristic function of `π_t` at `q` is `Z_H⁻¹ ⟨φ_t, 𝗆_q φ_t⟩`"). The position measure
`∑_x ‖P_x v‖² δ_{x/r}` has mass `‖v‖²` and characteristic function `⟪v, 𝗆_q v⟫` (`QD.Lib.RandomTwo`); `‖φ_t‖² = Z_H` since
`e^{-ir²tH}` is unitary (`QD.Lib.CalcEvol.norm_evol`).
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ENNReal

namespace QD.Wide

variable {M : ℕ}

/-- `π_t` is a probability measure when `Z_H > 0`. -/
lemma isProbabilityMeasure_positionLaw (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {χ : ℝ → ℝ} {E δ r t : ℝ}
    {ψ : Hil M} (hZ : 0 < filterMass Φ χ E δ ψ) : IsProbabilityMeasure (positionLaw Φ χ E δ r t ψ) := by
  constructor
  rw [positionLaw, Measure.smul_apply, QD.Lib.RandomTwo.posMeasure_univ, filteredState,
    QD.Lib.CalcEvol.norm_evol hAlg hΦ, smul_eq_mul, ← filterMass]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top

/-- **The characteristic function of `π_t`**: `Z_H⁻¹ ⟪φ_t, 𝗆_q φ_t⟫`. -/
lemma charFun_positionLaw {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (χ : ℝ → ℝ) (E δ r t : ℝ) (ψ : Hil M) (q : R3)
    (hZ : 0 < filterMass Φ χ E δ ψ) :
    charFun (positionLaw Φ χ E δ r t ψ) q = ((filterMass Φ χ E δ ψ)⁻¹ : ℝ) *
      ⟪filteredState Φ χ E δ r t ψ, phaseMultiplier M q r (filteredState Φ χ E δ r t ψ)⟫_ℂ := by
  rw [charFun_apply, positionLaw, integral_smul_measure, ← charFun_apply, QD.Lib.RandomTwo.charFun_posMeasure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, Complex.real_smul]

end QD.Wide
