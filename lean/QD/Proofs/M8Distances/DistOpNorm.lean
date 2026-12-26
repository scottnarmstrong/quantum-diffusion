module

public import QD.Lib.CellAverage
public import QD.Lib.Eigenbasis
public import QD.Lib.RelNormForms

/-!
# Lemma 13.8: the relative norm when `h̃ > 2h`

"If `h̃ > 2h`, then `η_j h² > 3/4`, and the operator bound for the full derivative suffices."

The energy form `ℰ_{τ,a} = (1 - S + a)(1 - S + a + τ)⁻¹` lies above `a/(a + τ)` (`QD.Lib.energyForm_lower`), so
`‖Y‖_{τ,a} ≤ (a + τ)/a · ‖Y‖` (`relNorm_energyForm_le_norm`). For `a = η` and `h̃ > 2h`, i.e. `η > 3τ`
(`QD.M8Distances.ratio_iff`), the factor is below `4/3` (`relNorm_energyForm_le_of_ratio`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Distances

variable {n : Type*} [Fintype n] [DecidableEq n]

open QD.Lib.RelNormForms in
/-- A form above `r > 0` bounds the relative norm by the operator norm: `‖Y‖_Φ ≤ ‖Y‖/r`. -/
lemma relNorm_le_of_lower {Φ : Matrix n n ℂ} {r : ℝ} (hr : 0 < r)
    (hΦ : ∀ f : n → ℂ, r * ∑ x, ‖f x‖ ^ 2 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) (Y : Matrix n n ℂ) :
    relNorm Φ Y ≤ ENNReal.ofReal (‖Y‖ / r) := by
  have hnv : ∀ f : n → ℂ, QD.Lib.nv f ≤ formLen Φ f / √r := by
    intro f
    have e : QD.Lib.nv f = √(∑ x, ‖f x‖ ^ 2) := EuclideanSpace.norm_eq (WithLp.toLp 2 f)
    rw [e, le_div_iff₀ (Real.sqrt_pos.2 hr), formLen, ← Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [hΦ f])
  refine relNorm_le_of_norm_form_le (div_nonneg (norm_nonneg _) hr.le) fun f w => ?_
  refine (QD.Lib.dot_le Y f w).trans ?_
  have hsr : √r * √r = r := Real.mul_self_sqrt hr.le
  calc ‖Y‖ * QD.Lib.nv f * QD.Lib.nv w ≤ ‖Y‖ * (formLen Φ f / √r) * (formLen Φ w / √r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hnv f) (norm_nonneg _)) (hnv w) (norm_nonneg (WithLp.toLp 2 w))
          (mul_nonneg (norm_nonneg _) (div_nonneg (formLen_nonneg _ _) (Real.sqrt_nonneg _)))
    _ = ‖Y‖ / r * formLen Φ f * formLen Φ w := by
        rw [show ‖Y‖ * (formLen Φ f / √r) * (formLen Φ w / √r) = ‖Y‖ * formLen Φ f * formLen Φ w / (√r * √r) by ring,
          hsr]
        ring

/-- **The operator bound for the energy form**: `‖Y‖_{τ,a} ≤ (a + τ)/a · ‖Y‖` for `0 ⪯ 1 - S`, `a > 0`, `τ ≥ 0`. -/
lemma relNorm_energyForm_le_norm {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ a : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ)
    (Y : Matrix n n ℂ) : relNorm (energyForm S τ a) Y ≤ ENNReal.ofReal (‖Y‖ * ((a + τ) / a)) := by
  have hr : 0 < a / (a + τ) := div_pos ha (by linarith)
  have h := relNorm_le_of_lower hr (QD.Lib.energyForm_lower hL ha hτ) Y
  rwa [div_div_eq_mul_div, mul_div_assoc] at h

/-- **`h̃ > 2h`**: for `η > 3τ`, `‖Y‖_{τ,η} ≤ (4/3)‖Y‖`. -/
lemma relNorm_energyForm_le_of_ratio {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ η : ℝ} (hτ : 0 ≤ τ)
    (hη : 3 * τ < η) (Y : Matrix n n ℂ) : relNorm (energyForm S τ η) Y ≤ ENNReal.ofReal (4 / 3 * ‖Y‖) := by
  have hη0 : 0 < η := by linarith
  refine (relNorm_energyForm_le_norm hL hη0 hτ Y).trans (ENNReal.ofReal_le_ofReal ?_)
  have hq : (η + τ) / η ≤ 4 / 3 := by
    rw [div_le_iff₀ hη0]; linarith
  nlinarith [norm_nonneg Y]

end QD.M8Distances
