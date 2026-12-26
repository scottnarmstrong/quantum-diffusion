module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Persistence: the normalized form of the comparison on one piece

Proposition 8.11 ((8.32)). The outcome of `QD.Persist.piece_inst` is the unnormalized
comparison `X_t ≤ X_a + c_f (Ξ_t - Ξ_a) + Ξ_t I + 2xΞ_t`; divided by `Ξ_t > 0` it is the comparison of the normalized test
`Y = X/Ξ` in the form of `QD.Persist.telescope`: `Y_t ≤ (Ξ_a/Ξ_t) Y_a + c_f (1 - Ξ_a/Ξ_t) + I + 2x`. A drift bound
`D ≤ B Ξ` with `B ≤ c_f r + e` is the drift hypothesis of `QD.Persist.piece_inst`.
-/

public section

namespace QD.Persist

/-- **The comparison, normalized.** -/
lemma comparison_div {X₀ X₁ Ξa Ξt cf I x : ℝ} (ha : 0 < Ξa) (ht : 0 < Ξt)
    (h : X₁ ≤ X₀ + cf * (Ξt - Ξa) + Ξt * I + 2 * x * Ξt) :
    X₁ / Ξt ≤ Ξa / Ξt * (X₀ / Ξa) + cf * (1 - Ξa / Ξt) + I + 2 * x := by
  have e : Ξa / Ξt * (X₀ / Ξa) + cf * (1 - Ξa / Ξt) + I + 2 * x =
      (X₀ + cf * (Ξt - Ξa) + Ξt * I + 2 * x * Ξt) / Ξt := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h ht.le

/-- **The drift hypothesis from a normalized drift bound.** -/
lemma drift_of_bound {D B cn ξ cf r e : ℝ} (hΞ : 0 ≤ cn * ξ) (hD : D ≤ B * (cn * ξ)) (hB : B ≤ cf * r + e) :
    D ≤ cn * ξ * (cf * r + e) := by
  calc D ≤ B * (cn * ξ) := hD
    _ ≤ (cf * r + e) * (cn * ξ) := mul_le_mul_of_nonneg_right hB hΞ
    _ = cn * ξ * (cf * r + e) := mul_comm _ _

/-- **The bracket hypothesis from a normalized bracket bound.** -/
lemma bracket_of_bound {Q v cn ξ : ℝ} (hQ : Q ≤ v * (cn * ξ) ^ 2) : Q ≤ (cn * ξ) ^ 2 * v := by
  rwa [mul_comm] at hQ

end QD.Persist
