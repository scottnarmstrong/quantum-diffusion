module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lemma 10.10, Step 2: the drift of the level is nonpositive above `C_op/4` on the far interval (proof of Lemma 10.10)

On the far interval Lemma 10.8 and (10.7) allow `c² v₁ ≤ C_B C_op² h²`, `c² S ≤ C_B C_op⁴ C_P h²/M` (with
`f*f ≤ C_P h² f` and `c² f = 1`), `‖𝒲‖ ≤ C_q M⁻² h² p` (so `c ‖𝒲‖ ≤ C_q h²/M²`, `c p = 1`), `m = C_mom`, and
`∂_s log p ≥ q h²/8`. Above `λ ≥ C_op/4` the negative term `-(q h²/8)(λ - C_op/16) ≤ -(3q/128) C_op h²` beats the rest of the
bound of `point_drift`, which is `h² (C_q/M² + 96 C_B C_op + 192 C_B C_P C_op³/M + 384·32⁸ C_B C_P C_mom⁴/C_op⁵)`, once
`q ≥ 128(32 C_B + 1)` and the last three terms other than `96 C_B C_op` are at most `3 C_op` (`far_drift_nonpos`).
-/

public section

namespace QD.M6Pole

/-- The remainder of `point_drift` with the far bounds, in closed form. -/
lemma far_rest_eq {Cop CB CP Cm Mr h : ℝ} (hCop : 0 < Cop) (hM : 0 < Mr) :
    (3 / 2) * ((2 / (Cop / 16)) * (2 * (CB * Cop ^ 2 * h ^ 2) + 2 * (2 * (CB * Cop ^ 4 * CP * h ^ 2 / Mr))) +
      4 * (2 * (CB * Cop ^ 4 * CP * h ^ 2 / Mr)) * (2 * Mr * Cm ^ 4 * (2 / (Cop / 16)) ^ 8 / (Cop / 16))) =
      h ^ 2 * (96 * CB * Cop + 192 * CB * CP * Cop ^ 3 / Mr + 384 * 32 ^ 8 * CB * CP * Cm ^ 4 / Cop ^ 5) := by
  field_simp
  ring

/-- **The far drift of the level is nonpositive above `C_op/4`.** -/
theorem far_drift_nonpos {q Cop CB CP Cq Cm Mr h d lam c p v₁ S nD : ℝ} (hCop : 16 < Cop) (hM : 0 < Mr)
    (hc : 0 ≤ c) (hcp : c * p = 1)
    (hd : q * h ^ 2 / 8 ≤ d) (hq0 : 0 ≤ q) (hlam : Cop / 4 ≤ lam)
    (hv : c ^ 2 * v₁ ≤ CB * Cop ^ 2 * h ^ 2) (hS : c ^ 2 * S ≤ CB * Cop ^ 4 * CP * h ^ 2 / Mr)
    (hnD : nD ≤ Cq / Mr ^ 2 * (h ^ 2 * p)) (hq : 128 * (32 * CB + 1) ≤ q)
    (hsmall : Cq / Mr ^ 2 + 192 * CB * CP * Cop ^ 3 / Mr + 384 * 32 ^ 8 * CB * CP * Cm ^ 4 / Cop ^ 5 ≤ 3 * Cop) :
    -(d * (lam - Cop / 16)) + c * nD +
      (3 / 2) * ((2 / (Cop / 16)) * (2 * (c ^ 2 * v₁) + 2 * (2 * (c ^ 2 * S))) +
        4 * (2 * (c ^ 2 * S)) * (2 * Mr * Cm ^ 4 * (2 / (Cop / 16)) ^ 8 / (Cop / 16))) ≤ 0 := by
  have hCop0 : 0 < Cop := by linarith
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  have h1 : -(d * (lam - Cop / 16)) ≤ -(q * h ^ 2 / 8 * (3 * Cop / 16)) := by
    have : q * h ^ 2 / 8 * (3 * Cop / 16) ≤ d * (lam - Cop / 16) :=
      mul_le_mul hd (by linarith) (by linarith) ((by positivity : 0 ≤ q * h ^ 2 / 8).trans hd)
    linarith
  have h2 : c * nD ≤ Cq / Mr ^ 2 * h ^ 2 := by
    calc c * nD ≤ c * (Cq / Mr ^ 2 * (h ^ 2 * p)) := mul_le_mul_of_nonneg_left hnD hc
      _ = Cq / Mr ^ 2 * h ^ 2 * (c * p) := by ring
      _ = Cq / Mr ^ 2 * h ^ 2 := by rw [hcp, mul_one]
  have h3 : (3 / 2) * ((2 / (Cop / 16)) * (2 * (c ^ 2 * v₁) + 2 * (2 * (c ^ 2 * S))) +
        4 * (2 * (c ^ 2 * S)) * (2 * Mr * Cm ^ 4 * (2 / (Cop / 16)) ^ 8 / (Cop / 16))) ≤
      (3 / 2) * ((2 / (Cop / 16)) * (2 * (CB * Cop ^ 2 * h ^ 2) + 2 * (2 * (CB * Cop ^ 4 * CP * h ^ 2 / Mr))) +
        4 * (2 * (CB * Cop ^ 4 * CP * h ^ 2 / Mr)) * (2 * Mr * Cm ^ 4 * (2 / (Cop / 16)) ^ 8 / (Cop / 16))) := by
    gcongr
  rw [far_rest_eq hCop0 hM] at h3
  have h4 : h ^ 2 * (Cq / Mr ^ 2 + 192 * CB * CP * Cop ^ 3 / Mr + 384 * 32 ^ 8 * CB * CP * Cm ^ 4 / Cop ^ 5) ≤
      h ^ 2 * (3 * Cop) := mul_le_mul_of_nonneg_left hsmall hh
  have h5 : h ^ 2 * (128 * (32 * CB + 1)) * Cop ≤ h ^ 2 * q * Cop :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hh) hCop0.le
  nlinarith

end QD.M6Pole
