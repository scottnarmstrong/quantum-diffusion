module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QD.Defs.M1.Shifted
public import QD.Lib.BlockRunNumeric

/-!
# Lemma 10.9: numerics of the constants

Eventual smallness in `M` (`exists_small` with `M^{-p}`, `M^{-2}`, `(1 + log M)/M`), the length is at least `1/√2`
(`inv_sqrt_two_le`), `X C^{3/4} ≤ C` once `X⁴ ≤ C`, and the two exponents of the runs against `c M/(1 + log M)`.
-/

@[expose] public section

open Filter Topology

namespace QD.M6Moment

open QD.Lib.BlockRun

/-- `X C^{3/4} ≤ C` once `X⁴ ≤ C`. -/
lemma mul_rpow_three_quarters_le {X C : ℝ} (hX : 0 ≤ X) (h : X ^ 4 ≤ C) : X * C ^ (3 / 4 : ℝ) ≤ C := by
  have hC : 0 ≤ C := (pow_nonneg hX 4).trans h
  have h1 : X ≤ C ^ (1 / 4 : ℝ) := by
    have e : (X ^ 4) ^ (1 / 4 : ℝ) = X := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hX (by norm_num)
    rw [← e]
    exact Real.rpow_le_rpow (pow_nonneg hX 4) h (by norm_num)
  calc X * C ^ (3 / 4 : ℝ) ≤ C ^ (1 / 4 : ℝ) * C ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hC _)
    _ = C := by
        rcases hC.lt_or_eq with hC' | hC'
        · rw [← Real.rpow_add hC']
          norm_num
        · rw [← hC']
          simp

/-- The exponent of the far run. -/
lemma far_exp_le {K₁ CB Cop Cq Cm b M c : ℝ} (hK₁ : 0 < K₁) (hCB : 0 < CB) (hCop : 0 < Cop) (hCq : 0 < Cq)
    (hCm : 0 < Cm) (hb : 0 ≤ b) (hM : 0 < M) (hlog : 0 < 1 + Real.log M)
    (hc : c ≤ 9 * Cm / (128 * K₁ ^ 2 * CB * Cop ^ 4 * Cq * (1 + 2 * b))) :
    2 * Real.exp (-((3 / 4) ^ 2 / (K₁ ^ 2 * (4 * (CB * Cop ^ 4 * Cq / M) / Cm) * ((1 + 2 * b) * (1 + Real.log M)))) /
      2) ≤ 2 * Real.exp (-(c * M / (1 + Real.log M))) := by
  have hk : 0 < 128 * K₁ ^ 2 * CB * Cop ^ 4 * Cq * (1 + 2 * b) := by positivity
  have e : (3 / 4) ^ 2 / (K₁ ^ 2 * (4 * (CB * Cop ^ 4 * Cq / M) / Cm) * ((1 + 2 * b) * (1 + Real.log M))) / 2 =
      9 * Cm / (128 * K₁ ^ 2 * CB * Cop ^ 4 * Cq * (1 + 2 * b)) * (M / (1 + Real.log M)) := by
    field_simp
    ring
  rw [neg_div, e]
  gcongr
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hc (div_nonneg hM.le hlog.le)

/-- The exponent of the near run. -/
lemma near_exp_le {CB Cop Cq Cm cq CqN ℓ M c : ℝ} (hCB : 0 < CB) (hCop : 0 < Cop) (hCq : 0 < Cq) (hCm : 0 < Cm)
    (hcq : 0 < cq) (hCqN : 0 < CqN) (hℓ : 0 ≤ ℓ) (hM : 0 < M) (hlog : 1 ≤ 1 + Real.log M) (hc0 : 0 ≤ c)
    (hc : c ≤ Cm * cq ^ 2 / (128 * CB * Cop ^ 4 * Cq * CqN)) :
    2 * Real.exp (-((Cm * cq / (4 * (1 + ℓ))) ^ 2 / (4 * Cm * (CB * Cop ^ 4 * Cq / M) * CqN / (1 + ℓ) ^ 2)) / 2) ≤
      2 * Real.exp (-(c * M / (1 + Real.log M))) := by
  have hℓ1 : 0 < 1 + ℓ := by linarith
  have e : (Cm * cq / (4 * (1 + ℓ))) ^ 2 / (4 * Cm * (CB * Cop ^ 4 * Cq / M) * CqN / (1 + ℓ) ^ 2) / 2 =
      Cm * cq ^ 2 / (128 * CB * Cop ^ 4 * Cq * CqN) * M := by
    field_simp
    ring
  rw [neg_div, e]
  gcongr
  calc c * M / (1 + Real.log M) ≤ c * M := div_le_self (mul_nonneg hc0 hM.le) hlog
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hM.le

end QD.M6Moment
