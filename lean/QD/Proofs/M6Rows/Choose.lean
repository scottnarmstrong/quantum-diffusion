module

public import QD.Proofs.M6Rows.Numeric
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 10.11: the choice of `ϱ`, then of `M₀` ("`ϱ → ∞`")

First `ϱ ≥ 1` makes the terms `ϱ^{-1/2}` and `ϱ^{-ϑ}` at most `ε/4`; then `M₀` makes the terms with `ε₁ = C_q M^{-0.52}(1 + log M)`
and `e = M^{-0.49}` at most `ε/4`, using `log M ≤ 50 M^{0.02}`.
-/

@[expose] public section

open Filter Topology

namespace QD.M6Rows

/-- The terms of `bnd` that do not involve `M`, and those that do. -/
lemma bnd_eq (k : Consts) (ε₁ e ϱ : ℝ) :
    k.bnd ε₁ e ϱ = ε₁ * (√k.Cf * Real.exp ((k.Cpos * k.Cf + 1 + k.Cc) * ϱ ^ 2)) +
      e * (ϱ ^ 2 * (k.Cpos * √k.Cf * k.Cc) + (1 + k.Cpos * k.Cf) / k.c₀ * (k.CK * √k.Cf)) +
      ((k.Cpos + k.CK) * √k.Cf * (√ϱ)⁻¹ + 2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * ϱ ^ (-k.ϑ)) := by
  unfold Consts.bnd
  ring

/-- **The choice of `ϱ`.** -/
lemma choose_rho {T₂ T₅ ϑ ε : ℝ} (hϑ : 0 < ϑ) (hε : 0 < ε) :
    ∃ ϱ : ℝ, 1 ≤ ϱ ∧ T₂ * (√ϱ)⁻¹ + T₅ * ϱ ^ (-ϑ) ≤ ε / 4 := by
  have h1 : Tendsto (fun ϱ : ℝ => T₂ * (√ϱ)⁻¹ + T₅ * ϱ ^ (-ϑ)) atTop (𝓝 (T₂ * 0 + T₅ * 0)) :=
    (Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul T₂).add ((tendsto_rpow_neg_atTop hϑ).const_mul T₅)
  rw [mul_zero, mul_zero, add_zero] at h1
  exact ((h1.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).and (eventually_ge_atTop 1)).exists.imp
    fun ϱ h => ⟨h.2, h.1⟩

/-- `C_q x^{-0.52} (1 + log x) ≤ 51 C_q x^{-0.49}` for `x ≥ 1`. -/
lemma forcing_le {Cq x : ℝ} (hCq : 0 ≤ Cq) (hx : 1 ≤ x) :
    Cq * x ^ (-0.52 : ℝ) * (1 + Real.log x) ≤ 51 * Cq * x ^ (-0.49 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hl : Real.log x ≤ x ^ (0.02 : ℝ) / 0.02 := Real.log_le_rpow_div hx0.le (by norm_num)
  have h1 : x ^ (-0.52 : ℝ) ≤ x ^ (-0.49 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h2 : x ^ (-0.52 : ℝ) * x ^ (0.02 : ℝ) ≤ x ^ (-0.49 : ℝ) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h3 : 0 ≤ x ^ (-0.52 : ℝ) := by positivity
  have h4 : x ^ (-0.52 : ℝ) * (1 + Real.log x) ≤ 51 * x ^ (-0.49 : ℝ) := by
    have : x ^ (-0.52 : ℝ) * Real.log x ≤ x ^ (-0.52 : ℝ) * (x ^ (0.02 : ℝ) / 0.02) :=
      mul_le_mul_of_nonneg_left hl h3
    have e : x ^ (-0.52 : ℝ) * (x ^ (0.02 : ℝ) / 0.02) = 50 * (x ^ (-0.52 : ℝ) * x ^ (0.02 : ℝ)) := by ring
    rw [mul_add, mul_one]
    linarith
  calc Cq * x ^ (-0.52 : ℝ) * (1 + Real.log x) = Cq * (x ^ (-0.52 : ℝ) * (1 + Real.log x)) := by ring
    _ ≤ Cq * (51 * x ^ (-0.49 : ℝ)) := mul_le_mul_of_nonneg_left h4 hCq
    _ = 51 * Cq * x ^ (-0.49 : ℝ) := by ring

/-- **The choice of `M₀`**: eventually `M^{-0.49} ≤ δ`. -/
lemma eventually_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ M : ℕ in atTop, 1 ≤ (M : ℝ) ∧ (M : ℝ) ^ (-0.49 : ℝ) ≤ δ := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.49)).comp tendsto_natCast_atTop_atTop
  refine ((h.eventually (ge_mem_nhds hδ)).and (eventually_ge_atTop 1)).mono fun M hM => ⟨by exact_mod_cast hM.2, ?_⟩
  exact hM.1

end QD.M6Rows
