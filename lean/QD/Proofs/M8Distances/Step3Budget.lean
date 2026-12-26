module

public import QD.Proofs.M8Distances.Step3Num
public import QD.Proofs.M8Distances.Step3KCorr

/-!
# Lemma 13.8, Step 3 (numerics): the distance budget at the comparison horizon

At the comparison horizon `s₁ = min(s', c'')` the distances must be `≤ T' = ℓ_in^{-0.014}/(C_f K_corr)`, so that the far
step (`farOpp_of_near`, `farSame_of_near`, one factor `C_f ≥ 1`) gives `≤ ℓ_in^{-0.014}/K_corr` at `s'`
(`mul_target_far`). The shares (`dist_budget`): the diagonal blocks `δ = ℓ_in^{-0.02}/(2K_corr)` (the block bound of
`CIntervalBound`) with the factor `1 + C` of `distOpp_horizon_le`, the continued pair `β_Y = ℓ_in^{-0.018}`
(`incrementBound_le`), the `C°` term `β_C = ℓ_in^{-0.014}/(3C_f K_corr)` (`circLoc_numerics` at `C_f C₂`, or `4/3 ℓ_in^{-0.018}`
from `circ_tail` and `gap_ratio_le` when `h̃ > 2h`). The far reduction: `lt_div_of_lt_mul`, `ofReal_lt_div_of_lt_mul`.
-/

@[expose] public section

namespace QD.M8Distances

/-- **The distance budget**. See the module docstring. -/
lemma dist_budget {C Cf Cvol : ℝ} (hC : 0 ≤ C) (hCf : 1 ≤ Cf) (hCvol : 0 ≤ Cvol) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → 1 ≤ ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol →
      (1 + C) * (ℓin ^ (-0.02 : ℝ) / (2 * kCorr ℓ ℓin)) + ℓin ^ (-0.018 : ℝ) +
          ℓin ^ (-0.014 : ℝ) / (3 * Cf * kCorr ℓ ℓin) ≤ ℓin ^ (-0.014 : ℝ) / (Cf * kCorr ℓ ℓin) ∧
        4 / 3 * ℓin ^ (-0.018 : ℝ) ≤ ℓin ^ (-0.014 : ℝ) / (3 * Cf * kCorr ℓ ℓin) ∧
        ℓin ^ (-0.018 : ℝ) ≤ ℓin ^ (-0.014 : ℝ) / (Cf * kCorr ℓ ℓin) := by
  have hCf0 : 0 < Cf := by linarith
  obtain ⟨L₁, hL₁, h₁⟩ := const_mul_rpow_le (C := 3 * Cf * (1 + C) / 2) (by positivity)
    (show (-0.02 : ℝ) < -0.014 by norm_num)
  obtain ⟨L₂, hL₂, h₂⟩ := rpow_absorb_kCorr (C := 3 * Cf) (a := 0.018) (b := 0.014) (by positivity) hCvol (by norm_num)
  obtain ⟨L₃, hL₃, h₃⟩ := rpow_absorb_kCorr (C := 4 * Cf) (a := 0.018) (b := 0.014) (by positivity) hCvol (by norm_num)
  refine ⟨max L₁ (max L₂ L₃), le_max_of_le_left hL₁, fun ℓin ℓ hL hℓ hℓ2 => ?_⟩
  have hL1 : L₁ ≤ ℓin := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ ℓin := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : L₃ ≤ ℓin := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hℓ0 : 0 < ℓin := by linarith
  set K : ℝ := (kCorr ℓ ℓin : ℝ) with hKdef
  set x := ℓin ^ (-0.02 : ℝ)
  set y := ℓin ^ (-0.018 : ℝ)
  set w := ℓin ^ (-0.014 : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hy : 0 ≤ y := Real.rpow_nonneg hℓ0.le _
  have e3 : w / (3 * Cf * K) = w / K / (3 * Cf) := by rw [div_div, mul_comm K]
  have eC : w / (Cf * K) = w / K / Cf := by rw [div_div, mul_comm K]
  have h3 : (0 : ℝ) < 3 * Cf := by positivity
  -- the diagonal share
  have hδ : (1 + C) * (x / (2 * K)) ≤ w / (3 * Cf * K) := by
    have e : (1 + C) * (x / (2 * K)) = (1 + C) / 2 * x / K := by ring
    have e' : w / (3 * Cf * K) = w / (3 * Cf) / K := by rw [div_div]
    rw [e, e']
    refine div_le_div_of_nonneg_right ?_ hK
    rw [le_div_iff₀ h3]
    calc (1 + C) / 2 * x * (3 * Cf) = 3 * Cf * (1 + C) / 2 * x := by ring
      _ ≤ w := h₁ ℓin hL1
  -- the continued pair share
  have hY3 : y ≤ w / (3 * Cf * K) := by
    rw [e3, le_div_iff₀ h3]
    calc y * (3 * Cf) = 3 * Cf * y := by ring
      _ ≤ w / K := h₂ ℓin ℓ hL2 hℓ hℓ2
  have hsum : w / (3 * Cf * K) + w / (3 * Cf * K) + w / (3 * Cf * K) = w / (Cf * K) := by
    rw [e3, eC]; field_simp; ring
  refine ⟨by linarith, ?_, by linarith⟩
  rw [e3, le_div_iff₀ h3]
  calc 4 / 3 * y * (3 * Cf) = 4 * Cf * y := by ring
    _ ≤ w / K := h₃ ℓin ℓ hL3 hℓ hℓ2

/-- **The far step at the budget**: `C_f · ℓ_in^{-0.014}/(C_f K_corr) = ℓ_in^{-0.014}/K_corr`. -/
lemma mul_target_far {Cf w K : ℝ} (hCf : Cf ≠ 0) : Cf * (w / (Cf * K)) = w / K := by
  rw [mul_div_assoc', mul_div_mul_left _ _ hCf]

/-- The far reduction, `ENNReal` form: `ofReal T < ofReal C · d` with `C > 0` gives `ofReal (T / C) < d`. -/
lemma ofReal_lt_div_of_lt_mul {T C : ℝ} {d : ENNReal} (hC : 0 < C) (h : ENNReal.ofReal T < ENNReal.ofReal C * d) :
    ENNReal.ofReal (T / C) < d := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : ENNReal.ofReal C * d ≤ ENNReal.ofReal C * ENNReal.ofReal (T / C) := by gcongr
  rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne'] at h1
  exact absurd (h.trans_le h1) (lt_irrefl _)

end QD.M8Distances
