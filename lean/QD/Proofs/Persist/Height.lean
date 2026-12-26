module

public import QD.Defs.M1.Shifted
public import QD.Lib.PersistShared
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Persistence: the integral of `h²`

Proposition 8.11 (Step 3: "`∫_{s_in}^{s_ex} h² ds = 2 log(h(s_ex)/h(s_in))`") and (Step 5:
"`∫ h² ds = 2 log 2` over a complete doubling interval"). With `h(u) = (1 - u + η)^{-1/2}`, `h² = (1 - u + η)⁻¹`, so
`∫_{t₁}^{t₂} h² = 2 (log h(t₂) - log h(t₁))`.
-/

public section

namespace QD.Persist

/-- **`∫_{t₁}^{t₂} h² = 2 (log h(t₂) - log h(t₁))`.** -/
lemma integral_heightLength_sq {η t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (hpos : 0 < 1 - t₂ + η) :
    ∫ u in t₁..t₂, heightLength (1 - u) η ^ 2 =
      2 * (Real.log (heightLength (1 - t₂) η) - Real.log (heightLength (1 - t₁) η)) := by
  have hpos1 : 0 < 1 - t₁ + η := by linarith
  have hcongr : Set.EqOn (fun u => heightLength (1 - u) η ^ 2) (fun u => ((1 + η) - u)⁻¹) (Set.uIcc t₁ t₂) := by
    intro u hu
    rw [Set.uIcc_of_le h12] at hu
    have hu' : 0 < 1 - u + η := by linarith [hu.2]
    simp only
    rw [QD.Lib.PersistShared.heightLength_sq hu']
    ring_nf
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) (1 + η),
    integral_inv_of_pos (by linarith) (by linarith), QD.Lib.PersistShared.log_heightLength hpos, QD.Lib.PersistShared.log_heightLength hpos1,
    Real.log_div (by linarith) (by linarith)]
  ring_nf

end QD.Persist
