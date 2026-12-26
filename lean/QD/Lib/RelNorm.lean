module

public import QD.Defs.M1.Matrices
public import QD.Defs.Model.Semicircle

/-!
# Library: triangle inequalities for the relative norm and the operator norm

The relative norm `QD.relNorm Φ` is subadditive, and `QD.matOpNorm` satisfies the triangle inequality for differences.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.Lib.RelNorm

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- The triangle inequality for the relative norm. -/
lemma relNorm_add_le (Φ X Y : Matrix σ σ ℂ) : relNorm Φ (X + Y) ≤ relNorm Φ X + relNorm Φ Y := by
  unfold relNorm
  rw [ENNReal.sInf_add]
  refine le_iInf₂ fun b hb => ?_
  rw [ENNReal.add_sInf]
  refine le_iInf₂ fun d hd => sInf_le ?_
  intro f w
  calc ‖star f ⬝ᵥ ((X + Y) *ᵥ w)‖ₑ = ‖star f ⬝ᵥ (X *ᵥ w) + star f ⬝ᵥ (Y *ᵥ w)‖ₑ := by
        rw [Matrix.add_mulVec, dotProduct_add]
    _ ≤ ‖star f ⬝ᵥ (X *ᵥ w)‖ₑ + ‖star f ⬝ᵥ (Y *ᵥ w)‖ₑ := enorm_add_le _ _
    _ ≤ b * ENNReal.ofReal √((star f ⬝ᵥ (Φ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ *ᵥ w)).re) +
          d * ENNReal.ofReal √((star f ⬝ᵥ (Φ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ *ᵥ w)).re) :=
        add_le_add (hb f w) (hd f w)
    _ = (b + d) * ENNReal.ofReal √((star f ⬝ᵥ (Φ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ *ᵥ w)).re) := by
        ring

/-- The triangle inequality for `matOpNorm` of a difference. -/
lemma matOpNorm_sub_le (X Y : Matrix σ σ ℂ) : matOpNorm (X - Y) ≤ matOpNorm X + matOpNorm Y := by
  unfold matOpNorm
  rw [map_sub]
  exact norm_sub_le _ _

end QD.Lib.RelNorm
