module

public import QD.Lib.RelNormForms
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Lemma 10.7: the relative norm decreases when the form increases (horizon `s' = 1`)

At a mesh horizon `s' = 1` (`η > 0`, `τ' = 0`) Steps 2–4 bound the box sum in `ℰ_{τ₁,η}` with `τ₁ > 0`; the last clause of
`M1FloorClaim` gives `ℰ_{0,η} - ℰ_{τ₁,η} ⪰ 0`, and `relNorm_le_of_posSemidef_sub` passes the bound to `ℰ_{0,η}`.
-/

@[expose] public section

open scoped Matrix ENNReal ComplexOrder

namespace QD.M6Relative

variable {n : Type*} [Fintype n]

/-- A larger form gives a smaller relative norm: if `Φ' - Φ ⪰ 0` then `‖Y‖_{Φ'} ≤ e` whenever `‖Y‖_Φ ≤ e`. -/
lemma relNorm_le_of_posSemidef_sub {Φ Φ' Y : Matrix n n ℂ} (hΦ : Matrix.PosSemidef (Φ' - Φ)) {e : ℝ} (he : 0 ≤ e)
    (h : relNorm Φ Y ≤ ENNReal.ofReal e) : relNorm Φ' Y ≤ ENNReal.ofReal e := by
  have hlen : ∀ f : n → ℂ, Lib.RelNormForms.formLen Φ f ≤ Lib.RelNormForms.formLen Φ' f := by
    intro f
    have h0 := hΦ.re_dotProduct_nonneg f
    rw [Matrix.sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at h0
    exact Real.sqrt_le_sqrt (by linarith)
  refine Lib.RelNormForms.relNorm_le_of_norm_form_le he fun f w => ?_
  refine (Lib.RelNormForms.norm_form_le_of_relNorm_le he h f w).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hlen f) he) (hlen w) (Lib.RelNormForms.formLen_nonneg _ _)
    (mul_nonneg he (Lib.RelNormForms.formLen_nonneg _ _))

end QD.M6Relative
