module

public import QD.Defs.M1.Matrices

/-!
# Library: the relative norm as a bound on the pairing

`QD.relNorm Φ Y ≤ e` exactly when `‖f^* Y w‖ ≤ e ‖f‖_Φ ‖w‖_Φ` for all `f, w`, where `‖f‖_Φ = ⟨f, Φ f⟩^{1/2}`.
-/

public section

open scoped Matrix ENNReal

namespace QD.Lib.RelNormForms

variable {n : Type*} [Fintype n]

/-- The length `⟨f, Φ f⟩^{1/2}` of a vector in the form `Φ`. -/
@[expose] noncomputable def formLen (Φ : Matrix n n ℂ) (f : n → ℂ) : ℝ := √((star f ⬝ᵥ (Φ *ᵥ f)).re)

lemma formLen_nonneg (Φ : Matrix n n ℂ) (f : n → ℂ) : 0 ≤ formLen Φ f := Real.sqrt_nonneg _

/-- A relative norm at most `e` bounds the pairing. -/
lemma norm_form_le_of_relNorm_le {Φ Y : Matrix n n ℂ} {e : ℝ} (he : 0 ≤ e) (h : relNorm Φ Y ≤ ENNReal.ofReal e)
    (f w : n → ℂ) : ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ e * formLen Φ f * formLen Φ w := by
  set a := formLen Φ f with ha
  set b := formLen Φ w with hb
  have hab : 0 ≤ a * b := mul_nonneg (formLen_nonneg _ _) (formLen_nonneg _ _)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set δ' := δ / (a * b + 1) with hδ'
  have hδ'0 : 0 < δ' := div_pos hδ (by linarith)
  have hlt : relNorm Φ Y < ENNReal.ofReal (e + δ') :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨C, hC, hClt⟩ := sInf_lt_iff.1 hlt
  have h1 : ‖star f ⬝ᵥ (Y *ᵥ w)‖ₑ ≤ ENNReal.ofReal (e + δ') * ENNReal.ofReal a * ENNReal.ofReal b :=
    (hC f w).trans (mul_le_mul_left (mul_le_mul_left hClt.le _) _)
  have hpos : 0 ≤ e + δ' := by linarith
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hpos, ← ENNReal.ofReal_mul (mul_nonneg hpos (formLen_nonneg _ _)),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hpos (formLen_nonneg _ _)) (formLen_nonneg _ _))] at h1
  have h2 : δ' * (a * b) ≤ δ := by
    rw [hδ', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linear_combination h1 + h2

/-- A bound on the pairing bounds the relative norm. -/
lemma relNorm_le_of_norm_form_le {Φ Y : Matrix n n ℂ} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ k * formLen Φ f * formLen Φ w) : relNorm Φ Y ≤ ENNReal.ofReal k := by
  refine sInf_le fun f w => ?_
  change _ ≤ ENNReal.ofReal k * ENNReal.ofReal (formLen Φ f) * ENNReal.ofReal (formLen Φ w)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (mul_nonneg hk (formLen_nonneg _ _))]
  exact ENNReal.ofReal_le_ofReal (h f w)

end QD.Lib.RelNormForms
