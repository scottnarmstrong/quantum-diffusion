module

public import QD.Proofs.Continuation.OppTrans
public import QD.Lib.RelNorm

/-!
# Differences of two data, opposite signs (proof of Proposition 5.9)

The difference of the continued data `𝒴 = T𝒲⁻¹𝒮ᵗX` (Step 3) and of the comparison matrices after the change of transforms
`C_{τ'} = (𝒮⁻¹𝒮')ᵗ(Φ𝒲⁻¹Ψ)(T⁻¹T')` (Step 2) are bounded term by term.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.Continuation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The four-term bound on `[T𝒲⁻¹𝒮ᵗX]`. -/
lemma ydiff_bound {T T₂ P P₂ V V₂ X X₂ : Matrix n n ℂ} {w dV dT dP : ℝ} (hT₂ : ‖T₂‖ ≤ 2) (hP : ‖P‖ ≤ 2)
    (hP₂ : ‖P₂‖ ≤ 2) (hV : ‖V‖ ≤ w) (hV₂ : ‖V₂‖ ≤ w) (hdV : ‖V - V₂‖ ≤ dV) (hdT : ‖T - T₂‖ ≤ dT)
    (hdP : ‖P - P₂‖ ≤ dP) :
    ‖T * V * Pᵀ * X - T₂ * V₂ * P₂ᵀ * X₂‖ ≤
      dT * w * 2 * ‖X‖ + 2 * dV * 2 * ‖X‖ + 2 * w * dP * ‖X‖ + 2 * w * 2 * ‖X - X₂‖ := by
  have e : T * V * Pᵀ * X - T₂ * V₂ * P₂ᵀ * X₂ = (T - T₂) * V * Pᵀ * X + T₂ * (V - V₂) * Pᵀ * X +
      T₂ * V₂ * (P - P₂)ᵀ * X + T₂ * V₂ * P₂ᵀ * (X - X₂) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hw : 0 ≤ w := (norm_nonneg _).trans hV
  have hdT0 : 0 ≤ dT := (norm_nonneg _).trans hdT
  have hdV0 : 0 ≤ dV := (norm_nonneg _).trans hdV
  have hdP0 : 0 ≤ dP := (norm_nonneg _).trans hdP
  have h4 : ∀ A B C Z : Matrix n n ℂ, ‖A * B * C * Z‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖Z‖ := fun A B C Z =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((h4 _ _ _ _).trans ?_) ((h4 _ _ _ _).trans ?_))) ((h4 _ _ _ _).trans ?_))) ((h4 _ _ _ _).trans ?_))
  · rw [norm_transpose]
    gcongr
  · rw [norm_transpose]
    gcongr
  · rw [norm_transpose]
    gcongr
  · rw [norm_transpose]
    gcongr

omit [DecidableEq n] in
/-- The relative norm of `[Bᵗ G A]`. -/
lemma relNorm_change_le {E G G₂ A A₂ B B₂ : Matrix n n ℂ} {g lg ka kb da db : ℝ} (hg : 0 ≤ g) (hlg : 0 ≤ lg)
    (hka : 0 ≤ ka) (hkb : 0 ≤ kb) (hda : 0 ≤ da) (hdb : 0 ≤ db)
    (hGG : relNorm E (G - G₂) ≤ ENNReal.ofReal g) (hG₂ : relNorm E G₂ ≤ ENNReal.ofReal lg)
    (hA : ∀ w, qf E (A *ᵥ w) ≤ ka * qf E w) (hB : ∀ f, qf E (Bᵀᴴ *ᵥ f) ≤ kb * qf E f)
    (hB₂ : ∀ f, qf E (B₂ᵀᴴ *ᵥ f) ≤ kb * qf E f) (hAA : ∀ w, qf E ((A - A₂) *ᵥ w) ≤ da * qf E w)
    (hBB : ∀ f, qf E ((B - B₂)ᵀᴴ *ᵥ f) ≤ db * qf E f) :
    relNorm E (Bᵀ * G * A - B₂ᵀ * G₂ * A₂) ≤ ENNReal.ofReal (kb * ka * g + db * ka * lg + kb * da * lg) := by
  have e : Bᵀ * G * A - B₂ᵀ * G₂ * A₂ = Bᵀ * (G - G₂) * A + (B - B₂)ᵀ * G₂ * A + B₂ᵀ * G₂ * (A - A₂) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans (add_le_add ((QD.Lib.RelNorm.relNorm_add_le _ _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · exact relNorm_sandwich_le hg hkb hka hGG hB hA
  · exact relNorm_sandwich_le hlg hdb hka hG₂ hBB hA
  · exact relNorm_sandwich_le hlg hkb hda hG₂ hB₂ hAA

omit [Fintype n] in
lemma conjTranspose_transpose_sub_one (B : Matrix n n ℂ) : Bᵀᴴ - 1 = (B - 1)ᵀᴴ := by
  rw [Matrix.transpose_sub, Matrix.conjTranspose_sub, Matrix.transpose_one, Matrix.conjTranspose_one]

/-- `T⁻¹(T + aD) = 1 + a T⁻¹D`. -/
lemma inv_mul_add_smul {T D : Matrix n n ℂ} (hT : IsUnit T) (a : ℂ) :
    T⁻¹ * (T + a • D) = 1 + a • (T⁻¹ * D) := by
  rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hT), Matrix.mul_smul]

/-- The difference of the changes of transforms. -/
lemma change_diff_le {T T₂ D D₂ : Matrix n n ℂ} (hT : IsUnit T) (hT₂ : IsUnit T₂) (hTi : ‖T⁻¹‖ ≤ 2)
    (hTi₂ : ‖T₂⁻¹‖ ≤ 2) (a : ℂ) {d k R : ℝ} (hD : ‖D - D₂‖ ≤ d) (hTT : ‖T - T₂‖ ≤ k * d) (hD₂ : ‖D₂‖ ≤ R)
    (hkR : k * R ≤ 1 / 2) :
    ‖T⁻¹ * (T + a • D) - T₂⁻¹ * (T₂ + a • D₂)‖ ≤ ‖a‖ * (4 * d) := by
  rw [inv_mul_add_smul hT, inv_mul_add_smul hT₂, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_inv_mul_sub_le hT hT₂ hTi hTi₂ D D₂).trans ?_) (norm_nonneg _)
  have hd : 0 ≤ d := (norm_nonneg _).trans hD
  have h1 : 4 * ‖T - T₂‖ * ‖D₂‖ ≤ 4 * (k * d) * R :=
    mul_le_mul (mul_le_mul_of_nonneg_left hTT (by norm_num)) hD₂ (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans hTT))
  nlinarith

end QD.Continuation
