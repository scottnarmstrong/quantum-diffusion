module

public import QD.Proofs.M8Square.PhiCalc
public import QD.Proofs.M8Square.Drift

/-!
# Lemma 13.10: the drift of `b + C_f Q_f` at one state, from the estimates of its parts

proof of Lemma 13.10. The drift of `φ(t, X_t) = b + C_f Q_f` (`driftV` of `PhiCalc`) at a state with
`X = X⁺`, drift `D = X K X + X_res` (`K = S` symmetric) and noises `N ι`, and with `a - s = h⁻²`, splits into
* the drift `b(D)` of `b`;
* `-(‖q₁‖² + ‖q₂‖²)` (the derivative of `h⁻²`), with `q₁ = X f`, `q₂ = Xᵀ f`;
* `h⁻²(2 Re⟨q₁, X K q₁⟩ + 2 Re⟨q₁, X_res f⟩ + (transposes) + ∑_ι (‖N_ι f‖² + ‖N_ιᵀ f‖²))` (`sqForm_split`).
`driftV_le` bounds it by `2A · 32 E²/h⁴ + (1 + 10A) β h² b` from the walk bound `‖X K q_i‖ ≤ μh²‖q_i‖ + E`, the residual box bound
`‖X_res f‖ + ‖X_resᵀ f‖ ≤ β h³ √(b + Q_f)`, the bracket rates `≤ β h⁴ (b + Q_f)` and the drift of `b`, `b(D) ≤ A h² Q_f + β h² b`
((13.28)), through `drift_Qf_le` and `drift_total_le` of `Drift`.
-/

public section

open scoped Matrix

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Cauchy–Schwarz for `Re⟨u, v⟩`. -/
lemma re_star_dotProduct_le (u v : Λ → ℂ) :
    (star u ⬝ᵥ v).re ≤ QD.Lib.Approx.l2S u * QD.Lib.Approx.l2S v := by
  have h := re_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ Λ) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  exact h

/-- `sqForm f X (X K X + X_res)` with `Kᵀ = K`, split into the walk and the residual terms of `q₁ = X f` and `q₂ = Xᵀ f`. -/
lemma sqForm_split (f : Λ → ℂ) (X K Xr : Matrix Λ Λ ℂ) (hK : Kᵀ = K) :
    sqForm f (Matrix.of.symm X) (Matrix.of.symm (X * K * X + Xr)) =
      ((star (X *ᵥ f) ⬝ᵥ (X *ᵥ (K *ᵥ (X *ᵥ f)))).re + (star (X *ᵥ f) ⬝ᵥ (Xr *ᵥ f)).re) +
      ((star (Xᵀ *ᵥ f) ⬝ᵥ (Xᵀ *ᵥ (K *ᵥ (Xᵀ *ᵥ f)))).re + (star (Xᵀ *ᵥ f) ⬝ᵥ (Xrᵀ *ᵥ f)).re) := by
  rw [sqForm_apply]
  simp only [Equiv.apply_symm_apply]
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hK, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re]
  simp only [← Matrix.mulVec_mulVec]

/-- `‖v‖₂² = euclidNormSq v`. -/
lemma l2S_sq_eq (v : Λ → ℂ) : QD.Lib.Approx.l2S v ^ 2 = QD.M3.euclidNormSq v := by
  rw [QD.Lib.Approx.l2S_sq, QD.M3.euclidNormSq]

/-- **The drift of `b + C_f Q_f` at one state** (proof of Lemma 13.10), `C_f = 2A`, from the bounds of its parts (see the
module
docstring). Here `b = b(X)` and `Q = h⁻² sqForm(X, X)`. -/
theorem driftV_le {κ : Type*} [Fintype κ] (f : Λ → ℂ) (X K Xr : Matrix Λ Λ ℂ) (hK : Kᵀ = K) (N : κ → Matrix Λ Λ ℂ)
    {A a s h μ β E : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (has : a - s = (h ^ 2)⁻¹) (hμ : μ ≤ 1 / 16) (hβ : 0 ≤ β)
    (hβ' : β ≤ 1 / 16) (hb : 0 ≤ massL f (Matrix.of.symm X))
    (hW₁ : QD.Lib.Approx.l2S (X *ᵥ (K *ᵥ (X *ᵥ f))) ≤
      μ * h ^ 2 * QD.Lib.Approx.l2S (X *ᵥ f) + E)
    (hW₂ : QD.Lib.Approx.l2S (Xᵀ *ᵥ (K *ᵥ (Xᵀ *ᵥ f))) ≤
      μ * h ^ 2 * QD.Lib.Approx.l2S (Xᵀ *ᵥ f) + E)
    (hR : QD.Lib.Approx.l2S (Xr *ᵥ f) + QD.Lib.Approx.l2S (Xrᵀ *ᵥ f) ≤
      β * h ^ 3 * √(massL f (Matrix.of.symm X) + (h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X)))
    (hB : ∑ ι, sqForm f (Matrix.of.symm (N ι)) (Matrix.of.symm (N ι)) ≤
      β * h ^ 4 * (massL f (Matrix.of.symm X) + (h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X)))
    (hdb : massL f (Matrix.of.symm (X * K * X + Xr)) ≤
      A * h ^ 2 * ((h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X)) +
        β * h ^ 2 * massL f (Matrix.of.symm X)) :
    driftV f (2 * A) a s (Matrix.of.symm X) (Matrix.of.symm (X * K * X + Xr)) (fun ι => Matrix.of.symm (N ι)) ≤
      2 * A * (32 * E ^ 2 / h ^ 4) + (1 + 10 * A) * β * h ^ 2 * massL f (Matrix.of.symm X) := by
  set b := massL f (Matrix.of.symm X) with hbdef
  set Q := (h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X) with hQdef
  set a₁ := QD.Lib.Approx.l2S (X *ᵥ f)
  set a₂ := QD.Lib.Approx.l2S (Xᵀ *ᵥ f)
  have h2 : (0 : ℝ) < h ^ 2 := pow_pos hh 2
  have hsq : sqForm f (Matrix.of.symm X) (Matrix.of.symm X) = a₁ ^ 2 + a₂ ^ 2 := by
    rw [sqForm_self, Equiv.apply_symm_apply, l2S_sq_eq, l2S_sq_eq]
  have haQ : a₁ ^ 2 + a₂ ^ 2 = h ^ 2 * Q := by
    rw [hQdef, hsq, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
  have hQ : 0 ≤ Q := mul_nonneg (inv_nonneg.2 h2.le) (sqForm_self_nonneg _ _)
  have hβ5 : 5 * β ≤ 5 / 16 := by linarith
  have hRa : ∀ (u v : Λ → ℂ), QD.Lib.Approx.l2S v ≤ β * h ^ 3 * √(b + Q) →
      (star u ⬝ᵥ v).re ≤ QD.Lib.Approx.l2S u * (β * h ^ 3 * √(b + Q)) := fun u v hv =>
    (re_star_dotProduct_le u v).trans (mul_le_mul_of_nonneg_left hv (apply_nonneg _ _))
  have hR₁ := hRa (X *ᵥ f) (Xr *ᵥ f) (le_of_add_le_of_nonneg_left hR (apply_nonneg _ _))
  have hR₂ := hRa (Xᵀ *ᵥ f) (Xrᵀ *ᵥ f) (le_of_add_le_of_nonneg_right hR (apply_nonneg _ _))
  have hWa : ∀ (u v : Λ → ℂ), QD.Lib.Approx.l2S v ≤ μ * h ^ 2 * QD.Lib.Approx.l2S u + E →
      (star u ⬝ᵥ v).re ≤ QD.Lib.Approx.l2S u * (μ * h ^ 2 * QD.Lib.Approx.l2S u + E) := fun u v hv =>
    (re_star_dotProduct_le u v).trans (mul_le_mul_of_nonneg_left hv (apply_nonneg _ _))
  have hdQ := drift_Qf_le hh hμ hβ hβ5 hb hQ (apply_nonneg _ _) (apply_nonneg _ _) haQ
    (hWa _ _ hW₁) (hWa _ _ hW₂) hR₁ hR₂ hB
  have htot := drift_total_le hA hdb hdQ
  refine le_of_eq_of_le ?_ htot
  rw [driftV, sqForm_split f X K Xr hK, has, hsq]
  ring

end QD.M8Square
