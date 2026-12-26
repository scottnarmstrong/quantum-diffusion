module

public import QD.Proofs.M8Square.PhiCalc
public import QD.Proofs.M8Square.Drift
public import QD.Lib.ResidualBox.Basic

/-!
# Lemma 13.10: the drift of `b` through `Υ`

The drift of `X⁺ = 𝒳(G, G^*)` over all roots is `𝒳(GΥG, G^*) + 𝒳(G, G^*Υ'G^*) + ∑_ι 𝒳(G'_ι, (G'_ι)^*)`
(`M3.pairDriftOn`, `Υ' = Υ(G^*)`). Paired with `f = 𝟙_{Λ_obs}` on both sides (`b(·) = massL f`):
* `massL_twoRes`: `b(𝒳(Z, Z')) = Re M⁻¹ Tr(P Z P Z')`, `P = P_f`;
* `massL_driftL_le`, `massL_driftR_le`: the two drift terms are at most `‖Υ‖ δ⁻¹ b` and `‖Υ'‖ δ⁻¹ b` ("bounded by
  `2√b ‖P_f G Υ G P_f‖_{2,M}`", via `norm_trace_drift_le`, the Ward identity with `D ≥ δ`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `b(𝒳(Z, Z')) = Re M⁻¹ Tr(P Z P Z')` for `f = 𝟙_Q`. -/
lemma massL_twoRes (Q : Finset (Fin 3 → ℤ)) (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    massL (QD.indicator Q) (Matrix.of.symm (twoRes Z Z')) =
      (M : ℝ)⁻¹ * (orbProjSet M Q * Z * orbProjSet M Q * Z').trace.re := by
  rw [massL_apply, Equiv.apply_symm_apply, QD.Lib.ResidualBox.dot_twoRes_mulVec, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rfl

/-- The trace of the first drift term is `Tr((PGP)ᴴ (PGΥGP))`. -/
lemma trace_driftL_eq (Q : Finset (Fin 3 → ℤ)) (G Υ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (orbProjSet M Q * (G * Υ * G) * orbProjSet M Q * Gᴴ).trace =
      ((orbProjSet M Q * G * orbProjSet M Q)ᴴ * (orbProjSet M Q * G * Υ * G * orbProjSet M Q)).trace := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q
  have hPH : Pᴴ = P := QD.Lib.orbProjSet_conjTranspose Q
  have hPP : P * P = P := QD.Lib.OrbProfileTools.orbProjSet_mul_self Q
  have e1 : (P * (G * Υ * G) * P * Gᴴ).trace = (G * Υ * G * P * Gᴴ * P).trace := by
    rw [show P * (G * Υ * G) * P * Gᴴ = P * (G * Υ * G * P * Gᴴ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have e2 : (P * G * P)ᴴ * (P * G * Υ * G * P) = (P * Gᴴ * P) * (G * Υ * G * P) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hPP]
  rw [e1, e2, Matrix.trace_mul_comm (P * Gᴴ * P)]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P, hPP]

/-- **The first drift term of `b`**: `b(𝒳(GΥG, G^*)) ≤ ‖Υ‖ δ⁻¹ b`. -/
lemma massL_driftL_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G)
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) (Q : Finset (Fin 3 → ℤ))
    (Υ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    massL (QD.indicator Q) (Matrix.of.symm (twoRes (G * Υ * G) Gᴴ)) ≤ ‖Υ‖ * δ⁻¹ * M8.boxdataMass Q G := by
  rw [massL_twoRes, trace_driftL_eq]
  refine le_trans ?_ (norm_trace_drift_le hδ hD hw₁ hw₂ Q Υ)
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- **The second drift term of `b`**: `b(𝒳(G, G^*Υ'G^*)) ≤ ‖Υ'‖ δ⁻¹ b` (the adjoint of the first form with `Υ'ᴴ`). -/
lemma massL_driftR_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G)
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) (Q : Finset (Fin 3 → ℤ))
    (Υ' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    massL (QD.indicator Q) (Matrix.of.symm (twoRes G (Gᴴ * Υ' * Gᴴ))) ≤ ‖Υ'‖ * δ⁻¹ * M8.boxdataMass Q G := by
  have hPH : (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = orbProjSet M Q := QD.Lib.orbProjSet_conjTranspose Q
  have e : (orbProjSet M Q * G * orbProjSet M Q * (Gᴴ * Υ' * Gᴴ)).trace =
      star (orbProjSet M Q * (G * Υ'ᴴ * G) * orbProjSet M Q * Gᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, show orbProjSet M Q * G * orbProjSet M Q * (Gᴴ * Υ' * Gᴴ) =
      orbProjSet M Q * (G * orbProjSet M Q * (Gᴴ * Υ' * Gᴴ)) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPH, Matrix.mul_assoc]
  have h := massL_driftL_le hδ hD hw₁ hw₂ Q Υ'ᴴ
  rw [massL_twoRes] at h ⊢
  rw [e, Complex.star_def, Complex.conj_re]
  rwa [Matrix.l2_opNorm_conjTranspose] at h

end QD.M8Square
