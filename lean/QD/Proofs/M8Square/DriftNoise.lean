module

public import QD.Proofs.M8Square.DriftB
public import QD.Proofs.M8Square.DriftSplit
public import QD.Lib.ContinuationMap

/-!
# Lemma 13.10: the positive quadratic variation in the drift of `b`

"The positive quadratic variation in the drift of `b` is at most `C fᵗX⁺SX⁺f ≤ Ch²Q_f` by (6.5) and (6.18) at order
zero applied to `G P_f G^*`." With `G'_ι = -G V'_ι G` (`resolventNoise`; at `G^*` it is `(G'_ι)^*`), `Y = G^* P G`,
`Z = G P G^*`:
* `massL_noise_eq`: `b(𝒳(G'_ι, (G'_ι)^*)) = Re M⁻¹ Tr(Y V'_ι Z V'_ι^*)`;
* `trace_orbDiag_mul`, `q₁_eq`, `q₂_eq`: `M⁻¹ Tr(diag(w) Z) = ∑ₓ wₓ ⟨Z⟩ₓ`, `⟨G P G^*⟩ = q₁`, `⟨G^* P G⟩ = q₂`;
* `massL_noise_le`: from the order-zero bracket `∑_ι V'_ι Z V'_ι^* ≤ C diag(S⟨Z⟩)` (`QD.M2Bracket.Stmt`),
  `∑_ι b(𝒳(G'_ι, (G'_ι)^*)) ≤ C Re⟨q₂, S q₁⟩ ≤ C ‖q₁‖₂ ‖q₂‖₂`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `b(𝒳(G'_ι, (G'_ι)^*))` as the trace `Re M⁻¹ Tr(Y V Z V^*)`. -/
lemma massL_noise_eq (Q : Finset (Fin 3 → ℤ)) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    massL (QD.indicator Q) (Matrix.of.symm (twoRes (-(G * V * G)) (-(G * V * G))ᴴ)) =
      (M : ℝ)⁻¹ * ((Gᴴ * orbProjSet M Q * G) * (V * (G * orbProjSet M Q * Gᴴ) * Vᴴ)).trace.re := by
  have e : (orbProjSet M Q * -(G * V * G) * orbProjSet M Q * (-(G * V * G))ᴴ).trace =
      ((Gᴴ * orbProjSet M Q * G) * (V * (G * orbProjSet M Q * Gᴴ) * Vᴴ)).trace := by
    simp only [Matrix.conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Gᴴ]
    simp only [Matrix.mul_assoc]
  rw [massL_twoRes, e]

/-- `M⁻¹ Tr(diag(w) Z) = ∑ₓ wₓ ⟨Z⟩ₓ`. -/
lemma trace_orbDiag_mul (w : Λ → ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (M : ℂ)⁻¹ * (orbDiag w * Z).trace = ∑ x, w x * siteTrace Z x := by
  simp only [Matrix.trace, Matrix.diag_apply, orbDiag, Matrix.diagonal_mul, Fintype.sum_prod_type, siteTrace,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `q₁ = ⟨G P G^*⟩`. -/
lemma q₁_eq (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) :
    (twoRes G Gᴴ *ᵥ QD.indicator Q) y = siteTrace (G * orbProjSet M Q * Gᴴ) y := by
  have h := QD.Lib.ResidualBox.dot_twoRes_mulVec (Pi.single y 1) (QD.indicator Q) G Gᴴ
  rw [single_one_dotProduct] at h
  rw [h, show orbDiag (Pi.single y 1) * G * orbDiag (QD.indicator Q) * Gᴴ =
    orbDiag (Pi.single y 1) * (G * orbProjSet M Q * Gᴴ) by simp only [Matrix.mul_assoc]; rfl,
    trace_orbDiag_mul]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `q₂ = ⟨G^* P G⟩`. -/
lemma q₂_eq (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q) x = siteTrace (Gᴴ * orbProjSet M Q * G) x := by
  have h := QD.Lib.ResidualBox.dot_twoRes_mulVec (QD.indicator Q) (Pi.single x 1) G Gᴴ
  rw [Matrix.mulVec_single_one, dotProduct_comm] at h
  have e : ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q) x = (twoRes G Gᴴ).col x ⬝ᵥ QD.indicator Q := rfl
  rw [e, h, show orbDiag (QD.indicator Q) * G * orbDiag (Pi.single x 1) * Gᴴ =
    (orbProjSet M Q * G) * (orbDiag (Pi.single x 1) * Gᴴ) by simp only [Matrix.mul_assoc]; rfl,
    Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, trace_orbDiag_mul]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The positive quadratic variation in the drift of `b`** (see the module docstring). -/
lemma massL_noise_le {κ : Type*} [Fintype κ] (S : Matrix Λ Λ ℝ) (hS : ‖cplx S‖ ≤ 1) (Q : Finset (Fin 3 → ℤ))
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (V : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbr : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, V ι * Z * (V ι)ᴴ).PosSemidef) :
    ∑ ι, massL (QD.indicator Q) (Matrix.of.symm (twoRes (-(G * V ι * G)) (-(G * V ι * G))ᴴ)) ≤
      C * (QD.Lib.Approx.l2S (twoRes G Gᴴ *ᵥ QD.indicator Q) *
        QD.Lib.Approx.l2S ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q)) := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q with hPdef
  have hPH : Pᴴ = P := QD.Lib.orbProjSet_conjTranspose Q
  have hPP : P * P = P := QD.Lib.OrbProfileTools.orbProjSet_mul_self Q
  have hY : (Gᴴ * P * G).PosSemidef := by
    have e : Gᴴ * P * G = (P * G)ᴴ * (P * G) := by
      rw [Matrix.conjTranspose_mul, hPH]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hPP]
    rw [e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hZ : (G * P * Gᴴ).PosSemidef := by
    have e : G * P * Gᴴ = (P * Gᴴ)ᴴ * (P * Gᴴ) := by
      rw [Matrix.conjTranspose_mul, hPH, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hPP]
    rw [e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hnn := re_trace_mul_nonneg hY (hbr _ hZ)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum, sub_nonneg] at hnn
  simp only [massL_noise_eq, ← Finset.mul_sum]
  have hM : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hnn hM).trans ?_
  rw [smul_eq_mul, Complex.re_ofReal_mul, mul_left_comm, ← Complex.re_ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Matrix.trace_mul_comm (Gᴴ * P * G), trace_orbDiag_mul]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have e : ∑ x, (cplx S *ᵥ siteTraces (G * P * Gᴴ)) x * siteTrace (Gᴴ * P * G) x =
      star (star ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q)) ⬝ᵥ (cplx S *ᵥ (twoRes G Gᴴ *ᵥ QD.indicator Q)) := by
    rw [star_star, dotProduct_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [q₂_eq]
    congr 2
    funext y
    exact (q₁_eq Q G y).symm
  rw [e]
  refine (re_star_dotProduct_le _ _).trans ?_
  have hs : QD.Lib.Approx.l2S (star ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q)) =
      QD.Lib.Approx.l2S ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q) := by
    simp only [QD.Lib.Approx.l2S_eq, Pi.star_apply, norm_star]
  rw [hs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)
  exact (l2S_mulVec_le _ _).trans (mul_le_of_le_one_left (apply_nonneg _ _) hS)

end QD.M8Square
