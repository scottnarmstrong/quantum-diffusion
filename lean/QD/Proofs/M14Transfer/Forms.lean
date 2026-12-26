module

public import QD.Proofs.M14Transfer.Linear
public import QD.Defs.M1.Shifted
public import QD.Lib.ShiftedArg

/-!
# Lemma 19.9, Step 2: the two Ward identities

`‖G^sc v‖ = ‖[Id + G^sc (G_{s_J}(E)⁻¹ - (G^sc)⁻¹)] G_{s_J}(E) v‖`, and by the two Ward
identities `Im G_{s_J}(E) ⪰ c J^{-3ν₀} Im G^sc`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M14Transfer

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The comparison of the forms of `Im (H - z)⁻¹` and `Im G_s(E)` through the Ward identities: `δ₁` is a lower bound of the
imaginary weight of `G_s(E)` and `δ₂` a bound of `G_s(E)⁻¹ - (H - z)`. -/
lemma form_compare {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s E : ℝ)
    (g : Λ → ℂ) (hu : IsUnit (shiftedArg H S s E g)) (z : ℂ) (hz : 0 < z.im) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hd : ∀ x, δ₁ ≤ (1 - s) * (S *ᵥ fun y => (g y).im) x)
    (hdiff : matOpNorm (shiftedArg H S s E g - (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))) ≤ δ₂)
    (v : Λ × Fin M → ℂ) :
    δ₁ * qf (matImPart (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹) v ≤
      z.im * (1 + δ₂ / z.im) ^ 2 * qf (matImPart (shiftedResolvent H S s E g)) v := by
  set A := shiftedArg H S s E g with hA
  set B := H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) with hB
  have huB : IsUnit B := QD.Lib.HermitianResolvent.isUnit_sub_smul_one hH hz.ne'
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hdetB := (Matrix.isUnit_iff_isUnit_det _).1 huB
  have hBnorm : matOpNorm B⁻¹ ≤ z.im⁻¹ := by
    have h := QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hH hz.ne'
    rwa [abs_of_pos hz] at h
  have hδ₂ : 0 ≤ δ₂ := (norm_nonneg _).trans hdiff
  -- the two Ward identities
  have hwardB : qf (matImPart B⁻¹) v = z.im * vecNorm2 (B⁻¹ *ᵥ v) ^ 2 := by
    have hsub : B - Bᴴ = (-(2 * Complex.I)) • orbDiag (σ := Λ) (M := M) (fun _ => (z.im : ℂ)) := by
      have e : orbDiag (σ := Λ) (M := M) (fun _ => (z.im : ℂ)) = (z.im : ℂ) • 1 := by
        rw [orbDiag, Matrix.smul_one_eq_diagonal]
      have h1 := Complex.sub_conj z
      rw [e, smul_smul, hB, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq,
        sub_sub_sub_cancel_left, ← sub_smul, Complex.star_def]
      congr 1
      push_cast at h1
      linear_combination -h1
    rw [qf_ward B (fun _ => z.im) huB hsub v, QD.Lib.L1Shells.vecNorm2_sq, Finset.mul_sum]
  have hwardA : δ₁ * vecNorm2 (A⁻¹ *ᵥ v) ^ 2 ≤ qf (matImPart A⁻¹) v := by
    have hsub := QD.Lib.ShiftedArg.arg_sub_conj H hH S s (E : ℂ) g
    rw [qf_ward A _ hu hsub v, QD.Lib.L1Shells.vecNorm2_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Complex.ofReal_im, zero_add]
    exact hd p.1
  -- the comparison of the two vectors
  have hvec : vecNorm2 (B⁻¹ *ᵥ v) ≤ (1 + δ₂ / z.im) * vecNorm2 (A⁻¹ *ᵥ v) := by
    have e : B⁻¹ *ᵥ v = A⁻¹ *ᵥ v + B⁻¹ *ᵥ ((A - B) *ᵥ (A⁻¹ *ᵥ v)) := by
      have h1 : A *ᵥ (A⁻¹ *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      have h2 : B⁻¹ *ᵥ (B *ᵥ (A⁻¹ *ᵥ v)) = A⁻¹ *ᵥ v := by
        rw [Matrix.mulVec_mulVec _ B⁻¹, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub, h1, h2, add_sub_cancel]
    have h3 : vecNorm2 (B⁻¹ *ᵥ ((A - B) *ᵥ (A⁻¹ *ᵥ v))) ≤ z.im⁻¹ * (δ₂ * vecNorm2 (A⁻¹ *ᵥ v)) :=
      (QD.Lib.L1Shells.vecNorm2_mulVec_le _ _).trans (mul_le_mul hBnorm
        ((QD.Lib.L1Shells.vecNorm2_mulVec_le _ _).trans
          (mul_le_mul_of_nonneg_right hdiff (QD.Lib.L1Shells.vecNorm2_nonneg _)))
        (QD.Lib.L1Shells.vecNorm2_nonneg _) (inv_nonneg.2 hz.le))
    rw [e]
    refine (QD.Lib.L1Shells.vecNorm2_add_le _ _).trans ((add_le_add le_rfl h3).trans_eq ?_)
    ring
  change δ₁ * qf (matImPart B⁻¹) v ≤ z.im * (1 + δ₂ / z.im) ^ 2 * qf (matImPart A⁻¹) v
  rw [hwardB]
  have h1 := pow_le_pow_left₀ (QD.Lib.L1Shells.vecNorm2_nonneg _) hvec 2
  have h2 : 0 ≤ z.im * (1 + δ₂ / z.im) ^ 2 := mul_nonneg hz.le (sq_nonneg _)
  calc δ₁ * (z.im * vecNorm2 (B⁻¹ *ᵥ v) ^ 2)
      ≤ δ₁ * (z.im * ((1 + δ₂ / z.im) * vecNorm2 (A⁻¹ *ᵥ v)) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hz.le) hδ₁.le
    _ = z.im * (1 + δ₂ / z.im) ^ 2 * (δ₁ * vecNorm2 (A⁻¹ *ᵥ v) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwardA h2

end QD.M14Transfer
