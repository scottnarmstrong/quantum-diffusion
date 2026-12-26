module

public import QD.Defs.M13.RowsEvent
public import QD.Lib.SolvesConj

/-!
# Lemma 18.7: the resolvent identity paired with the two inputs

"Subtracting the inverses in (2.2) and using the resolvent identity in either order gives
`(G_{s_b}(z₊) - G_{s_b}(z₋))/(2i) = G_{s_b}(z₂) diag(Δ𝟙 + τ_b S v_b) G_{s_b}(z₁)`. Pairing with the two inputs gives
`τ_b Y_{s_b} S v_b = ⟨ψ₂, … ψ₁⟩ - Δ Y_{s_b} 𝟙`."
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.RowsLeading

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `⟨ψ₂, G₂ diag(c) G₁ ψ₁⟩ = ∑_x c_x Y(x)`. -/
lemma pair_orbDiag (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (c : Λ → ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    star ψ₂ ⬝ᵥ ((G₂ * orbDiag c * G₁) *ᵥ ψ₁) = ∑ x, c x * rowVector G₂ G₁ ψ₂ ψ₁ x := by
  have e : (orbDiag c : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = ∑ x, c x • siteProj M x := by
    ext p q
    by_cases h : p = q
    · subst h
      simp [orbDiag, siteProj, Matrix.sum_apply]
    · simp [orbDiag, siteProj, Matrix.sum_apply, h]
  rw [e, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, rowVector]

/-- The difference of the two shifted arguments, at `z₋ = b̄` and at `z₊ = a`. -/
lemma shiftedArg_sub_conj (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (a b : ℂ)
    (ga gb : Λ → ℂ) :
    shiftedArg H S s (conj b) (fun x => conj (gb x)) - shiftedArg H S s a ga =
      (2 * Complex.I) • orbDiag (fun x => (a - conj b) / (2 * Complex.I) +
        ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ fun y => (ga y - conj (gb y)) / (2 * Complex.I)) x) := by
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hv : (cplx S *ᵥ fun y => (ga y - conj (gb y)) / (2 * Complex.I)) =
      (2 * Complex.I)⁻¹ • (cplx S *ᵥ ga - cplx S *ᵥ fun y => conj (gb y)) := by
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
    congr 1
    funext y
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [hv]
  ext p q
  by_cases h : p = q
  · subst h
    simp only [shiftedArg, orbDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  · simp [shiftedArg, orbDiag, h]

/-- **The pairing identity**: with `Y` the row of `G(a)` and `G(b)^*` in either order,
`⟨ψ₂, (G(a) - G(b)^*)/(2i) ψ₁⟩ = Δ Y𝟙 + τ Y S v`. -/
lemma pair_resolvent_identity (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s : ℝ)
    (a b : ℂ) (ga gb : Λ → ℂ) (ha : SolvesShifted H S s a ga) (hb : SolvesShifted H S s b gb)
    (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hG : G₂ = shiftedResolvent H S s a ga ∧ G₁ = (shiftedResolvent H S s b gb)ᴴ ∨
      G₂ = (shiftedResolvent H S s b gb)ᴴ ∧ G₁ = shiftedResolvent H S s a ga)
    (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • (shiftedResolvent H S s a ga - (shiftedResolvent H S s b gb)ᴴ)) *ᵥ ψ₁) =
      (a - conj b) / (2 * Complex.I) * ∑ x, rowVector G₂ G₁ ψ₂ ψ₁ x +
        ((1 - s : ℝ) : ℂ) * M13.rowPair (rowVector G₂ G₁ ψ₂ ψ₁)
          (cplx S *ᵥ fun y => (ga y - conj (gb y)) / (2 * Complex.I)) := by
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  set c : Λ → ℂ := fun x => (a - conj b) / (2 * Complex.I) +
    ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ fun y => (ga y - conj (gb y)) / (2 * Complex.I)) x with hc
  set A := shiftedArg H S s a ga with hA
  set B := shiftedArg H S s (conj b) (fun x => conj (gb x)) with hB
  have hBu : IsUnit B := by
    rw [hB, ← QD.Lib.SolvesConj.shiftedArg_conjTranspose S s H hH]
    exact hb.1.star
  have hAu : IsUnit A := ha.1
  have hBA : B - A = (2 * Complex.I) • orbDiag c := shiftedArg_sub_conj H S s a b ga gb
  have hBG : (shiftedResolvent H S s b gb)ᴴ = B⁻¹ := by
    rw [shiftedResolvent, Matrix.conjTranspose_nonsing_inv, QD.Lib.SolvesConj.shiftedArg_conjTranspose S s H hH]
  have hAG : shiftedResolvent H S s a ga = A⁻¹ := rfl
  have key : (2 * Complex.I)⁻¹ • (A⁻¹ - B⁻¹) = G₂ * orbDiag c * G₁ := by
    rw [hBG, hAG] at hG
    rcases hG with ⟨h2, h1⟩ | ⟨h2, h1⟩
    · rw [h2, h1, Matrix.inv_sub_inv (iff_of_true hAu hBu), hBA, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ hI, one_smul]
    · have e : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
        rw [← neg_sub B⁻¹ A⁻¹, Matrix.inv_sub_inv (iff_of_true hBu hAu), ← neg_sub B A, Matrix.mul_neg,
          Matrix.neg_mul, neg_neg]
      rw [h2, h1, e, hBA, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hI, one_smul]
  rw [hAG, hBG, key, pair_orbDiag, M13.rowPair, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hc]
  ring

end QD.RowsLeading
