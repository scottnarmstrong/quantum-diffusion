module

public import QD.Proofs.M6Moment.Gradient

/-!
# Lemma 10.9: the gradient bounds after normalization

With `Y = M^{-1/8} ‖Z‖₁₆²` the derivative of `F = ‖·‖₁₆²` against a matrix `D` is at most `2√Y ‖D‖` after multiplication by
`M^{-1/8}`, and the sum of its squares against the noise is at most `4 Y V` after multiplication by `M^{-1/4}` (proof of Lemma
10.9).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Moment

variable {M : ℕ}

/-- `Y = M^{-1/8} ‖Z‖₁₆²`. -/
noncomputable def normMoment (Z : Fin M → Fin M → ℂ) : ℝ :=
  (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (Matrix.of Z) ^ 2

/-- `M^{-1/8} · 2 M^{1/16} ‖Z‖₁₆ = 2 √Y`. -/
lemma two_sqrt_normMoment (hM : 0 < M) (Z : Fin M → Fin M → ℂ) :
    (M : ℝ) ^ (-(1 / 8 : ℝ)) * (2 * (M : ℝ) ^ (1 / 16 : ℝ) * schattenNorm 16 (Matrix.of Z)) =
      2 * √(normMoment Z) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hS := QD.Lib.SchattenNorm.schattenNorm_nonneg 16 (Matrix.of Z)
  have e : normMoment Z = ((M : ℝ) ^ (-(1 / 16 : ℝ)) * schattenNorm 16 (Matrix.of Z)) ^ 2 := by
    unfold normMoment
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (-(1 / 16 : ℝ))), ← Real.rpow_mul hMr.le]
    norm_num
  rw [e, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hMr.le _) hS)]
  have e2 : (M : ℝ) ^ (-(1 / 8 : ℝ)) * (M : ℝ) ^ (1 / 16 : ℝ) = (M : ℝ) ^ (-(1 / 16 : ℝ)) := by
    rw [← Real.rpow_add hMr]
    norm_num
  linear_combination (2 * schattenNorm 16 (Matrix.of Z)) * e2

/-- **The first derivative after normalization**: `M^{-1/8} |DF(Z) D| ≤ 2 √Y ‖D‖`. -/
lemma normalized_grad_le (hM : 0 < M) (Z : Fin M → Fin M → ℂ) (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ)
    (Γ : Matrix (Fin M) (Fin M) ℂ) (hL : ∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re)
    (hΓ : schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
      schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z)) (D : Matrix (Fin M) (Fin M) ℂ) :
    (M : ℝ) ^ (-(1 / 8 : ℝ)) * |L (D : Fin M → Fin M → ℂ)| ≤ 2 * √(normMoment Z) * ‖D‖ := by
  have h := abs_grad_le Z L Γ hL hΓ D
  have hc : 0 ≤ (M : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have h2 := mul_le_mul_of_nonneg_left h hc
  rw [← two_sqrt_normMoment hM Z]
  linarith [mul_assoc ((M : ℝ) ^ (-(1 / 8 : ℝ))) (2 * (M : ℝ) ^ (1 / 16 : ℝ) * schattenNorm 16 (Matrix.of Z)) ‖D‖]

/-- **The bracket after normalization**: `M^{-1/4} ∑_ι (DF(Z) B_ι)² ≤ 4 Y V`. -/
lemma normalized_sum_sq_grad_le (hM : 0 < M) (Z : Fin M → Fin M → ℂ) (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ)
    (Γ : Matrix (Fin M) (Fin M) ℂ) (hL : ∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re)
    (hΓ : schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
      schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    {κ : Type*} [Fintype κ] (B : κ → Matrix (Fin M) (Fin M) ℂ) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ V) :
    (M : ℝ) ^ (-(1 / 4 : ℝ)) * ∑ ι, L (B ι : Fin M → Fin M → ℂ) ^ 2 ≤ 4 * normMoment Z * V := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h := sum_sq_grad_le Z L Γ hL hΓ B hV0 hV
  have hc : 0 ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hMr.le _
  have h2 := mul_le_mul_of_nonneg_left h hc
  have e : (M : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ) ^ (1 / 8 : ℝ) = (M : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_add hMr]
    norm_num
  have e2 : (M : ℝ) ^ (-(1 / 4 : ℝ)) * (4 * (M : ℝ) ^ (1 / 8 : ℝ) * schattenNorm 16 (Matrix.of Z) ^ 2 * V) =
      4 * normMoment Z * V := by
    unfold normMoment
    linear_combination (4 * schattenNorm 16 (Matrix.of Z) ^ 2 * V) * e
  linarith

end QD.M6Moment
