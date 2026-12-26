module

public import QD.Proofs.M6Moment.NearBounds
public import QD.Proofs.M6Moment.Normal
public import QD.Statements.M2.M2Schatten

/-!
# Lemma 10.9: the near drift and bracket of `Y` at one time

With `F = ‖·‖₁₆²` and `k = M^{-1/8}`, the integrand of the integrated inequality of Lemma 6.7 (iii) (with `q = 8`) is at
most `(2√C_mom A + 8 C_S C_B C_mom^{3/4})/c_q · f_t · (h/f + h^{3/2}/√f)` after normalization (`near_point_drift`, from
`near_density_le`), and the square sum of the normalized martingale integrand is at most `4 C_mom f V` (`near_point_noise`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Moment

variable {M : ℕ} {κ : Type*} [Fintype κ] {CS CB Cm A f ft cq h : ℝ}
  {Z : Fin M → Fin M → ℂ} {DZ : Matrix (Fin M) (Fin M) ℂ} {B : κ → Matrix (Fin M) (Fin M) ℂ} {V' : ℝ}

/-- **The near drift at one time.** -/
theorem near_point_drift (hM : 0 < M)
    (hF1 : ∃ (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ),
      HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z ∧
      (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
        schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    (hCm : 0 < Cm) (hf : 0 < f) (hA : 0 ≤ A) (hCS : 0 ≤ CS) (hCB : 0 ≤ CB) (hh : 0 ≤ h)
    (hmom : normMoment Z ≤ Cm * f) (hdrift : ‖DZ‖ ≤ A * h ^ (3 / 2 : ℝ))
    (hx : (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i)ᴴ * B i) ≤ CB * Cm ^ (3 / 4 : ℝ) * h)
    (hy : (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i * (B i)ᴴ) ≤ CB * Cm ^ (3 / 4 : ℝ) * h)
    (hcq : 0 < cq) (hft : cq * f ≤ ft) :
    (M : ℝ) ^ (-(1 / 8 : ℝ)) * (fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) Z
        (DZ : Fin M → Fin M → ℂ) + CS * ((8 : ℕ) : ℝ) * max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i)ᴴ * B i))
          (schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i * (B i)ᴴ))) ≤
      (2 * √Cm * A + 8 * CS * CB * Cm ^ (3 / 4 : ℝ)) / cq * ft * (h / f + h ^ (3 / 2 : ℝ) / √f) := by
  obtain ⟨L, Γ, hL, hLΓ, hΓ⟩ := hF1
  have e8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  rw [hL.fderiv, e8]
  exact near_density_le (Real.rpow_nonneg (Nat.cast_nonneg M) _) hCm hf hA hCS hCB
    (Real.rpow_nonneg hCm.le _) hh (Real.rpow_nonneg hh _) hmom (norm_nonneg _)
    (normalized_grad_le hM Z L Γ hLΓ hΓ DZ) hdrift (e8 ▸ hx) (e8 ▸ hy) hcq hft

/-- **The near bracket at one time**: `∑ (M^{-1/8} DF(Z) B_ι)² ≤ 4 C_mom f V`. -/
theorem near_point_noise (hM : 0 < M)
    (hF1 : ∃ (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ),
      HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z ∧
      (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
        schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    (hmom : normMoment Z ≤ Cm * f) (hV0 : 0 ≤ V')
    (hscalar : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ V') :
    ∑ i, ((M : ℝ) ^ (-(1 / 8 : ℝ)) *
      fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) Z (B i : Fin M → Fin M → ℂ)) ^ 2 ≤
      4 * (Cm * f) * V' := by
  obtain ⟨L, Γ, hL, hLΓ, hΓ⟩ := hF1
  have h1 := normalized_sum_sq_grad_le hM Z L Γ hLΓ hΓ B hV0 hscalar
  have e : ∑ i, ((M : ℝ) ^ (-(1 / 8 : ℝ)) * L (B i : Fin M → Fin M → ℂ)) ^ 2 =
      (M : ℝ) ^ (-(1 / 4 : ℝ)) * ∑ i, L (B i : Fin M → Fin M → ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, sq ((M : ℝ) ^ (-(1 / 8 : ℝ))), ← Real.rpow_add (Nat.cast_pos.2 hM)]
    norm_num
  rw [hL.fderiv, e]
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmom (by norm_num)) hV0)

end QD.M6Moment
