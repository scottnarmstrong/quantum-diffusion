module

public import QD.Statements.M12.DX1Claim
public import QD.Lib.Approx
public import QD.Lib.HermitianResolvent
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Claim `DX1Claim`: the derivative bound `max_i ‖∂_{z_i} X_1‖ ≤ η^{-3}` (17.18)

proof of Proposition 17.1. Since `∂_z G = G²`, `∂_{z_1} X_1 = 𝒳(G(z_1)², G(z_2))` and `∂_{z_2} X_1 = 𝒳(G(z_1), G(z_2)²)`,
and `‖𝒳(Z, Z')‖ ≤ ‖Z‖ ‖Z'‖` with `‖G(z)‖ ≤ η⁻¹`. The last clause of the statement is `J^{-ν} ≤ r² η` cubed.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.DX1Claim

variable {Λ : Finset Site} {M : ℕ}

/-- The complex derivative of `𝒳(Z(w), B)` in `w`, entry by entry. -/
private lemma hasDerivAt_twoRes_fst {Z : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {z : ℂ} (hZ : ∀ p q, HasDerivAt (fun w => Z w p q) (Z' p q) z) (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    HasDerivAt (fun w => twoRes (Z w) B x y) (twoRes Z' B x y) z :=
  (HasDerivAt.fun_sum fun _ _ => HasDerivAt.fun_sum fun _ _ => (hZ _ _).mul_const _).const_mul _

/-- The complex derivative of `𝒳(A, Z(w))` in `w`, entry by entry. -/
private lemma hasDerivAt_twoRes_snd {Z : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {z : ℂ} (hZ : ∀ p q, HasDerivAt (fun w => Z w p q) (Z' p q) z) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    HasDerivAt (fun w => twoRes A (Z w) x y) (twoRes A Z' x y) z :=
  (HasDerivAt.fun_sum fun _ _ => HasDerivAt.fun_sum fun _ _ => (hZ _ _).const_mul _).const_mul _

/-- `‖𝒳(Z, Z')‖ ≤ b` when `‖Z‖ ‖Z'‖ ≤ b`, for every number of orbitals (with none, `𝒳` is an empty sum). -/
private lemma matOpNorm_twoRes_le (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {b : ℝ} (hb : 0 ≤ b) (h : ‖Z‖ * ‖Z'‖ ≤ b) :
    matOpNorm (twoRes Z Z') ≤ b := by
  change ‖twoRes Z Z'‖ ≤ b
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 : twoRes Z Z' = 0 := by
      ext x y
      simp [twoRes]
    rwa [h0, norm_zero]
  · exact (QD.Lib.Approx.norm_twoRes_le_mul hM Z Z').trans h

/-- `η^{-3} ≤ J^{3ν} r⁶` for a pair of (17.2) with `|Im z₁| = η`. -/
private lemma zpow_le_of_pair {J r ν E η : ℝ} {z₁ z₂ : ℂ} (hη : 0 < η) (h₁ : |z₁.im| = η) (hJ : 0 < J)
    (h : IsM12Pair J r ν E z₁ z₂) : η ^ (-3 : ℤ) ≤ J ^ (3 * ν) * r ^ 6 := by
  obtain ⟨E₁, E₂, η', rfl, -, -, hlow, -⟩ := h
  have him : ((E₁ : ℂ) + (η' : ℂ) * Complex.I).im = η' := by simp
  rw [him] at h₁
  have hν : 0 < J ^ ν := Real.rpow_pos_of_pos hJ ν
  rw [Real.rpow_neg hJ.le] at hlow
  have hη' : 0 < η' := pos_of_mul_pos_right ((inv_pos.2 hν).trans_le hlow) (sq_nonneg r)
  rw [abs_of_pos hη'] at h₁
  subst h₁
  have h1 : η'⁻¹ ≤ J ^ ν * r ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hη', mul_assoc]
    exact (inv_le_iff_one_le_mul₀' hν).1 hlow
  calc η' ^ (-3 : ℤ) = η'⁻¹ ^ 3 := by rw [zpow_neg, inv_pow]; rfl
    _ ≤ (J ^ ν * r ^ 2) ^ 3 := pow_le_pow_left₀ (inv_nonneg.2 hη'.le) h1 3
    _ = J ^ (3 * ν) * r ^ 6 := by
      rw [mul_comm 3 ν, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hJ.le]
      ring

/-- **Claim `DX1Claim`** (proof of Proposition 17.1). -/
theorem proof : QD.DX1Claim.Stmt := by
  intro M Λ H hH z₁ z₂ η hη h₁ h₂ G D₁ D₂
  have him : ∀ z : ℂ, |z.im| = η → z.im ≠ 0 := fun z hz h => by
    rw [h, abs_zero] at hz
    exact hη.ne hz
  have hG : ∀ z : ℂ, |z.im| = η → ‖G z‖ ≤ η⁻¹ := fun z hz =>
    hz ▸ QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hH (him z hz)
  have hd : ∀ z : ℂ, |z.im| = η → ∀ p q, HasDerivAt (fun w => G w p q) ((G z * G z) p q) z := fun z hz =>
    QD.Lib.HermitianResolvent.hasDerivAt_inv_sub_smul_one_apply hH (him z hz)
  have hsq : ∀ z : ℂ, |z.im| = η → ‖G z * G z‖ ≤ η⁻¹ * η⁻¹ := fun z hz =>
    (norm_mul_le _ _).trans (mul_le_mul (hG z hz) (hG z hz) (norm_nonneg _) (inv_nonneg.2 hη.le))
  have e₁ : D₁ = twoRes (G z₁ * G z₁) (G z₂) := by
    ext x y
    exact (hasDerivAt_twoRes_fst (hd z₁ h₁) (G z₂) x y).deriv
  have e₂ : D₂ = twoRes (G z₁) (G z₂ * G z₂) := by
    ext x y
    exact (hasDerivAt_twoRes_snd (hd z₂ h₂) (G z₁) x y).deriv
  have h3 : η ^ (-3 : ℤ) = η⁻¹ * η⁻¹ * η⁻¹ := by
    rw [zpow_neg, ← mul_inv, ← mul_inv]
    congr 1
    exact pow_three' η
  have h0 : 0 ≤ η ^ (-3 : ℤ) := zpow_nonneg hη.le _
  have hi : 0 ≤ η⁻¹ := inv_nonneg.2 hη.le
  refine ⟨max_le ?_ ?_, fun J r ν E hJ _ h => zpow_le_of_pair hη h₁ hJ h⟩
  · rw [e₁]
    refine matOpNorm_twoRes_le _ _ h0 ?_
    rw [h3]
    exact mul_le_mul (hsq z₁ h₁) (hG z₂ h₂) (norm_nonneg _) (mul_nonneg hi hi)
  · rw [e₂]
    refine matOpNorm_twoRes_le _ _ h0 ?_
    rw [h3, mul_assoc]
    exact mul_le_mul (hG z₁ h₁) (hsq z₂ h₂) (norm_nonneg _) hi

end QD.DX1Claim
