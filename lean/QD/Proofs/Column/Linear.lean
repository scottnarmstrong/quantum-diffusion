module

public import QD.Proofs.Column.Phi
public import QD.Proofs.Column.Bounds
public import QD.Lib.BlockTools

/-!
# Lemma 8.19: the linear term

 .
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Both one-sided bounds of (8.12) give the column bound in either orientation. -/
lemma norm_displace_ori_mul_siteProj_le (adj : Bool) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (Wd : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) {B : ℝ}
    (h : ‖siteProj M x₀ * orbDisplaceNorm γ k Wd‖ + ‖orbDisplaceNorm γ k Wd * siteProj M x₀‖ ≤ B ∨
      ‖orbDisplaceNorm γ k Wd * siteProj M x₀‖ + ‖siteProj M x₀ * orbDisplaceNorm γ k Wd‖ ≤ B) :
    ‖orbDisplaceNorm γ k (if adj then Wdᴴ else Wd) * siteProj M x₀‖ ≤ B := by
  have h8 : ‖orbDisplaceNorm γ k Wd * siteProj M x₀‖ + ‖siteProj M x₀ * orbDisplaceNorm γ k Wd‖ ≤ B := by
    rcases h with h | h
    · rwa [add_comm]
    · exact h
  cases adj
  · exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h8
  · change ‖orbDisplaceNorm γ k Wdᴴ * siteProj M x₀‖ ≤ _
    have hPH : (siteProj M x₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M x₀ := by
      rw [siteProj, Matrix.diagonal_conjTranspose]
      congr 1
      funext v
      simp only [Pi.star_apply]
      split_ifs <;> simp
    have e : ‖orbDisplaceNorm γ k Wdᴴ * siteProj M x₀‖ = ‖siteProj M x₀ * orbDisplaceNorm γ k Wd‖ := by
      rw [orbDisplaceNorm_conjTranspose, Matrix.smul_mul, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, ← Matrix.l2_opNorm_conjTranspose (siteProj M x₀ * orbDisplaceNorm γ k Wd),
        Matrix.conjTranspose_mul, hPH]
    rw [e]
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) h8

/-- **The linear term** (proof of Lemma 8.19). -/
lemma inner_colT_le {W : Λ → ℝ} (hW0 : ∀ x, 0 ≤ W x) {R : ℝ} (hR1 : 1 ≤ R) (hWhi : ∀ x, W x ≤ R) (γ : ℕ → ℝ)
    (k : Fin 3 → ℕ) (G D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) (hψ : M3.IsUnitVec ψ)
    {h U B : ℝ} (hh0 : 0 < h) (hU0 : 0 < U) (hUlo : R⁻¹ ≤ U) (hB : 0 ≤ B)
    (hsite : ‖orbDisplaceNorm γ k D * siteProj M x₀‖ ≤ B)
    (hTG : ∑ y, W y * nsq y (orbDisplaceNorm γ k G *ᵥ embed x₀ ψ) ≤ h ^ 2 * U) :
    ⟪colT W γ k (embed x₀ ψ) (Matrix.of.symm G), colT W γ k (embed x₀ ψ) (Matrix.of.symm D)⟫_ℝ ≤ R * B * h * U := by
  have hR0 : 0 < R := one_pos.trans_le hR1
  set P : ℝ := √U with hP
  have hP0 : 0 < P := Real.sqrt_pos.2 hU0
  have hP2 : P ^ 2 = U := Real.sq_sqrt hU0.le
  have hTGn : ‖colT W γ k (embed x₀ ψ) (Matrix.of.symm G)‖ ≤ h * P := by
    have h8 : ‖colT W γ k (embed x₀ ψ) (Matrix.of.symm G)‖ ^ 2 ≤ (h * P) ^ 2 := by
      rw [mul_pow, hP2, norm_colT_sq hW0]
      exact hTG
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hh0.le hP0.le)).1 h8
  have h8 : ‖colT W γ k (embed x₀ ψ) (Matrix.of.symm D)‖ ≤ √R * B := by
    have h9 : ‖colT W γ k (embed x₀ ψ) (Matrix.of.symm D)‖ ^ 2 ≤ (√R * B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hR0.le, norm_colT_sq hW0]
      have h10 := sum_norm_sq_mulVec_embed_le (orbDisplaceNorm γ k D) x₀ ψ hψ hsite
      rw [← sum_nsq] at h10
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h10 hR0.le)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hWhi y)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).1 h9
  have h10 : 1 ≤ √R * P := by
    rw [hP, ← Real.sqrt_mul hR0.le, Real.one_le_sqrt]
    have := mul_le_mul_of_nonneg_left hUlo hR0.le
    rwa [mul_inv_cancel₀ hR0.ne'] at this
  refine (real_inner_le_norm _ _).trans ((mul_le_mul hTGn h8 (norm_nonneg _) (mul_nonneg hh0.le hP0.le)).trans ?_)
  have h11 : √R * P ≤ R * P ^ 2 := by
    have h12 := mul_le_mul_of_nonneg_left h10 (mul_nonneg (Real.sqrt_nonneg R) hP0.le)
    rw [mul_one] at h12
    refine h12.trans_eq ?_
    rw [show √R * P * (√R * P) = √R ^ 2 * P ^ 2 by ring, Real.sq_sqrt hR0.le]
  have h13 := mul_le_mul_of_nonneg_left h11 (mul_nonneg hh0.le hB)
  refine le_of_eq_of_le (by ring) (h13.trans_eq ?_)
  rw [← hP2]
  ring

end QD.Column
