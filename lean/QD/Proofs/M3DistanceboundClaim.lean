module

public import QD.Statements.M3.M3DistanceboundClaim
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Proof of claim `M3DistanceboundClaim`, §7.1

`h₀ ≤ h(s')` and `h(s')² = (τ' + η)⁻¹` give the weighted bounds on the increment; the normalized trace at a site is at most
the operator norm of the diagonal block.
-/

public section

open scoped Matrix ComplexOrder NNReal Matrix.Norms.L2Operator

namespace QD.M3DistanceboundClaim

private theorem norm_diag_le_matOpNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (a : n) :
    ‖A a a‖ ≤ matOpNorm A := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single a (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ (h.trans_eq (Matrix.cstar_norm_def A))
  refine le_of_eq_of_le ?_ (PiLp.norm_apply_le _ a)
  simp

private theorem norm_normalizedTrace_le {M : ℕ} (hM : 1 ≤ M) (A : Matrix (Fin M) (Fin M) ℂ) :
    ‖(M : ℂ)⁻¹ * ∑ a, A a a‖ ≤ matOpNorm A := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum : ‖∑ a, A a a‖ ≤ M * matOpNorm A := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => norm_diag_le_matOpNorm A a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hM0.le)).trans_eq (inv_mul_cancel_left₀ hM0.ne' _)

private theorem sq_heightLength {τ η : ℝ} (h : 0 ≤ τ + η) : heightLength τ η ^ 2 = (τ + η)⁻¹ := by
  rw [heightLength, ← Real.rpow_natCast, ← Real.rpow_mul h, ← Real.rpow_neg_one]
  norm_num

theorem proof : QD.M3DistanceboundClaim.Stmt := by
  intro η Δ sIn s' h₀ b hη hs hs1 hη0 hh₀ hb hh Λ I hI
  have hincr : ((1 - s' + ‖Δ‖) * matOpNorm (((h₀ ^ 2 : ℝ) : ℂ) • I) ≤ b * (heightLength (1 - s') η ^ 2 * ((1 - s') + ‖Δ‖)) ∧
        ∀ t, sIn ≤ t → t ≤ s' → heightLength (1 - s') η ^ 2 * ((1 - s') + ‖Δ‖) ≤
          4 * (heightLength (1 - t) η ^ 2 * ((1 - t) + ‖Δ‖))) ∧
      ((1 - s' + η) * matOpNorm (((h₀ ^ 2 : ℝ) : ℂ) • I) ≤ b) := by
    have hpos : ∀ t ≤ s', 0 < 1 - t + η := by
      intro t ht
      rcases hη.lt_or_eq with h | h
      · linarith
      · have := hη0 h.symm
        linarith
    have hs' := hh s' hs le_rfl
    have hnorm : matOpNorm (((h₀ ^ 2 : ℝ) : ℂ) • I) = h₀ ^ 2 * matOpNorm I := by
      unfold matOpNorm
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : h₀ ^ 2 ≤ heightLength (1 - s') η ^ 2 := pow_le_pow_left₀ hh₀.le hs'.1 2
    have hI0 : 0 ≤ matOpNorm I := norm_nonneg _
    have hΔ : 0 ≤ 1 - s' + ‖Δ‖ := add_nonneg (by linarith) (norm_nonneg _)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hnorm]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hsq hI (norm_nonneg _) (sq_nonneg _)) hΔ).trans_eq ?_
      ring
    · intro t ht hts
      have ht' := hh t ht hts
      have h2 : heightLength (1 - s') η ≤ 2 * heightLength (1 - t) η := by linarith [hs'.2, ht'.1]
      have h4 : heightLength (1 - s') η ^ 2 ≤ 4 * heightLength (1 - t) η ^ 2 := by
        refine (pow_le_pow_left₀ (hh₀.le.trans hs'.1) h2 2).trans_eq ?_
        ring
      rw [← mul_assoc 4]
      exact mul_le_mul h4 (by linarith) hΔ (mul_nonneg zero_le_four (sq_nonneg _))
    · have hτ := hpos s' le_rfl
      rw [sq_heightLength hτ.le] at hsq
      have h1 : (1 - s' + η) * h₀ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_left hsq hτ.le).trans_eq (mul_inv_cancel₀ hτ.ne')
      rw [hnorm, ← mul_assoc]
      exact (mul_le_mul h1 hI hI0 zero_le_one).trans_eq (one_mul b)
  refine ⟨hincr.1, hincr.2, ?_⟩
  intro Λ M H₁ H₂ S s₁ s₂ z g₁ g₂ hM h₁ h₂ x
  have solves : ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s : ℝ) (g : Λ → ℂ), M4.IsStabilityBranch H S s z g →
      g x = siteTrace (shiftedResolvent H S s z g) x := by
    intro H s g hg
    rcases hg with hg | ⟨hz, hg⟩
    · exact hg.2.1.2 x
    · have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hz.symm)
      have h3 := hg.2.1
      rw [hz'] at h3
      exact h3.2 x
  have hdiff : g₂ x - g₁ x = (M : ℂ)⁻¹ *
      ∑ a, block (shiftedResolvent H₂ S s₂ z g₂ - shiftedResolvent H₁ S s₁ z g₁) x x a a := by
    rw [solves H₂ s₂ g₂ h₂, solves H₁ s₁ g₁ h₁]
    simp only [siteTrace, block, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
  rw [hdiff]
  exact norm_normalizedTrace_le hM _

end QD.M3DistanceboundClaim
