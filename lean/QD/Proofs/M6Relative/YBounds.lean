module

public import QD.Lib.FamilyVariance

/-!
# Lemma 10.7: the coefficients of the continued matrix (Step 1, (10.29) for `h₀⁻²𝒴`, proof of Lemma 10.7)

"`d𝒴 = ∑_ι R₁N_ιR₂ dW_ι + R₁(∑_𝒜 Ψ_𝒜 + u∑_ι N_ιSR₁N_ι)R₂ ds`. The norm of the last sum, including `u`, is at most `Cu𝒱(N)` …
by multiplication of a row and a column of matrices." With `‖R₁‖, ‖R₂‖ ≤ 8` and `‖S‖ ≤ 1`: `√𝒱(R₁NR₂) ≤ 64√𝒱(N)` and the
drift has norm at most `64(‖∑Ψ‖ + 8u𝒱(N))`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.FamilyVariance

variable {κ ρ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] [Fintype n] [DecidableEq n]

/-- The noise of the continued matrix. -/
lemma sqrt_familyVariance_cont_le (N : κ → Matrix n n ℂ) (R R' : Matrix n n ℂ) (hR : ‖R‖ ≤ 8) (hR' : ‖R'‖ ≤ 8) :
    √(familyVariance fun i => R * N i * R') ≤ 64 * √(familyVariance N) := by
  refine (sqrt_familyVariance_mul_le N R R').trans ?_
  have h0 := Real.sqrt_nonneg (familyVariance N)
  have h1 := mul_le_mul_of_nonneg_right hR h0
  have h2 := mul_le_mul h1 hR' (norm_nonneg _) (by positivity)
  linarith

/-- The drift of the continued matrix, summed over a set of groups. -/
lemma norm_cont_drift_le (root : κ → ρ) (N : κ → Matrix n n ℂ) (Ψ : ρ → Matrix n n ℂ) (S R R' : Matrix n n ℂ) (u : ℝ)
    (hu : 0 ≤ u) (hS : ‖S‖ ≤ 1) (hR : ‖R‖ ≤ 8) (hR' : ‖R'‖ ≤ 8) :
    ‖∑ r, R * (Ψ r + (u : ℂ) • ∑ i with root i = r, N i * S * R * N i) * R'‖ ≤
      64 * (‖∑ r, Ψ r‖ + 8 * u * familyVariance N) := by
  have e : ∑ r, R * (Ψ r + (u : ℂ) • ∑ i with root i = r, N i * S * R * N i) * R' =
      R * (∑ r, Ψ r + (u : ℂ) • ∑ i, N i * (S * R) * N i) * R' := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_fiberwise Finset.univ root (fun i => N i * S * R * N i)]
    simp only [Matrix.mul_assoc]
  rw [e]
  have hsum : ‖∑ i, N i * (S * R) * N i‖ ≤ 8 * familyVariance N := by
    refine (norm_sum_mul_le N (S * R) N).trans ?_
    have hSR : ‖S * R‖ ≤ 8 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg S, norm_nonneg R])
    have h0 := Real.sqrt_nonneg (familyVariance N)
    have hsq := Real.mul_self_sqrt (familyVariance_nonneg N)
    have := mul_le_mul_of_nonneg_left hSR h0
    nlinarith
  have hin : ‖∑ r, Ψ r + (u : ℂ) • ∑ i, N i * (S * R) * N i‖ ≤ ‖∑ r, Ψ r‖ + 8 * u * familyVariance N := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu, mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hsum hu
  have h3 := (norm_mul_le (R * (∑ r, Ψ r + (u : ℂ) • ∑ i, N i * (S * R) * N i)) R').trans
    (mul_le_mul (norm_mul_le _ _) hR' (norm_nonneg _) (by positivity))
  have h4 : 0 ≤ ‖∑ r, Ψ r‖ + 8 * u * familyVariance N := by
    have := familyVariance_nonneg N
    positivity
  have h5 := mul_le_mul hR hin (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
  nlinarith [norm_nonneg (∑ r, Ψ r + (u : ℂ) • ∑ i, N i * (S * R) * N i), norm_nonneg R]

end QD.M6Relative
