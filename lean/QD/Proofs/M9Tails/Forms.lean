module

public import QD.Lib.FormChange
public import QD.Lib.RefInverse

/-!
# Lemma 14.18, the last two conclusions in the abstract: invertibility and (14.34) (proof of Lemma 14.18)

"The inverses in (3.1) for `𝓕` are bounded by perturbing from the reference, by (14.26) and (14.28)" with
(14.35) (`QD.Lib.RefInverse.ref_inverse`, left inverse of norm at most `3`): a two-resolvent matrix `Y` with
`τ‖Y - K⁺‖ ≤ 1/12` has `1 + τY(1 - S)` invertible with inverse of norm at most `6`, and `‖τY‖ ≤ 6`. "For `𝒰` use
(14.36)" and "the inverse identity now gives (14.34)": the perturbation bounds of `QD.Lib.FormChange`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix within `1/12` of the real reference kernel (after the factor `τ`) has a bounded transfer inverse. -/
lemma unit_near_ref {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {Y : Matrix n n ℂ}
    (hY : (1 - s) * ‖Y - ((1 : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹‖ ≤ 1 / 12) :
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (Y * (1 - cplx S))) ∧
      ‖(1 + ((1 - s : ℝ) : ℂ) • (Y * (1 - cplx S)))⁻¹‖ ≤ 6 ∧ ‖((1 - s : ℝ) : ℂ) • Y‖ ≤ 6 := by
  set K := ((1 : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ with hKdef
  have hτ : 0 < 1 - s := by linarith only [hs1]
  have hτn : ‖((1 - s : ℝ) : ℂ)‖ = 1 - s := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hsS : ‖(s : ℂ) • cplx S‖ ≤ s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hS hs0).trans (mul_one _).le
  have hK : ‖K‖ ≤ (1 - s)⁻¹ := by
    have h := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hsS (by rwa [norm_one])).2
    rwa [norm_one] at h
  have hτK : (1 - s) * ‖K‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hK hτ.le).trans (mul_inv_cancel₀ hτ.ne').le
  have hL : ‖1 - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := QD.Lib.Approx.norm_one_le (n := n)
    linarith only [this, hS]
  obtain ⟨Bi, hBi, hBin⟩ := QD.Lib.RefInverse.ref_inverse hS hs0 hs1
  have he : ‖(1 + ((1 - s : ℝ) : ℂ) • (K * (1 - cplx S))) - (1 + ((1 - s : ℝ) : ℂ) • (Y * (1 - cplx S)))‖ ≤ 1 / 6 := by
    have e : (1 + ((1 - s : ℝ) : ℂ) • (K * (1 - cplx S))) - (1 + ((1 - s : ℝ) : ℂ) • (Y * (1 - cplx S))) =
        -(((1 - s : ℝ) : ℂ) • ((Y - K) * (1 - cplx S))) := by
      rw [Matrix.sub_mul, smul_sub]
      abel
    rw [e, norm_neg, norm_smul, hτn]
    have h1 : ‖(Y - K) * (1 - cplx S)‖ ≤ ‖Y - K‖ * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
    calc (1 - s) * ‖(Y - K) * (1 - cplx S)‖ ≤ (1 - s) * (‖Y - K‖ * 2) := mul_le_mul_of_nonneg_left h1 hτ.le
      _ = ((1 - s) * ‖Y - K‖) * 2 := by ring
      _ ≤ 1 / 12 * 2 := mul_le_mul_of_nonneg_right hY (by norm_num)
      _ = 1 / 6 := by norm_num
  obtain ⟨hu, hi⟩ := QD.Lib.RefInverse.isUnit_and_norm_inv_le_of_near hBi hBin he (by norm_num)
  refine ⟨hu, by linarith only [hi], ?_⟩
  rw [norm_smul, hτn]
  have h1 : ‖Y‖ ≤ ‖K‖ + ‖Y - K‖ := norm_le_norm_add_norm_sub' _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
  rw [mul_add] at h2
  linarith only [h2, hτK, hY]

/-- **Invertibility and (14.34) in the abstract**: for `τ‖X - K⁺‖ ≤ μ`, `τ‖X' - X‖ ≤ μ ≤ 1/24` and transforms within
`1/8` of the identity, `1 + τX'(1 - S)` is invertible, and the changes of `𝒞`, `𝒰` and `𝓕` are at most
`212‖T' - T‖ + 2190 τ‖X' - X‖`. -/
theorem forms_abstract {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {X X' T T' : Matrix n n ℂ} {μ dT : ℝ}
    (hXK : (1 - s) * ‖X - ((1 : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹‖ ≤ μ)
    (hX'X : (1 - s) * ‖X' - X‖ ≤ μ) (hμ : μ ≤ 1 / 24)
    (hT : ‖T - 1‖ ≤ 1 / 8) (hT' : ‖T' - 1‖ ≤ 1 / 8) (hdT : ‖T' - T‖ ≤ dT) :
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (X' * (1 - cplx S))) ∧
      ‖comparisonC T' (transfer S (1 - s) X') - comparisonC T (transfer S (1 - s) X)‖ +
        ‖formU S (1 - s) T' - formU S (1 - s) T‖ + ‖transfer S (1 - s) X' - transfer S (1 - s) X‖ ≤
        212 * dT + 2190 * ((1 - s) * ‖X' - X‖) := by
  set K := ((1 : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ with hKdef
  have hτ : 0 < 1 - s := by linarith only [hs1]
  have hτn : ‖((1 - s : ℝ) : ℂ)‖ = 1 - s := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hL : ‖1 - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := QD.Lib.Approx.norm_one_le (n := n)
    linarith only [this, hS]
  have hX'K : (1 - s) * ‖X' - K‖ ≤ 1 / 12 := by
    have h1 : ‖X' - K‖ ≤ ‖X' - X‖ + ‖X - K‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
    rw [mul_add] at h2
    linarith only [h2, hXK, hX'X, hμ]
  obtain ⟨hu, hi, hXn⟩ := unit_near_ref hS hs0 hs1 (Y := X) (by linarith only [hXK, hμ])
  obtain ⟨hu', hi', hXn'⟩ := unit_near_ref hS hs0 hs1 hX'K
  set δ := (1 - s) * ‖X' - X‖ with hδ
  have hd : ‖((1 - s : ℝ) : ℂ) • (X' - X)‖ ≤ δ := by rw [norm_smul, hτn]
  have hdF := QD.Lib.FormChange.norm_transfer_change_le S (1 - s) hL hXn hd hu hu' hi hi'
  have hF := QD.Lib.FormChange.norm_transfer_le_of_factors S (1 - s) hXn hi
  have hF' := QD.Lib.FormChange.norm_transfer_le_of_factors S (1 - s) hXn' hi'
  have hTn := (QD.Lib.FormChange.formP_near_one hT).2
  have hTn' := (QD.Lib.FormChange.formP_near_one hT').2
  have hC := QD.Lib.FormChange.norm_comparison_change_le hTn hTn' hF hF' hdT hdF
  have hU := QD.Lib.FormChange.norm_formU_change_le hS hτ hT hT' hdT
  refine ⟨hu', ?_⟩
  have e1 : (6 : ℝ) + 2 * 6 ^ 3 = 438 := by norm_num
  have e2 : (1 : ℝ) + 6 * 6 = 37 := by norm_num
  rw [e1] at hdF hC
  rw [e2] at hC
  linarith only [hdF, hC, hU]

end QD.M9Tails
