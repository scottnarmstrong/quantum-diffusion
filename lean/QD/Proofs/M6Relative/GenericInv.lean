module

public import QD.Proofs.M6Relative.GenericJac
public import QD.Lib.ContinuationInverses

/-!
# Lemma 10.7, Step 3 (generic): the continuation factors and the transfer as normalized inverses (proof of Lemma 10.7)

"The matrices inverted after `G` in (10.12), (10.26) and (10.28) and their inverses have bounded norms."

`normInv_one_sub`: `‖Z‖ ≤ 7/8` gives `NormInv W K A (1 - Z)` for `8 ≤ A ≤ W^K`. `normInv_cont`: both factors
`1 - δXS`, `1 - δSX` of the continuation, from `δ‖X‖ ≤ 7/8` (as in `continuation_bounds`: `‖K‖ ≤ H`, `‖X - K‖ ≤ εH`,
`ε ≤ 1/8`, `δH ≤ 3/4`). `normInv_transfer`: the transfer `1 + τ'𝒴(1 - S)` of (10.28) from `transfer_inverse_bounds`
(norm `≤ 19`, inverse `≤ 2`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.ContinuationInverses

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A small perturbation of the identity is a normalized inverse with constant `8`. -/
lemma normInv_one_sub {Z : Matrix Λ Λ ℂ} {A W K : ℝ} (hZ : ‖Z‖ ≤ 7 / 8) (hA : 8 ≤ A) (hW : A ≤ W ^ K) :
    Lib.Locality.NormInv W K A (1 - Z) := by
  obtain ⟨hU, hI⟩ := isUnit_one_sub_and_norm_le hZ (by norm_num)
  have h1 := Lib.Coeff.norm_one_le (Λ := Λ)
  refine normInv_of_le hU ((norm_sub_le _ _).trans (by linarith)) (hI.trans (by norm_num; linarith)) hW

/-- `δ‖X‖ ≤ 7/8` under the hypotheses of `continuation_bounds`. -/
lemma cont_small {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {δ H ε : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hδH : δ * H ≤ 3 / 4)
    {X K : Matrix Λ Λ ℂ} (hK : ‖K‖ ≤ H) (hX : ‖X - K‖ ≤ ε * H) (hε : ε ≤ 1 / 8) :
    ‖(δ : ℂ) • (X * cplx S)‖ ≤ 7 / 8 ∧ ‖(δ : ℂ) • (cplx S * X)‖ ≤ 7 / 8 := by
  have hX' : ‖X‖ ≤ 9 / 8 * H := by
    have h := norm_add_le (X - K) K
    rw [sub_add_cancel] at h
    nlinarith [mul_le_mul_of_nonneg_right hε hH]
  have hδX : δ * ‖X‖ ≤ 7 / 8 := by nlinarith [mul_le_mul_of_nonneg_left hX' hδ]
  have h1 : ‖X * cplx S‖ ≤ ‖X‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hS)
  have h2 : ‖cplx S * X‖ ≤ ‖X‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hS)
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
  exact ⟨(mul_le_mul_of_nonneg_left h1 hδ).trans hδX, (mul_le_mul_of_nonneg_left h2 hδ).trans hδX⟩

/-- **Both factors of the continuation** are normalized inverses ((10.26)). -/
lemma normInv_cont {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {δ H ε : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hδH : δ * H ≤ 3 / 4)
    {X K : Matrix Λ Λ ℂ} (hK : ‖K‖ ≤ H) (hX : ‖X - K‖ ≤ ε * H) (hε : ε ≤ 1 / 8) {A W Ke : ℝ} (hA : 8 ≤ A)
    (hW : A ≤ W ^ Ke) :
    Lib.Locality.NormInv W Ke A (1 - (δ : ℂ) • (X * cplx S)) ∧
      Lib.Locality.NormInv W Ke A (1 - (δ : ℂ) • (cplx S * X)) := by
  obtain ⟨h1, h2⟩ := cont_small hS hδ hH hδH hK hX hε
  exact ⟨normInv_one_sub h1 hA hW, normInv_one_sub h2 hA hW⟩

/-- **The transfer of (10.28)** is a normalized inverse with constant `19`. -/
lemma normInv_transfer {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {t s' ε : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' < 1)
    (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) {X : Matrix Λ Λ ℂ} (hX : ‖X - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹)
    (hK : ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹) (hε : ε ≤ 1 / 256) (hε0 : 0 ≤ ε) {A W Ke : ℝ} (hA : 19 ≤ A)
    (hW : A ≤ W ^ Ke) :
    Lib.Locality.NormInv W Ke A (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) X * (1 - cplx S))) := by
  obtain ⟨hU, hI⟩ := transfer_inverse_bounds hS ht hts hs1 hδH hX hK hε hε0
  have ht1 : 0 < 1 - t := by linarith
  have hH : 0 ≤ (1 - t)⁻¹ := (inv_pos.2 ht1).le
  have hc := (continuation_bounds hS (by linarith) hH hδH hK hX (hε.trans (by norm_num))).2.2.2
  have h1 := Lib.Coeff.norm_one_le (Λ := Λ)
  have hS' : ‖(1 : Matrix Λ Λ ℂ) - cplx S‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hτ : (1 - s') * (1 - t)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one ht1]
    linarith
  have hZ : ‖((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) X * (1 - cplx S))‖ ≤ 18 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 := (norm_mul_le (continuation S (s' - t) X) (1 - cplx S)).trans
      (mul_le_mul hc hS' (norm_nonneg _) (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - s')
    nlinarith [mul_le_mul_of_nonneg_left hτ (by norm_num : (0 : ℝ) ≤ 18)]
  exact normInv_of_le hU ((norm_add_le _ _).trans (by linarith)) (hI.trans (by linarith)) hW

end QD.M6Relative
