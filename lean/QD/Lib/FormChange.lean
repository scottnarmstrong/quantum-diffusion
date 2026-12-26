module

public import QD.Defs.M1.Transforms
public import QD.Lib.Approx
public import QD.Lib.MatrixBasics
public import QD.Lib.RealFactors

/-!
# Library: perturbation bounds for the forms (3.1)

The abstract estimates behind §14.13 (and the proof of Lemma 14.18, (14.36)): the changes of `𝓕`, `𝒞` and
`𝒰` in operator norm under a small change of the transform and of the two-resolvent matrix, with bounded factors.

Moved unchanged from the work of `M9ChangeformsClaim` (`QD.Proofs.M9ChangeformsClaim.Perturb`), for Lemma 14.18.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.FormChange

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The change of a product, factor by factor. -/
lemma norm_product_change_le {A A' B B' : Matrix n n ℂ} {a b d e : ℝ} (hA' : ‖A'‖ ≤ a) (hB : ‖B‖ ≤ b)
    (hd : ‖A - A'‖ ≤ d) (he : ‖B - B'‖ ≤ e) : ‖A * B - A' * B'‖ ≤ d * b + a * e := by
  have h : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul hd hB (norm_nonneg _) ((norm_nonneg _).trans hd))
  · exact (norm_mul_le _ _).trans (mul_le_mul hA' he (norm_nonneg _) ((norm_nonneg _).trans hA'))

/-- `‖𝓕_τ‖ ≤ 1 + K²` under the factor bounds. -/
lemma norm_transfer_le_of_factors (S : Matrix n n ℝ) (τ : ℝ) {X : Matrix n n ℂ} {K : ℝ}
    (hX : ‖(τ : ℂ) • X‖ ≤ K) (hi : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ K) :
    ‖transfer S τ X‖ ≤ 1 + K * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hX
  rw [transfer]
  refine (norm_sub_le _ _).trans (add_le_add QD.Lib.Approx.norm_one_le ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul hi hX (norm_nonneg _) hK)

/-- The change of `𝓕_τ` under a change of the two-resolvent matrix, with bounded factors at both matrices. -/
lemma norm_transfer_change_le (S : Matrix n n ℝ) (τ : ℝ) {X X' : Matrix n n ℂ} {K δ : ℝ}
    (hL : ‖1 - cplx S‖ ≤ 2) (hX : ‖(τ : ℂ) • X‖ ≤ K) (hd : ‖(τ : ℂ) • (X' - X)‖ ≤ δ)
    (hu : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) (hu' : IsUnit (1 + (τ : ℂ) • (X' * (1 - cplx S))))
    (hi : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ K) (hi' : ‖(1 + (τ : ℂ) • (X' * (1 - cplx S)))⁻¹‖ ≤ K) :
    ‖transfer S τ X' - transfer S τ X‖ ≤ (K + 2 * K ^ 3) * δ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hX
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hd
  set A := 1 + (τ : ℂ) • (X * (1 - cplx S)) with hA
  set A' := 1 + (τ : ℂ) • (X' * (1 - cplx S)) with hA'
  have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have hAA' : A' * A'⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu')
  have hinv : A'⁻¹ - A⁻¹ = A⁻¹ * (A - A') * A'⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hAA, Matrix.one_mul, Matrix.mul_assoc, hAA', Matrix.mul_one]
  have hAd : ‖A - A'‖ ≤ δ * 2 := by
    have e : A - A' = -(((τ : ℂ) • (X' - X)) * (1 - cplx S)) := by
      rw [hA, hA', Matrix.smul_mul, Matrix.sub_mul, smul_sub]
      abel
    rw [e, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul hd hL (norm_nonneg _) hδ)
  have hid : ‖A'⁻¹ - A⁻¹‖ ≤ K * (δ * 2) * K := by
    rw [hinv]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hi' (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul hi hAd (norm_nonneg _) hK)
  have hτd : ‖(τ : ℂ) • X - (τ : ℂ) • X'‖ ≤ δ := by
    rw [← smul_sub, ← norm_neg, ← smul_neg, neg_sub]
    exact hd
  have h := norm_product_change_le (A := A⁻¹) (A' := A'⁻¹) (B := (τ : ℂ) • X) (B' := (τ : ℂ) • X') (a := K) (b := K)
    (d := K * (δ * 2) * K) (e := δ) hi' hX (by rwa [norm_sub_rev]) hτd
  have e : transfer S τ X' - transfer S τ X = A⁻¹ * ((τ : ℂ) • X) - A'⁻¹ * ((τ : ℂ) • X') := by
    rw [transfer, transfer, ← hA, ← hA']
    abel
  rw [e]
  refine h.trans_eq ?_
  ring

/-- The change of `𝒞 = Tᵗ𝓕T` under changes of the transform and of the transfer matrix. -/
lemma norm_comparison_change_le {T T' F F' : Matrix n n ℂ} {b dT dF : ℝ} (hT : ‖T‖ ≤ 2) (hT' : ‖T'‖ ≤ 2)
    (hF : ‖F‖ ≤ b) (hF' : ‖F'‖ ≤ b) (hdT : ‖T' - T‖ ≤ dT) (hdF : ‖F' - F‖ ≤ dF) :
    ‖comparisonC T' F' - comparisonC T F‖ ≤ 4 * b * dT + 4 * dF := by
  have hb : 0 ≤ b := (norm_nonneg _).trans hF
  have htr : ‖T'ᵀ - Tᵀ‖ ≤ dT := by
    rw [← Matrix.transpose_sub]
    exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hdT
  have hTt : ‖Tᵀ‖ ≤ 2 := (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hT
  have h1 := norm_product_change_le hTt hF' htr hdF
  have h2 : ‖Tᵀ * F‖ ≤ 2 * b := (norm_mul_le _ _).trans (mul_le_mul hTt hF (norm_nonneg _) (by norm_num))
  have h3 := norm_product_change_le h2 hT' h1 hdT
  unfold comparisonC
  refine h3.trans_eq ?_
  ring

/-- **(14.36)**: for `‖P - 1‖ ≤ 1/2` and `‖S‖ ≤ 1` the matrix `1 - S + τP` is invertible and `‖τ(1 - S + τP)⁻¹‖ ≤ 2`. -/
lemma isUnit_and_norm_factor_le {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) {P : Matrix n n ℂ}
    (hP : ‖P - 1‖ ≤ 1 / 2) :
    IsUnit (1 - cplx S + (τ : ℂ) • P) ∧ ‖(τ : ℂ) • (1 - cplx S + (τ : ℂ) • P)⁻¹‖ ≤ 2 := by
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have ha : ‖((1 + τ : ℝ) : ℂ)‖ = 1 + τ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨hu0, hn0⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) hS (by rw [ha]; linarith)
  rw [ha, add_sub_cancel_left] at hn0
  set B₀ := ((1 + τ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - cplx S with hB₀
  set B := 1 - cplx S + (τ : ℂ) • P with hB
  have e : B - B₀ = (τ : ℂ) • (P - 1) := by
    rw [hB, hB₀]
    push_cast
    module
  have he : ‖B - B₀‖ ≤ τ * (1 / 2) := by
    rw [e, norm_smul, hτn]
    exact mul_le_mul_of_nonneg_left hP hτ.le
  have hd0 := (Matrix.isUnit_iff_isUnit_det _).1 hu0
  have hsmall : ‖-(B₀⁻¹ * (B - B₀))‖ < 1 := by
    rw [norm_neg]
    refine ((norm_mul_le _ _).trans (mul_le_mul hn0 he (norm_nonneg _) (inv_nonneg.2 hτ.le))).trans_lt ?_
    rw [← mul_assoc, inv_mul_cancel₀ hτ.ne']
    norm_num
  have hu : IsUnit B := by
    have h := hu0.mul (isUnit_one_sub_of_norm_lt_one hsmall)
    rwa [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd0,
      Matrix.one_mul, add_sub_cancel] at h
  refine ⟨hu, ?_⟩
  have h := QD.Lib.RealFactors.norm_inv_le_of_near (b := τ⁻¹) (e := τ * (1 / 2)) hu (Matrix.nonsing_inv_mul _ hd0) hn0
    (by rwa [norm_sub_rev]) (by rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul])
  rw [norm_smul, hτn]
  refine (mul_le_mul_of_nonneg_left h hτ.le).trans_eq ?_
  field_simp

/-- The change of `𝒰 = P - τP(1 - S + τP)⁻¹P` for `P` near the identity. -/
lemma norm_minForm_change_le {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) {P P' : Matrix n n ℂ}
    {d : ℝ} (hP : ‖P - 1‖ ≤ 1 / 2) (hP' : ‖P' - 1‖ ≤ 1 / 2) (hd : ‖P' - P‖ ≤ d) :
    ‖generalMinForm S τ P' - generalMinForm S τ P‖ ≤ 16 * d := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  obtain ⟨hu, hW⟩ := isUnit_and_norm_factor_le hS hτ hP
  obtain ⟨hu', hW'⟩ := isUnit_and_norm_factor_le hS hτ hP'
  have hbound : ∀ Q : Matrix n n ℂ, ‖Q - 1‖ ≤ 1 / 2 → ‖Q‖ ≤ 3 / 2 := fun Q hQ => by
    have h := norm_le_norm_add_norm_sub' Q 1
    have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := QD.Lib.Approx.norm_one_le
    linarith
  set B := 1 - cplx S + (τ : ℂ) • P with hB
  set B' := 1 - cplx S + (τ : ℂ) • P' with hB'
  set W := (τ : ℂ) • B⁻¹ with hWd
  set W' := (τ : ℂ) • B'⁻¹ with hWd'
  have hform : ∀ Q : Matrix n n ℂ, generalMinForm S τ Q = Q - Q * ((τ : ℂ) • (1 - cplx S + (τ : ℂ) • Q)⁻¹) * Q :=
    fun Q => by rw [generalMinForm, Matrix.mul_smul, Matrix.smul_mul]
  have hWW : ‖W' - W‖ ≤ 4 * d := by
    have h1 : B'⁻¹ * B' = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu')
    have h2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
    have hinv : B'⁻¹ - B⁻¹ = B'⁻¹ * (B - B') * B⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
    have hBB : B - B' = (τ : ℂ) • (P - P') := by
      rw [hB, hB', smul_sub]
      abel
    have e : W' - W = W' * (P - P') * W := by
      rw [hWd, hWd', ← smul_sub, hinv, hBB]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    have hPd : ‖P - P'‖ ≤ d := by rwa [norm_sub_rev]
    refine ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hW' hPd (norm_nonneg _) (by norm_num))) hW (norm_nonneg _) (by positivity))).trans_eq ?_
    ring
  have h1 : ‖P' * W' - P * W‖ ≤ d * 2 + 3 / 2 * (4 * d) :=
    norm_product_change_le (hbound P hP) hW' hd hWW
  have h2 : ‖P * W‖ ≤ 3 / 2 * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul (hbound P hP) hW (norm_nonneg _) (by norm_num))
  have h3 := norm_product_change_le h2 (hbound P' hP') h1 hd
  have e : generalMinForm S τ P' - generalMinForm S τ P = (P' - P) - (P' * W' * P' - P * W * P) := by
    rw [hform P', hform P, ← hB, ← hB', ← hWd, ← hWd']
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add hd h3).trans ?_)
  linarith

/-- A transform within `1/8` of the identity has `𝒫 = TᵗT` within `1/2` of it, and norm at most `2`. -/
lemma formP_near_one {T : Matrix n n ℂ} (hT : ‖T - 1‖ ≤ 1 / 8) : ‖formP T - 1‖ ≤ 1 / 2 ∧ ‖T‖ ≤ 2 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := QD.Lib.Approx.norm_one_le
  have h2 := norm_le_norm_add_norm_sub' T 1
  have hTn : ‖T‖ ≤ 9 / 8 := by linarith
  refine ⟨?_, by linarith⟩
  have e : formP T - 1 = (T - 1)ᵀ * T + (T - 1) := by
    rw [formP, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [e]
  have h3 : ‖(T - 1)ᵀ * T‖ ≤ 1 / 8 * (9 / 8) :=
    (norm_mul_le _ _).trans (mul_le_mul ((QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hT) hTn
      (norm_nonneg _) (by norm_num))
  refine (norm_add_le _ _).trans ((add_le_add h3 hT).trans ?_)
  norm_num

/-- **The change of `𝒰`** for transforms within `1/8` of the identity. -/
lemma norm_formU_change_le {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) {T T' : Matrix n n ℂ}
    {dT : ℝ} (hT : ‖T - 1‖ ≤ 1 / 8) (hT' : ‖T' - 1‖ ≤ 1 / 8) (hd : ‖T' - T‖ ≤ dT) :
    ‖formU S τ T' - formU S τ T‖ ≤ 64 * dT := by
  have hd0 : 0 ≤ dT := (norm_nonneg _).trans hd
  obtain ⟨hP, hTn⟩ := formP_near_one hT
  obtain ⟨hP', hTn'⟩ := formP_near_one hT'
  have htr : ‖T'ᵀ - Tᵀ‖ ≤ dT := by
    rw [← Matrix.transpose_sub]
    exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hd
  have hPd : ‖formP T' - formP T‖ ≤ 4 * dT := by
    have h := norm_product_change_le ((QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hTn) hTn' htr hd
    unfold formP
    refine h.trans_eq ?_
    ring
  refine (norm_minForm_change_le hS hτ hP hP' hPd).trans_eq ?_
  ring

end QD.Lib.FormChange
