module

public import QD.Proofs.Continuation.Forms
public import QD.Lib.Walk

/-!
# Algebra of the continuation with the transforms kept at time `s` (proof of Proposition 5.9, (5.43))

With `M = 1 - (s' - s)XS`, `𝒲 = 𝒮ᵗ M T = ι Ψ + (1 - ι) Φ` for `Φ = 𝒮ᵗ(1 - τXS)T`, `Ψ = 𝒮ᵗT`; then `𝒴 = T𝒲⁻¹𝒮ᵗX` and
`𝒮ᵗ(1 - τ'𝒴S)T = Φ𝒲⁻¹Ψ`. Changing the transforms to those at `s'` multiplies by `(𝒮⁻¹𝒮')ᵗ` and `T⁻¹T'`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Continuation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖P - 1‖ ≤ 1/2` gives an inverse of norm at most `2`. -/
lemma inv_two {P : Matrix n n ℂ} (h : ‖P - 1‖ ≤ 1 / 2) : IsUnit P ∧ ‖P⁻¹‖ ≤ 2 := by
  have h1 := QD.Lib.Walk.isUnit_and_norm_inv_le (A := 1 - P) (a := 1) (q := 1 / 2) (by rwa [norm_sub_rev])
    (by rw [norm_one]; norm_num)
  rw [one_smul, sub_sub_cancel, norm_one] at h1
  exact ⟨h1.1, h1.2.trans (by norm_num)⟩

lemma inv_sub_inv {P P' : Matrix n n ℂ} (hP : IsUnit P) (hP' : IsUnit P') :
    P⁻¹ - P'⁻¹ = P⁻¹ * (P' - P) * P'⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have hd' := (Matrix.isUnit_iff_isUnit_det _).1 hP'
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hd', Matrix.mul_one]

lemma norm_inv_sub_le {P P' : Matrix n n ℂ} (hP : IsUnit P) (hP' : IsUnit P') (hn : ‖P⁻¹‖ ≤ 2)
    (hn' : ‖P'⁻¹‖ ≤ 2) : ‖P⁻¹ - P'⁻¹‖ ≤ 4 * ‖P - P'‖ := by
  rw [inv_sub_inv hP hP']
  calc _ ≤ ‖P⁻¹‖ * ‖P' - P‖ * ‖P'⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 2 * ‖P' - P‖ * 2 := by gcongr
    _ = 4 * ‖P - P'‖ := by rw [norm_sub_rev]; ring

lemma norm_inv_mul_sub_le {P P' : Matrix n n ℂ} (hP : IsUnit P) (hP' : IsUnit P') (hn : ‖P⁻¹‖ ≤ 2)
    (hn' : ‖P'⁻¹‖ ≤ 2) (E E' : Matrix n n ℂ) :
    ‖P⁻¹ * E - P'⁻¹ * E'‖ ≤ 2 * ‖E - E'‖ + 4 * ‖P - P'‖ * ‖E'‖ := by
  have e : P⁻¹ * E - P'⁻¹ * E' = P⁻¹ * (E - E') + (P⁻¹ - P'⁻¹) * E' := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (norm_inv_sub_le hP hP' hn hn') (norm_nonneg _)

lemma isUnit_transpose' {P : Matrix n n ℂ} (hP : IsUnit P) : IsUnit Pᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).1 hP

/-- `𝒲 = 𝒮ᵗ M T` ((5.43)). -/
lemma interpW_eq (P Q Z : Matrix n n ℂ) {ι τ δ : ℝ} (hδ : (1 - ι) * τ = δ) :
    interpW ι (Pᵀ * (1 - (τ : ℂ) • Z) * Q) (Pᵀ * Q) = Pᵀ * (1 - (δ : ℂ) • Z) * Q := by
  have e : (1 - (δ : ℂ) • Z) = (ι : ℂ) • 1 + ((1 - ι : ℝ) : ℂ) • (1 - (τ : ℂ) • Z) := by
    rw [← hδ, smul_sub, smul_smul]
    push_cast
    module
  rw [interpW, e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul]

/-- `1 - τ'𝒴S = M⁻¹(1 - τXS)`. -/
lemma one_sub_cont (X S : Matrix n n ℂ) {δ τ τ' : ℝ} (hδ : δ + τ' = τ)
    (hM : IsUnit (1 - (δ : ℂ) • (X * S))) :
    1 - (τ' : ℂ) • ((1 - (δ : ℂ) • (X * S))⁻¹ * X * S) =
      (1 - (δ : ℂ) • (X * S))⁻¹ * (1 - (τ : ℂ) • (X * S)) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  set M := 1 - (δ : ℂ) • (X * S) with hM_def
  have e : 1 - (τ : ℂ) • (X * S) = M - (τ' : ℂ) • (X * S) := by
    rw [hM_def, ← hδ]; push_cast; module
  rw [e, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hd, Matrix.mul_smul, Matrix.mul_assoc]

/-- The comparison matrix of the continuation with the transforms kept: `𝒮ᵗ(1 - τ'𝒴S)T = Φ𝒲⁻¹Ψ`, and `𝒴 = T𝒲⁻¹𝒮ᵗX`. -/
lemma cont_identify (P Q X S : Matrix n n ℂ) {δ τ τ' : ℝ} (hδ : δ + τ' = τ) (hP : IsUnit P) (hQ : IsUnit Q)
    (hM : IsUnit (1 - (δ : ℂ) • (X * S))) :
    Pᵀ * (1 - (τ' : ℂ) • ((1 - (δ : ℂ) • (X * S))⁻¹ * X * S)) * Q =
        (Pᵀ * (1 - (τ : ℂ) • (X * S)) * Q) * (Pᵀ * (1 - (δ : ℂ) • (X * S)) * Q)⁻¹ * (Pᵀ * Q) ∧
      (1 - (δ : ℂ) • (X * S))⁻¹ * X = Q * (Pᵀ * (1 - (δ : ℂ) • (X * S)) * Q)⁻¹ * Pᵀ * X := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have hPd := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_transpose' hP)
  have hQd := (Matrix.isUnit_iff_isUnit_det _).1 hQ
  set M := 1 - (δ : ℂ) • (X * S) with hM_def
  set A := 1 - (τ : ℂ) • (X * S) with hA_def
  have hinv : (Pᵀ * M * Q)⁻¹ = Q⁻¹ * M⁻¹ * (Pᵀ)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hcomm : A * M = M * A := by
    rw [hA_def, hM_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hAM : A * M⁻¹ = M⁻¹ * A := by
    calc A * M⁻¹ = M⁻¹ * (M * A) * M⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
      _ = M⁻¹ * A := by
          rw [← hcomm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  constructor
  · rw [one_sub_cont X S hδ hM, hinv]
    calc Pᵀ * (M⁻¹ * A) * Q = Pᵀ * (A * M⁻¹) * Q := by rw [hAM]
      _ = Pᵀ * A * (Q * Q⁻¹) * M⁻¹ * ((Pᵀ)⁻¹ * Pᵀ) * Q := by
          rw [Matrix.mul_nonsing_inv _ hQd, Matrix.nonsing_inv_mul _ hPd]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [hinv]
    calc M⁻¹ * X = (Q * Q⁻¹) * M⁻¹ * ((Pᵀ)⁻¹ * Pᵀ) * X := by
          rw [Matrix.mul_nonsing_inv _ hQd, Matrix.nonsing_inv_mul _ hPd, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Changing the transforms: `𝒮'ᵗ Z T' = (𝒮⁻¹𝒮')ᵗ (𝒮ᵗ Z T) (T⁻¹T')`. -/
lemma change_transforms (P P' Q Q' Z : Matrix n n ℂ) (hP : IsUnit P) (hQ : IsUnit Q) :
    P'ᵀ * Z * Q' = (P⁻¹ * P')ᵀ * (Pᵀ * Z * Q) * (Q⁻¹ * Q') := by
  have hPd := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have hQd := (Matrix.isUnit_iff_isUnit_det _).1 hQ
  rw [Matrix.transpose_mul]
  calc P'ᵀ * Z * Q' = P'ᵀ * (P * P⁻¹)ᵀ * Z * ((Q * Q⁻¹) * Q') := by
        rw [Matrix.mul_nonsing_inv _ hPd, Matrix.mul_nonsing_inv _ hQd, Matrix.transpose_one, Matrix.mul_one,
          Matrix.one_mul]
    _ = _ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

end QD.Continuation
