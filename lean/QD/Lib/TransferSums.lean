module

public import QD.Defs.M1.Transforms

/-!
# Library: the factorization of the transfer matrix and the sums of the comparison matrix

(5.33) (§5.6) and the sums `C_τ𝟙 = C_τᵗ𝟙 = α_τ T_τᵗ𝟙` (proof of Lemma 5.8).
-/

public section

open scoped Matrix

namespace QD.Lib.TransferSums

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The factorization (5.33): `𝓕_τ = (1 + τX(1 - S))⁻¹(1 - τXS)`. -/
lemma transfer_eq_factor (S : Matrix n n ℝ) (t : ℝ) (X : Matrix n n ℂ)
    (hN : IsUnit (1 + (t : ℂ) • (X * (1 - cplx S)))) :
    transfer S t X = (1 + (t : ℂ) • (X * (1 - cplx S)))⁻¹ * (1 - (t : ℂ) • (X * cplx S)) := by
  have hNd := (Matrix.isUnit_iff_isUnit_det _).1 hN
  have e : 1 - (t : ℂ) • (X * cplx S) = (1 + (t : ℂ) • (X * (1 - cplx S))) - (t : ℂ) • X := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    module
  rw [transfer, e, Matrix.mul_sub ((1 + (t : ℂ) • (X * (1 - cplx S)))⁻¹), Matrix.nonsing_inv_mul _ hNd]

/-- Both sums of `C_τ` are `α_τ T_τᵗ𝟙` (proof of Lemma 5.8). -/
lemma sums_centredC {S : Matrix n n ℝ} {𝒬 X : Matrix n n ℂ} {τ : ℝ} {Δ vs : ℂ} {v : n → ℂ}
    (hS : (cplx S)ᵀ = cplx S) (hS1 : cplx S *ᵥ 1 = 1) (hQ1 : 𝒬 *ᵥ 1 = 1) (hd : Δ + τ * vs ≠ 0)
    (hW : WardPair S τ Δ v X) :
    centredC S τ X (transformT 𝒬 τ Δ vs v) *ᵥ 1 = alphaTau τ Δ vs • ((transformT 𝒬 τ Δ vs v)ᵀ *ᵥ 1) ∧
      (centredC S τ X (transformT 𝒬 τ Δ vs v))ᵀ *ᵥ 1 = alphaTau τ Δ vs • ((transformT 𝒬 τ Δ vs v)ᵀ *ᵥ 1) := by
  set T := transformT 𝒬 τ Δ vs v with hT
  set q : n → ℂ := Δ • 1 + (τ : ℂ) • (cplx S *ᵥ v) with hq
  have hXq : X *ᵥ q = v ∧ Xᵀ *ᵥ q = v := by
    have e : q = fun x => Δ + ((τ : ℂ) • (cplx S *ᵥ v)) x := by
      funext x
      simp [hq]
    rw [e]
    exact hW
  have hT1 : T *ᵥ 1 = (Δ + τ * vs)⁻¹ • (Δ • 1 + (τ : ℂ) • v) := by
    rw [hT, transformT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQ1]
    funext x
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
    field_simp
    ring
  have hST : cplx S *ᵥ (T *ᵥ 1) = (Δ + τ * vs)⁻¹ • q := by
    rw [hT1, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hS1]
  have hs1 : transformS S T *ᵥ 1 = (Δ + τ * vs)⁻¹ • q := by
    rw [transformS, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_sub, hS1, hST]
    abel
  have hst1 : (transformS S T)ᵀ *ᵥ 1 = Tᵀ *ᵥ 1 := by
    rw [transformS, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, hS, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hS1,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have key : ∀ Y : Matrix n n ℂ, Y *ᵥ q = v →
      (Δ + τ * vs)⁻¹ • (Δ • 1 + (τ : ℂ) • v) - (τ : ℂ) • (Y *ᵥ ((Δ + τ * vs)⁻¹ • q)) =
        alphaTau τ Δ vs • (1 : n → ℂ) := by
    intro Y hY
    rw [Matrix.mulVec_smul, hY, alphaTau, div_eq_inv_mul]
    module
  constructor
  · rw [centredC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hST]
    rw [hT1, key X hXq.1, Matrix.mulVec_smul, hst1]
  · rw [centredC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hS,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hs1, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have e : (Δ + τ * vs)⁻¹ • q - (τ : ℂ) • (cplx S *ᵥ (Xᵀ *ᵥ ((Δ + τ * vs)⁻¹ • q))) =
        alphaTau τ Δ vs • (1 : n → ℂ) := by
      rw [Matrix.mulVec_smul Xᵀ, hXq.2, Matrix.mulVec_smul, hq, alphaTau, div_eq_inv_mul]
      module
    rw [e, Matrix.mulVec_smul]

end QD.Lib.TransferSums
