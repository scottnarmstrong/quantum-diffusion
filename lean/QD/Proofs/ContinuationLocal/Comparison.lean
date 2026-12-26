module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Shifted
public import QD.Lib.Cplx

/-!
# Lemma 11.3, Step 1: zero sums of `𝒞_{τ'}` at a real parameter

Source: (with (5.34)): at `Δ = 0` the transform sends `𝟙` to `v/v_*`, and the Ward
identities `τ𝒴Sv = τ𝒴ᵗSv = v` give `𝓕v = 0` and `vᵗ𝓕 = 0`, so both sums of `𝒞 = Tᵗ𝓕T` vanish.
-/

@[expose] public section

open scoped Matrix

namespace QD.ContinuationLocal

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- At `Δ = 0`, `T𝟙 = v/v_*`. -/
lemma transformT_mulVec_one (𝒬 : Matrix Λ Λ ℂ) (h𝒬 : 𝒬 *ᵥ (fun _ => 1) = fun _ => 1) {τ : ℝ} (hτ : τ ≠ 0)
    {vs : ℂ} (hvs : vs ≠ 0) (v : Λ → ℂ) : transformT 𝒬 τ 0 vs v *ᵥ (fun _ => 1) = vs⁻¹ • v := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  have hc : (τ : ℂ) / (0 + τ * vs) = vs⁻¹ := by
    rw [zero_add, div_mul_eq_div_div, div_self hτ', one_div]
  rw [transformT, hc, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h𝒬]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, mul_one, smul_eq_mul]
  field_simp
  ring

/-- `𝓕v = 0` and `vᵗ𝓕 = 0` from the Ward identities at `Δ = 0`. -/
lemma transfer_ward (S : Matrix Λ Λ ℝ) (hS : Sᵀ = S) (τ : ℝ) (v : Λ → ℂ) (Y : Matrix Λ Λ ℂ)
    (hW : WardPair S τ 0 v Y) (hA : IsUnit (1 + (τ : ℂ) • (Y * (1 - cplx S)))) :
    transfer S τ Y *ᵥ v = 0 ∧ v ᵥ* transfer S τ Y = 0 := by
  set A := 1 + (τ : ℂ) • (Y * (1 - cplx S)) with hAdef
  set B := 1 + (τ : ℂ) • ((1 - cplx S) * Y) with hBdef
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    have h := Matrix.det_one_add_mul_comm ((τ : ℂ) • Y) (1 - cplx S)
    rw [hAdef, ← Matrix.smul_mul] at hA
    rw [hBdef, ← Matrix.mul_smul, ← h]
    exact hA
  have hY1 : Y *ᵥ ((τ : ℂ) • (cplx S *ᵥ v)) = v := by
    have := hW.1
    simp only [zero_add] at this
    exact this
  have hY2 : Yᵀ *ᵥ ((τ : ℂ) • (cplx S *ᵥ v)) = v := by
    have := hW.2
    simp only [zero_add] at this
    exact this
  have hSc : (cplx S)ᵀ = cplx S := by rw [← QD.Lib.Cplx.cplx_transpose, hS]
  have hAv : A *ᵥ v = (τ : ℂ) • (Y *ᵥ v) := by
    rw [hAdef, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_sub, smul_sub]
    have : (τ : ℂ) • (Y *ᵥ (cplx S *ᵥ v)) = v := by
      rw [← Matrix.mulVec_smul]
      exact hY1
    rw [this]
    abel
  have hSY : (τ : ℂ) • (v ᵥ* cplx S ᵥ* Y) = v := by
    have e : v ᵥ* cplx S ᵥ* Y = Yᵀ *ᵥ (cplx S *ᵥ v) := by
      rw [Matrix.mulVec_transpose]
      congr 1
      rw [← Matrix.vecMul_transpose, hSc]
    rw [e, ← Matrix.mulVec_smul]
    exact hY2
  have hvB : v ᵥ* B = v ᵥ* ((τ : ℂ) • Y) := by
    have e : v ᵥ* B = v + (τ : ℂ) • (v ᵥ* Y) - (τ : ℂ) • (v ᵥ* cplx S ᵥ* Y) := by
      rw [hBdef, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, Matrix.vecMul_sub,
        Matrix.vecMul_one, Matrix.sub_vecMul, smul_sub]
      abel
    rw [e, hSY, Matrix.vecMul_smul]
    abel
  have hdA := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hdB := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have hAY : A⁻¹ * ((τ : ℂ) • Y) = ((τ : ℂ) • Y) * B⁻¹ := by
    have h : A * ((τ : ℂ) • Y) = ((τ : ℂ) • Y) * B := by
      simp only [hAdef, hBdef, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc, smul_add]
    calc A⁻¹ * ((τ : ℂ) • Y) = A⁻¹ * ((τ : ℂ) • Y) * B * B⁻¹ := by
          rw [Matrix.mul_assoc _ B, Matrix.mul_nonsing_inv _ hdB, Matrix.mul_one]
      _ = A⁻¹ * (A * ((τ : ℂ) • Y)) * B⁻¹ := by rw [h, Matrix.mul_assoc A⁻¹]
      _ = ((τ : ℂ) • Y) * B⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdA, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [transfer, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← hAv,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdA, Matrix.one_mulVec, sub_self]
  · rw [transfer, Matrix.vecMul_sub, Matrix.vecMul_one, ← hAdef, hAY, ← Matrix.vecMul_vecMul, ← hvB,
      Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdB, Matrix.vecMul_one, sub_self]

/-- Both sums of `𝒞 = Tᵗ𝓕T` vanish at `Δ = 0` for a Ward pair. -/
lemma comparison_zeroSums (S : Matrix Λ Λ ℝ) (hS : Sᵀ = S) (𝒬 : Matrix Λ Λ ℂ)
    (h𝒬 : 𝒬 *ᵥ (fun _ => 1) = fun _ => 1) {τ : ℝ} (hτ : τ ≠ 0) {vs : ℂ} (hvs : vs ≠ 0) (v : Λ → ℂ)
    (Y : Matrix Λ Λ ℂ) (hW : WardPair S τ 0 v Y) (hA : IsUnit (1 + (τ : ℂ) • (Y * (1 - cplx S)))) :
    HasZeroSums (comparisonC (transformT 𝒬 τ 0 vs v) (transfer S τ Y)) := by
  obtain ⟨h1, h2⟩ := transfer_ward S hS τ v Y hW hA
  have hT := transformT_mulVec_one 𝒬 h𝒬 hτ hvs v
  set T := transformT 𝒬 τ 0 vs v
  set F := transfer S τ Y
  refine ⟨?_, ?_⟩
  · rw [comparisonC, ← Matrix.mulVec_mulVec, hT, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_zero, smul_zero]
  · rw [comparisonC, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, hT, Matrix.smul_vecMul,
      h2, smul_zero, Matrix.zero_vecMul]

end QD.ContinuationLocal
