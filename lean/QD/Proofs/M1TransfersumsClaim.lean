module

public import QD.Statements.M1.M1TransfersumsClaim
public import QD.Statements.M1.M1Sums
public import QD.Lib.TransferSums
public import QD.Lib.WardContinuation
public import QD.Lib.Walk

/-!
# Proof of the text claim `M1TransfersumsClaim`

§5.6. The factorization (5.33) and the sums of `C_τ` come from `QD.Lib.TransferSums`. The sums
of `𝒞_τ` follow from `𝓕_τ(Δ𝟙 + τv) = 𝓕_τᵗ(Δ𝟙 + τv) = Δ𝟙`. The input Lemma 5.8 is not needed: it is stated for the grid average
and the semicircle `v_*` only.
-/

public section

open scoped Matrix

namespace QD.M1TransfersumsClaim

open QD.Lib.WardContinuation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Text claim `M1TransfersumsClaim`** (§5.6). -/
theorem proof : QD.M1Sums.Stmt → QD.M1TransfersumsClaim.Stmt := by
  intro _ cstar _ _ Λ _ c _ _ 𝒬 hQ τ _ Δ vs hd v X S hW hN F T u r
  have hS : (cplx S)ᵀ = cplx S := by
    ext x y
    exact congrArg Complex.ofReal (QD.Lib.Walk.walkMatrix_symm (cf := c) y x)
  have hS1 : cplx S *ᵥ 1 = 1 := by
    funext x
    have h := congrArg Complex.ofReal (QD.Lib.Walk.walkMatrix_row_sum (cf := c) x)
    simpa [Matrix.mulVec, dotProduct, cplx, S] using h
  have hQ1 : 𝒬 *ᵥ 1 = 1 := hQ
  have hu : u = Δ • 1 + (τ : ℂ) • v := by
    funext x
    simp [u]
  have hconst : (fun _ => Δ : Λ → ℂ) = Δ • 1 := by
    funext x
    simp
  have hF := transfer_mulVec_gap hS hW hN
  rw [← hu, ← hconst] at hF
  have hT1 : T *ᵥ 1 = (Δ + τ * vs)⁻¹ • u := by
    have h : (Matrix.diagonal fun x => v x - vs) *ᵥ 1 = fun x => v x - vs := by
      funext x
      simp [Matrix.mulVec_diagonal]
    simp only [T, transformT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQ1, h]
    funext x
    simp only [u, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hcomp : ∀ G : Matrix Λ Λ ℂ, G *ᵥ u = (fun _ => Δ) → Tᵀ *ᵥ (G *ᵥ (T *ᵥ 1)) = r := by
    intro G hG
    rw [hT1, Matrix.mulVec_smul, hG, hconst, smul_smul, Matrix.mulVec_smul, inv_mul_eq_div]
    rfl
  have hC := QD.Lib.TransferSums.sums_centredC hS hS1 hQ1 hd hW
  refine ⟨QD.Lib.TransferSums.transfer_eq_factor S τ X hN, hF.1, hF.2, ?_, ?_, hC.1, hC.2⟩
  · change (Tᵀ * F * T) *ᵥ 1 = r
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hcomp F hF.1
  · change (Tᵀ * F * T)ᵀ *ᵥ 1 = r
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    exact hcomp Fᵀ hF.2

end QD.M1TransfersumsClaim
