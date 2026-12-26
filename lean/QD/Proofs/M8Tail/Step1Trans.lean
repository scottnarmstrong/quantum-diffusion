module

public import QD.Proofs.M8Tail.StretchDelta
public import QD.Lib.ContinuationMap

/-!
# The start of `Δ` and the transposed orientation (proof of Lemma 13.9)

* `delta_start_eq`: `X₁u_{s₁} = X̄_{s'}f` (so `Δ_{s₁} = 0`, the hypothesis `hY0` of `row_det` with `Y₀ = X₁`).
* `continuation_transpose`: for a symmetric `S`, `(X̄)ᵀ = continuation S δ Xᵀ`. With `𝒳(G, G*)ᵀ` along the path this is the
  transposed orientation `tr = true` of `RowBound` ("the same argument with the transposed Ward identity" ):
  `(Xᵀ - X̄ᵀ)f` is the end form of `row_det` for the transposed matrices.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Tail

/-- `X₁u_{s₁} = X̄_{s'}f`. -/
lemma delta_start_eq {Λ : Finset (Fin 3 → ℤ)} (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) (s₁ s' : ℝ)
    (h' : IsUnit (1 - ((s' - s₁ : ℝ) : ℂ) • (X₁ * cplx S))) (f : Λ → ℂ) :
    X₁ *ᵥ dualVec S X₁ s₁ s' f s₁ = continuation S (s' - s₁) X₁ *ᵥ f := by
  have h0 : IsUnit (1 - ((s₁ - s₁ : ℝ) : ℂ) • (X₁ * cplx S)) := by simp
  have h := bar_mulVec_dual S X₁ h0 h' f
  rwa [sub_self, continuation_zero] at h

lemma cplx_transpose {σ : Type*} (S : Matrix σ σ ℝ) : (cplx S)ᵀ = cplx Sᵀ := by
  ext x y
  rfl

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The continuation commutes with the transpose for a symmetric `S`. -/
lemma continuation_transpose (S : Matrix σ σ ℝ) (hS : Sᵀ = S) (δ : ℝ) (X : Matrix σ σ ℂ)
    (h : IsUnit (1 - (δ : ℂ) • (X * cplx S))) :
    (continuation S δ X)ᵀ = continuation S δ Xᵀ := by
  have hT : (1 - (δ : ℂ) • (X * cplx S))ᵀ = 1 - (δ : ℂ) • (cplx S * Xᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, cplx_transpose, hS]
  have hu' : IsUnit (1 - (δ : ℂ) • (Xᵀ * cplx S)) := by
    have h2 := (QD.Lib.ContinuationMap.continuation_swap S δ X h).1
    rw [Matrix.isUnit_iff_isUnit_det] at h2 ⊢
    have : 1 - (δ : ℂ) • (Xᵀ * cplx S) = (1 - (δ : ℂ) • (cplx S * X))ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, cplx_transpose, hS]
    rwa [this, Matrix.det_transpose]
  rw [(QD.Lib.ContinuationMap.continuation_swap S δ Xᵀ hu').2, continuation, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hT]

end QD.M8Tail
