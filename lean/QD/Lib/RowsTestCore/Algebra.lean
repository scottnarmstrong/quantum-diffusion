module

public import QD.Defs.M13.RowsEvent

/-!
# Lemma 18.6: algebra of the row against tests

* `rowPair_vecMul`: `(Y A) f = Y (A f)` (sums without conjugation).
* `cont_adapted`: the continuation identity of Step 1, `X̄_s f̃_s = X̄₁ f_r` with `f̃_s = f_r + τ S X̄₁ f_r` (18.13),
  from `X̄_s (Id + τ S X̄₁) = X̄₁`.
* `rowPair_rowVector`: the row against a test is the form `⟨ψ₂, Q ψ₁⟩` of one matrix `Q`.
* scaling of the row, its noise and drift coefficients, and of the regularized initial form in the inputs.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `(Y A) f = Y (A f)`, for sums against tests without conjugation. -/
lemma rowPair_vecMul (Y : Λ → ℂ) (A : Matrix Λ Λ ℂ) (f : Λ → ℂ) : rowPair (Y ᵥ* A) f = rowPair Y (A *ᵥ f) := by
  unfold rowPair
  change (Y ᵥ* A) ⬝ᵥ f = Y ⬝ᵥ (A *ᵥ f)
  exact (Matrix.dotProduct_mulVec Y A f).symm

lemma rowPair_add (Y : Λ → ℂ) (f g : Λ → ℂ) : rowPair Y (f + g) = rowPair Y f + rowPair Y g := by
  unfold rowPair
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma rowPair_sub (Y : Λ → ℂ) (f g : Λ → ℂ) : rowPair Y (f - g) = rowPair Y f - rowPair Y g := by
  unfold rowPair
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma rowPair_smul (Y : Λ → ℂ) (c : ℂ) (f : Λ → ℂ) : rowPair Y (c • f) = c * rowPair Y f := by
  unfold rowPair
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma rowPair_add_left (Y Y' : Λ → ℂ) (f : Λ → ℂ) : rowPair (Y + Y') f = rowPair Y f + rowPair Y' f := by
  unfold rowPair
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The continuation identity at the matrix level: with `X̄_δ = 𝒴_δ(X)` and `X̄ = 𝒴_{δ+τ}(X)`,
`X̄_δ + τ X̄_δ S X̄ = X̄`. -/
lemma cont_adapted_mat {S : Matrix Λ Λ ℝ} {X : Matrix Λ Λ ℂ} {δ τ : ℝ}
    (h₁ : IsUnit (1 - (δ : ℂ) • (X * cplx S))) (h₂ : IsUnit (1 - ((δ + τ : ℝ) : ℂ) • (X * cplx S))) :
    continuation S δ X + (τ : ℂ) • (continuation S δ X * (cplx S * continuation S (δ + τ) X)) =
      continuation S (δ + τ) X := by
  set B := 1 - (δ : ℂ) • (X * cplx S) with hB
  set A := 1 - ((δ + τ : ℝ) : ℂ) • (X * cplx S) with hA
  have hBi : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).1 h₁)
  have hBi' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).1 h₁)
  have hAi' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 h₂)
  have hBA : B = A + (τ : ℂ) • (X * cplx S) := by
    rw [hA, hB, Complex.ofReal_add, add_smul]
    abel
  unfold continuation
  rw [← hA, ← hB]
  have e1 : B * (B⁻¹ * X) = X := by rw [← Matrix.mul_assoc, hBi', Matrix.one_mul]
  have e2 : B * (A⁻¹ * X) = X + (τ : ℂ) • (X * (cplx S * (A⁻¹ * X))) := by
    rw [hBA, Matrix.add_mul, ← Matrix.mul_assoc, hAi', Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have key : B * (B⁻¹ * X + (τ : ℂ) • (B⁻¹ * X * (cplx S * (A⁻¹ * X)))) = B * (A⁻¹ * X) := by
    rw [e2, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc B (B⁻¹ * X), e1]
  have h3 := congrArg (fun Z => B⁻¹ * Z) key
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹ B, hBi, Matrix.one_mul, Matrix.one_mul] at h3
  exact h3

/-- **The continuation identity of Step 1** (proof of Lemma 18.6): `X̄_s f̃_s = X̄₁ f_r` for the adapted
test
`f̃_s = f_r + τ S X̄₁ f_r`. -/
lemma cont_adapted {S : Matrix Λ Λ ℝ} {X : Matrix Λ Λ ℂ} {δ τ : ℝ}
    (h₁ : IsUnit (1 - (δ : ℂ) • (X * cplx S))) (h₂ : IsUnit (1 - ((δ + τ : ℝ) : ℂ) • (X * cplx S))) (f : Λ → ℂ) :
    continuation S δ X *ᵥ adaptedTest S τ (continuation S (δ + τ) X) f = continuation S (δ + τ) X *ᵥ f := by
  conv_rhs => rw [← cont_adapted_mat h₁ h₂]
  unfold adaptedTest
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- The row against a site function is the form of one matrix: `Y f = ⟨ψ₂, (∑ₓ fₓ G₂ Pₓ G₁) ψ₁⟩`. -/
lemma rowPair_rowVector (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (f : Λ → ℂ) :
    rowPair (rowVector G₂ G₁ ψ₂ ψ₁) f = star ψ₂ ⬝ᵥ ((∑ x, f x • (G₂ * siteProj M x * G₁)) *ᵥ ψ₁) := by
  unfold rowPair rowVector
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Scaling of the inputs in a form `⟨ψ₂, A ψ₁⟩`. -/
lemma form_smul (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (c d : ℂ) :
    star (c • ψ₂) ⬝ᵥ (A *ᵥ (d • ψ₁)) = (conj c * d) * (star ψ₂ ⬝ᵥ (A *ᵥ ψ₁)) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  simp only [RCLike.star_def]
  ring

lemma rowVector_smul (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (c d : ℂ) :
    rowVector G₂ G₁ (c • ψ₂) (d • ψ₁) = (conj c * d) • rowVector G₂ G₁ ψ₂ ψ₁ := by
  funext x
  simp only [rowVector, Pi.smul_apply, smul_eq_mul]
  exact form_smul _ _ _ c d

/-- The regularized initial form is quadratic: `U(cψ) = |c|² U(ψ)`. -/
lemma rowForm_smul (J : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ : Λ × Fin M → ℂ) (c : ℂ) :
    rowForm J G (c • ψ) = ‖c‖ ^ 2 * rowForm J G ψ := by
  unfold rowForm
  have h1 := form_smul (matImPart G) ψ ψ c c
  have h2 := form_smul 1 ψ ψ c c
  simp only [Matrix.one_mulVec] at h2
  rw [h1, h2, mul_comm (conj c) c, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

end QD.Lib.RowsTestCore
