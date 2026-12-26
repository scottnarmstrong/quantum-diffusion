module

public import QD.Proofs.RowsEvolution.Drift
public import QD.Lib.MatrixNorms

/-!
# The drift of the row in Euclidean norms (Step 2 of Lemma 18.5)

`sum_norm_rowDrift_le`: by `rowDrift_eq` and Cauchy–Schwarz over the sites and directions, `‖Y^d‖₁` is at most the sum of
five products of Euclidean norms: the two insertions of `𝒲`, and the three products with a shift in at least one factor.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squared Euclidean norm of an orbital vector. -/
noncomputable def nsq (v : Λ × Fin M → ℂ) : ℝ :=
  ∑ p, ‖v p‖ ^ 2

lemma nsq_nonneg (v : Λ × Fin M → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nsq_mulVec_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) :
    nsq (A *ᵥ v) ≤ ‖A‖ ^ 2 * nsq v :=
  QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A v

/-- The `ℓ¹` sum of one pairing through `Pₓ`. -/
lemma sum_norm_dot_mul_site_le (ψ₂ ψ₁ : Λ × Fin M → ℂ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ x : Λ, ‖star ψ₂ ⬝ᵥ ((A * siteProj M x * B) *ᵥ ψ₁)‖ ≤ √(nsq (Aᴴ *ᵥ ψ₂)) * √(nsq (B *ᵥ ψ₁)) := by
  simp only [dot_mul_site]
  exact sum_norm_dot_site_le _ _

/-- The `ℓ¹` sum of a sum over directions of pairings through `Pₓ`. -/
lemma sum_norm_sum_dot_mul_site_le {ι : Type*} [Fintype ι] (ψ₂ ψ₁ : Λ × Fin M → ℂ)
    (A B : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ x : Λ, ‖∑ i, star ψ₂ ⬝ᵥ ((A i * siteProj M x * B i) *ᵥ ψ₁)‖ ≤
      √(∑ i, nsq ((A i)ᴴ *ᵥ ψ₂)) * √(∑ i, nsq (B i *ᵥ ψ₁)) := by
  simp only [dot_mul_site]
  exact sum_norm_sum_dot_site_le _ _

/-- **`‖Y^d‖₁` by Euclidean norms** (Step 2). -/
theorem sum_norm_rowDrift_le {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (s : ℝ)
    (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    let S := walkMatrix cf Λ
    ∑ x, ‖rowDrift S s G₂ G₁ ψ₂ ψ₁ x‖ ≤
      √(nsq ((resolventDrift S s G₂)ᴴ *ᵥ ψ₂)) * √(nsq (G₁ *ᵥ ψ₁)) +
      √(nsq (G₂ᴴ *ᵥ ψ₂)) * √(nsq (resolventDrift S s G₁ *ᵥ ψ₁)) +
      √(∑ ι, nsq ((G₂ * shiftDir S s G₂ ι * G₂)ᴴ *ᵥ ψ₂)) * √(∑ ι, nsq ((G₁ * modDir S s G₁ ι * G₁) *ᵥ ψ₁)) +
      √(∑ ι, nsq ((G₂ * modDir S s G₂ ι * G₂)ᴴ *ᵥ ψ₂)) * √(∑ ι, nsq ((G₁ * shiftDir S s G₁ ι * G₁) *ᵥ ψ₁)) +
      √(∑ ι, nsq ((G₂ * shiftDir S s G₂ ι * G₂)ᴴ *ᵥ ψ₂)) * √(∑ ι, nsq ((G₁ * shiftDir S s G₁ ι * G₁) *ᵥ ψ₁)) := by
  intro S
  have h1 := sum_norm_dot_mul_site_le ψ₂ ψ₁ (resolventDrift S s G₂) G₁
  have h2 := sum_norm_dot_mul_site_le ψ₂ ψ₁ G₂ (resolventDrift S s G₁)
  have h3 := sum_norm_sum_dot_mul_site_le ψ₂ ψ₁ (fun ι => G₂ * shiftDir S s G₂ ι * G₂)
    (fun ι => G₁ * modDir S s G₁ ι * G₁)
  have h4 := sum_norm_sum_dot_mul_site_le ψ₂ ψ₁ (fun ι => G₂ * modDir S s G₂ ι * G₂)
    (fun ι => G₁ * shiftDir S s G₁ ι * G₁)
  have h5 := sum_norm_sum_dot_mul_site_le ψ₂ ψ₁ (fun ι => G₂ * shiftDir S s G₂ ι * G₂)
    (fun ι => G₁ * shiftDir S s G₁ ι * G₁)
  have hpt : ∀ x, ‖rowDrift S s G₂ G₁ ψ₂ ψ₁ x‖ ≤
      ‖star ψ₂ ⬝ᵥ ((resolventDrift S s G₂ * siteProj M x * G₁) *ᵥ ψ₁)‖ +
      ‖star ψ₂ ⬝ᵥ ((G₂ * siteProj M x * resolventDrift S s G₁) *ᵥ ψ₁)‖ +
      ‖∑ ι, star ψ₂ ⬝ᵥ ((G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * modDir S s G₁ ι * G₁)) *ᵥ ψ₁)‖ +
      ‖∑ ι, star ψ₂ ⬝ᵥ ((G₂ * modDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁)) *ᵥ ψ₁)‖ +
      ‖∑ ι, star ψ₂ ⬝ᵥ ((G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁)) *ᵥ ψ₁)‖ := by
    intro x
    rw [rowDrift_eq hcf hdeg]
    simp only [Matrix.add_mulVec, dotProduct_add, Finset.sum_add_distrib]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (star ψ₂ ⬝ᵥ ((resolventDrift S s G₂ * siteProj M x * G₁) *ᵥ ψ₁))
      (star ψ₂ ⬝ᵥ ((G₂ * siteProj M x * resolventDrift S s G₁) *ᵥ ψ₁))
    have h6 := norm_add₃_le (a := ∑ ι, star ψ₂ ⬝ᵥ
        ((G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * modDir S s G₁ ι * G₁)) *ᵥ ψ₁))
      (b := ∑ ι, star ψ₂ ⬝ᵥ ((G₂ * modDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁)) *ᵥ ψ₁))
      (c := ∑ ι, star ψ₂ ⬝ᵥ
        ((G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁)) *ᵥ ψ₁))
    linarith
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  simp only [Finset.sum_add_distrib]
  linarith

end QD.RowsEvolution
