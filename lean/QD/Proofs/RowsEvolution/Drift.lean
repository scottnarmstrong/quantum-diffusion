module

public import QD.Defs.M13.Rows
public import QD.Lib.TraceIto

/-!
# Step 1 of the proof of Lemma 18.5: the drift of the row

With `V'_ι = V_ι - T_ι`, `T_ι = τ diag(S f_ι)` (Step 1), the product of the two noise coefficients is
`V ⊗ V - T₂ ⊗ V'₁ - V'₂ ⊗ T₁ - T₂ ⊗ T₁`. The covariance identity ((18.10), `sum_direction_mul_mul_walk`) turns the
first term into `(Y S X)_x`, so the drift `Y^d` is the two insertions of `𝒲` minus three products, each with a shift in at
least one factor (`rowDrift_eq`). Cauchy–Schwarz over the sites and the directions bounds its `ℓ¹` norm by Euclidean norms
(`sum_norm_rowDrift_le`).
-/

@[expose] public section

open scoped Matrix

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The shift `T_ι = τ diag(S f_ι)` of the modified direction at `G`. -/
noncomputable def shiftDir (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S s G (direction S ι))

/-- The modified direction `V'_ι` at `G`. -/
noncomputable def modDir (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  modDirection S s G (direction S ι)

lemma modDir_eq (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) :
    modDir S s G ι = direction S ι - shiftDir S s G ι := rfl

/-- A pairing through the middle of a product with a site projection. -/
lemma dot_mul_site (ψ₂ ψ₁ : Λ × Fin M → ℂ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    star ψ₂ ⬝ᵥ ((A * siteProj M x * B) *ᵥ ψ₁) = star (Aᴴ *ᵥ ψ₂) ⬝ᵥ (siteProj M x *ᵥ (B *ᵥ ψ₁)) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The site pairing written out. -/
lemma dot_siteProj (a b : Λ × Fin M → ℂ) (x : Λ) :
    star a ⬝ᵥ (siteProj M x *ᵥ b) = ∑ p : Λ × Fin M, if p.1 = x then star (a p) * b p else 0 := by
  simp only [dotProduct, siteProj, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-- Cauchy–Schwarz over the sites: `∑ₓ |⟨a, Pₓ b⟩| ≤ ‖a‖ ‖b‖`. -/
lemma sum_norm_dot_site_le (a b : Λ × Fin M → ℂ) :
    ∑ x : Λ, ‖star a ⬝ᵥ (siteProj M x *ᵥ b)‖ ≤ √(∑ p, ‖a p‖ ^ 2) * √(∑ p, ‖b p‖ ^ 2) := by
  have h1 : ∀ x : Λ, ‖star a ⬝ᵥ (siteProj M x *ᵥ b)‖ ≤
      ∑ p : Λ × Fin M, if p.1 = x then ‖a p‖ * ‖b p‖ else 0 := by
    intro x
    rw [dot_siteProj]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    split_ifs <;> simp
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Cauchy–Schwarz over the sites and the directions. -/
lemma sum_norm_sum_dot_site_le {ι : Type*} [Fintype ι] (a b : ι → Λ × Fin M → ℂ) :
    ∑ x : Λ, ‖∑ i, star (a i) ⬝ᵥ (siteProj M x *ᵥ b i)‖ ≤
      √(∑ i, ∑ p, ‖a i p‖ ^ 2) * √(∑ i, ∑ p, ‖b i p‖ ^ 2) := by
  calc ∑ x : Λ, ‖∑ i, star (a i) ⬝ᵥ (siteProj M x *ᵥ b i)‖
      ≤ ∑ x : Λ, ∑ i, ‖star (a i) ⬝ᵥ (siteProj M x *ᵥ b i)‖ :=
        Finset.sum_le_sum fun x _ => norm_sum_le _ _
    _ = ∑ i, ∑ x : Λ, ‖star (a i) ⬝ᵥ (siteProj M x *ᵥ b i)‖ := Finset.sum_comm
    _ ≤ ∑ i, √(∑ p, ‖a i p‖ ^ 2) * √(∑ p, ‖b i p‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => sum_norm_dot_site_le _ _
    _ ≤ √(∑ i, √(∑ p, ‖a i p‖ ^ 2) ^ 2) * √(∑ i, √(∑ p, ‖b i p‖ ^ 2) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        congr 2 <;> refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt ?_ <;>
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The entries of `A Pₓ B`. -/
lemma mul_siteProj_mul_apply (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (p q : Λ × Fin M) :
    (A * siteProj M x * B) p q = ∑ b : Fin M, A p (x, b) * B (x, b) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [siteProj, Matrix.mul_diagonal]

/-- The normalized trace of `A Pₓ B` at `y` is the entry `(y, x)` of the two-resolvent matrix. -/
lemma siteTraces_mul_siteProj_mul (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    siteTraces (A * siteProj M x * B) y = twoRes A B y x := by
  simp only [siteTraces, siteTrace, twoRes, mul_siteProj_mul_apply]

/-- A site diagonal is the combination of the site projections. -/
lemma orbDiag_eq_sum (w : Λ → ℂ) : (orbDiag w : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = ∑ y, w y • siteProj M y := by
  ext p q
  simp only [orbDiag, siteProj, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq]

/-- The term of leading order: `⟨ψ₂, G₂ diag(S⟨G₂ Pₓ G₁⟩) G₁ ψ₁⟩ = (Y S X)ₓ`. -/
lemma dot_diag_eq_vecMul (S : Matrix Λ Λ ℝ) (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (x : Λ) :
    star ψ₂ ⬝ᵥ ((G₂ * orbDiag (cplx S *ᵥ siteTraces (G₂ * siteProj M x * G₁)) * G₁) *ᵥ ψ₁) =
      (rowVector G₂ G₁ ψ₂ ψ₁ ᵥ* cplx S ᵥ* twoRes G₂ G₁) x := by
  rw [orbDiag_eq_sum, Matrix.mul_sum, Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  set Y := rowVector G₂ G₁ ψ₂ ψ₁ with hY
  have hY' : ∀ y, star ψ₂ ⬝ᵥ ((G₂ * siteProj M y * G₁) *ᵥ ψ₁) = Y y := fun y => rfl
  simp only [hY']
  have hv : ∀ y, (cplx S *ᵥ siteTraces (G₂ * siteProj M x * G₁)) y = ∑ y', cplx S y y' * twoRes G₂ G₁ y' x := by
    intro y
    simp only [Matrix.mulVec, dotProduct, siteTraces_mul_siteProj_mul]
  have hw : (Y ᵥ* cplx S ᵥ* twoRes G₂ G₁) x = ∑ y', (∑ y, Y y * cplx S y y') * twoRes G₂ G₁ y' x := rfl
  rw [hw]
  simp only [hv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The product of two modified directions: `V'₂ ⊗ V'₁ = V ⊗ V - (T₂ ⊗ V'₁ + V'₂ ⊗ T₁ + T₂ ⊗ T₁)`. -/
lemma noise_product (A B V T₂ T₁ P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    A * (V - T₂) * A * P * (B * (V - T₁) * B) =
      A * V * A * P * (B * V * B) -
        (A * T₂ * A * P * (B * (V - T₁) * B) + A * (V - T₂) * A * P * (B * T₁ * B) + A * T₂ * A * P * (B * T₁ * B)) := by
  noncomm_ring

/-- **The drift of the row** (Step 1): the two insertions of `𝒲` minus the three products with a shift. -/
theorem rowDrift_eq {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (s : ℝ)
    (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (x : Λ) :
    let S := walkMatrix cf Λ
    rowDrift S s G₂ G₁ ψ₂ ψ₁ x =
      star ψ₂ ⬝ᵥ ((resolventDrift S s G₂ * siteProj M x * G₁ + G₂ * siteProj M x * resolventDrift S s G₁) *ᵥ ψ₁) -
        ∑ ι : CubeDirection Λ M, star ψ₂ ⬝ᵥ
          ((G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * modDir S s G₁ ι * G₁) +
            G₂ * modDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁) +
            G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁)) *ᵥ ψ₁) := by
  intro S
  have hsum : ∑ ι : CubeDirection Λ M, resolventNoise S s G₂ ι * siteProj M x * resolventNoise S s G₁ ι =
      G₂ * orbDiag (cplx S *ᵥ siteTraces (G₂ * siteProj M x * G₁)) * G₁ -
        ∑ ι : CubeDirection Λ M,
          (G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * modDir S s G₁ ι * G₁) +
            G₂ * modDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁) +
            G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁)) := by
    have hcov := QD.Lib.TraceIto.sum_direction_mul_mul_walk (M := M) hcf hdeg (G₂ * siteProj M x * G₁)
    rw [Finset.sum_fiberwise] at hcov
    have e1 : ∀ ι : CubeDirection Λ M, resolventNoise S s G₂ ι * siteProj M x * resolventNoise S s G₁ ι =
        G₂ * direction S ι * G₂ * siteProj M x * (G₁ * direction S ι * G₁) -
          (G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * modDir S s G₁ ι * G₁) +
            G₂ * modDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁) +
            G₂ * shiftDir S s G₂ ι * G₂ * siteProj M x * (G₁ * shiftDir S s G₁ ι * G₁)) := by
      intro ι
      rw [modDir_eq, modDir_eq, ← noise_product]
      simp only [resolventNoise, modDirection, shiftDir, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Finset.sum_congr rfl fun ι _ => e1 ι, Finset.sum_sub_distrib, ← hcov]
    congr 1
    rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [Matrix.mul_assoc]
    rfl
  change star ψ₂ ⬝ᵥ ((resolventDrift S s G₂ * siteProj M x * G₁ + G₂ * siteProj M x * resolventDrift S s G₁ +
      ∑ ι : CubeDirection Λ M, resolventNoise S s G₂ ι * siteProj M x * resolventNoise S s G₁ ι) *ᵥ ψ₁) -
    (rowVector G₂ G₁ ψ₂ ψ₁ ᵥ* cplx S ᵥ* twoRes G₂ G₁) x = _
  rw [hsum]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sum]
  rw [dot_diag_eq_vecMul]
  ring

end QD.RowsEvolution
