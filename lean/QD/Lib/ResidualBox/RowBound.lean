module

public import QD.Lib.ResidualBox.Rows

/-!
# Library: The row sums of the residual drift (proof of Lemma 7.8, Step 4)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.ResidualBox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The triangle inequality for the row sums of the decomposition. -/
lemma rowsum_split (T₁ T₂ A B C : Matrix Λ Λ ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (x : Λ) :
    ∑ y, ‖(T₁ + T₂ + (-((τ : ℂ) • A) - (τ : ℂ) • B + (τ : ℂ) ^ 2 • C)) x y‖ ≤
      ∑ y, ‖T₁ x y‖ + ∑ y, ‖T₂ x y‖ + τ * ∑ y, ‖A x y‖ + τ * ∑ y, ‖B x y‖ + τ ^ 2 * ∑ y, ‖C x y‖ := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  calc ‖T₁ x y + T₂ x y + (-((τ : ℂ) * A x y) - (τ : ℂ) * B x y + (τ : ℂ) ^ 2 * C x y)‖
      ≤ ‖T₁ x y‖ + ‖T₂ x y‖ + (‖(τ : ℂ) * A x y‖ + ‖(τ : ℂ) * B x y‖ + ‖(τ : ℂ) ^ 2 * C x y‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _)) ?_)
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq ?_) le_rfl)
        rw [norm_neg]
    _ = _ := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, hn]
        ring

/-- The row sums of the residual drift. -/
lemma residual_row_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (𝒮 : Finset (Root Λ)) (hsum : ∀ x y, ∑ r ∈ 𝒮, rootMatrix S r x y ≤ S x y)
    (hM : 0 < M) (s : ℝ) (hτ : 0 ≤ 1 - s) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h1 : M3.residualDrift S s G₁ G₂ 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b)
    {a g w B : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hP₁ : ∀ y, ‖siteProj M y * G₁‖ ≤ a) (hQ₂ : ∀ y, ‖G₂ * siteProj M y‖ ≤ a)
    (hn₁ : ‖G₁‖ ≤ g) (hn₂ : ‖G₂‖ ≤ g)
    (hW₁ : ∀ y, ‖siteProj M y * M3.resolventDriftOn S s G₁ 𝒮‖ ≤ w)
    (hW₂ : ∀ y, ‖M3.resolventDriftOn S s G₂ 𝒮 * siteProj M y‖ ≤ w)
    (hd₁ : ∀ y, ∑ k ∈ 𝒮.sigma rootDirs, ‖(cplx S *ᵥ traceCoeff S s G₁ (direction (M := M) S k.2)) y‖ ^ 2 ≤ B ^ 2)
    (hd₂ : ∀ y, ∑ k ∈ 𝒮.sigma rootDirs, ‖(cplx S *ᵥ traceCoeff S s G₂ (direction (M := M) S k.2)) y‖ ^ 2 ≤ B ^ 2)
    (x : Λ) :
    ∑ y, ‖M3.residualDrift S s G₁ G₂ 𝒮 x y‖ ≤
      w * a + a * w + (1 - s) * (a ^ 2 * (g * B * a)) + (1 - s) * ((g * B * a) * a ^ 2) +
        (1 - s) ^ 2 * ((g * B * a) * (g * B * a)) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set I := 𝒮.sigma (rootDirs (M := M)) with hI
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτc
  set d₁ : (Σ _ : Root Λ, CubeDirection Λ M) → Λ → ℂ := fun k => cplx S *ᵥ traceCoeff S s G₁ (direction S k.2)
  set d₂ : (Σ _ : Root Λ, CubeDirection Λ M) → Λ → ℂ := fun k => cplx S *ᵥ traceCoeff S s G₂ (direction S k.2)
  have hsplit : ∑ k ∈ I, (-(τ • twoRes (G₁ * direction S k.2 * G₁) (G₂ * diagF S s G₂ k.2 * G₂)) -
        τ • twoRes (G₁ * diagF S s G₁ k.2 * G₁) (G₂ * direction S k.2 * G₂) +
        τ ^ 2 • twoRes (G₁ * diagF S s G₁ k.2 * G₁) (G₂ * diagF S s G₂ k.2 * G₂)) =
      -(τ • ∑ k ∈ I, twoRes (G₁ * direction S k.2 * G₁) (G₂ * orbDiag (d₂ k) * G₂)) -
        τ • ∑ k ∈ I, twoRes (G₁ * orbDiag (d₁ k) * G₁) (G₂ * direction S k.2 * G₂) +
        τ ^ 2 • ∑ k ∈ I, twoRes (G₁ * orbDiag (d₁ k) * G₁) (G₂ * orbDiag (d₂ k) * G₂) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.smul_sum]
    rfl
  rw [residual_eq S s G₁ G₂ 𝒮 h1, hsplit]
  refine (rowsum_split _ _ _ _ _ hτ x).trans ?_
  have hT₁ : ∑ y, ‖twoRes (M3.resolventDriftOn S s G₁ 𝒮) G₂ x y‖ ≤ w * a :=
    (rowsum_twoRes_single _ _ x).trans (inv_sqrt_mul_sqrt_le hMr hw ha
      ((sum_site_row_sq_le _ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hW₁ x) 2)
        hMr.le))
      ((sum_site_col_sq_le _ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hQ₂ x) 2)
        hMr.le)))
  have hT₂ : ∑ y, ‖twoRes G₁ (M3.resolventDriftOn S s G₂ 𝒮) x y‖ ≤ a * w :=
    (rowsum_twoRes_single _ _ x).trans (inv_sqrt_mul_sqrt_le hMr ha hw
      ((sum_site_row_sq_le _ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP₁ x) 2)
        hMr.le))
      ((sum_site_col_sq_le _ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hW₂ x) 2)
        hMr.le)))
  have hgBa₁ : ‖G₁‖ * B * a ≤ g * B * a := by gcongr
  have hgBa₂ : ‖G₂‖ * B * a ≤ g * B * a := by gcongr
  have hgBa : 0 ≤ g * B * a := by positivity
  have hA : ∑ y, ‖(∑ k ∈ I, twoRes (G₁ * direction S k.2 * G₁) (G₂ * orbDiag (d₂ k) * G₂)) x y‖ ≤
      a ^ 2 * (g * B * a) :=
    (rowsum_twoRes_le I _ _ x).trans (inv_sqrt_mul_sqrt_le hMr (sq_nonneg a) hgBa
      (cov_row_le S hS hsymm hrow 𝒮 hsum hM G₁ hP₁ x)
      ((diag_col_le I d₂ hd₂ G₂ G₂ hQ₂ x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgBa₂ 2) hMr.le)))
  have hB' : ∑ y, ‖(∑ k ∈ I, twoRes (G₁ * orbDiag (d₁ k) * G₁) (G₂ * direction S k.2 * G₂)) x y‖ ≤
      (g * B * a) * a ^ 2 :=
    (rowsum_twoRes_le I _ _ x).trans (inv_sqrt_mul_sqrt_le hMr hgBa (sq_nonneg a)
      ((diag_row_le I d₁ hd₁ G₁ G₁ hP₁ x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgBa₁ 2) hMr.le))
      (cov_col_le S hS hsymm hrow 𝒮 hsum hM G₂ hQ₂ x))
  have hC : ∑ y, ‖(∑ k ∈ I, twoRes (G₁ * orbDiag (d₁ k) * G₁) (G₂ * orbDiag (d₂ k) * G₂)) x y‖ ≤
      (g * B * a) * (g * B * a) :=
    (rowsum_twoRes_le I _ _ x).trans (inv_sqrt_mul_sqrt_le hMr hgBa hgBa
      ((diag_row_le I d₁ hd₁ G₁ G₁ hP₁ x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgBa₁ 2) hMr.le))
      ((diag_col_le I d₂ hd₂ G₂ G₂ hQ₂ x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgBa₂ 2) hMr.le)))
  gcongr

end QD.Lib.ResidualBox
