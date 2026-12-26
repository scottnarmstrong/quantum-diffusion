module

public import QD.Lib.M9FullCore.BandF
public import QD.Lib.M9FullCore.TileF
public import QD.Lib.M9FullCore.Tiled
public import QD.Lib.M9FullCore.Agree
public import QD.Statements.M8.PolyinverseClaim

/-!
# Lemma 14.20: the asymmetry of the transfer matrix of the cube (Step 3, (14.38))

proof of Lemma 14.20. With `C - Cᵗ = Tᵗ(𝓕 - 𝓕ᵗ)T` (`realC_sub_transpose`) only the transfer matrix `𝓕` needs the
locality argument. At the common positive parameter the two-resolvent matrix `X'` is truncated at `r` (`norm_twoRes_sub_trunc_le`,
from the block tails); the truncations of the cube and of a subcube agree near the centre (`agr_trunc_twoRes`, from the row
agreement of Lemma 6.17); the banded transfer `𝓕'_L` of `BandF` approximates `𝓕'` (`norm_transfer_sub_transferL_of_poly`,
from `PolyinverseClaim`). `norm_transfer_asym_le` assembles: `‖𝓕 - 𝓕ᵗ‖ ≤ 2(‖𝓕 - 𝓕'‖ + ‖𝓕' - 𝓕'_L‖) + √27(e + 2|Λ|η)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Algebra -/

/-- `𝒞 - 𝒞ᵗ = Tᵗ(𝓕 - 𝓕ᵗ)T`. -/
lemma comparisonC_sub_transpose {n : Type*} [Fintype n] (T F : Matrix n n ℂ) :
    comparisonC T F - (comparisonC T F)ᵀ = Tᵀ * (F - Fᵀ) * T := by
  rw [comparisonC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc Tᵀ Fᵀ T]

lemma norm_comparisonC_asym_le {n : Type*} [Fintype n] [DecidableEq n] (T F : Matrix n n ℂ) :
    ‖comparisonC T F - (comparisonC T F)ᵀ‖ ≤ ‖T‖ ^ 2 * ‖F - Fᵀ‖ := by
  rw [comparisonC_sub_transpose]
  have h1 := norm_mul_le (Tᵀ * (F - Fᵀ)) T
  have h2 := norm_mul_le Tᵀ (F - Fᵀ)
  have h3 := QD.Lib.MatrixBasics.norm_transpose_le_self T
  have h4 : ‖Tᵀ‖ * ‖F - Fᵀ‖ ≤ ‖T‖ * ‖F - Fᵀ‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  calc ‖Tᵀ * (F - Fᵀ) * T‖ ≤ ‖Tᵀ‖ * ‖F - Fᵀ‖ * ‖T‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ ≤ ‖T‖ * ‖F - Fᵀ‖ * ‖T‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = ‖T‖ ^ 2 * ‖F - Fᵀ‖ := by ring

/-- The asymmetry of `A` from that of a nearby `B`. -/
lemma norm_asym_le_of_near {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    ‖A - Aᵀ‖ ≤ 2 * ‖A - B‖ + ‖B - Bᵀ‖ := by
  have e : A - Aᵀ = (A - B) - (A - B)ᵀ + (B - Bᵀ) := by
    rw [Matrix.transpose_sub]
    abel
  rw [e]
  have h := QD.Lib.MatrixBasics.norm_transpose_le_self (A - B)
  refine (norm_add_le _ _).trans ?_
  linarith [norm_sub_le (A - B) (A - B)ᵀ]

/-! ### Truncation of the two-resolvent matrix -/

lemma wt_one (A : Matrix Λ Λ ℂ) : wt (fun _ => 1) A = A := by
  ext y w
  rw [wt_apply, one_mul]

/-- The far part of `X = 𝒳(G, G')` from the block tails of `G`. -/
lemma norm_twoRes_sub_trunc_le (hM : 1 ≤ M) (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {r tl : ℝ}
    (htl : BlockTailsAtMost r tl G) (htl0 : 0 ≤ tl) :
    ‖twoRes G G' - trunc r (twoRes G G')‖ ≤ ‖G'‖ * tl := by
  obtain ⟨hrow, hcol⟩ := far_wt_le hM (fun _ => (1 : ℂ)) zero_le_one (fun _ _ => by rw [norm_one]) G G' 0 r
    le_rfl htl (fun _ _ _ => by rw [Matrix.zero_apply, norm_zero])
  rw [sub_zero, wt_one] at hrow hcol
  refine norm_sub_trunc_le r _ (by positivity) (fun y => (hrow y).trans_eq ?_) fun w => (hcol w).trans_eq ?_ <;> ring

/-- **The truncated two-resolvent matrices agree near the centre** under row agreement of the resolvents. -/
lemma agr_trunc_twoRes (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ) (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (x : Fin 3 → ℤ) (ρ r : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hrow : ∀ y : Λ, y.1 ∈ ball x ρ → ‖siteProj M y * (G₁ - extendByZero G₂)‖ ≤ η) :
    Agr h x ρ (Λ.card * (η * (2 * ‖G₁‖ + η))) (trunc r (twoRes G₁ G₁ᴴ)) (trunc r (twoRes G₂ G₂ᴴ)) := by
  unfold Agr
  rw [← trunc_ext, ← trunc_sub]
  refine norm_cut_mul_le_entry _ _ (by positivity) fun y w hy => ?_
  simp only [trunc]
  split_ifs
  · rw [Matrix.sub_apply]
    exact norm_twoRes_row_le hM h G₁ G₂ y w (hrow y hy)
  · rw [norm_zero]
    positivity

/-! ### The banded transfer from `PolyinverseClaim` -/

/-- The banded transfer approximates the transfer, given the conclusion of `PolyinverseClaim` for its matrices.
-/
lemma norm_transfer_sub_transferL_of_poly {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (τ : ℝ)
    (β : ℂ) (m : ℕ) (X Xb : Matrix n n ℂ) {C c' t a b : ℝ} (hC : 0 ≤ C) (hS : ‖1 - cplx S‖ ≤ 2)
    (ht : ‖(τ : ℂ) • (X - Xb)‖ ≤ t) (ha : ‖(τ : ℂ) • X‖ ≤ a) (hb : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ b)
    (hpoly : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ - QD.polyInverse β m (matY (cplx S) τ Xb)‖ ≤
      C * (‖(1 + (τ : ℂ) • (X * (1 - cplx S))) - matY (cplx S) τ Xb‖ + Real.exp (-(c' * m)))) :
    ‖transfer S τ X - transferL (cplx S) τ β m Xb‖ ≤ C * (2 * t + Real.exp (-(c' * m))) * (a + t) + b * t := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  have hY : ‖(1 + (τ : ℂ) • (X * (1 - cplx S))) - matY (cplx S) τ Xb‖ ≤ 2 * t :=
    (norm_matY_sub_le S τ X Xb).trans (by nlinarith [norm_nonneg ((τ : ℂ) • (X - Xb)), norm_nonneg (1 - cplx S)])
  have hP : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ - QD.polyInverse β m (matY (cplx S) τ Xb)‖ ≤
      C * (2 * t + Real.exp (-(c' * m))) :=
    hpoly.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have hXb : ‖(τ : ℂ) • Xb‖ ≤ a + t := by
    have e : (τ : ℂ) • Xb = (τ : ℂ) • X - (τ : ℂ) • (X - Xb) := by rw [smul_sub]; abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add ha ht)
  refine (norm_transfer_sub_transferL_le S τ β m X Xb).trans (add_le_add ?_ ?_)
  · exact mul_le_mul hP hXb (norm_nonneg _) (by positivity)
  · exact mul_le_mul hb ht (norm_nonneg _) ((norm_nonneg _).trans hb)

/-! ### Assembly -/

/-- **The asymmetry of the transfer matrix of the cube** (proof of Lemma 14.20): from the change to the common
positive parameter (`δ₁`), the banded approximation there (`δ₂`) and, near every site, a subcube whose banded transfer agrees up to
`η` and has asymmetry at most `e`. -/
theorem norm_transfer_asym_le (F F' FL : Matrix Λ Λ ℂ) (a : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) {R e η δ₁ δ₂ : ℝ}
    (hRL : R ≤ L) (he : 0 ≤ e) (hη : 0 ≤ η) (hFL : Rng id R FL) (h₁ : ‖F - F'‖ ≤ δ₁) (h₂ : ‖F' - FL‖ ≤ δ₂)
    (hloc : ∀ x : Λ, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ) (D₂ : Matrix Λ₂ Λ₂ ℂ), Rng id R D₂ ∧
      ‖D₂ - D₂ᵀ‖ ≤ e ∧ Agr h x.1 (L + R) η FL D₂) :
    ‖F - Fᵀ‖ ≤ 2 * (δ₁ + δ₂) + √27 * (e + Λ.card * (2 * η)) := by
  have h3 := norm_asym_le_of_agr FL a hL hRL he hη hFL hloc
  have h4 := norm_asym_le_of_near F FL
  have h5 : ‖F - FL‖ ≤ δ₁ + δ₂ := by
    have := norm_add_le (F - F') (F' - FL)
    rw [sub_add_sub_cancel] at this
    linarith
  linarith

end QD.Lib.M9FullCore
