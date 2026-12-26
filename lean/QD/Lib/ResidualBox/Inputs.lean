module

public import QD.Lib.ResidualBox.Core
public import QD.Lib.Walk

/-!
# Library: Reading the inputs in the form of the estimates

The root matrices of a subset of roots under the walk matrix, the Hilbert–Schmidt form of the block bounds of (7.24),
and the weight `u_f` of a box test (§7.3).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.Lib.ResidualBox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The root matrices of a subset of roots sum to at most the walk matrix. -/
lemma sum_root_le_walk (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (𝒮 : Finset (Root Λ)) (x y : Λ) : ∑ r ∈ 𝒮, rootMatrix (walkMatrix c Λ) r x y ≤ walkMatrix c Λ x y := by
  have hS : ∀ x y : Λ, 0 ≤ walkMatrix c Λ x y := Lib.Walk.walkMatrix_nonneg hc hdeg
  have hbond : ∀ x y : Λ, x ≠ y → walkMatrix c Λ x y = c.bond x.1 y.1 := fun x y h => by
    unfold walkMatrix
    rw [ite_eq_right h]
  calc ∑ r ∈ 𝒮, rootMatrix (walkMatrix c Λ) r x y ≤ ∑ r, rootMatrix (walkMatrix c Λ) r x y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => rootMatrix_nonneg _ hS r x y
    _ = walkMatrix c Λ x y := by
        rw [← Matrix.sum_apply, Lib.Direction.sum_rootMatrix c _ hbond]

/-- The block bound of (7.24) in Hilbert–Schmidt form. -/
lemma block_hs_le (hM : 0 < M) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w : Λ → ℝ)
    (h : ∀ y z, M3.normSchattenM M 2 (block Φ y z) ^ 2 ≤ M * w y * w z) (y z : Λ) :
    ∑ b, ∑ c, ‖Φ (y, b) (z, c)‖ ^ 2 ≤ (M : ℝ) ^ 2 * (w y * w z) := by
  have e := hs_eq_schatten hM (block Φ y z)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc ∑ b, ∑ c, ‖Φ (y, b) (z, c)‖ ^ 2 = M * M3.normSchattenM M 2 (block Φ y z) ^ 2 := e
    _ ≤ M * (M * w y * w z) := mul_le_mul_of_nonneg_left (h y z) hM0
    _ = (M : ℝ) ^ 2 * (w y * w z) := by ring

/-- The Hilbert–Schmidt norm from the normalized Schatten 2-norm. -/
lemma hs_le_of_schatten (hM : 0 < M) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {φ : ℝ}
    (h : M3.normSchattenM M 2 Φ ≤ φ) : ∑ p, ∑ q, ‖Φ p q‖ ^ 2 ≤ M * φ ^ 2 := by
  rw [hs_eq_schatten hM Φ]
  have h0 : 0 ≤ M3.normSchattenM M 2 Φ := by
    unfold M3.normSchattenM
    exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg M)) (Finset.sum_nonneg fun k _ =>
      Real.rpow_nonneg ((Matrix.posSemidef_conjTranspose_mul_self Φ).eigenvalues_nonneg k) _)) _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (Nat.cast_nonneg M)

/-- The weight `u_f` of a box test: `‖u_f‖₂² ≤ 2h² 𝖰_f` (§7.3). -/
lemma uWeight_sq_le (w₁ w₂ : ℂ) (hw : w₁ = w₂) (Xp : ℂ → Matrix Λ Λ ℂ) (𝒜 : Finset (Fin 3 → ℤ)) {h : ℝ}
    (hh : 0 < h) :
    ∑ z, M3.uWeight {w₁, w₂} Xp (indicator 𝒜) z ^ 2 ≤ 2 * h ^ 2 * M3.boxQ h (Xp w₁) (indicator 𝒜) := by
  subst hw
  have hf : (fun y => ((‖(indicator 𝒜 : Λ → ℂ) y‖ : ℝ) : ℂ)) = indicator 𝒜 := by
    funext y
    unfold indicator
    split_ifs <;> simp
  set u₁ := Xp w₁ *ᵥ indicator 𝒜 with hu₁
  set u₂ := (Xp w₁)ᵀ *ᵥ indicator 𝒜 with hu₂
  have hU : ∀ z, M3.uWeight {w₁, w₁} Xp (indicator 𝒜) z = (u₁ z + u₂ z).re := by
    intro z
    rw [M3.uWeight, Finset.insert_eq_of_mem (Finset.mem_singleton_self w₁), Finset.sum_singleton, hf]
  have hpt : ∀ z, M3.uWeight {w₁, w₁} Xp (indicator 𝒜) z ^ 2 ≤ 2 * ‖u₁ z‖ ^ 2 + 2 * ‖u₂ z‖ ^ 2 := by
    intro z
    rw [hU, ← sq_abs]
    have h1 : |(u₁ z + u₂ z).re| ≤ ‖u₁ z‖ + ‖u₂ z‖ := (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (‖u₁ z‖ - ‖u₂ z‖)]
  have hQ : 2 * h ^ 2 * M3.boxQ h (Xp w₁) (indicator 𝒜) = 2 * (M3.euclidNormSq u₁ + M3.euclidNormSq u₂) := by
    rw [M3.boxQ]
    field_simp
    rfl
  rw [hQ, M3.euclidNormSq, M3.euclidNormSq, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun z _ => hpt z

end QD.Lib.ResidualBox
