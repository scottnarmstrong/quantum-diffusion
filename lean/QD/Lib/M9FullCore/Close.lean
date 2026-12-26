module

public import QD.Lib.M9FullCore.Full0
public import QD.Lib.M9FullCore.G2Full
public import QD.Lib.M9RemovalBlocks
public import QD.Lib.MomentKernel

/-!
# Lemma 14.20: the closeness of the cube and a subcube at `E` (Step 4, for (G2))

proof of Lemma 14.20: at a site `y` of a subcube, the trace fields and diagonal blocks of the full cube and of the
subcube at `E` are close: the full cube at `E` is within `d = J^{-7}` of the full cube at `z₀` (Proposition 12.1), which agrees
with the subcube at `z₀` up to `η` (Lemma 6.17), which is within `d` of the subcube at `E` (Proposition 12.1). `close_chain`
gives the three `ξ`-closeness facts of `g2_full` with `ξ = (2d + η)/min(1, c₀²)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The closeness of the cube and a subcube at `E`** at one site. -/
theorem close_chain (h : Λ₂ ⊆ Λ₁) (y : Λ₂) {g₁E g₁z : Λ₁ → ℂ} {g₂E g₂z : Λ₂ → ℂ}
    {G₁E G₁z : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ} {G₂E G₂z : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ} {d η c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (h1 : ‖g₁E ⟨y.1, h y.2⟩ - g₁z ⟨y.1, h y.2⟩‖ +
      matOpNorm (block (G₁E - G₁z) ⟨y.1, h y.2⟩ ⟨y.1, h y.2⟩) ≤ d)
    (h2 : ‖g₂z y - g₁z ⟨y.1, h y.2⟩‖ + matOpNorm ((G₁z - extendByZero G₂z) * siteProj M (⟨y.1, h y.2⟩ : Λ₁)) ≤ η)
    (h3 : ‖g₂z y - g₂E y‖ + matOpNorm (block (G₂z - G₂E) y y) ≤ d)
    (hi1 : c₀ ≤ (g₁E ⟨y.1, h y.2⟩).im) (hi2 : c₀ ≤ (g₂E y).im) :
    ‖g₁E ⟨y.1, h y.2⟩ - g₂E y‖ ≤ 2 * d + η ∧
      |matOpNorm (block G₁E ⟨y.1, h y.2⟩ ⟨y.1, h y.2⟩) - matOpNorm (block G₂E y y)| ≤ 2 * d + η ∧
      |((g₁E ⟨y.1, h y.2⟩).im)⁻¹ - ((g₂E y).im)⁻¹| ≤ (2 * d + η) / c₀ ^ 2 := by
  set y₁ : Λ₁ := ⟨y.1, h y.2⟩
  have hn : ∀ A : Matrix (Fin M) (Fin M) ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  simp only [hn] at h1 h3 ⊢
  rw [QD.Lib.Moment.matOpNorm_eq_norm] at h2
  have hg : ‖g₁E y₁ - g₂E y‖ ≤ 2 * d + η := by
    have e : g₁E y₁ - g₂E y = (g₁E y₁ - g₁z y₁) - (g₂z y - g₁z y₁) + (g₂z y - g₂E y) := by ring
    rw [e]
    have := norm_add_le ((g₁E y₁ - g₁z y₁) - (g₂z y - g₁z y₁)) (g₂z y - g₂E y)
    have := norm_sub_le (g₁E y₁ - g₁z y₁) (g₂z y - g₁z y₁)
    have := norm_nonneg (block (G₁E - G₁z) y₁ y₁)
    have := norm_nonneg ((G₁z - extendByZero G₂z) * siteProj M y₁)
    have := norm_nonneg (block (G₂z - G₂E) y y)
    linarith
  have hblk : block (G₁z - extendByZero G₂z) y₁ y₁ = block G₁z y₁ y₁ - block G₂z y y := by
    rw [QD.Lib.M9RemovalBlocks.block_sub, block_extendByZero]
    split_ifs with hy
    · rfl
    · exact absurd ⟨y.2, y.2⟩ hy
  have hb2 : ‖block G₁z y₁ y₁ - block G₂z y y‖ ≤ ‖(G₁z - extendByZero G₂z) * siteProj M y₁‖ := by
    rw [← hblk]
    exact norm_block_le_mul_siteProj _ _ _
  have hb : |‖block G₁E y₁ y₁‖ - ‖block G₂E y y‖| ≤ 2 * d + η := by
    have e : block G₁E y₁ y₁ - block G₂E y y = block (G₁E - G₁z) y₁ y₁ + (block G₁z y₁ y₁ - block G₂z y y) +
        block (G₂z - G₂E) y y := by
      rw [QD.Lib.M9RemovalBlocks.block_sub, QD.Lib.M9RemovalBlocks.block_sub]
      abel
    have hd : ‖block G₁E y₁ y₁ - block G₂E y y‖ ≤ 2 * d + η := by
      rw [e]
      have := norm_add_le (block (G₁E - G₁z) y₁ y₁ + (block G₁z y₁ y₁ - block G₂z y y)) (block (G₂z - G₂E) y y)
      have := norm_add_le (block (G₁E - G₁z) y₁ y₁) (block G₁z y₁ y₁ - block G₂z y y)
      have := norm_nonneg (g₁E y₁ - g₁z y₁)
      have := norm_nonneg (g₂z y - g₁z y₁)
      have := norm_nonneg (g₂z y - g₂E y)
      linarith
    exact (abs_norm_sub_norm_le _ _).trans hd
  have him : |(g₁E y₁).im - (g₂E y).im| ≤ 2 * d + η := by
    have := Complex.abs_im_le_norm (g₁E y₁ - g₂E y)
    rw [Complex.sub_im] at this
    linarith
  refine ⟨hg, hb, (inv_sub_le hc₀ hi1 hi2).trans ?_⟩
  exact div_le_div_of_nonneg_right him (by positivity)

end QD.Lib.M9FullCore
