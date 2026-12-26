module

public import QD.Defs.Setting.Inputs
public import QD.Lib.ExcessLipschitz
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.OrbSiteFacts

/-!
# The empirical bounds survive a small change of the blocks

proof of Lemma 14.16: "Proposition 11.6 … changes each block by at most `J_-^{-1/4}`. In particular
`Im G̃_{xx} ⪰ J_-^{-2ν₀}`, `‖G̃_{xx}‖ ≤ J_-^{2ν₀}`. Thus even the reciprocal trace changes by at most `CJ_-^{-1/4+4ν₀}`, giving the
empirical assertion."
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Corrected

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The imaginary part of the new trace stays above half the old lower bound. -/
lemma im_half (hM : 0 < M) {G₀ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ g₁ : Λ → ℂ}
    (hg₀ : ∀ x, g₀ x = siteTrace G₀ x) (hg₁ : ∀ x, g₁ x = siteTrace G₁ x) {δ r : ℝ} (hδr : δ ≤ r / 2)
    (hblk : ∀ x, matOpNorm (block (G₁ - G₀) x x) ≤ δ) (him : ∀ x, r ≤ (g₀ x).im) (x : Λ) : r / 2 ≤ (g₁ x).im := by
  have htr : ‖g₁ x - g₀ x‖ ≤ δ := by
    rw [hg₁, hg₀, ← QD.Lib.OrbSiteFacts.siteTrace_sub]
    exact (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans (hblk x)
  have hi : |(g₁ x).im - (g₀ x).im| ≤ δ := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans htr
  linarith [(abs_le.1 hi).1, him x]

/-- **The box bounds of (G2) after a block change by at most `δ`**, with traces bounded below by `r`. -/
lemma g2_step (hM : 0 < M) {G₀ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ g₁ : Λ → ℂ}
    (hg₀ : ∀ x, g₀ x = siteTrace G₀ x) (hg₁ : ∀ x, g₁ x = siteTrace G₁ x) {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r)
    (hδr : δ ≤ r / 2) (hblk : ∀ x, matOpNorm (block (G₁ - G₀) x x) ≤ δ) (him : ∀ x, r ≤ (g₀ x).im)
    {Cemp a : ℝ} (Q : Finset (Fin 3 → ℤ)) (m : ℂ)
    (h : rmsDeviation Q g₀ m ≤ a ∧ ExcessesAtMost Cemp a Q G₀ g₀) :
    rmsDeviation Q g₁ m ≤ a + (δ + 2 * δ / r ^ 2) ∧ ExcessesAtMost Cemp (a + (δ + 2 * δ / r ^ 2)) Q G₁ g₁ := by
  have hb : 0 ≤ 2 * δ / r ^ 2 := by positivity
  have htr : ∀ x, ‖g₁ x - g₀ x‖ ≤ δ := by
    intro x
    rw [hg₁, hg₀, ← QD.Lib.OrbSiteFacts.siteTrace_sub]
    exact (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans (hblk x)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := (abs_le.1 (QD.Lib.ExcessLipschitz.abs_rmsDeviation_sub_le Q m hδ htr)).2
    linarith
  · have hd : ∀ x, |matOpNorm (block G₁ x x) - matOpNorm (block G₀ x x)| ≤ δ := by
      intro x
      refine (abs_norm_sub_norm_le (block G₁ x x) (block G₀ x x)).trans ?_
      exact hblk x
    have := (abs_le.1 (QD.Lib.ExcessLipschitz.abs_excessNorm_sub_le Q Cemp hδ hd)).2
    linarith
  · have hd : ∀ x, |((g₁ x).im)⁻¹ - ((g₀ x).im)⁻¹| ≤ 2 * δ / r ^ 2 := by
      intro x
      have hi : |(g₁ x).im - (g₀ x).im| ≤ δ := by
        rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans (htr x)
      have h0 := him x
      have h1' : r / 2 ≤ (g₁ x).im := by linarith [(abs_le.1 hi).1]
      have hp0 : 0 < (g₀ x).im := hr.trans_le h0
      have hp1 : 0 < (g₁ x).im := by linarith
      rw [inv_sub_inv hp1.ne' hp0.ne', abs_div, abs_of_pos (mul_pos hp1 hp0), abs_sub_comm]
      rw [div_le_div_iff₀ (mul_pos hp1 hp0) (by positivity)]
      have h4 : r / 2 * r ≤ (g₁ x).im * (g₀ x).im := mul_le_mul h1' h0 hr.le hp1.le
      calc |(g₁ x).im - (g₀ x).im| * r ^ 2 ≤ δ * r ^ 2 := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
        _ = 2 * δ * (r / 2 * r) := by ring
        _ ≤ 2 * δ * ((g₁ x).im * (g₀ x).im) := mul_le_mul_of_nonneg_left h4 (by linarith)
    have := (abs_le.1 (QD.Lib.ExcessLipschitz.abs_excessNorm_sub_le Q Cemp hb hd)).2
    linarith

end QD.M9Corrected
