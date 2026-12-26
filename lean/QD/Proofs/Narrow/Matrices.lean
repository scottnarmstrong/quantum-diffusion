module

public import QD.Proofs.Narrow.Coeff
public import QD.Proofs.Narrow.Gauss

/-!
# Proposition 21.4: `𝒟_{M,J}` and `𝒟_M` at one energy

From Proposition 16.1 (`A` positive, `|A - ā| + |ρ_J - 1| ≤ c_*/2`, `c_* ⪯ ā ⪯ 1/4`) and a bound `d` on `|𝒟_{M,J} - 𝒟_M|`: both
matrices
are positive semidefinite, and `|u_f^{𝒟_{M,J}} - u_f^{𝒟_M}| ≤ K_D d` (M16Gaussian, ellipticity `v_min c_*/6 ⪯ · ⪯ 4`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace QD.Narrow

open QD.Lib.LoewnerTools (loewner_mono matOpNorm_sub_comm loewner_of_near posSemidef_of_loewner)


/-- **The two diffusion matrices at one energy**. -/
theorem dm_facts (hG : QD.M16Gaussian.Stmt) {cstar a₀ b₀ : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha₀ : -2 < a₀) (hab : a₀ ≤ b₀) (hb₀ : b₀ < 2) :
    ∃ KD : ℝ, 0 ≤ KD ∧ ∀ (E ρJ ρM d : ℝ) (A aM ahom : Matrix (Fin 3) (Fin 3) ℝ), E ∈ Set.Icc a₀ b₀ → A.PosDef →
      IsLoewnerBetween cstar (1 / 4) ahom → matOpNorm (A - ahom) + |ρJ - 1| ≤ cstar / 2 →
      (diffusionMatrixOf (vStarReal E) ρM aM).IsSymm →
      matOpNorm (diffusionMatrixOf (vStarReal E) ρJ A - diffusionMatrixOf (vStarReal E) ρM aM) ≤ d →
      d ≤ vmin a₀ b₀ * cstar / 6 → d ≤ 1 →
      (diffusionMatrixOf (vStarReal E) ρJ A).PosSemidef ∧ (diffusionMatrixOf (vStarReal E) ρM aM).PosSemidef ∧
      ∀ f : R3 → ℝ, Measurable f → (∀ y, |f y| ≤ 1) → ∀ s : ℝ, 0 ≤ s → ∀ u : R3,
        |heatFlow (diffusionMatrixOf (vStarReal E) ρJ A) f s u - heatFlow (diffusionMatrixOf (vStarReal E) ρM aM) f s u|
          ≤ KD * d := by
  have hvm := vmin_pos ha₀ hb₀ hab
  have hlo : 0 < vmin a₀ b₀ * cstar / 6 := by positivity
  have hv1 : vmin a₀ b₀ ≤ 1 := (vmin_le (Set.left_mem_Icc.2 hab)).trans (QD.Lib.DMGood.vStarReal_le_one a₀)
  have h4 : vmin a₀ b₀ * cstar / 6 ≤ 4 := by nlinarith only [hc1, hc0, hvm, hv1]
  obtain ⟨C, hC⟩ := abs_heatFlow_sub_le hG hlo h4
  refine ⟨max C 0, le_max_right _ _, fun E ρJ ρM d A aM ahom hE hA hah he hSM hd hd1 hd2 => ?_⟩
  set v := vStarReal E
  have hv0 : 0 ≤ v := QD.Lib.DMGood.vStarReal_nonneg E
  have hv1 : v ≤ 1 := QD.Lib.DMGood.vStarReal_le_one E
  have hvE : vmin a₀ b₀ ≤ v := vmin_le hE
  have hJ := loewner_diffusionOf (v := v) (ρ := ρJ) hc0 hc1 hv0 hv1 hah he le_rfl
  have hAs : A.IsSymm := by
    have h := hA.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hSJ : (diffusionMatrixOf v ρJ A).IsSymm := hAs.smul _
  have hn0 : 0 ≤ matOpNorm (diffusionMatrixOf v ρJ A - diffusionMatrixOf v ρM aM) := by
    exact norm_nonneg _
  have hM := loewner_of_near hJ ((matOpNorm_sub_comm _ _).le.trans hd)
  have hJ' : IsLoewnerBetween (vmin a₀ b₀ * cstar / 6) 4 (diffusionMatrixOf v ρJ A) :=
    loewner_mono hJ (by nlinarith only [hvE, hc0, hvm]) (by norm_num)
  have hM' : IsLoewnerBetween (vmin a₀ b₀ * cstar / 6) 4 (diffusionMatrixOf v ρM aM) :=
    loewner_mono hM (by nlinarith only [hvE, hc0, hvm, hd1]) (by linarith only [hd2])
  refine ⟨posSemidef_of_loewner hSJ hJ' hlo.le, posSemidef_of_loewner hSM hM' hlo.le,
    fun f hf hf1 s hs u => ?_⟩
  refine (hC _ _ hSJ hJ' hSM hM' f hf hf1 s hs u).trans ?_
  exact mul_le_mul (le_max_left _ _) hd hn0 (le_max_right _ _)

end QD.Narrow
