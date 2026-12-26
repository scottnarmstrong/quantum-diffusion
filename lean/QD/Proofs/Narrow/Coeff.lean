module

public import QD.Lib.RandomLocalCore
public import QD.Lib.DMGood
public import QD.Lib.CoeffLimitTools
public import QD.Lib.LoewnerTools

/-!
# Proposition 21.4: ellipticity of `𝒟_{M,J}(E)` and `𝒟_M(E)`

Replacing `𝒟_{M,J}` by `𝒟_M` in the Gaussian uses Lemma 21.3, which needs both matrices symmetric and between two positive
multiples of the identity. From Proposition 16.1: `a_J` is symmetric, `|a_J - ā| + |ρ_J - 1| ≤ CM^{-0.38}` and `c_* ⪯ ā ⪯ ¼`;
and
`v_*(E) ≥ v_min > 0` on `I₀ ⊂ (-2, 2)`. The limit `𝒟_M` is within `CJ^{-c}` of `𝒟_{M,J}` (17.6) and `a_M` is symmetric as a
limit of symmetric matrices.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD.Narrow

open QD.Lib.LoewnerTools (dot_self_nonneg)

/-- The smallest value of `v_*` on `[a₀, b₀]`. -/
noncomputable def vmin (a₀ b₀ : ℝ) : ℝ :=
  Real.sqrt (4 - max |a₀| |b₀| ^ 2) / 2

lemma vmin_pos {a₀ b₀ : ℝ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hab : a₀ ≤ b₀) : 0 < vmin a₀ b₀ := by
  unfold vmin
  have h1 : |a₀| < 2 := abs_lt.2 ⟨ha₀, by linarith only [hab, hb₀]⟩
  have h2 : |b₀| < 2 := abs_lt.2 ⟨by linarith only [hab, ha₀], hb₀⟩
  have h3 : max |a₀| |b₀| < 2 := max_lt h1 h2
  have h0 : 0 ≤ max |a₀| |b₀| := le_max_of_le_left (abs_nonneg a₀)
  have h4 : max |a₀| |b₀| ^ 2 < 4 := by nlinarith only [h0, h3]
  have := Real.sqrt_pos.2 (by linarith only [h4] : (0 : ℝ) < 4 - max |a₀| |b₀| ^ 2)
  positivity

lemma vmin_le {a₀ b₀ E : ℝ} (hE : E ∈ Set.Icc a₀ b₀) : vmin a₀ b₀ ≤ vStarReal E := by
  rw [QD.Lib.RandomLocalCore.vStarReal_eq, vmin]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
  have h : |E| ≤ max |a₀| |b₀| := by
    rcases le_total 0 E with h | h
    · exact (abs_of_nonneg h ▸ hE.2.trans (le_abs_self b₀)).trans (le_max_right _ _)
    · exact (abs_of_nonpos h ▸ (neg_le_neg hE.1).trans (neg_le_abs a₀)).trans (le_max_left _ _)
  have h' : E ^ 2 ≤ max |a₀| |b₀| ^ 2 := by
    rw [← sq_abs E]
    exact pow_le_pow_left₀ (abs_nonneg E) h 2
  linarith only [h']

/-- **Ellipticity of `𝒟_{M,J}`**: `(v c_*/3) ⪯ (2v/ρ) a ⪯ 3` when `|a - ā| + |ρ - 1| ≤ e ≤ c_*/2`, `c_* ⪯ ā ⪯ ¼`. -/
lemma loewner_diffusionOf {cstar v ρ e : ℝ} {A ahom : Matrix (Fin 3) (Fin 3) ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hah : IsLoewnerBetween cstar (1 / 4) ahom) (he : matOpNorm (A - ahom) + |ρ - 1| ≤ e)
    (he2 : e ≤ cstar / 2) : IsLoewnerBetween (v * cstar / 3) 3 (diffusionMatrixOf v ρ A) := by
  intro ξ
  have hξ := dot_self_nonneg ξ
  have hn0 : 0 ≤ matOpNorm (A - ahom) := norm_nonneg _
  have hq := QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm (A - ahom) ξ
  rw [Matrix.sub_mulVec, dotProduct_sub] at hq
  have hq1 := (abs_le.1 hq).1
  have hq2 := (abs_le.1 hq).2
  have hρ := abs_le.1 ((le_add_of_nonneg_left hn0).trans he)
  have hmn : matOpNorm (A - ahom) * dotProduct ξ ξ ≤ cstar / 2 * dotProduct ξ ξ :=
    mul_le_mul_of_nonneg_right (by linarith only [he, he2, abs_nonneg (ρ - 1)]) hξ
  obtain ⟨hl, hu⟩ := hah ξ
  have hρ1 : 23 / 24 ≤ ρ := by linarith only [hρ.1, he2, hc1]
  have hρ2 : ρ ≤ 25 / 24 := by linarith only [hρ.2, he2, hc1]
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have heq : dotProduct ξ (diffusionMatrixOf v ρ A *ᵥ ξ) = 2 * v / ρ * dotProduct ξ (A *ᵥ ξ) := by
    rw [diffusionMatrixOf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heq]
  have hlo : cstar / 2 * dotProduct ξ ξ ≤ dotProduct ξ (A *ᵥ ξ) := by linarith only [hq1, hmn, hl]
  have hhi : dotProduct ξ (A *ᵥ ξ) ≤ 7 / 24 * dotProduct ξ ξ := by
    have : cstar / 2 * dotProduct ξ ξ ≤ 1 / 24 * dotProduct ξ ξ := mul_le_mul_of_nonneg_right (by linarith only [hc1]) hξ
    linarith only [hq2, hmn, hu, this]
  have hA0 : 0 ≤ dotProduct ξ (A *ᵥ ξ) := le_trans (mul_nonneg (by linarith only [hc0]) hξ) hlo
  have hk1 : 48 / 25 * v ≤ 2 * v / ρ := by
    rw [le_div_iff₀ hρ0]
    nlinarith only [hv0, hρ2]
  have hk2 : 2 * v / ρ ≤ 48 / 23 := by
    rw [div_le_iff₀ hρ0]
    nlinarith only [hv1, hρ1]
  constructor
  · have h1 : v * cstar / 3 * dotProduct ξ ξ ≤ 48 / 25 * v * (cstar / 2 * dotProduct ξ ξ) := by
      have : 0 ≤ v * cstar * dotProduct ξ ξ := mul_nonneg (mul_nonneg hv0 hc0.le) hξ
      nlinarith only [this]
    refine h1.trans ((mul_le_mul_of_nonneg_left hlo (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right hk1 hA0
  · calc 2 * v / ρ * dotProduct ξ (A *ᵥ ξ) ≤ 48 / 23 * (7 / 24 * dotProduct ξ ξ) :=
          mul_le_mul hk2 hhi hA0 (by norm_num)
      _ ≤ 3 * dotProduct ξ ξ := by nlinarith only [hξ]

/-- The limit matrix `a_M` of an `IsCoeffLimit` pair is symmetric, hence so is `(2v/ρ) a_M`. -/
lemma isSymm_of_coeffLimit {μ : Measure Cond} {M : ℕ} {B E v : ℝ} {aM : Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ}
    (hlim : IsCoeffLimit μ M B E aM ρM) : (diffusionMatrixOf v ρM aM).IsSymm := by
  have hsol : ∀ j, ∃ sol : UpperSolMap M,
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol :=
    fun j => QD.Lib.DMGood.exists_upperSolutionChoice M _ _
  choose sol hsol using hsol
  obtain ⟨hex, hconv⟩ := hlim sol hsol
  choose A hA using hex
  have h := QD.Lib.CoeffLimitTools.isSymm_of_tendsto (hconv A hA).1 fun j => (hA j).1
  exact h.smul _

end QD.Narrow
