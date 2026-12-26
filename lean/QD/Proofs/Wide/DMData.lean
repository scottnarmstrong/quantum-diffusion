module

public import QD.Lib.SymmPosSemidef
public import QD.Lib.DMGoodQuad
public import QD.Proofs.Wide.DM
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Defs.M13.Solution
public import QD.Statements.M12.PLimit
public import QD.Statements.M11.PHomog
public import QD.Lib.L1Prefix
public import QD.Lib.DMGood
public import QD.Lib.AhomEnergy
public import QD.Lib.AhomExistence

/-!
# Proposition 22.3: the diffusion matrix `𝒟_M` on `[lo, hi]`

proof of Proposition 22.2 with Proposition 17.2 and Proposition 16.1. For `M` large there is a measurable `𝒟` on `ℝ`, positive
semidefinite
with `y·𝒟y ≤ 3|y|²`, equal on `[lo, hi]` to `diffusionMatrixOf (v_*(s)) ρ a` for every limit pair `(a, ρ)` at `s` (Proposition
17.2: limits
exist, are unique and Hölder in `s`; `QD.Lib.DMGood`: the bounds from Proposition 16.1 once `C M^{-0.38} ≤ 1/2`).
-/

@[expose] public section

open MeasureTheory

namespace QD.Wide

open QD.Lib.L1Prefix

/-- The properties of the diffusion matrix used by Proposition 22.3. -/
def DMProps (μc : Measure Cond) (M : ℕ) (B lo hi : ℝ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Measurable D ∧ (∀ s, (D s).PosSemidef) ∧ (∀ s, ∀ y : R3, quadForm (D s) y ≤ 3 * ‖y‖ ^ 2) ∧
    (∀ s ∈ Set.Icc lo hi, ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ),
      IsCoeffLimit μc M B s aM ρM ∧ D s = diffusionMatrixOf (vStarReal s) ρM aM) ∧
    ∀ s ∈ Set.Icc lo hi, ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B s aM ρM →
      D s = diffusionMatrixOf (vStarReal s) ρM aM

/-- **The diffusion matrix**, from Proposition 17.2 and Proposition 16.1. -/
theorem dm_data (hPL : QD.PLimit.Stmt) (hPH : QD.PHomog.Stmt) {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ}
    (hadm : IsAdmissibleLaw μc cstar Rdep) {lo hi : ℝ} (hlo : -2 < lo) (hlohi : lo ≤ hi) (hhi : hi < 2) :
    L1 fun p => ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ D, DMProps μc M p.B lo hi D := by
  have hcs := hadm.2.1
  have hc12 := hadm.2.2.1
  have hprob := hadm.1
  obtain ⟨ahom, hahom⟩ := QD.Lib.AhomExistence.exists_isHomogenizedMatrix (μ := μc)
    (QD.Lib.AhomEnergy.condBounds hcs hadm.2.2.2.2.2.2)
  obtain ⟨ν, γ, hν, hγ, Ce, qs, mm, hLp⟩ := hPL cstar hcs hc12 lo hi hlo hlohi hhi
  obtain ⟨ν', γ', hν', hγ', Ce', qs', mm', hHp⟩ := hPH cstar hcs hc12 lo hi hlo hlohi hhi
  refine ⟨min ν ν', min γ γ', lt_min hν hν', lt_min hγ hγ', fun x y z => max (Ce x y z) (Ce' x y z),
    fun t => max (qs t) (qs' t), fun t => max (mm t) (mm' t),
    fun p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq hqm hm => ?_⟩
  have hpν₁ := hpν.trans (min_le_left _ _)
  have hpγ₁ := hpγ.trans (min_le_left _ _)
  have hC₁ := (le_max_left _ _).trans hC
  have hq₁ := (le_max_left _ _).trans hq
  have hm₁ := (le_max_left _ _).trans hm
  have hLP := hLp p hp h1 h2 h3 h4 hpν₁ hpγ₁ Cemp hC₁ hq₁ hqm hm₁ μc Rdep hadm
  obtain ⟨⟨C, c, α, hc, hα, M₀, hM⟩, huniq⟩ := hLP
  obtain ⟨M₁, huniqM⟩ := huniq lo hi hlo hlohi hhi p hp h1 h2 h3 h4 hpν₁ hpγ₁ Cemp hC₁ hq₁ hqm hm₁
  obtain ⟨CH, hCH⟩ := hHp p hp h1 h2 h3 h4 (hpν.trans (min_le_right _ _)) (hpγ.trans (min_le_right _ _)) Cemp
    ((le_max_right _ _).trans hC) ((le_max_right _ _).trans hq) hqm ((le_max_right _ _).trans hm)
  obtain ⟨M₂, hM₂⟩ := hCH Rdep
  have hev : ∀ᶠ M : ℕ in Filter.atTop, CH * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ 1 / 2 := by
    have ht : Filter.Tendsto (fun M : ℕ => CH * (M : ℝ) ^ (-(0.38 : ℝ))) Filter.atTop (nhds (CH * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul CH
    exact (ht.eventually (Iic_mem_nhds (by norm_num))).mono fun M h => h
  obtain ⟨M₃, hM₃⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max M₀ M₁) (max M₂ M₃), fun M hMM => ?_⟩
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hMM)
  have hM1 : M₁ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hMM)
  have hM2 : M₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hMM)
  have hM3 : M₃ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hMM)
  obtain ⟨aM, ρM, hlim, -, -, -, -, K, hHol⟩ := hM M hM0
  have hgood : ∀ s ∈ Set.Icc lo hi, QD.Lib.DMGood.GoodDM (diffusionMatrixOf (vStarReal s) (ρM s) (aM s)) :=
    fun s hs => QD.Lib.DMGood.goodDM_of_coeffLimit (hlim s hs)
      (fun j sol hsol => (hM₂ μc hadm M hM2 s (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem hlo hhi hs) j sol hsol).2.2.1) ⟨ahom, hahom⟩
      (hM₃ M hM3)
  have hgoodD : ∀ s, QD.Lib.DMGood.GoodDM (clampDM hlohi aM ρM s) := fun s => by
    rw [clampDM]
    exact hgood _ (clampIcc_mem hlohi s)
  refine ⟨clampDM hlohi aM ρM, measurable_clampDM hlohi hα hHol,
    fun s => QD.Lib.SymmPosSemidef.posSemidef_of_isSymm (hgoodD s).1 fun ξ => ((hgoodD s).2 ξ).1,
    fun s y => QD.Lib.DMGoodQuad.quadForm_le (hgoodD s) y,
    fun s hs => ⟨aM s, ρM s, hlim s hs, clampDM_of_mem hlohi aM ρM hs⟩, fun s hs a ρ hl => ?_⟩
  obtain ⟨rfl, rfl⟩ := huniqM M hM1 s ⟨hs, hs⟩ a (aM s) ρ (ρM s) hl (hlim s hs)
  exact clampDM_of_mem hlohi _ _ hs

end QD.Wide
