module

public import QD.Statements.M17.M16Gaussian
public import QD.Statements.M16.M16Spread
public import QD.Statements.M16.Critical
public import QD.Statements.M11.PHomog
public import QD.Statements.M12.PLimit
public import QD.Statements.M16.Wide
public import QD.Statements.M12.DMIdentifyClaim
public import QD.Statements.P1.DMIndepClaim
public import QD.Statements.Background.AhomExists
public import QD.Statements.P1.Preparations
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import QD.Lib.BlocksExponents
public import QD.Lib.ExponentTools
public import QD.Lib.M9FullCore.DirProb
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Lib.RandomTwo.PosMeasure
public import QD.Proofs.Preparations.Params
public import QD.Proofs.Preparations.Coeff
public import QD.Proofs.Preparations.Shell
public import QD.Proofs.Preparations.Mixture
public import QD.Proofs.Preparations.Point

/-!
# Proposition 3.8 (Filtered local preparations)

Map:
* Parameters: one `p` for the L1 prefixes of Proposition 22.2, Proposition 22.3, Proposition 16.1, Proposition 17.2,
  `DMIdentifyClaim` (`exists_of_L1`), exponents by
  `QD.Lib.BlocksExponents` for the minima of the two `(c_D, ν)`. Intervals `a₀ = a - 2δ₀`, `b₀ = b + 2δ₀`,
  `I₁ = [a - δ₀, b + δ₀]`; Proposition 22.3 with `δmax = δ₀`; `Csupp = T = 1`.
* `𝒟_M`: on `I₁`, `DMIdentifyClaim` + `DMIndepClaim` give `D s = (2v_*/ρ_M)a_M` for every `IsCoeffLimit` pair (`hDeq`);
  Proposition 16.1 +
  `AhomExists` bound it with `M`-independent `loD, Dmax` (`QD.Lib.RandomLocalCore.pointwise_bounds`); Proposition 17.2 gives a
  Hölder
  bound with exponent `ϑ = min (min α 1) α_v` (`Coeff.lean`), hence continuity and a measurable version `S`.
* Event: failure ⊆ Proposition 22.2-failure(r) ∪ Proposition 22.3-failure(r) ∪ Proposition 22.3-failure(r²) ∪ null (calculus,
  setting of Definition 19.1
  `Shell.lean`). Proposition 22.3 at `r²` covers every `δ ≥ r^{-2}` and shows that the weight of `Π_t` is a probability
  measure.
* Wide regime `δ ≥ r^{-2+β}`: `wide_point` (the moment through `μ_ψ`, which exists by
  `UnboundedSpectral.BorelCalculusMeasures`).
  Critical regime: `critical_point` with Proposition 22.2, Lemma 22.4 (`p = 1` coupling, `p = 4` moment) and Lemma 21.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral Matrix
open scoped ContDiff

namespace QD.Preparations

theorem proof (hG : QD.M16Gaussian.Stmt) (hS : QD.M16Spread.Stmt) (hC : QD.Critical.Stmt) (hH : QD.PHomog.Stmt)
    (hL : QD.PLimit.Stmt) (hW : QD.Wide.Stmt) (hI : QD.DMIdentifyClaim.Stmt) (hD : QD.DMIndepClaim.Stmt)
    (hA : QD.AhomExists.Stmt) (hB : UnboundedSpectral.BorelCalculusMeasures.Stmt) : QD.Preparations.Stmt := by
  intro μc cstar R hμ a b ha hab hb χ hχ hχs hχ0 l δ₀ hδ0 hδ1 ha3 hb3
  have hc0 : 0 < cstar := hμ.2.1
  have hc1 : cstar ≤ 1 / 12 := hμ.2.2.1
  have hlo : -2 < a - δ₀ := by linarith
  have hlh : a - δ₀ ≤ b + δ₀ := by linarith
  have hhi : b + δ₀ < 2 := by linarith
  -- one admissible parameter record for the five prefixes
  have P1 := hC μc cstar R hμ (a - 2 * δ₀) (b + 2 * δ₀) (by linarith) (by linarith) (by linarith)
  have P2 := hW μc cstar R hμ (a - 2 * δ₀) (b + 2 * δ₀) (by linarith) (by linarith) (by linarith)
  have P3 := hH cstar hc0 hc1 (a - δ₀) (b + δ₀) hlo hlh hhi
  obtain ⟨ν4, γ4, hν4, hγ4, C4f, q4, m4, k4⟩ := hL cstar hc0 hc1 (a - δ₀) (b + δ₀) hlo hlh hhi
  have P4 := (show QD.Lib.L1Prefix.L1 (fun p => _) from ⟨ν4, γ4, hν4, hγ4, C4f, q4, m4,
    fun p hp h1 h2 h3 h4 h5 h6 Cemp hC hq hqm hm => (k4 p hp h1 h2 h3 h4 h5 h6 Cemp hC hq hqm hm μc R hμ).1⟩)
  have P5 := hI cstar hc0 hc1 (a - δ₀) (b + δ₀) hlo hlh hhi
  obtain ⟨p, hpA, ⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩ := exists_of_L1
    (QD.Lib.L1Prefix.L1.and (QD.Lib.L1Prefix.L1.and (QD.Lib.L1Prefix.L1.and
      (QD.Lib.L1Prefix.L1.and P1 P2) P3) P4) P5)
  obtain ⟨cD, ν, hcD, hν, Hc⟩ := hp1
  obtain ⟨cD', ν', hcD', hν', Hw⟩ := hp2
  obtain ⟨ν₁, ν₂, σ, β, hRow, hPow, hBeta⟩ :=
    QD.Lib.BlocksExponents.exists_exponents (lt_min hcD hcD') (lt_min hν hν') (QD.Lib.M9FullCore.one_le_B hpA)
  obtain ⟨c₁, Cmom, hc₁, hWc⟩ := Hc ν₁ ν₂ σ β
    (QD.Lib.ExponentTools.rowExponents_mono hRow (min_le_left _ _) (min_le_left _ _)) hPow
    hBeta a b (by linarith only [hδ0]) hab (by linarith only [hδ0]) χ hχ hχs hχ0 l 1 1 one_pos zero_le_one
  obtain ⟨c₂, hc₂, hWw⟩ := Hw ν₁ ν₂ σ β
    (QD.Lib.ExponentTools.rowExponents_mono hRow (min_le_right _ _) (min_le_right _ _)) hPow
    hBeta a b δ₀ hab hδ0 hδ1 (by linarith only [hδ0]) (by linarith only [hδ0]) χ hχ hχs hχ0 l 1 1 one_pos zero_le_one
  unfold HoldsWHP at hWc hWw
  obtain ⟨Mc, HcM⟩ := hWc
  obtain ⟨Mw, HwM⟩ := hWw
  obtain ⟨Ch, hPH⟩ := hp3
  obtain ⟨Mh, hPH⟩ := hPH R
  obtain ⟨CL, cL, αL, hcL, hαL, ML, hPL⟩ := hp4
  obtain ⟨Mi, hPI⟩ := hp5 μc R hμ
  obtain ⟨⟨ahom, hahom⟩, -, hahomB⟩ := hA μc cstar R hμ
  have hβ0 : 0 < β := hBeta.1
  have hβ1 : β < 1 / 10 := hBeta.2.1
  -- constants independent of `M`
  set K := matOpNorm ahom with hKd
  have hK0 : 0 ≤ K := norm_nonneg _
  set Dmax : ℝ := 4 * (K + 1) with hDmax
  have hDmax0 : 0 ≤ Dmax := by linarith only [hK0]
  set v₀ : ℝ := Real.sqrt (min (4 - (a - δ₀) ^ 2) (4 - (b + δ₀) ^ 2)) / 2 with hv₀d
  have hv₀ : 0 < v₀ := half_pos (Real.sqrt_pos.2 (QD.Lib.RandomLocalCore.min_four_sub_sq_pos hlo hlh hhi))
  have hvb : ∀ s ∈ Set.Icc (a - δ₀) (b + δ₀), v₀ ≤ vStarReal s ∧ vStarReal s ≤ 1 := fun s hs =>
    QD.Lib.RandomLocalCore.vStar_bounds hs
  have hv₀1 : v₀ ≤ 1 := ((hvb _ (Set.left_mem_Icc.2 hlh)).1).trans (hvb _ (Set.left_mem_Icc.2 hlh)).2
  set loD : ℝ := 2 / 3 * v₀ * cstar with hloDd
  have hloD : 0 < loD := by rw [hloDd]; exact mul_pos (mul_pos (by norm_num) hv₀) hc0
  have hloDle : loD ≤ Dmax := by
    have : v₀ * cstar ≤ 1 := (mul_le_mul hv₀1 (by linarith only [hc1] : cstar ≤ 1) hc0.le zero_le_one).trans_eq (one_mul 1)
    rw [hloDd, hDmax]
    linarith only [this, hK0]
  obtain ⟨C₁, hS1⟩ := hS χ hχ hχs hχ0 l 1 Dmax zero_le_one
  obtain ⟨C₄, hS4⟩ := hS χ hχ hχs hχ0 l 4 Dmax (by norm_num)
  obtain ⟨Cg, hGg⟩ := hG loD Dmax hloD hloDle
  obtain ⟨Cv, αv, hαv, -, hCv⟩ := QD.Lib.RandomLocalCore.holder_two_vStar hlo hlh hhi
  set ϑ : ℝ := min (min αL 1) αv with hϑd
  have hϑ : 0 < ϑ := lt_min (lt_min hαL one_pos) hαv
  set c : ℝ := min c₁ (min c₂ ((2 - β) * ϑ)) with hcd
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ (mul_pos (by linarith only [hβ1]) hϑ))
  set C : ℝ := max C₁ 1 with hCd
  have hC0 : 0 < C := lt_max_of_lt_right one_pos
  set Bmix : ℝ := (ENNReal.ofReal ((2 + Real.sqrt (2 * Dmax)) ^ 4) *
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ 4) ∂(ProbabilityTheory.stdGaussian R3)).toReal with hBmixd
  have hBmix : 0 ≤ Bmix := ENNReal.toReal_nonneg
  obtain ⟨Me, hMe⟩ : ∃ Me : ℕ, ∀ M : ℕ, Me ≤ M → Ch * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ min (1 / 2) (cstar / 2) := by
    have ht : Tendsto (fun M : ℕ => Ch * (M : ℝ) ^ (-(0.38 : ℝ))) atTop (𝓝 (Ch * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.38)).comp tendsto_natCast_atTop_atTop).const_mul Ch
    rw [mul_zero] at ht
    obtain ⟨Me, hMe⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 _ (lt_min one_half_pos (half_pos hc0)))
    exact ⟨Me, fun M hM => (hMe M hM).le⟩
  -- the threshold in `M` and the constants `C_M`
  set M₀ : ℕ := max (max Mc Mw) (max (max Mh ML) (max Mi (max Me 1))) with hM₀d
  have hMc : ∀ {M : ℕ}, M₀ ≤ M → Mc ≤ M := fun h => (le_max_left _ _).trans ((le_max_left _ _).trans h)
  have hMw : ∀ {M : ℕ}, M₀ ≤ M → Mw ≤ M := fun h => (le_max_right _ _).trans ((le_max_left _ _).trans h)
  have hMh : ∀ {M : ℕ}, M₀ ≤ M → Mh ≤ M := fun h =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h))
  have hML : ∀ {M : ℕ}, M₀ ≤ M → ML ≤ M := fun h =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h))
  have hMi : ∀ {M : ℕ}, M₀ ≤ M → Mi ≤ M := fun h =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h))
  have hMe' : ∀ {M : ℕ}, M₀ ≤ M → Me ≤ M := fun h =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h)))
  choose Ccf hCcf using HcM
  choose Cwf hCwf using HwM
  dsimp only at hPL
  choose aMf ρMf hlimf h₂ h₃ h₄ h₅ KLf hKLf using hPL
  clear h₂ h₃ h₄ h₅
  set CMf : ℕ → ℝ := fun M => if h : M₀ ≤ M then
      1 + |Cg| * (2 * |Cv| * (K + 1) + 8 * |KLf M (hML h)| * (K + 1) + 4 * |KLf M (hML h)|) + 3 * |C₄| + Bmix + 1 +
        |Ccf M (hMc h)| + 2 * |Cwf M (hMw h)|
    else 0 with hCMfd
  refine ⟨c, C, (M₀ : ℝ), hc, hC0, CMf, fun M hM => ?_⟩
  have hM' : M₀ ≤ M := by exact_mod_cast hM
  set KL := KLf M (hML hM') with hKLd
  set Cc := Ccf M (hMc hM') with hCcd
  set Cw := Cwf M (hMw hM') with hCwd
  set aM := aMf M (hML hM') with haMd
  set ρM := ρMf M (hML hM') with hρMd
  set KD : ℝ := 2 * |Cv| * (K + 1) + 8 * |KL| * (K + 1) + 4 * |KL| with hKDd
  have hK1 : 0 ≤ K + 1 := by linarith only [hK0]
  have hKD : 0 ≤ KD := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hK1)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hK1)) (mul_nonneg (by norm_num) (abs_nonneg _))
  set KG : ℝ := |Cg| * KD with hKGd
  have hKG : 0 ≤ KG := mul_nonneg (abs_nonneg _) hKD
  have hCM : CMf M = 1 + KG + 3 * |C₄| + Bmix + 1 + |Cc| + 2 * |Cw| := dite_eq_left hM'
  have hC4 := abs_nonneg C₄
  have hCc := abs_nonneg Cc
  have hCw := abs_nonneg Cw
  have hCM1 : Bmix + 1 ≤ CMf M := by rw [hCM]; linarith only [hKG, hC4, hCc, hCw]
  have hCM2 : 1 ≤ CMf M := by rw [hCM]; linarith only [hKG, hC4, hCc, hCw, hBmix]
  have hCM3 : 1 + KG ≤ CMf M := by rw [hCM]; linarith only [hC4, hCc, hCw, hBmix]
  have hCM4 : 3 * |C₄| + 1 ≤ CMf M := by rw [hCM]; linarith only [hKG, hCc, hCw, hBmix]
  have hCM5 : |Cc| + |Cw| + |Cw| ≤ CMf M := by rw [hCM]; linarith only [hKG, hC4, hBmix]
  have hlim := hlimf M (hML hM')
  have hKL := hKLf M (hML hM')
  -- the diffusion matrix of Proposition 17.2 on `I₁`
  set I₁ := Set.Icc (a - δ₀) (b + δ₀) with hI₁
  set Dt : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => diffusionMatrixOf (vStarReal s) (ρM s) (aM s) with hDtd
  have he : Ch * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ min (1 / 2) (cstar / 2) := hMe M (hMe' hM')
  have hclose : ∀ s ∈ I₁, matOpNorm (aM s - ahom) + |ρM s - 1| ≤ Ch * (M : ℝ) ^ (-(0.38 : ℝ)) := fun s hs =>
    close_of_coeffLimit (hlim s hs) fun j sol hsol A hA =>
      (((hPH μc hμ M (hMh hM') s (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem hlo hhi hs) j sol hsol).2.2.1
        A hA).2.2 ahom hahom).1
  have pb : ∀ s ∈ I₁, _ := fun s hs =>
    QD.Lib.RandomLocalCore.pointwise_bounds (fun ξ => (hahomB ahom hahom ξ).1)
      (hv₀.trans_le (hvb s hs).1) (hvb s hs).2 (hclose s hs) (he.trans (min_le_left _ _))
      (he.trans (min_le_right _ _))
  have hHold := holder_diffusionMatrixOf (I := I₁) (aM := aM) (ρM := ρM) hαL hαv (abs_nonneg KL) (abs_nonneg Cv)
    hK1
    (fun s hs s' hs' => (hKL s hs s' hs').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg
      (abs_nonneg _) _)))
    (fun s hs s' hs' => (hCv s hs s' hs').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg
      (abs_nonneg _) _)))
    (fun s hs => (pb s hs).1) (fun s hs => (pb s hs).2.1)
  have hcont : ContinuousOn Dt I₁ := continuousOn_of_holder hϑ hHold
  set prj : ℝ → ℝ := fun s => (Set.projIcc (a - δ₀) (b + δ₀) hlh s : ℝ) with hprj
  have hprjI : ∀ s, prj s ∈ I₁ := fun s => (Set.projIcc (a - δ₀) (b + δ₀) hlh s).2
  have hprj_of : ∀ s ∈ I₁, prj s = s := fun s hs => by
    simp [hprj, Set.projIcc_of_mem hlh hs]
  have hDt'c : Continuous fun s => Dt (prj s) :=
    hcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hprjI
  set S : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t s => (2 * |t|) • Dt (prj s) with hSd
  have hSm : ∀ t, Measurable (S t) := fun t => (hDt'c.const_smul (2 * |t|)).measurable
  have hloew : ∀ s ∈ I₁, IsLoewnerBetween loD Dmax (Dt s) := fun s hs ξ => by
    obtain ⟨hl, hu⟩ := (pb s hs).2.2.2.2 ξ
    have hξ := QD.Lib.RandomLocalCore.dotProduct_self_nonneg' ξ
    have hv := (hvb s hs).1
    refine ⟨le_trans ?_ hl, hu⟩
    have : loD ≤ 2 / 3 * vStarReal s * cstar := by
      simp only [hloDd]
      gcongr
    exact mul_le_mul_of_nonneg_right this hξ
  -- the realization
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, max (max Cc Cw) 1 ≤ r₀ := ⟨⌈max (max Cc Cw) 1⌉₊, Nat.le_ceil _⟩
  refine ⟨r₀, fun r hr => ?_⟩
  intro Ω _ P _ cf H hmap hcond Φ hΦ D hDiff
  have hr' : max (max Cc Cw) 1 ≤ (r : ℝ) := hr₀.trans (by exact_mod_cast hr)
  have hr1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans hr'
  have hrc : Cc ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr')
  have hrw : Cw ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr')
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr1
  have hrr : (r : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact le_self_pow₀ hr1 (by norm_num)
  have hDeq : ∀ s ∈ I₁, ∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ρ' : ℝ), IsCoeffLimit μc M p.B s a' ρ' →
      D s = diffusionMatrixOf (vStarReal s) ρ' a' ∧ a'.PosDef := fun s hs a' ρ' hl => by
    obtain ⟨hAL, hDM⟩ := hPI M (hMi hM') s hs a' ρ' hl Ω P cf H hmap hcond Φ hΦ
    exact ⟨(hD μc cstar R hμ M Ω P cf H hmap hcond Φ hΦ s (by linarith only [hs.1, hlo]) (by linarith only [hs.2, hhi])).2 _ _
      (hDiff s hs) hDM, hAL.1⟩
  have hDt : ∀ s ∈ I₁, D s = Dt s := fun s hs => (hDeq s hs _ _ (hlim s hs)).1
  have hsymm : ∀ s ∈ I₁, (Dt s).IsSymm := fun s hs => by
    have h := (hDeq s hs _ _ (hlim s hs)).2.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact Matrix.IsSymm.smul h _
  have hpsd : ∀ t s, (S t s).PosSemidef := fun t s => by
    simp only [hSd]
    refine posSemidef_of_isSymm ((hsymm _ (hprjI s)).smul _) fun ξ => ?_
    rw [QD.Lib.RandomLocalCore.quad_smul]
    exact mul_nonneg (by positivity) (le_trans (mul_nonneg hloD.le (QD.Lib.RandomLocalCore.dotProduct_self_nonneg' ξ))
      ((hloew _ (hprjI s)) ξ).1)
  have hSc : ∀ t, |t| ≤ 1 → ∀ s, ∀ y : R3, quadForm (S t s) y ≤ 2 * Dmax * ‖y‖ ^ 2 := fun t ht s => by
    simp only [hSd]
    refine quadForm_le fun ξ => ?_
    rw [QD.Lib.RandomLocalCore.quad_smul]
    have h1 := ((hloew _ (hprjI s)) ξ)
    have hξ := QD.Lib.RandomLocalCore.dotProduct_self_nonneg' ξ
    have h0 : 0 ≤ dotProduct ξ (Dt (prj s) *ᵥ ξ) := le_trans (mul_nonneg hloD.le hξ) h1.1
    have ht0 := abs_nonneg t
    calc 2 * |t| * dotProduct ξ (Dt (prj s) *ᵥ ξ) ≤ 2 * 1 * (Dmax * dotProduct ξ ξ) := by gcongr; exact h1.2
      _ = 2 * Dmax * dotProduct ξ ξ := by ring
  have hgood : ∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w) ∧ IsShellSetting (H w) :=
    hΦ.and (ae_isShellSetting hcond hΦ)
  have hBc := hCcf M (hMc hM') Ω P cf H ⟨inferInstance, hmap, hcond⟩ r hrc
  have hBw := hCwf M (hMw hM') Ω P cf H ⟨inferInstance, hmap, hcond⟩ r hrw
  have hBw2 := hCwf M (hMw hM') Ω P cf H ⟨inferInstance, hmap, hcond⟩ (r ^ 2) (hrw.trans hrr)
  refine (measure_not_le_of_imp P hgood ?_).trans ((add_le_add (add_le_add hBc hBw) hBw2).trans ?_)
  · intro w h1 h2 h3 hg E hE δ hδ x₀ hx₀ t ht ψ hψ
    obtain ⟨-, hAc⟩ := h1
    obtain ⟨-, hAw⟩ := h2
    obtain ⟨-, hAw2⟩ := h3
    obtain ⟨hΦw, hSh⟩ := hg
    have hδ0' : 0 < δ := lt_of_lt_of_le (inv_pos.2 (pow_pos hr0 2)) hδ.1
    have hEI : Set.Icc (E - δ) (E + δ) ⊆ I₁ := fun s hs =>
      ⟨by linarith only [hs.1, hE.1, hδ.2], by linarith only [hs.2, hE.2, hδ.2]⟩
    have hEI' : E ∈ I₁ := hEI ⟨by linarith only [hδ0'], by linarith only [hδ0']⟩
    have hx₀' : Site.norm x₀ ≤ 1 * (r : ℝ) := by rw [one_mul]; exact hx₀
    have hx₀n : ‖(r : ℝ)⁻¹ • Site.toE x₀‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0, mul_one]
      exact hx₀
    have hDS : ∀ s ∈ Set.Icc (E - δ) (E + δ), (2 * |t|) • D s = S t s := fun s hs => by
      simp only [hSd, hprj_of s (hEI hs), hDt s (hEI hs)]
    have hWDM : ∀ s ∈ Set.Icc (E - δ) (E + δ), ∃ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ρ' : ℝ),
        IsCoeffLimit μc M p.B s a' ρ' ∧ D s = diffusionMatrixOf (vStarReal s) ρ' a' := fun s hs =>
      ⟨aM s, ρM s, hlim s (hEI hs), hDt s (hEI hs)⟩
    have hμex : ∃ μ : Measure ℝ, IsSpectralMeasureOfCalculus (Φ w) ψ μ := by
      obtain ⟨μ, hμ, -⟩ := hΦw.2 ψ
      exact ⟨μ, ((hB (Hil M) _ _ hΦw).2.2.1 ψ μ).2 hμ⟩
    -- Proposition 22.3 at the scale `r²`: the weight of the mixture is a probability measure
    have hlow2 : ((r ^ 2 : ℕ) : ℝ) ^ (-2 + β) ≤ δ := by
      have h1 : (1 : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := hr1.trans hrr
      calc ((r ^ 2 : ℕ) : ℝ) ^ (-2 + β) ≤ ((r ^ 2 : ℕ) : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [hβ1])
        _ = ((r : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg_one, Nat.cast_pow]
        _ ≤ δ := hδ.1
    obtain ⟨-, -, hW2⟩ := hAw2 (Φ w) hΦw E hE x₀ (hx₀.trans (by rw [one_mul]; exact hrr)) ψ hψ δ hlow2 hδ.2
    have hwP : ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus (Φ w) ψ μ →
        IsProbabilityMeasure (mixWeight (Φ w) μ χ E δ ψ) := fun μ hμ =>
      isProbabilityMeasure_mixWeight (hSm t) hDS (hW2 μ hμ D hWDM t ht).1
    have hmixr : ∀ μ : Measure ℝ, mixtureComparison (Φ w) μ χ E δ ψ x₀ D r t =
        QD.Lib.GaussKernel.gaussKernel ((r : ℝ)⁻¹ • Site.toE x₀) (S t) (hSm t) ∘ₘ mixWeight (Φ w) μ χ E δ ψ :=
      fun μ => mixtureComparison_eq (hSm t) hDS
    have hfin : 0 < filterMass (Φ w) χ E δ ψ → IsFiniteMeasure (positionLaw (Φ w) χ E δ r t ψ) := fun hZ => by
      unfold positionLaw
      exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hZ).ne')
    have hZpos : (r : ℝ)⁻¹ * δ ^ (2 * l + 1) ≤ filterMass (Φ w) χ E δ ψ → 0 < filterMass (Φ w) χ E δ ψ :=
      fun hZ => lt_of_lt_of_le (mul_pos (inv_pos.2 hr0) (pow_pos hδ0' _)) hZ
    rcases le_or_gt ((r : ℝ) ^ (-2 + β)) δ with hδw | hδc
    · -- the wide regime
      obtain ⟨hZ, -, hW1⟩ := hAw (Φ w) hΦw E hE x₀ hx₀' ψ hψ δ hδw hδ.2
      refine wide_point (c₂ := c₂) (Bmix := Bmix) hr1 hδ0' ((min_le_right _ _).trans (min_le_left _ _)) hc₂
        hC0.le hCM1 hCM2 (hfin (hZpos hZ)) hZ (fun μ hμ => ?_) (fun μ hμ => ?_) hμex
      · obtain ⟨h1, h2, -, h4⟩ := hW1 μ hμ D hWDM t ht
        exact ⟨h1, h2, h4⟩
      · rw [hmixr μ]
        have := hwP μ hμ
        exact integral_pow_four_comp_le _ hx₀n (hSm t) (hpsd t) (by linarith only [hDmax0]) (hSc t ht) _
    · -- the critical regime
      have hlow : (r : ℝ) ^ (-2 : ℝ) ≤ δ := by
        rw [Real.rpow_neg hr0.le, Real.rpow_two]
        exact hδ.1
      obtain ⟨hZ, hunit, Y₀, hY₀, h𝒵, -, -, ⟨a', ρ', hl'⟩, hall⟩ :=
        hAc (Φ w) hΦw E hE x₀ hx₀' ψ hψ δ hlow hδc.le
      obtain ⟨hρP, hπ4, -, hb⟩ := hall a' ρ' hl' t ht
      have hDE : D E = diffusionMatrixOf (vStarReal E) ρ' a' := (hDeq E hEI' a' ρ' hl').1
      rw [← hDE] at hρP hb
      have hsE : (D E).IsSymm := by rw [hDt E hEI']; exact hsymm E hEI'
      have hlE : IsLoewnerBetween 0 Dmax (D E) := fun ξ => by
        rw [hDt E hEI']
        have := (hloew E hEI' ξ)
        have := QD.Lib.RandomLocalCore.dotProduct_self_nonneg' ξ
        exact ⟨by rw [zero_mul]; exact le_trans (mul_nonneg hloD.le this) (hloew E hEI' ξ).1, (hloew E hEI' ξ).2⟩
      have hEo : E ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith only [hE.1, hlo, hδ0], by linarith only [hE.2, hhi, hδ0]⟩
      obtain ⟨-, -, -, hsp4⟩ := hS4 M (H w) (Φ w) hSh hΦw x₀ E δ ψ hEo hδ0' hψ Y₀ hY₀ hunit (D E) hsE hlE h𝒵
      obtain ⟨-, -, hmom4, -⟩ := hsp4 r t hr0 (by norm_num)
      obtain ⟨-, -, -, hsp1⟩ := hS1 M (H w) (Φ w) hSh hΦw x₀ E δ ψ hEo hδ0' hψ Y₀ hY₀ hunit (D E) hsE hlE h𝒵
      obtain ⟨-, -, -, π₁, hm1, hm2, hint1, hle1⟩ := hsp1 r t hr0 one_pos
      have hcoup := (QD.Lib.BLDistance.dBL_le_of_coupling hm1 hm2 hint1 fun q => by
        rw [dist_eq_norm, Real.rpow_one]).trans hle1
      refine critical_point (β := β) (ϑ := ϑ) (c₁ := c₁) (C₁ := C₁) (C₄ := C₄) (KG := KG) hr1 hδ.1 hδc.le ht hx₀n
        (min_le_left _ _) hc₁ hϑ ((min_le_right _ _).trans (min_le_right _ _)) hKG (le_max_left _ _) hCM3 hCM4
        (hfin (hZpos hZ)) hZ hπ4 ?_ hmom4 hcoup (fun μ hμ => ?_)
      · have := abs_nonneg (filterMass (Φ w) χ E δ ψ / spreadMass (H w) x₀ l E δ ψ χ Y₀ - 1)
        linarith only [this, hb]
      · have hP := hwP μ hμ
        rw [hmixr μ]
        refine ⟨inferInstance, dBL_comp_gaussKernel_le _ (hSm t) _ _ ?_⟩
        have hmem : ∀ᵐ s ∂(mixWeight (Φ w) μ χ E δ ψ), s ∈ Set.Icc (E - δ) (E + δ) := by
          unfold mixWeight
          exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)) _
        filter_upwards [hmem] with s hs
        have hsI := hEI hs
        obtain ⟨-, π, g1, g2, gint, gle⟩ := hGg (Dt s) (Dt E) (hsymm s hsI) (hloew s hsI) (hsymm E hEI')
          (hloew E hEI') |t| (abs_nonneg t)
        have hS' : S t s = (2 * |t|) • Dt s := by simp only [hSd, hprj_of s hsI]
        rw [hS', hDt E hEI']
        refine (dBL_gaussianLaw_le_of_coupling _ _ _ _ _ g1 g2 gint gle).trans ?_
        have hsq : Real.sqrt |t| ≤ 1 := Real.sqrt_le_one.2 ht
        have hsE : |s - E| ≤ δ := abs_le.2 ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
        have hd1 : |s - E| ≤ 1 := hsE.trans (hδ.2.trans hδ1)
        have hH := hHold s hsI E hEI' hd1
        have hpow : |s - E| ^ ϑ ≤ δ ^ ϑ := Real.rpow_le_rpow (abs_nonneg _) hsE hϑ.le
        have hn0 : 0 ≤ matOpNorm (Dt s - Dt E) := QD.Lib.RandomLocalCore.matOpNorm_nonneg_re _
        calc |Cg| * Real.sqrt |t| * matOpNorm (Dt s - Dt E) ≤ |Cg| * 1 * (KD * δ ^ ϑ) := by
              gcongr
              exact hH.trans (mul_le_mul_of_nonneg_left hpow hKD)
          _ = KG * δ ^ ϑ := by rw [hKGd]; ring
  · have hr3 : 0 ≤ (r : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg hr0.le _
    have hr23 : ((r ^ 2 : ℕ) : ℝ) ^ (-3 : ℝ) ≤ (r : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr0 hrr (by norm_num)
    have hr23' : 0 ≤ ((r ^ 2 : ℕ) : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg (by positivity) _
    have e1 : Cc * (r : ℝ) ^ (-3 : ℝ) ≤ |Cc| * (r : ℝ) ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hr3
    have e2 : Cw * (r : ℝ) ^ (-3 : ℝ) ≤ |Cw| * (r : ℝ) ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hr3
    have e3 : Cw * ((r ^ 2 : ℕ) : ℝ) ^ (-3 : ℝ) ≤ |Cw| * (r : ℝ) ^ (-3 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hr23').trans (mul_le_mul_of_nonneg_left hr23 (abs_nonneg _))
    have hsum : |Cc| * (r : ℝ) ^ (-3 : ℝ) + |Cw| * (r : ℝ) ^ (-3 : ℝ) + |Cw| * (r : ℝ) ^ (-3 : ℝ) ≤
        CMf M * (r : ℝ) ^ (-3 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hCM5 hr3
      linarith only [this]
    calc ENNReal.ofReal (Cc * (r : ℝ) ^ (-3 : ℝ)) + ENNReal.ofReal (Cw * (r : ℝ) ^ (-3 : ℝ)) +
          ENNReal.ofReal (Cw * ((r ^ 2 : ℕ) : ℝ) ^ (-3 : ℝ))
        ≤ ENNReal.ofReal (|Cc| * (r : ℝ) ^ (-3 : ℝ)) + ENNReal.ofReal (|Cw| * (r : ℝ) ^ (-3 : ℝ)) +
          ENNReal.ofReal (|Cw| * (r : ℝ) ^ (-3 : ℝ)) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal e1) (ENNReal.ofReal_le_ofReal e2))
            (ENNReal.ofReal_le_ofReal e3)
      _ = ENNReal.ofReal (|Cc| * (r : ℝ) ^ (-3 : ℝ) + |Cw| * (r : ℝ) ^ (-3 : ℝ) + |Cw| * (r : ℝ) ^ (-3 : ℝ)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (CMf M * (r : ℝ) ^ (-3 : ℝ)) := ENNReal.ofReal_le_ofReal hsum

end QD.Preparations
