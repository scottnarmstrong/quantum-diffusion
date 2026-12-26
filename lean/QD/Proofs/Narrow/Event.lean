module

public import QD.Proofs.Narrow.Tuple
public import QD.Proofs.Narrow.Powers
public import QD.Lib.BranchRegularity.Limit
public import QD.Defs.M13.Level

/-!
# Proposition 21.4: the bound `δJ^{-150σ}` at one tuple

On the events (boundary comparison below `η_J`, the lag bounds, the four pairs of Proposition 18.2) and with the
deterministic
facts on `𝒟_{M,J}` and `𝒟_M`, the block bound of `block12` (a test of the list) or `block3` (`f ≡ 1`) at
`η = J^{-ν₁/2}/r²`, and the powers of `Powers.lean`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function QD.Lib.FourierProfile Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Narrow

/-- The constant of the error sum, uniform over the list. -/
noncomputable def Kmax (B Lχ SI SF SFm e₀ KD : ℝ) : ℝ :=
  (3 + 2 * e₀) * (Ke B Lχ * (4 * B + Ke B Lχ)) + SI * SI / Real.pi ^ 2 +
    3 * SI * (2 * SF + 2 * SFm + KD * SF) / (2 * Real.pi ^ 2) +
    (Ke (B * B) (2 * B * Lχ) * (3 + 2 * e₀) + B * SI * (2 * e₀ + 1) / Real.pi)

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- The scales at the level: `0 < δ ≤ J^{σ-400}`, `η = J^{-ν₁/2}/r²`, `η/δ ≤ J^{σ-ν₁/2}`, `|r²tδ| ≤ J^{2σ}`. -/
lemma scales {J σ ν₁ δ t r : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hδ1 : J ^ (-σ) ≤ r ^ 2 * δ)
    (hδ2 : r ^ 2 * δ ≤ J ^ σ) (ht : |t| ≤ J ^ σ) :
    0 < r ∧ 0 < δ ∧ δ ≤ J ^ (σ - 400) ∧ 0 < J ^ (-(ν₁ / 2)) / r ^ 2 ∧ r ^ 2 * (J ^ (-(ν₁ / 2)) / r ^ 2) = J ^ (-(ν₁ / 2)) ∧
      J ^ (-(ν₁ / 2)) / r ^ 2 / δ ≤ J ^ (σ - ν₁ / 2) ∧ |r ^ 2 * t * δ| ≤ J ^ (2 * σ) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hr
  have hr2 : 0 < r ^ 2 := by positivity
  have hrδ : 0 < r ^ 2 * δ := (Real.rpow_pos_of_pos hJ0 _).trans_le hδ1
  have hδ0 : 0 < δ := pos_of_mul_pos_right hrδ hr2.le
  have h400 : J ^ (400 : ℝ) ≤ r ^ 2 := by
    rw [show (400 : ℝ) = 200 * 2 by norm_num, Real.rpow_mul hJ0.le, Real.rpow_two]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hJ0.le _) hr 2
  refine ⟨hr0, hδ0, ?_, by positivity, by field_simp, ?_, ?_⟩
  · have e : J ^ (σ - 400) = J ^ σ / J ^ (400 : ℝ) := Real.rpow_sub hJ0 _ _
    rw [e, le_div_iff₀ (Real.rpow_pos_of_pos hJ0 _)]
    calc δ * J ^ (400 : ℝ) ≤ δ * r ^ 2 := mul_le_mul_of_nonneg_left h400 hδ0.le
      _ = r ^ 2 * δ := mul_comm _ _
      _ ≤ J ^ σ := hδ2
  · have hinv : (r ^ 2 * δ)⁻¹ ≤ J ^ σ := by
      rw [inv_le_comm₀ hrδ (Real.rpow_pos_of_pos hJ0 _), ← Real.rpow_neg hJ0.le]
      exact hδ1
    have e : J ^ (-(ν₁ / 2)) / r ^ 2 / δ = J ^ (-(ν₁ / 2)) * (r ^ 2 * δ)⁻¹ := by field_simp
    rw [e, show σ - ν₁ / 2 = -(ν₁ / 2) + σ by ring, Real.rpow_add hJ0]
    exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hJ0.le _)
  · rw [show r ^ 2 * t * δ = (r ^ 2 * δ) * t by ring, abs_mul, abs_of_pos hrδ, two_mul, Real.rpow_add hJ0]
    exact mul_le_mul hδ2 ht (abs_nonneg _) (Real.rpow_nonneg hJ0.le _)

/-- **The bound for a test of the list**. -/
theorem tuple_list (hM : BorelCalculusMeasures.Stmt) (hInv : QD.M16Inversion.Stmt) (hΦ : IsBorelCalculus A Φ)
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1)
    (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {B Lχ SI SF SFm e₀ KD : ℝ} (hB₁ : ∀ s, |χ₁ s| ≤ B) (hB₂ : ∀ s, |χ₂ s| ≤ B)
    (hL₁ : ∀ s t, |χ₁ s - χ₁ t| ≤ Lχ * |s - t|) (hL₂ : ∀ s t, |χ₂ s - χ₂ t| ≤ Lχ * |s - t|) (hLχ : 0 ≤ Lχ)
    (hI₁ : ∫ p, |χ₁ p| ≤ SI) (hI₂ : ∫ p, |χ₂ p| ≤ SI) (hF : ∫ s, ‖fhat χ₂ s‖ ≤ SF)
    (hFm : ∫ s, |s| * ‖fhat χ₂ s‖ ≤ SFm) (he₀ : 0 ≤ e₀) (hKD : 0 ≤ KD)
    {J σ ν₁ ν₂ cD E δ t Lv eb εD : ℝ} {r : ℕ} (hJ : 1 ≤ J) (hPow : M17Powers ν₁ ν₂ σ) (hcD : 200 * σ ≤ cD)
    (hJν : 2 * J ^ σ ≤ J ^ ν₁) (hr : J ^ (200 : ℝ) ≤ r) (hδ1 : J ^ (-σ) ≤ (r : ℝ) ^ 2 * δ)
    (hδ2 : (r : ℝ) ^ 2 * δ ≤ J ^ σ) (ht : |t| ≤ J ^ σ) (hK : Kmax B Lχ SI SF SFm e₀ KD ≤ J ^ (49 * σ))
    (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hf1 : ∀ y, |f y| ≤ 1)
    (DJ DM : Matrix (Fin 3) (Fin 3) ℝ) (hDJ : DJ.PosSemidef) (hDM : DM.PosSemidef)
    (hD : ∀ s, 0 ≤ s → ∀ u, |heatFlow DJ f s u - heatFlow DM f s u| ≤ εD) (hεD0 : 0 ≤ εD)
    (hεD : εD ≤ KD * J ^ (-cD)) (x y : Site) {Bxx Byy Bxy Byx : Matrix (Fin M) (Fin M) ℂ}
    (hxx : IsBoundaryBlock Φ E x x Bxx) (hyy : IsBoundaryBlock Φ E y y Byy) (hxy : IsBoundaryBlock Φ E x y Bxy)
    (hyx : IsBoundaryBlock Φ E y x Byx)
    (hPx : ((((3 * Lv : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ)).PosSemidef)
    (hPy : ((((3 * Lv : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Byy - Byyᴴ)).PosSemidef)
    (hTm : matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ 3 * Lv) (hLv0 : 0 ≤ Lv) (hLv : Lv ≤ J ^ (σ / 10 ^ 5))
    (heb0 : 0 ≤ eb) (heb : eb ≤ e₀ * J ^ (-(1 / 8 : ℝ)))
    (hgx : ∀ q ∈ Set.Ioc 0 (etaOf J), ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x x -
      latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x x‖ ≤ eb)
    (hgy : ∀ q ∈ Set.Ioc 0 (etaOf J), ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) y y -
      latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) y y‖ ≤ eb)
    (hrowEv : ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ → ∃ Bxy' Byx' : Matrix (Fin M) (Fin M) ℂ,
      IsBoundaryBlock Φ E x y Bxy' ∧ IsBoundaryBlock Φ E y x Byx' ∧
        matOpNorm (((r : ℂ) ^ 2)⁻¹ • siteBlock M (Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
          siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)) x y -
          rowSolutionPair DJ r z₁ z₂ f ((r : ℝ)⁻¹ • Site.toE x) • ((2 * Complex.I)⁻¹ • (Bxy' - Byx'ᴴ))) ≤
          J ^ (-(ν₂ / 10))) :
    matOpNorm (siteBlock M (Φ (filterFn χ₁ E δ) ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
        siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L evol Φ ((r : ℝ) ^ 2 * t) ∘L
          Φ (filterFn χ₂ E δ)) x y -
      (((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ s, star (fhat χ₁ s) * fhat χ₂ s *
          ((heatFlow DM f |t - s / ((r : ℝ) ^ 2 * δ)| ((r : ℝ)⁻¹ • Site.toE x) : ℝ) : ℂ)) •
        ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤ δ * J ^ (-(150 * σ)) := by
  obtain ⟨hσ, -, hσ8, hmin⟩ := hPow
  have hν₁ : 201 * σ ≤ ν₁ / 4 - σ / 2 := hmin.trans (min_le_left _ _)
  have hν₂ : 201 * σ ≤ ν₂ / 10 - σ := hmin.trans (min_le_right _ _)
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  obtain ⟨hr0, hδ0, hδJ', hη0, hrη, hε, hA⟩ := scales (ν₁ := ν₁) hJ hr hδ1 hδ2 ht
  set η := J ^ (-(ν₁ / 2)) / (r : ℝ) ^ 2 with hη
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  have hε0 : 0 ≤ η / δ := (div_pos hη0 hδ0).le
  have hδJ : δ ≤ etaOf J := hδJ'.trans (rpow_mono hJ (by linarith only [hσ8]))
  have hlo : J ^ (-ν₁) ≤ (r : ℝ) ^ 2 * η := by
    rw [hrη]
    exact rpow_mono hJ (by linarith only [hσ, hν₁])
  have hhi : (r : ℝ) ^ 2 * η ≤ J ^ ν₁ := by
    rw [hrη]
    exact rpow_mono hJ (by linarith only [hσ, hν₁])
  have h2 : 2 * (r : ℝ) ^ 2 * δ ≤ J ^ ν₁ := by linarith only [hδ2, hJν]
  have hrow : ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ →
      ‖((r : ℂ) ^ 2)⁻¹ • siteBlock M (Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
          siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)) x y -
        rowSolutionPair DJ r z₁ z₂ f ((r : ℝ)⁻¹ • Site.toE x) • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))‖ ≤
        J ^ (-(ν₂ / 10)) := by
    intro z₁ z₂ hz
    obtain ⟨Bxy', Byx', h1, h2, h3⟩ := hrowEv z₁ z₂ hz
    rw [tendsto_nhds_unique h1 hxy, tendsto_nhds_unique h2 hyx, QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h3
    exact h3
  have hb := block12 (e := poissonE B (Lχ + B * |(r : ℝ) ^ 2 * t * δ|) (η / δ)) (t := t) (L := Lv)
    (ε := J ^ (-(ν₂ / 10))) (ηJ := etaOf J) (J := J) (ν₁ := ν₁) (E := E) (εD := εD) (eb := eb)
    hΦ hM hInv hχ₁ hχ₂ hs₁ hs₂ hB₁ hB₂ hB0 (poissonE_nonneg hB0 hε0) hδ0 hη0
    hr0
    (Real.rpow_nonneg hJ0.le _) hεD0 hLv0 heb0 hδJ
    (poisson_phased hχ₁.continuous hs₁ hB₁ hLχ hL₁ _ (div_pos hη0 hδ0))
    (poisson_phased hχ₂.continuous hs₂ hB₂ hLχ hL₂ _ (div_pos hη0 hδ0)) f hf hfc hf1 DJ DM hDJ hDM hD x y hxx hyy
    hPx hPy hgx hgy _ h2 hlo hhi hrow
  refine hb.trans (final_le hJ hδ0.le ?_ hK)
  have hI₁0 : 0 ≤ ∫ p, |χ₁ p| := integral_nonneg fun _ => abs_nonneg _
  have hI₂0 : 0 ≤ ∫ p, |χ₂ p| := integral_nonneg fun _ => abs_nonneg _
  have hF0 : 0 ≤ ∫ s, ‖fhat χ₂ s‖ := integral_nonneg fun _ => norm_nonneg _
  have hFm0 : 0 ≤ ∫ s, |s| * ‖fhat χ₂ s‖ := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have heb1 : eb ≤ e₀ := heb.trans (mul_le_of_le_one_right he₀
    (Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)))
  have t1 := term1_le hJ hσ hν₁ hδ0.le hB0 hLχ he₀ hLv heb1 hA hε0 hε (L := Lχ)
  have t2 := term2_le hJ hσ hν₂ hδ0.le hI₁0 hI₂0 hδ2
  have hTn : ‖(2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)‖ ≤ 3 * Lv := by
    rw [← QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact hTm
  have t3 := term3_le hJ hσ hν₁ hcD hδ0.le hI₁0 hF0 hFm0 hKD hTn hLv hrη ht (by positivity) hδ1 hεD0 hεD
  have hK1 : (∫ p, |χ₁ p|) * (∫ p, |χ₂ p|) / Real.pi ^ 2 ≤ SI * SI / Real.pi ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul hI₁ hI₂ hI₂0 (hI₁0.trans hI₁)) (by positivity)
  have hK2 : 3 * (∫ p, |χ₁ p|) * (2 * (∫ s, ‖fhat χ₂ s‖) + 2 * (∫ s, |s| * ‖fhat χ₂ s‖) +
      KD * (∫ s, ‖fhat χ₂ s‖)) / (2 * Real.pi ^ 2) ≤
      3 * SI * (2 * SF + 2 * SFm + KD * SF) / (2 * Real.pi ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul (by linarith only [hI₁]) ?_ (by positivity) (by linarith only [hI₁0, hI₁])
    nlinarith only [hF, hFm, hKD, hF0]
  have hK3 : 0 ≤ Ke (B * B) (2 * B * Lχ) * (3 + 2 * e₀) + B * SI * (2 * e₀ + 1) / Real.pi := by
    have := Ke_nonneg (mul_nonneg hB0 hB0) (2 * B * Lχ)
    have hSI : 0 ≤ SI := hI₁0.trans hI₁
    positivity
  have hJs : 0 ≤ J ^ (-(199 * σ)) := Real.rpow_nonneg hJ0.le _
  have hKK : (3 + 2 * e₀) * (Ke B Lχ * (4 * B + Ke B Lχ)) + (∫ p, |χ₁ p|) * (∫ p, |χ₂ p|) / Real.pi ^ 2 +
      3 * (∫ p, |χ₁ p|) * (2 * (∫ s, ‖fhat χ₂ s‖) + 2 * (∫ s, |s| * ‖fhat χ₂ s‖) + KD * (∫ s, ‖fhat χ₂ s‖)) /
        (2 * Real.pi ^ 2) ≤ Kmax B Lχ SI SF SFm e₀ KD := by
    unfold Kmax
    linarith only [hK1, hK2, hK3]
  have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK hδ0.le) hJs
  nlinarith only [t1, t2, t3, hfin]

lemma integral_abs_mul_le {χ₁ χ₂ : ℝ → ℝ} (hχ₂ : Continuous χ₂) (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {B : ℝ}
    (hB₁ : ∀ s, |χ₁ s| ≤ B) : ∫ θ, |χ₁ θ * χ₂ θ| ≤ B * ∫ θ, |χ₂ θ| := by
  have hc : HasCompactSupport χ₂ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs₂.trans Set.Ioo_subset_Icc_self)
  have hi : Integrable fun θ => |χ₂ θ| := (hχ₂.abs.integrable_of_hasCompactSupport hc.abs)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi.const_mul B)
    (Eventually.of_forall fun θ => ?_)
  change |χ₁ θ * χ₂ θ| ≤ B * |χ₂ θ|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hB₁ θ) (abs_nonneg _)

/-- **The bound for `f ≡ 1`**. -/
theorem tuple_const (hSA : SelfAdjointResolvent.Stmt) (hM : BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1)
    (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {B Lχ SI SF SFm e₀ KD : ℝ} (hB₁ : ∀ s, |χ₁ s| ≤ B) (hB₂ : ∀ s, |χ₂ s| ≤ B)
    (hL₁ : ∀ s t, |χ₁ s - χ₁ t| ≤ Lχ * |s - t|) (hL₂ : ∀ s t, |χ₂ s - χ₂ t| ≤ Lχ * |s - t|) (hLχ : 0 ≤ Lχ)
    (hI₂ : ∫ p, |χ₂ p| ≤ SI) (hSF : 0 ≤ SF) (hSFm : 0 ≤ SFm) (he₀ : 0 ≤ e₀) (hKD : 0 ≤ KD)
    {J σ ν₁ ν₂ E δ t Lv eb : ℝ} {r : ℕ} (hJ : 1 ≤ J) (hPow : M17Powers ν₁ ν₂ σ)
    (hr : J ^ (200 : ℝ) ≤ r) (hδ1 : J ^ (-σ) ≤ (r : ℝ) ^ 2 * δ)
    (hδ2 : (r : ℝ) ^ 2 * δ ≤ J ^ σ) (ht : |t| ≤ J ^ σ) (hK : Kmax B Lχ SI SF SFm e₀ KD ≤ J ^ (49 * σ))
    (D : Matrix (Fin 3) (Fin 3) ℝ) (x y : Site) {Bxx Byy Bxy Byx : Matrix (Fin M) (Fin M) ℂ}
    (hxx : IsBoundaryBlock Φ E x x Bxx) (hyy : IsBoundaryBlock Φ E y y Byy) (hxy : IsBoundaryBlock Φ E x y Bxy)
    (hyx : IsBoundaryBlock Φ E y x Byx)
    (hPx : ((((3 * Lv : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ)).PosSemidef)
    (hPy : ((((3 * Lv : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Byy - Byyᴴ)).PosSemidef)
    (hLv0 : 0 ≤ Lv) (hLv : Lv ≤ J ^ (σ / 10 ^ 5)) (heb0 : 0 ≤ eb) (heb : eb ≤ e₀ * J ^ (-(1 / 8 : ℝ)))
    (hg : ∀ u v : Site, (u = x ∨ u = y) → (v = x ∨ v = y) → ∀ p : ℝ, |p| ≤ 1 → ∀ q ∈ Set.Ioc 0 (etaOf J),
      ‖latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (q : ℂ) * Complex.I) u v -
        latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (etaOf J : ℂ) * Complex.I) u v‖ ≤ eb) :
    Integrable (fun s => star (fhat χ₁ s) * fhat χ₂ s *
      ((heatFlow D (fun _ => 1) |t - s / ((r : ℝ) ^ 2 * δ)| ((r : ℝ)⁻¹ • Site.toE x) : ℝ) : ℂ)) ∧
    matOpNorm (siteBlock M (Φ (filterFn χ₁ E δ) ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
        siteMultiplier M (fun z => ((sampleScaled (r : ℝ) (fun _ => (1 : ℝ)) z : ℝ) : ℂ)) ∘L
          evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn χ₂ E δ)) x y -
      (((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ s, star (fhat χ₁ s) * fhat χ₂ s *
          ((heatFlow D (fun _ => 1) |t - s / ((r : ℝ) ^ 2 * δ)| ((r : ℝ)⁻¹ • Site.toE x) : ℝ) : ℂ)) •
        ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤ δ * J ^ (-(150 * σ)) := by
  obtain ⟨hσ, -, hσ8, hmin⟩ := hPow
  have hν₁ : 201 * σ ≤ ν₁ / 4 - σ / 2 := hmin.trans (min_le_left _ _)
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  obtain ⟨hr0, hδ0, hδJ', hη0, hrη, hε, -⟩ := scales (ν₁ := ν₁) hJ hr hδ1 hδ2 ht
  set η := J ^ (-(ν₁ / 2)) / (r : ℝ) ^ 2 with hη
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  have hε0 : 0 ≤ η / δ := (div_pos hη0 hδ0).le
  have hδJ : δ ≤ etaOf J := hδJ'.trans (rpow_mono hJ (by linarith only [hσ8]))
  have hηJ : η ≤ etaOf J := by
    have h1 : η / δ * δ ≤ J ^ (σ - ν₁ / 2) * J ^ (σ - 400) :=
      mul_le_mul hε hδJ' hδ0.le (Real.rpow_nonneg hJ0.le _)
    rw [div_mul_cancel₀ _ hδ0.ne', rpow_mul_rpow hJ] at h1
    exact h1.trans (rpow_mono hJ (by linarith only [hσ8, hν₁, hσ]))
  have hb := block3 (e := poissonE (B * B) (2 * B * Lχ) (η / δ)) hSA hΦ hM hχ₁ hχ₂ hs₁ hs₂
    (fun s => (hB₁ s).trans (le_refl B)) hB₂ (poissonE_nonneg (mul_nonneg hB0 hB0) hε0) hδ0 hη0 hηJ hδJ hLv0 heb0
    (poisson_prod hχ₁.continuous hχ₂.continuous hs₁ hB₁ hB₂ hLχ hL₁ hL₂ (div_pos hη0 hδ0))
    ((r : ℝ) ^ 2 * t) (r : ℝ) D ((r : ℝ)⁻¹ • Site.toE x) t ((r : ℝ) ^ 2 * δ) x y hxx hyy hxy hyx hPx hPy hg
  refine ⟨hb.1, hb.2.trans (final_le hJ hδ0.le ?_ hK)⟩
  have hI₂0 : 0 ≤ ∫ p, |χ₂ p| := integral_nonneg fun _ => abs_nonneg _
  have hI := (integral_abs_mul_le hχ₂.continuous hs₂ hB₁).trans (mul_le_mul_of_nonneg_left hI₂ hB0)
  have hI0 : 0 ≤ ∫ θ, |χ₁ θ * χ₂ θ| := integral_nonneg fun _ => abs_nonneg _
  have t4 := term4_le hJ hσ hν₁ hσ8 hδ0.le hB0 hLχ he₀ hI0 hLv0 heb0 hLv heb hε0 hε hδJ'
  have hJs : 0 ≤ J ^ (-(199 * σ)) := Real.rpow_nonneg hJ0.le _
  have hSI : 0 ≤ SI := hI₂0.trans hI₂
  have hKK : Ke (B * B) (2 * B * Lχ) * (3 + 2 * e₀) + (∫ θ, |χ₁ θ * χ₂ θ|) * (2 * e₀ + 1) / Real.pi ≤
      Kmax B Lχ SI SF SFm e₀ KD := by
    have h1 := Ke_nonneg hB0 Lχ
    have h2 : (∫ θ, |χ₁ θ * χ₂ θ|) * (2 * e₀ + 1) / Real.pi ≤ B * SI * (2 * e₀ + 1) / Real.pi :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI (by positivity)) Real.pi_pos.le
    have h3 : 0 ≤ (3 + 2 * e₀) * (Ke B Lχ * (4 * B + Ke B Lχ)) := by positivity
    have h4 : 0 ≤ SI * SI / Real.pi ^ 2 := by positivity
    have h5 : 0 ≤ 3 * SI * (2 * SF + 2 * SFm + KD * SF) / (2 * Real.pi ^ 2) := by positivity
    unfold Kmax
    linarith only [h2, h3, h4, h5]
  have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK hδ0.le) hJs
  unfold etaOf at t4 ⊢
  linarith only [t4, hfin]

end QD.Narrow
