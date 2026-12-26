module

public import QD.Proofs.Narrow.Event
public import QD.Lib.ExponentTools

/-!
# Proposition 21.4: one tuple, both kinds of test

Uniform constants over the list `L` of filters, and the target bound at one tuple `(E, δ, t, χ₁, χ₂, f, x, y)` from the
boundary blocks (LagEventClaim), the boundary comparison below `η_J` (`HeightEv`), the four pairs (Rowslattice) and
`|u_f^{𝒟_{M,J}} - u_f^{𝒟_M}| ≤ ε_D`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function QD.Lib.FourierProfile Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Narrow

open QD.Lib.ExponentTools (exists_uniform)

/-- The constants of the filters, uniform over the list. -/
lemma chi_consts {L : List (ℝ → ℝ)} (hL : ∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Ioo (-1) 1) :
    ∃ c, 0 ≤ c ∧ ∀ χ ∈ L, (∀ s, |χ s| ≤ c) ∧ (∀ s t, |χ s - χ t| ≤ c * |s - t|) ∧ ∫ p, |χ p| ≤ c ∧
      ∫ s, ‖fhat χ s‖ ≤ c ∧ ∫ s, |s| * ‖fhat χ s‖ ≤ c := by
  refine exists_uniform L _ (fun χ c c' hcc' ⟨h1, h2, h3, h4, h5⟩ => ⟨fun s => (h1 s).trans hcc',
    fun s t => (h2 s t).trans (mul_le_mul_of_nonneg_right hcc' (abs_nonneg _)), h3.trans hcc', h4.trans hcc',
    h5.trans hcc'⟩) fun χ hχ => ?_
  obtain ⟨hd, hs⟩ := hL χ hχ
  have hc : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Set.Ioo_subset_Icc_self)
  obtain ⟨B, -, hB⟩ := exists_abs_le hd.continuous hc
  obtain ⟨Lc, -, hLc⟩ := exists_lipschitz hd hc
  refine ⟨max (max B Lc) (max (∫ p, |χ p|) (max (∫ s, ‖fhat χ s‖) (∫ s, |s| * ‖fhat χ s‖))),
    fun s => (hB s).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun s t => (hLc s t).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (abs_nonneg _)), (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- **One tuple**: the target conclusion for every test of `1 :: Lf`. -/
theorem tuple_full (hM : BorelCalculusMeasures.Stmt) (hInv : QD.M16Inversion.Stmt) (hSA : SelfAdjointResolvent.Stmt)
    (hΦ : IsBorelCalculus A Φ) {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1) (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {c e₀ KD : ℝ}
    (hc₁ : (∀ s, |χ₁ s| ≤ c) ∧ (∀ s t, |χ₁ s - χ₁ t| ≤ c * |s - t|) ∧ ∫ p, |χ₁ p| ≤ c ∧
      ∫ s, ‖fhat χ₁ s‖ ≤ c ∧ ∫ s, |s| * ‖fhat χ₁ s‖ ≤ c)
    (hc₂ : (∀ s, |χ₂ s| ≤ c) ∧ (∀ s t, |χ₂ s - χ₂ t| ≤ c * |s - t|) ∧ ∫ p, |χ₂ p| ≤ c ∧
      ∫ s, ‖fhat χ₂ s‖ ≤ c ∧ ∫ s, |s| * ‖fhat χ₂ s‖ ≤ c) (hc0 : 0 ≤ c)
    (he₀ : 0 ≤ e₀) (hKD : 0 ≤ KD)
    {J σ ν₁ ν₂ cD E δ t Lv eb εD : ℝ} {r : ℕ} (hJ : 1 ≤ J) (hPow : M17Powers ν₁ ν₂ σ) (hcD : 200 * σ ≤ cD)
    (hJν : 2 * J ^ σ ≤ J ^ ν₁) (hr : J ^ (200 : ℝ) ≤ r) (hδ1 : J ^ (-σ) ≤ (r : ℝ) ^ 2 * δ)
    (hδ2 : (r : ℝ) ^ 2 * δ ≤ J ^ σ) (ht : |t| ≤ J ^ σ) (hK : Kmax c c c c c e₀ KD ≤ J ^ (49 * σ))
    (DJ DM : Matrix (Fin 3) (Fin 3) ℝ) (hDJ : DJ.PosSemidef) (hDM : DM.PosSemidef) (hεD0 : 0 ≤ εD)
    (hεD : εD ≤ KD * J ^ (-cD)) (Lfl : List (R3 → ℝ))
    (hLf : ∀ f ∈ Lfl, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ y, |f y| ≤ 1) ∧
      ∀ s, 0 ≤ s → ∀ u, |heatFlow DJ f s u - heatFlow DM f s u| ≤ εD)
    (x y : Site) {Bxx Byy Bxy Byx : Matrix (Fin M) (Fin M) ℂ}
    (hxx : IsBoundaryBlock Φ E x x Bxx) (hyy : IsBoundaryBlock Φ E y y Byy) (hxy : IsBoundaryBlock Φ E x y Bxy)
    (hyx : IsBoundaryBlock Φ E y x Byx)
    (hPx : ((((3 * Lv : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ)).PosSemidef)
    (hPy : ((((3 * Lv : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Byy - Byyᴴ)).PosSemidef)
    (hTm : matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ 3 * Lv) (hLv : Lv ≤ J ^ (σ / 10 ^ 5))
    (heb0 : 0 ≤ eb) (heb : eb ≤ e₀ * J ^ (-(1 / 8 : ℝ)))
    (hg : ∀ u v : Site, (u = x ∨ u = y) → (v = x ∨ v = y) → ∀ p : ℝ, |p| ≤ 1 → ∀ q ∈ Set.Ioc 0 (etaOf J),
      ‖latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (q : ℂ) * Complex.I) u v -
        latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (etaOf J : ℂ) * Complex.I) u v‖ ≤ eb)
    (hrowEv : ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ → ∀ f ∈ Lfl, ∃ Bxy' Byx' : Matrix (Fin M) (Fin M) ℂ,
      IsBoundaryBlock Φ E x y Bxy' ∧ IsBoundaryBlock Φ E y x Byx' ∧
        matOpNorm (((r : ℂ) ^ 2)⁻¹ • siteBlock M (Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
          siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)) x y -
          rowSolutionPair DJ r z₁ z₂ f ((r : ℝ)⁻¹ • Site.toE x) • ((2 * Complex.I)⁻¹ • (Bxy' - Byx'ᴴ))) ≤
          J ^ (-(ν₂ / 10)))
    (f : R3 → ℝ) (hf : f ∈ (fun _ => (1 : ℝ)) :: Lfl) :
    Integrable (fun s => star (fourierR (fun θ => (χ₁ θ : ℂ)) s) * fourierR (fun θ => (χ₂ θ : ℂ)) s *
      (heatFlow DM f |t - s / ((r : ℝ) ^ 2 * δ)| ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) ∧
    matOpNorm (siteBlock M (Φ (filterFn χ₁ E δ) ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
        siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L evol Φ ((r : ℝ) ^ 2 * t) ∘L
          Φ (filterFn χ₂ E δ)) x y -
      ((δ / (2 * Real.pi ^ 2) : ℝ) * ∫ s, star (fourierR (fun θ => (χ₁ θ : ℂ)) s) *
          fourierR (fun θ => (χ₂ θ : ℂ)) s *
          (heatFlow DM f |t - s / ((r : ℝ) ^ 2 * δ)| ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) •
        ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤ δ * J ^ (-(150 * σ)) := by
  obtain ⟨hB₁, hL₁, hI₁, -, -⟩ := hc₁
  obtain ⟨hB₂, hL₂, hI₂, hF₂, hFm₂⟩ := hc₂
  have hLv0 : 0 ≤ Lv := by
    have : 0 ≤ matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) := norm_nonneg _
    linarith only [this, hTm]
  rcases List.mem_cons.1 hf with rfl | hf
  · exact tuple_const hSA hM hΦ hχ₁ hχ₂ hs₁ hs₂ hB₁ hB₂ hL₁ hL₂ hc0 hI₂ hc0 hc0 he₀ hKD hJ hPow hr hδ1 hδ2 ht hK
      DM x y hxx hyy hxy hyx hPx hPy hLv0 hLv heb0 heb hg
  obtain ⟨hfd, hfc, hf1, hD⟩ := hLf f hf
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hr0 : (0 : ℝ) < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hr
  have hδ0 : 0 < δ := by
    have h1 : 0 < (r : ℝ) ^ 2 * δ := (Real.rpow_pos_of_pos hJ0 _).trans_le hδ1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hgxx : ∀ q ∈ Set.Ioc 0 (etaOf J), ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x x -
      latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x x‖ ≤ eb := by
    intro q hq
    simpa using hg x x (Or.inl rfl) (Or.inl rfl) 0 (by simp) q hq
  have hgyy : ∀ q ∈ Set.Ioc 0 (etaOf J), ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) y y -
      latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) y y‖ ≤ eb := by
    intro q hq
    simpa using hg y y (Or.inr rfl) (Or.inr rfl) 0 (by simp) q hq
  refine ⟨integrable_target hInv hχ₁ hχ₂ hs₁ hs₂ DM hDM f hfd hfc hf1 hr0 hδ0 t _, ?_⟩
  exact tuple_list hM hInv hΦ hχ₁ hχ₂ hs₁ hs₂ hB₁ hB₂ hL₁ hL₂ hc0 hI₁ hI₂ hF₂ hFm₂ he₀ hKD hJ hPow hcD hJν hr hδ1 hδ2
    ht hK f hfd hfc hf1 DJ DM hDJ hDM hD hεD0 hεD x y hxx hyy hxy hyx hPx hPy hTm hLv0 hLv heb0 heb hgxx hgyy
    fun z₁ z₂ hz => hrowEv z₁ z₂ hz f hf

end QD.Narrow
