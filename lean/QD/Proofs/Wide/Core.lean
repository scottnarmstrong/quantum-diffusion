module

public import QD.Proofs.Wide.CharEvent
public import QD.Proofs.Wide.Dist
public import QD.Proofs.Wide.DMData
public import QD.Proofs.Wide.Card
public import QD.Proofs.Wide.Moments
public import QD.Defs.M17.Filters

/-!
# Proposition 22.3: the conclusion at one sample

proof of Proposition 22.2, assembled at fixed `M`, `r`, `H`, `Φ`: the events of Corollary 19.5, Lemma 22.6
(`ε = β/4000`, `N = 1`, `m = 4`) and Proposition 21.1 (`I⁰ = I'`, radius `(C_supp + 1) r`, time `T + 1`, the profiles `χ_k`,
`k ≤ l + 1`),
the diffusion matrix `𝒟` of `dm_data`, and Steps 5–6 already instantiated at `r` (`hDist`, `hMom`) give the conclusion of
Proposition 22.3
with `c = β/2000`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex UnboundedSpectral
open scoped InnerProductSpace Matrix RealInnerProductSpace ENNReal ContDiff

namespace QD.Wide

/-- The constant of Step 4, uniform in `x₀`. -/
noncomputable def charConst (l M : ℕ) (C : ℝ) : ℝ :=
  ((l + 2 : ℕ) : ℝ) ^ 2 * ((2 * l + 3) ^ 3 * M) * (1 + 2 * C ^ 2 * (l + 1) / Real.pi)

/-- The bound on `∫ (1 + |x|)^8 dΠ_t`, `|x₀/r| ≤ C_supp`, `|t| ≤ T`. -/
noncomputable def mixMoment (Csupp T : ℝ) : ℝ :=
  (1 + Csupp + √(2 * T * 3)) ^ 8 * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ 8) ∂(stdGaussian R3)).toReal

/-- The profiles `χ_k(θ) = θ^k χ(θ)`, `k ≤ l + 1`. -/
noncomputable def profiles (l : ℕ) (χ : ℝ → ℝ) : List (ℝ → ℝ) :=
  (List.range (l + 2)).map fun k => monomialProfile k χ

lemma monomialProfile_mem_profiles {l k : ℕ} (hk : k < l + 2) (χ : ℝ → ℝ) : monomialProfile k χ ∈ profiles l χ :=
  List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩

lemma tsupport_monomialProfile_subset (k : ℕ) (χ : ℝ → ℝ) : tsupport (monomialProfile k χ) ⊆ tsupport χ :=
  tsupport_mul_subset_right (f := fun θ => θ ^ k) (g := χ)

lemma contDiff_monomialProfile {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (k : ℕ) : ContDiff ℝ ∞ (monomialProfile k χ) :=
  (contDiff_id.pow k).mul hχ

lemma hasCompactSupport_monomialProfile {χ : ℝ → ℝ} (hχ : HasCompactSupport χ) (k : ℕ) :
    HasCompactSupport (monomialProfile k χ) :=
  hχ.mul_left

variable {M : ℕ}

/-- **The conclusion of Proposition 22.3 at one sample.** -/
theorem wide_point (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hSh : QD.Shells.Stmt)
    {μc : Measure Cond} {B β : ℝ} (hβ : 0 < β) (hβ1 : β < 1 / 10)
    {a b δmax : ℝ} (hδmax1 : δmax ≤ 1) (hj₁ : -3 ≤ a - δmax) (hj₂ : b + δmax ≤ 3)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {C : ℝ} (hC : ∀ θ, |χ θ| ≤ C)
    {l : ℕ} {Csupp T : ℝ} (hCs : 0 < Csupp)
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hDP : DMProps μc M B (a - δmax) (b + δmax) D)
    {r : ℝ} (hr1 : 1 ≤ r) (hrl : (l : ℝ) + 1 ≤ r) {K₂ : ℝ}
    (hDist : ∀ (ν₁ ν₂ : Measure R3), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      (∀ q : R3, ‖q‖ ≤ r ^ (β / 80) → ‖charFun ν₁ q - charFun ν₂ q‖ ≤
        charConst l M C * r ^ (-(β / 16) + β / 10 ^ 6)) →
      Integrable (fun x : R3 => (1 + ‖x‖) ^ 8) ν₂ → ∫ x, (1 + ‖x‖) ^ 8 ∂ν₂ ≤ mixMoment Csupp T →
      dBL ν₁ ν₂ ≤ K₂ * r ^ (-(β / 200)))
    (hMom : ∀ (ν₁ ν₂ : Measure R3), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      dBL ν₁ ν₂ ≤ K₂ * r ^ (-(β / 200)) →
      IntegrableOn (fun x : R3 => (1 + ‖x‖) ^ (4 : ℝ)) {x | 2 * r ^ (β / 4000) < ‖x‖} ν₁ →
      ∫ x in {x : R3 | 2 * r ^ (β / 4000) < ‖x‖}, (1 + ‖x‖) ^ (4 : ℝ) ∂ν₁ ≤ r ^ (-(1 : ℝ)) →
      Integrable (fun x : R3 => (1 + ‖x‖) ^ 8) ν₂ → ∫ x, (1 + ‖x‖) ^ 8 ∂ν₂ ≤ mixMoment Csupp T →
      Integrable (fun x : R3 => ‖x‖ ^ 4) ν₁ ∧ Integrable (fun x : R3 => ‖x‖ ^ 4) ν₂ ∧
      dBL ν₁ ν₂ + |∫ x, ‖x‖ ^ 4 ∂ν₁ - ∫ x, ‖x‖ ^ 4 ∂ν₂| ≤ r ^ (-(β / 2000)))
    {H : Mat M} (hH : IsShellSetting H) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    {K : ℝ} (hK1 : 1 ≤ K) (hKr : K ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ r ^ (β / 10 ^ 7))
    (hMassY : ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
      ∃ Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
        ShellBoundsWith H Φ x₀ l K (Set.Icc (a - δmax) (b + δmax)) Y ∧
        ∀ s ∈ Set.Icc (a - δmax) (b + δmax), IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) (Y s))
    (hMassStar : ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r → ∀ E ∈ Set.Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
      ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
        max (δ ^ (2 * l + 1)) (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2) ≤
          r ^ (β / 10 ^ 6) * filterMass Φ χ E δ ψ)
    (hTails : ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r → ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
      ∀ δ : ℝ, r ^ (-2 : ℝ) ≤ δ → δ ≤ δmax →
        r ^ (-(β / 10 ^ 5)) * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ ∧
        ∀ t : ℝ, |t| ≤ T →
          IntegrableOn (fun x : R3 => (1 + ‖x‖) ^ (4 : ℝ)) {x | 2 * r ^ (β / 4000) < ‖x‖}
            (positionLaw Φ χ E δ r t ψ) ∧
          ∫ x in {x : R3 | 2 * r ^ (β / 4000) < ‖x‖}, (1 + ‖x‖) ^ (4 : ℝ) ∂positionLaw Φ χ E δ r t ψ ≤
            r ^ (-(1 : ℝ)))
    (hGbEx : ∀ s ∈ Set.Icc (a - δmax) (b + δmax), ∀ x y : Site, Site.norm x ≤ (Csupp + 1) * r →
      Site.norm y ≤ (Csupp + 1) * r → ∃ Bl : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ s x y Bl)
    (hBlk : ∀ DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ s ∈ Set.Icc (a - δmax) (b + δmax), ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ),
        IsCoeffLimit μc M B s aM ρM ∧ DM s = diffusionMatrixOf (vStarReal s) ρM aM) →
      ∀ Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ,
      (∀ s ∈ Set.Icc (a - δmax) (b + δmax), ∀ x y : Site, Site.norm x ≤ (Csupp + 1) * r →
        Site.norm y ≤ (Csupp + 1) * r → IsBoundaryBlock Φ s x y (Gb s x y)) →
      ∀ χ₁ ∈ profiles l χ, ∀ χ₂ ∈ profiles l χ, ∀ E δ : ℝ,
        IsBlocksAdmissible (Set.Icc (a - δmax) (b + δmax)) β r χ₁ χ₂ E δ →
      ∀ t : ℝ, |t| ≤ T + 1 → ∀ q : R3, ‖q‖ ≤ r ^ (β / 80) →
      ∀ x y : Site, Site.norm x ≤ (Csupp + 1) * r → Site.norm y ≤ (Csupp + 1) * r →
        (∀ o o' : Fin M, Integrable fun s => blocksG χ₁ χ₂ E δ t q DM Gb x y s o o') ∧
        matOpNorm ((δ : ℂ) • siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t) x y -
            (cexp (I * (inner ℝ q (r⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
              Matrix.of fun o o' => ∫ s, blocksG χ₁ χ₂ E δ t q DM Gb x y s o o') ≤
          δ * r ^ (-(β / 16)))
    {E : ℝ} (hE : E ∈ Set.Icc a b) {x₀ : Site} (hx₀ : Site.norm x₀ ≤ Csupp * r) {ψ : Hil M}
    (hψ : IsLocalPreparation M l x₀ ψ) {δ : ℝ} (hδ₁ : r ^ (-2 + β) ≤ δ) (hδ₂ : δ ≤ δmax) :
    r⁻¹ * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ ∧
    (∀ s ∈ Set.Icc (E - δ) (E + δ), ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M B s aM ρM) ∧
    ∀ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ →
    ∀ DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ s ∈ Set.Icc (E - δ) (E + δ), ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ),
        IsCoeffLimit μc M B s aM ρM ∧ DM s = diffusionMatrixOf (vStarReal s) ρM aM) →
    ∀ t : ℝ, |t| ≤ T →
      IsProbabilityMeasure (mixtureComparison Φ μ χ E δ ψ x₀ DM r t) ∧
      Integrable (fun x : R3 => ‖x‖ ^ 4) (positionLaw Φ χ E δ r t ψ) ∧
      Integrable (fun x : R3 => ‖x‖ ^ 4) (mixtureComparison Φ μ χ E δ ψ x₀ DM r t) ∧
      dBL (positionLaw Φ χ E δ r t ψ) (mixtureComparison Φ μ χ E δ ψ x₀ DM r t) +
        |∫ x, ‖x‖ ^ 4 ∂positionLaw Φ χ E δ r t ψ - ∫ x, ‖x‖ ^ 4 ∂mixtureComparison Φ μ χ E δ ψ x₀ DM r t| ≤
          r ^ (-(β / 2000)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hs := support_of_tsupport hsupp
  have hδ0 : 0 < δ := (Real.rpow_pos_of_pos hr0 _).trans_le hδ₁
  have hδ1 : δ ≤ 1 := hδ₂.trans hδmax1
  have hI : Set.Icc (E - δ) (E + δ) ⊆ Set.Icc (a - δmax) (b + δmax) :=
    Set.Icc_subset_Icc (by linarith [hE.1]) (by linarith [hE.2])
  have hδr2 : r ^ (-2 : ℝ) ≤ δ := (rpow_le_rpow_of_le hr1 (by linarith)).trans hδ₁
  obtain ⟨hZt, htails⟩ := hTails E hE x₀ hx₀ ψ hψ δ hδr2 hδ₂
  have hZ : 0 < filterMass Φ χ E δ ψ := lt_of_lt_of_le (by positivity) hZt
  refine ⟨?_, fun s hs' => ?_, fun μ hμ DM hDM t ht => ?_⟩
  · refine le_trans ?_ hZt
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_neg_one]
    exact rpow_le_rpow_of_le hr1 (by linarith)
  · obtain ⟨aM, ρM, h, -⟩ := hDP.2.2.2.1 s (hI hs')
    exact ⟨aM, ρM, h⟩
  have hDMD : ∀ s ∈ Set.Icc (E - δ) (E + δ), DM s = D s := fun s hs' => by
    obtain ⟨aM, ρM, hl, he⟩ := hDM s hs'
    rw [he, hDP.2.2.2.2 s (hI hs') aM ρM hl]
  have hχc : Continuous χ := hχ.continuous
  have hCb : ∃ C, ∀ θ, |χ θ| ≤ C := ⟨C, hC⟩
  have hπ := isProbabilityMeasure_positionLaw hAlg hΦ (r := r) (t := t) hZ
  have hmix := isProbabilityMeasure_mix hMeas hΦ hμ hχc hCb hs hδ0 hZ x₀ hDP.1 hDMD r t
  -- moments of `Π_t`
  have hmom := lintegral_mix_moment_le hMeas hΦ hμ hχc hCb hs hδ0 hZ x₀ hDP.1 hDP.2.1 hDMD (by norm_num : (0 : ℝ) ≤ 3)
    hDP.2.2.1 r t 8
  have hstd := QD.Lib.GaussKernel.lintegral_std_lt_top 8
  have hmom' : ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ 8) ∂(mixtureComparison Φ μ χ E δ ψ x₀ DM r t) ≤
      ENNReal.ofReal (mixMoment Csupp T) := by
    refine hmom.trans ?_
    rw [mixMoment, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hstd.ne]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hx : ‖r⁻¹ • Site.toE x₀‖ ≤ Csupp := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), inv_mul_le_iff₀ hr0, mul_comm]
      exact hx₀
    have ht' : √(2 * |t| * 3) ≤ √(2 * T * 3) := Real.sqrt_le_sqrt (by nlinarith [abs_nonneg t])
    exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  obtain ⟨hmi, hmb⟩ := integrable_of_lintegral_le 8 hmom'
  have hmb' : ∫ x, (1 + ‖x‖) ^ 8 ∂(mixtureComparison Φ μ χ E δ ψ x₀ DM r t) ≤ mixMoment Csupp T :=
    hmb.trans (max_le le_rfl (by unfold mixMoment; positivity))
  -- Step 4
  obtain ⟨Y, hYsb, hYim⟩ := hMassY x₀ hx₀
  have hstar := (le_max_right _ _).trans (hMassStar x₀ hx₀ E hE δ hδ0 hδ₂ ψ hψ)
  classical
  set Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ := fun s x y =>
    if h : ∃ Bl, IsBoundaryBlock Φ s x y Bl then h.choose else 0 with hGbd
  have hGbAll : ∀ s ∈ Set.Icc (a - δmax) (b + δmax), ∀ x y : Site, Site.norm x ≤ (Csupp + 1) * r →
      Site.norm y ≤ (Csupp + 1) * r → IsBoundaryBlock Φ s x y (Gb s x y) := fun s hs' x y hx hy => by
    have h := hGbEx s hs' x y hx hy
    simp only [hGbd, h, ↓reduceDIte]
    exact h.choose_spec
  have hball : ∀ x : shellBall x₀ (l + 1), Site.norm x ≤ (Csupp + 1) * r := fun x => by
    have h1 := QD.Lib.SiteNorm.norm_le_add_norm1 x x₀
    have h2 : (Site.norm1 ((x : Site) - x₀) : ℝ) ≤ l + 1 := by
      have := QD.Lib.L1Shells.mem_shellBall.1 x.2
      exact_mod_cast this
    nlinarith
  have hGb : ∀ s ∈ Set.Icc (a - δmax) (b + δmax), ∀ x y : shellBall x₀ (l + 1),
      IsBoundaryBlock Φ s x y (Gb s x y) := fun s hs' x y => hGbAll s hs' x y (hball x) (hball y)
  have hKr' : K ≤ r ^ (β / 10 ^ 7) := by
    refine le_trans ?_ hKr
    calc K = K ^ (1 : ℝ) := (Real.rpow_one K).symm
      _ ≤ K ^ (3 * ((l : ℝ) + 2) ^ 3) := Real.rpow_le_rpow_of_exponent_le hK1 (by nlinarith [sq_nonneg ((l : ℝ) + 2)])
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hchar : ∀ q : R3, ‖q‖ ≤ r ^ (β / 80) →
      ‖charFun (positionLaw Φ χ E δ r t ψ) q - charFun (mixtureComparison Φ μ χ E δ ψ x₀ DM r t) q‖ ≤
        charConst l M C * r ^ (-(β / 16) + β / 10 ^ 6) := by
    intro q hq
    have hBl : ∀ k < l + 2, ∀ k' < l + 2, ∀ x y : shellBall x₀ (l + 1),
        (∀ o o' : Fin M, Integrable fun s =>
          blocksG (monomialProfile k χ) (monomialProfile k' χ) E δ t q D Gb x y s o o') ∧
        matOpNorm ((δ : ℂ) • siteBlock M (upsilonOp Φ (monomialProfile k χ) (monomialProfile k' χ) E δ r q t) x y -
            (cexp (I * (inner ℝ q (r⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
              Matrix.of fun o o' => ∫ s, blocksG (monomialProfile k χ) (monomialProfile k' χ) E δ t q D Gb x y s o o') ≤
          δ * r ^ (-(β / 16)) := by
      intro k hk k' hk' x y
      refine hBlk D hDP.2.2.2.1 Gb hGbAll _ (monomialProfile_mem_profiles hk χ) _
        (monomialProfile_mem_profiles hk' χ) E δ ⟨hδ₁, hδ1, fun θ hθ => ?_⟩ t (by linarith) q hq x y (hball x) (hball y)
      have hθ' : θ ∈ Set.Ioo (-1) 1 := by
        rcases hθ with h | h
        · exact hsupp (tsupport_monomialProfile_subset k χ h)
        · exact hsupp (tsupport_monomialProfile_subset k' χ h)
      refine hI ⟨?_, ?_⟩ <;> nlinarith [hθ'.1, hθ'.2]
    have h := char_event hAlg hMeas hSh hH hΦ hχc hsupp hC hj₁ hj₂ (by linarith [hE.1]) (by linarith [hE.2]) hδ0 hδ1
      hK1 hYsb hYim hψ hμ hDP.1 hDP.2.1 hDMD hr1 hβ hβ1 hKr' hZ hstar hGb t q hq hBl
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold charConst
    have hn := card_orbitals_le (M := M) x₀ l
    have hA : 0 ≤ 1 + 2 * C ^ 2 * (l + 1) / Real.pi := by positivity
    have hl : (0 : ℝ) ≤ ((l + 2 : ℕ) : ℝ) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hl) hA
  -- Steps 5 and 6
  have hd := hDist _ _ hπ hmix hchar hmi hmb'
  obtain ⟨htI, htB⟩ := htails t ht
  obtain ⟨hi₁, hi₂, hfin⟩ := hMom _ _ hπ hmix hd htI htB hmi hmb'
  exact ⟨hmix, hi₁, hi₂, hfin⟩

end QD.Wide
