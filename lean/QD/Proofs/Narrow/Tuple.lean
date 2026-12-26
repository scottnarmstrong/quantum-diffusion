module

public import QD.Proofs.Narrow.Bound
public import QD.Proofs.Narrow.Compare
public import QD.Lib.BranchRegularity.Limit

/-!
# Proposition 21.4: the block bound at one tuple `(E, δ, t, χ₁, χ₂, f, x, y)`

From the boundary comparison below `η_J` (15.2), the lag bounds `3L^{ν₀} - Im B_{yy} ⪰ 0`, `‖[Im B]_{xy}‖ ≤ 3L^{ν₀}`
(18.21) and, for `f` from the list, the four pairs of Proposition 18.2: the operator norm of the block of the filtered operator
minus `(δ/2π²) ∫ g · [Im G]_{xy}(E + i0)`. The forms at unit vectors are `form12` / `form3`; `matOpNorm_block_sub_le` gives the
operator norm.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function QD.Lib.FourierProfile Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Narrow

open QD.Lib.SiteBlockForms (form_siteBlock_two norm_vecAt)

open QD.Lib.DiagonalResolvent

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- A boundary block is within `e_b` of the block at the height `η_J` when all lower heights are. -/
lemma norm_boundary_sub_le {E ηJ eb : ℝ} (hηJ : 0 < ηJ) {x y : Site} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : IsBoundaryBlock Φ E x y B)
    (h : ∀ q ∈ Set.Ioc 0 ηJ, ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y -
      latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) x y‖ ≤ eb) :
    ‖B - latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) x y‖ ≤ eb := by
  refine le_of_tendsto ((hB.sub_const _).norm) ?_
  filter_upwards [Ioc_mem_nhdsGT hηJ] with q hq using h q hq

/-- The Lorentz weights at unit vectors at `y`: `≤ 3L + 2e_b` for `0 < δ ≤ η_J`. -/
lemma lor_le {E δ ηJ eb L : ℝ} (hδ : 0 < δ) (hδJ : δ ≤ ηJ) (y : Site) {Byy : Matrix (Fin M) (Fin M) ℂ}
    (hB : IsBoundaryBlock Φ E y y Byy)
    (hP : ((((3 * L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Byy - Byyᴴ)).PosSemidef)
    (h : ∀ q ∈ Set.Ioc 0 ηJ, ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) y y -
      latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) y y‖ ≤ eb)
    (a : Fin M → ℂ) (ha : ‖vecAt y a‖ = 1) : lor Φ E δ (vecAt y a) ≤ 3 * L + 2 * eb := by
  have ha' : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ = 1 := (norm_vecAt y _).symm.trans ha
  exact lor_vecAt_le y hP (h δ ⟨hδ, hδJ⟩) (norm_boundary_sub_le (hδ.trans_le hδJ) hB h) _ ha'

/-- `|a^* Z b| ≤ ‖Z‖` at unit vectors `vecAt x a`, `vecAt y b`. -/
lemma norm_form_vecAt_le (Z : Matrix (Fin M) (Fin M) ℂ) {x y : Site} {a b : Fin M → ℂ} (ha : ‖vecAt x a‖ = 1)
    (hb : ‖vecAt y b‖ = 1) : ‖star a ⬝ᵥ (Z *ᵥ b)‖ ≤ ‖Z‖ := by
  have ha' : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ = 1 := (norm_vecAt x _).symm.trans ha
  have hb' : ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin M))‖ = 1 := (norm_vecAt y _).symm.trans hb
  have h := norm_form_le Z (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  rw [ha', hb', mul_one, mul_one] at h
  exact h

/-- The forms of a block bound in operator norm: `‖⟪v_x, T w_y⟫ - a^*Z b‖ ≤ ‖T_{xy} - Z‖`. -/
lemma norm_inner_sub_form_le (T : Hil M →L[ℂ] Hil M) (Z : Matrix (Fin M) (Fin M) ℂ) {x y : Site} {a b : Fin M → ℂ}
    (ha : ‖vecAt x a‖ = 1) (hb : ‖vecAt y b‖ = 1) :
    ‖⟪vecAt x a, T (vecAt y b)⟫_ℂ - star a ⬝ᵥ (Z *ᵥ b)‖ ≤ ‖siteBlock M T x y - Z‖ := by
  rw [← form_siteBlock_two, ← dotProduct_sub, ← Matrix.sub_mulVec]
  exact norm_form_vecAt_le _ ha hb

/-- **The block bound for a test `f` of the list** (Steps 1–2 with `𝒟_M`). -/
theorem block12 (hΦ : IsBorelCalculus A Φ) (hM : BorelCalculusMeasures.Stmt) (hInv : QD.M16Inversion.Stmt)
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1) (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {Bχ e : ℝ}
    (hB₁ : ∀ x, |χ₁ x| ≤ Bχ) (hB₂ : ∀ x, |χ₂ x| ≤ Bχ) (hBχ : 0 ≤ Bχ) (he0 : 0 ≤ e)
    {E δ η r t J ν₁ ε εD ηJ eb L : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hr : 0 < r) (hε : 0 ≤ ε) (hεD : 0 ≤ εD)
    (hL : 0 ≤ L) (heb : 0 ≤ eb) (hδJ : δ ≤ ηJ)
    (he₁ : ∀ θ, ‖phased χ₁ (r ^ 2 * t * δ) θ -
      (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • phased χ₁ (r ^ 2 * t * δ) (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (he₂ : ∀ θ, ‖phased χ₂ (r ^ 2 * t * δ) θ -
      (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • phased χ₂ (r ^ 2 * t * δ) (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hf1 : ∀ y, |f y| ≤ 1)
    (DJ DM : Matrix (Fin 3) (Fin 3) ℝ) (hDJ : DJ.PosSemidef) (hDM : DM.PosSemidef)
    (hD : ∀ s, 0 ≤ s → ∀ u, |heatFlow DJ f s u - heatFlow DM f s u| ≤ εD)
    (x y : Site) {Bxx Byy : Matrix (Fin M) (Fin M) ℂ} (hxx : IsBoundaryBlock Φ E x x Bxx)
    (hyy : IsBoundaryBlock Φ E y y Byy)
    (hPx : ((((3 * L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ)).PosSemidef)
    (hPy : ((((3 * L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Byy - Byyᴴ)).PosSemidef)
    (hgx : ∀ q ∈ Set.Ioc 0 ηJ, ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x x -
      latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) x x‖ ≤ eb)
    (hgy : ∀ q ∈ Set.Ioc 0 ηJ, ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) y y -
      latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) y y‖ ≤ eb)
    (Tm : Matrix (Fin M) (Fin M) ℂ)
    (h2 : 2 * r ^ 2 * δ ≤ J ^ ν₁) (hl : J ^ (-ν₁) ≤ r ^ 2 * η) (hu : r ^ 2 * η ≤ J ^ ν₁)
    (hrow : ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ →
      ‖((r : ℂ) ^ 2)⁻¹ • siteBlock M (Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
          siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)) x y -
        rowSolutionPair DJ r z₁ z₂ f (r⁻¹ • Site.toE x) • Tm‖ ≤ ε) :
    matOpNorm (siteBlock M (Φ (filterFn χ₁ E δ) ∘L evol Φ (-(r ^ 2 * t)) ∘L
        siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) ∘L evol Φ (r ^ 2 * t) ∘L Φ (filterFn χ₂ E δ)) x y -
      (((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ s, star (fhat χ₁ s) * fhat χ₂ s *
          ((heatFlow DM f |t - s / (r ^ 2 * δ)| (r⁻¹ • Site.toE x) : ℝ) : ℂ)) • Tm) ≤
      δ * (3 * L + 2 * eb) * (e * (4 * Bχ + e)) +
        δ / Real.pi * (δ / Real.pi * ((∫ p, |χ₁ p|) * ((∫ p, |χ₂ p|) * (r ^ 2 * ε)))) +
        δ / (2 * Real.pi ^ 2) * (‖Tm‖ * ((∫ p, |χ₁ p|) *
          (2 * r ^ 2 * η * (|t| * ∫ s, ‖fhat χ₂ s‖) + 2 * r ^ 2 * η * (r ^ 2 * δ)⁻¹ * (∫ s, |s| * ‖fhat χ₂ s‖) +
            εD * ∫ s, ‖fhat χ₂ s‖))) := by
  have hI₁ : 0 ≤ ∫ p, |χ₁ p| := integral_nonneg fun _ => abs_nonneg _
  have hI₂ : 0 ≤ ∫ p, |χ₂ p| := integral_nonneg fun _ => abs_nonneg _
  have hF : 0 ≤ ∫ s, ‖fhat χ₂ s‖ := integral_nonneg fun _ => norm_nonneg _
  have hFm : 0 ≤ ∫ s, |s| * ‖fhat χ₂ s‖ := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hX : 0 ≤ (∫ p, |χ₁ p|) * (2 * r ^ 2 * η * (|t| * ∫ s, ‖fhat χ₂ s‖) +
      2 * r ^ 2 * η * (r ^ 2 * δ)⁻¹ * (∫ s, |s| * ‖fhat χ₂ s‖) + εD * ∫ s, ‖fhat χ₂ s‖) := by positivity
  have hΛ : 0 ≤ 3 * L + 2 * eb := by positivity
  have hm := norm_multiplier_apply_le (M := M) hf1 r
  refine matOpNorm_block_sub_le _ x y _ Tm (by positivity) fun v w hv hw a b hva hwb => ?_
  subst hva hwb
  have hφ := lor_le hδ hδJ x hxx hPx hgx a hv
  have hψ := lor_le hδ hδJ y hyy hPy hgy b hw
  have hr2 : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hr.ne')
  have hrow' : ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ →
      ‖⟪vecAt x a, res Φ z₂ (siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) (res Φ z₁ (vecAt y b)))⟫_ℂ -
        (r : ℂ) ^ 2 * rowSolutionPair DJ r z₁ z₂ f (r⁻¹ • Site.toE x) * (star a ⬝ᵥ (Tm *ᵥ b))‖ ≤ r ^ 2 * ε := by
    intro z₁ z₂ hz
    have h1 := norm_inner_sub_form_le (res Φ z₂ ∘L siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) ∘L
      res Φ z₁) (((r : ℂ) ^ 2) • rowSolutionPair DJ r z₁ z₂ f (r⁻¹ • Site.toE x) • Tm) hv hw
    have e1 : siteBlock M (res Φ z₂ ∘L siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) ∘L res Φ z₁) x y -
        ((r : ℂ) ^ 2) • rowSolutionPair DJ r z₁ z₂ f (r⁻¹ • Site.toE x) • Tm =
        ((r : ℂ) ^ 2) • (((r : ℂ) ^ 2)⁻¹ • siteBlock M (Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
          siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)) x y -
          rowSolutionPair DJ r z₁ z₂ f (r⁻¹ • Site.toE x) • Tm) := by
      rw [smul_sub, smul_smul ((r : ℂ) ^ 2) ((r : ℂ) ^ 2)⁻¹, mul_inv_cancel₀ hr2, one_smul]
      rfl
    rw [e1, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at h1
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hrow z₁ z₂ hz) (pow_nonneg hr.le 2))
  have h := form12 hΦ hM hInv hχ₁ hχ₂ hs₁ hs₂ hB₁ hB₂ he0 hδ hη hr hε he₁ he₂ _ hm _ _ hφ hψ DJ DM hDJ hDM f hf hfc
    hf1 hD (r⁻¹ • Site.toE x) a b Tm h2 hl hu hrow'
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (norm_form_vecAt_le Tm hv hw) hX) (div_nonneg hδ.le (by positivity))))

/-- **The block bound for `f ≡ 1`** (Step 3). -/
theorem block3 (hSA : SelfAdjointResolvent.Stmt) (hΦ : IsBorelCalculus A Φ) (hM : BorelCalculusMeasures.Stmt)
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1)
    (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {Bχ e : ℝ} (hB₁ : ∀ x, |χ₁ x| ≤ Bχ) (hB₂ : ∀ x, |χ₂ x| ≤ Bχ)
    (he0 : 0 ≤ e) {E δ η ηJ eb L : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hηJ : η ≤ ηJ) (hδJ : δ ≤ ηJ) (hL : 0 ≤ L)
    (heb : 0 ≤ eb)
    (he : ∀ θ, ‖((χ₁ θ * χ₂ θ : ℝ) : ℂ) - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ •
      ((χ₁ (θ + η / δ * u) * χ₂ (θ + η / δ * u) : ℝ) : ℂ)‖ ≤ e / (1 + θ ^ 2))
    (s ρs : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (u : R3) (t ℓ : ℝ) (x y : Site)
    {Bxx Byy Bxy Byx : Matrix (Fin M) (Fin M) ℂ} (hxx : IsBoundaryBlock Φ E x x Bxx)
    (hyy : IsBoundaryBlock Φ E y y Byy) (hxy : IsBoundaryBlock Φ E x y Bxy) (hyx : IsBoundaryBlock Φ E y x Byx)
    (hPx : ((((3 * L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ)).PosSemidef)
    (hPy : ((((3 * L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Byy - Byyᴴ)).PosSemidef)
    (hg : ∀ u v : Site, (u = x ∨ u = y) → (v = x ∨ v = y) → ∀ p : ℝ, |p| ≤ 1 → ∀ q ∈ Set.Ioc 0 ηJ,
      ‖latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (q : ℂ) * Complex.I) u v -
        latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (ηJ : ℂ) * Complex.I) u v‖ ≤ eb) :
    Integrable (fun x => star (fhat χ₁ x) * fhat χ₂ x * ((heatFlow D (fun _ => 1) |t - x / ℓ| u : ℝ) : ℂ)) ∧
    matOpNorm (siteBlock M (Φ (filterFn χ₁ E δ) ∘L evol Φ (-s) ∘L
        siteMultiplier M (fun z => ((sampleScaled ρs (fun _ => (1 : ℝ)) z : ℝ) : ℂ)) ∘L evol Φ s ∘L
          Φ (filterFn χ₂ E δ)) x y -
      (((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ x, star (fhat χ₁ x) * fhat χ₂ x *
          ((heatFlow D (fun _ => 1) |t - x / ℓ| u : ℝ) : ℂ)) • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤
      δ * (e * (3 * L + 2 * eb)) + δ / Real.pi * ((∫ θ, |χ₁ θ * χ₂ θ|) * (2 * eb + δ * (ηJ⁻¹ * ηJ⁻¹))) := by
  have hηJ0 : 0 < ηJ := hη.trans_le hηJ
  have hgE : ∀ u v : Site, (u = x ∨ u = y) → (v = x ∨ v = y) → ∀ q ∈ Set.Ioc 0 ηJ,
      ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) u v -
        latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) u v‖ ≤ eb := by
    intro u v hu hv q hq
    have h := hg u v hu hv 0 (by simp) q hq
    simpa using h
  refine ⟨(form3 hΦ hM hχ₁ hχ₂ hs₁ hs₂ hB₁ hB₂ he0 hδ hη he s (0 : Hil M) 0 (Λ := 0) (E₀ := E) (ε₃ := 0)
    (by simp [lor]) (by simp [lor]) D u t ℓ 0 (by simp)).1, ?_⟩
  · rw [multiplier_one]
    have hI : 0 ≤ ∫ θ, |χ₁ θ * χ₂ θ| := integral_nonneg fun _ => abs_nonneg _
    refine matOpNorm_block_sub_le _ x y _ _ (by positivity) fun v w hv hw a b hva hwb => ?_
    subst hva hwb
    have hφ := lor_le hδ hδJ x hxx hPx (hgE x x (Or.inl rfl) (Or.inl rfl)) a hv
    have hψ := lor_le hδ hδJ y hyy hPy (hgE y y (Or.inr rfl) (Or.inr rfl)) b hw
    refine (form3 hΦ hM hχ₁ hχ₂ hs₁ hs₂ hB₁ hB₂ he0 hδ hη he s _ _ hφ hψ D u t ℓ _ fun p hp => ?_).2
    refine (norm_inner_sub_form_le _ _ hv hw).trans ?_
    have h := norm_imRes_block_sub_le hSA hΦ hη hηJ0 x y (hg x y (Or.inl rfl) (Or.inr rfl) p hp η ⟨hη, hηJ⟩)
      (hg y x (Or.inr rfl) (Or.inl rfl) p hp η ⟨hη, hηJ⟩)
      (norm_boundary_sub_le hηJ0 hxy (hgE x y (Or.inl rfl) (Or.inr rfl)))
      (norm_boundary_sub_le hηJ0 hyx (hgE y x (Or.inr rfl) (Or.inl rfl)))
    have hp' : |δ * p| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le hp
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp'
      (mul_nonneg (inv_nonneg.2 hηJ0.le) (inv_nonneg.2 hηJ0.le))))

end QD.Narrow
