module

public import QD.Defs.M16.Spread
public import QD.Lib.GaussKernel
public import QD.Lib.CalcEvol

/-!
# Proposition 22.3: the mixture `Π_t` and its characteristic function

proof of Proposition 22.2. With `ν = 1_{[E-δ,E+δ]} χ((s-E)/δ)² μ_ψ(ds)` and a measurable `𝒟` equal to `DM` on
`[E - δ, E + δ]`, `Π_t = Z_H⁻¹ (s ↦ N(x₀/r, 2|t|𝒟(s))) ∘ ν`; `ν(ℝ) = ‖χ((H-E)/δ)ψ‖² = Z_H`, so `Π_t` is a probability measure, and
`Z_H charΠ_t(q) = e^{iq·x₀/r} ⟨χ(H)ψ, e^{-|t| q·𝒟(H)q} χ(H)ψ⟩`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex UnboundedSpectral
open scoped InnerProductSpace ENNReal RealInnerProductSpace

namespace QD.Wide

open QD.Lib.GaussKernel QD.Lib.CalcEvol

variable {M : ℕ}

/-- The weight measure `ν = 1_{[E-δ,E+δ]} χ((s-E)/δ)² μ`. -/
noncomputable def weightMeasure (μ : Measure ℝ) (χ : ℝ → ℝ) (E δ : ℝ) : Measure ℝ :=
  (μ.restrict (Set.Icc (E - δ) (E + δ))).withDensity fun s => ENNReal.ofReal (χ ((s - E) / δ) ^ 2)

lemma weightMeasure_apply_univ (μ : Measure ℝ) (χ : ℝ → ℝ) (E δ : ℝ) :
    weightMeasure μ χ E δ Set.univ = ∫⁻ s in Set.Icc (E - δ) (E + δ), ENNReal.ofReal (χ ((s - E) / δ) ^ 2) ∂μ := by
  rw [weightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- If `χ` vanishes outside `(-1, 1)`, the weight measure has mass `∫ χ((s-E)/δ)² dμ`. -/
lemma weightMeasure_univ {μ : Measure ℝ} {χ : ℝ → ℝ} (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1)
    {E δ : ℝ} (hδ : 0 < δ) :
    weightMeasure μ χ E δ Set.univ = ∫⁻ s, ENNReal.ofReal (χ ((s - E) / δ) ^ 2) ∂μ := by
  rw [weightMeasure_apply_univ, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  by_cases h : s ∈ Set.Icc (E - δ) (E + δ)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    by_cases h0 : χ ((s - E) / δ) = 0
    · rw [h0]; simp
    · exfalso
      obtain ⟨h1, h2⟩ := hs _ h0
      rw [lt_div_iff₀ hδ] at h1
      rw [div_lt_iff₀ hδ] at h2
      exact h ⟨by linarith, by linarith⟩

/-- `ν(ℝ) = Z_H`. -/
lemma weightMeasure_univ_eq (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) {A : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {ψ : Hil M} {μ : Measure ℝ}
    (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) {χ : ℝ → ℝ} (hχ : Continuous χ) (hb : ∃ C, ∀ θ, |χ θ| ≤ C)
    (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1) {E δ : ℝ} (hδ : 0 < δ) :
    weightMeasure μ χ E δ Set.univ = ENNReal.ofReal (filterMass Φ χ E δ ψ) := by
  have hfin := isFiniteMeasure_of_calculus hMeas hΦ hμ
  obtain ⟨C, hC⟩ := hb
  have hF : Measurable (filterFn χ E δ) := by unfold filterFn; fun_prop
  have hFb : ∃ C : ℝ, ∀ s, ‖filterFn χ E δ s‖ ≤ C := ⟨C, fun s => by rw [filterFn, Complex.norm_real]; exact hC _⟩
  rw [weightMeasure_univ hs hδ, filterMass, norm_sq_calc hMeas hΦ hμ hF hFb]
  have hint : Integrable (fun s => ‖filterFn χ E δ s‖ ^ 2) μ :=
    Integrable.of_bound (by fun_prop) (C ^ 2) (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (by positivity), filterFn, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun s => by positivity)]
  refine lintegral_congr fun s => ?_
  rw [filterFn, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The mixture as a composition with the Gaussian kernel. -/
lemma mixture_eq (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (μ : Measure ℝ) {χ : ℝ → ℝ} (hχm : Measurable χ) (E δ : ℝ) (ψ : Hil M) (x₀ : Site)
    {DM D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (hDM : ∀ s ∈ Set.Icc (E - δ) (E + δ), DM s = D s)
    (r t : ℝ) :
    mixtureComparison Φ μ χ E δ ψ x₀ DM r t = (ENNReal.ofReal (filterMass Φ χ E δ ψ))⁻¹ •
      (gaussKernel (r⁻¹ • Site.toE x₀) (fun s => (2 * |t|) • D s) (hD.const_smul (2 * |t|)) ∘ₘ
        weightMeasure μ χ E δ) := by
  rw [mixtureComparison]
  congr 1
  refine bind_eq_comp _ _ ?_
  refine (ae_withDensity_iff (by fun_prop)).2 ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs _ => ?_)
  rw [hDM s hs]

variable {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {ψ : Hil M} {μ : Measure ℝ} {χ : ℝ → ℝ} {E δ : ℝ}

lemma isFiniteMeasure_weightMeasure (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) (hχ : Continuous χ) (hb : ∃ C, ∀ θ, |χ θ| ≤ C)
    (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1) (hδ : 0 < δ) : IsFiniteMeasure (weightMeasure μ χ E δ) :=
  ⟨by rw [weightMeasure_univ_eq hMeas hΦ hμ hχ hb hs hδ]; exact ENNReal.ofReal_lt_top⟩

/-- **`Π_t` is a probability measure.** -/
lemma isProbabilityMeasure_mix (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) (hχ : Continuous χ) (hb : ∃ C, ∀ θ, |χ θ| ≤ C)
    (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1) (hδ : 0 < δ) (hZ : 0 < filterMass Φ χ E δ ψ) (x₀ : Site)
    {DM D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (hDM : ∀ s ∈ Set.Icc (E - δ) (E + δ), DM s = D s)
    (r t : ℝ) : IsProbabilityMeasure (mixtureComparison Φ μ χ E δ ψ x₀ DM r t) := by
  constructor
  rw [mixture_eq Φ μ hχ.measurable E δ ψ x₀ hD hDM, Measure.smul_apply, comp_univ, weightMeasure_univ_eq hMeas hΦ hμ hχ hb hs hδ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top

/-- **The characteristic function of `Π_t`.** -/
lemma charFun_mix (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) (hχ : Continuous χ) (hb : ∃ C, ∀ θ, |χ θ| ≤ C)
    (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1) (hδ : 0 < δ) (hZ : 0 < filterMass Φ χ E δ ψ) (x₀ : Site)
    {DM D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (hpsd : ∀ s, (D s).PosSemidef)
    (hDM : ∀ s ∈ Set.Icc (E - δ) (E + δ), DM s = D s) (r t : ℝ) (q : R3) :
    charFun (mixtureComparison Φ μ χ E δ ψ x₀ DM r t) q =
      ((filterMass Φ χ E δ ψ)⁻¹ : ℝ) * (Complex.exp (⟪q, r⁻¹ • Site.toE x₀⟫ * Complex.I) *
        ⟪Φ (filterFn χ E δ) ψ, Φ (fun s => (Real.exp (-(|t| * quadForm (D s) q)) : ℂ)) (Φ (filterFn χ E δ) ψ)⟫_ℂ) := by
  have hfin := isFiniteMeasure_weightMeasure hMeas hΦ hμ hχ hb hs hδ (E := E)
  have hμfin := isFiniteMeasure_of_calculus hMeas hΦ hμ
  obtain ⟨C, hC⟩ := hb
  have hF : Measurable (filterFn χ E δ) := by unfold filterFn; fun_prop
  have hFb : ∃ C : ℝ, ∀ s, ‖filterFn χ E δ s‖ ≤ C := ⟨C, fun s => by rw [filterFn, Complex.norm_real]; exact hC _⟩
  have hQ : Measurable fun s => quadForm (D s) q := by
    unfold quadForm
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hg : Measurable fun s => (Real.exp (-(|t| * quadForm (D s) q)) : ℂ) := by fun_prop
  have hgb : ∃ C : ℝ, ∀ s, ‖(Real.exp (-(|t| * quadForm (D s) q)) : ℂ)‖ ≤ C := ⟨1, fun s => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    have h0 : 0 ≤ quadForm (D s) q := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hpsd s)).2 (WithLp.ofLp q)
      rw [star_trivial] at h
      exact h
    positivity⟩
  have hpsd' : ∀ s, ((2 * |t|) • D s).PosSemidef := fun s => (hpsd s).smul (by positivity)
  have hcf : ∀ s, quadForm ((2 * |t|) • D s) q / 2 = |t| * quadForm (D s) q := fun s => by
    unfold quadForm
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hdm : Measurable fun s => ENNReal.ofReal (χ ((s - E) / δ) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hχ.measurable.comp (by fun_prop)).pow_const 2)
  have hw : ∫ s, Complex.exp (⟪q, r⁻¹ • Site.toE x₀⟫ * Complex.I - (quadForm ((2 * |t|) • D s) q : ℂ) / 2)
      ∂(weightMeasure μ χ E δ) = ∫ s, Complex.exp (⟪q, r⁻¹ • Site.toE x₀⟫ * Complex.I) *
        (((‖filterFn χ E δ s‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-(|t| * quadForm (D s) q)) : ℂ)) ∂μ := by
    rw [weightMeasure, integral_withDensity_eq_integral_toReal_smul hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have hx : Complex.exp (⟪q, r⁻¹ • Site.toE x₀⟫ * Complex.I - (quadForm ((2 * |t|) • D s) q : ℂ) / 2) =
        Complex.exp (⟪q, r⁻¹ • Site.toE x₀⟫ * Complex.I) * (Real.exp (-(|t| * quadForm (D s) q)) : ℂ) := by
      rw [Complex.ofReal_exp, ← hcf s, sub_eq_add_neg, Complex.exp_add]
      push_cast
      ring_nf
    by_cases h : s ∈ Set.Icc (E - δ) (E + δ)
    · simp only [filterFn]
      rw [Set.indicator_of_mem h, ENNReal.toReal_ofReal (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Complex.real_smul, hx]
      ring
    · rw [Set.indicator_of_notMem h]
      have h0 : χ ((s - E) / δ) = 0 := by
        by_contra h0
        obtain ⟨h1, h2⟩ := hs _ h0
        rw [lt_div_iff₀ hδ] at h1
        rw [div_lt_iff₀ hδ] at h2
        exact h ⟨by linarith, by linarith⟩
      simp only [filterFn, h0]
      simp
  rw [mixture_eq Φ μ hχ.measurable E δ ψ x₀ hD hDM, charFun_apply, integral_smul_measure, ← charFun_apply,
    charFun_comp _ _ hpsd', hw, inner_calc_calc hMeas hΦ hμ hF hFb hg hgb, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ.le, Complex.real_smul, integral_const_mul]

/-- **Moments of `Π_t`**: `∫ (1 + |x|)^n dΠ_t ≤ (1 + |x₀/r| + √(2|t|c))^n ∫ (1 + |y|)^n dN(0, I)` when `y·𝒟y ≤ c|y|²`. -/
lemma lintegral_mix_moment_le (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) (hχ : Continuous χ) (hb : ∃ C, ∀ θ, |χ θ| ≤ C)
    (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1) (hδ : 0 < δ) (hZ : 0 < filterMass Φ χ E δ ψ) (x₀ : Site)
    {DM D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (hpsd : ∀ s, (D s).PosSemidef)
    (hDM : ∀ s ∈ Set.Icc (E - δ) (E + δ), DM s = D s) {c : ℝ} (hc : 0 ≤ c)
    (hDc : ∀ s, ∀ y : R3, quadForm (D s) y ≤ c * ‖y‖ ^ 2) (r t : ℝ) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ n) ∂(mixtureComparison Φ μ χ E δ ψ x₀ DM r t) ≤
      ENNReal.ofReal ((1 + ‖r⁻¹ • Site.toE x₀‖ + √(2 * |t| * c)) ^ n) *
        ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ n) ∂(stdGaussian R3) := by
  have hpsd' : ∀ s, ((2 * |t|) • D s).PosSemidef := fun s => (hpsd s).smul (by positivity)
  have hSc : ∀ s, ∀ y : R3, quadForm ((2 * |t|) • D s) y ≤ (2 * |t| * c) * ‖y‖ ^ 2 := fun s y => by
    have h : quadForm ((2 * |t|) • D s) y = (2 * |t|) * quadForm (D s) y := by
      unfold quadForm
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h, mul_assoc (2 * |t|) c]
    exact mul_le_mul_of_nonneg_left (hDc s y) (by positivity : (0 : ℝ) ≤ 2 * |t|)
  rw [mixture_eq Φ μ hχ.measurable E δ ψ x₀ hD hDM, lintegral_smul_measure]
  refine (mul_le_mul_right (lintegral_comp_moment_le _ _ hpsd' (by positivity) hSc _ n) _).trans ?_
  rw [weightMeasure_univ_eq hMeas hΦ hμ hχ hb hs hδ, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top, one_mul]

end QD.Wide
