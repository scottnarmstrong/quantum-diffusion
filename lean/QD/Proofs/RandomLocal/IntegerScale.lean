module

public import QD.Proofs.RandomLocal.SecondMoment
public import QD.Proofs.RandomLocal.SqrtModulus

/-!
# Theorem 3 at one scale, for one sample

Source: ("Integer scales"). On a sample where the estimates of Proposition 3.8 hold at
the scale `r` (`Z_H > 0`, `∫ |y|⁴ dπ_t ≤ K`, `d_BL(π_t, Π_t) ≤ B` for the spectral measures of `ψ`), with `|x₀| ≤ r`,
`|t| ≤ 1` and a modulus `ε` of `λ ↦ √(2|t| D(λ))` on `[E - δ, E + δ]`: (4.6) `d_BL(π_t, N(x₀/r, 2|t|D(E))) ≤ B + ε`,
the squared displacement is finite, and the centred second moments differ from `2|t| D(E)` by at most
`9 (L² (B + ε) + 2 L⁻² K')` for every `L ≥ 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QD.RandomLocal

open QD.Lib.RandomTwo QD.Lib.BLDistance

variable {M : ℕ}

/-- The mixture `Π_t` against the Gaussian at `E`. -/
theorem dBL_mixture_le (hMeas : BorelCalculusMeasures.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hDm : Measurable D) {E δ r t : ℝ} (hδ : 0 < δ) {x₀ : Site} {ψ : Hil M} {ε : ℝ} {μ : Measure ℝ}
    (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) (hZ : 0 < filterMass Φ χ E δ ψ)
    (hmod : ∀ s ∈ Set.Icc (E - δ) (E + δ), 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt ((2 * |t|) • D s)) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt ((2 * |t|) • D E))‖ ≤ ε) :
    dBL (mixtureComparison Φ μ χ E δ ψ x₀ D r t) (gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E)) ≤ ε := by
  obtain ⟨ν, hνdef⟩ : ∃ ν : Measure ℝ, ν = (μ.restrict (Set.Icc (E - δ) (E + δ))).withDensity fun s =>
    ENNReal.ofReal (χ ((s - E) / δ) ^ 2) := ⟨_, rfl⟩
  have hν : ν Set.univ = ENNReal.ofReal (filterMass Φ χ E δ ψ) := by
    rw [hνdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_filter_eq hsupp hδ,
      ← ofReal_filterMass hMeas hΦ hχ hc hμ]
  have : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  have hprob : (ENNReal.ofReal (filterMass Φ χ E δ ψ))⁻¹ * ν Set.univ = 1 := by
    rw [hν]; exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top
  have hae : ∀ᵐ s ∂ν, s ∈ Set.Icc (E - δ) (E + δ) :=
    hνdef ▸ (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  have e : mixtureComparison Φ μ χ E δ ψ x₀ D r t = (ENNReal.ofReal (filterMass Φ χ E δ ψ))⁻¹ •
      ν.bind fun s => gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D s) := by
    rw [hνdef, mixtureComparison]
  rw [e]
  have hS : Measurable fun s => (2 * |t|) • D s := by fun_prop
  have hη : ∀ᵐ s ∂ν, 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt ((fun s => (2 * |t|) • D s) s)) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt ((2 * |t|) • D E))‖ ≤ ε := hae.mono fun s hs => hmod s hs
  refine dBL_le fun f hb hf => ?_
  exact abs_integral_mixture_sub_le (S := fun s => (2 * |t|) • D s) (S₀ := (2 * |t|) • D E) hprob
    (r⁻¹ • Site.toE x₀) hS hη hf hb

/-- **(4.6)** for one sample. -/
theorem dBL_gaussian_le (hMeas : BorelCalculusMeasures.Stmt) (hUni : UnitaryGroup.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hDm : Measurable D) {E δ r t : ℝ} (hδ : 0 < δ) {x₀ : Site} {ψ : Hil M} {B ε : ℝ}
    (hZ : 0 < filterMass Φ χ E δ ψ)
    (hB : ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
      dBL (positionLaw Φ χ E δ r t ψ) (mixtureComparison Φ μ χ E δ ψ x₀ D r t) ≤ B)
    (hmod : ∀ s ∈ Set.Icc (E - δ) (E + δ), 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt ((2 * |t|) • D s)) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt ((2 * |t|) • D E))‖ ≤ ε) :
    dBL (positionLaw Φ χ E δ r t ψ) (gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E)) ≤ B + ε := by
  obtain ⟨μ, hμ⟩ := exists_spectralMeasure hMeas hΦ ψ
  have := isProbabilityMeasure_positionLaw (r := r) (t := t) hUni hΦ hZ
  have := isProbabilityMeasure_mixture hMeas hΦ hχ hc hsupp hδ hμ hZ hDm x₀ r t
  have : IsProbabilityMeasure (gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E)) := by
    rw [gaussianLaw]; infer_instance
  exact (dBL_triangle _ _ _).trans (add_le_add (hB μ hμ) (dBL_mixture_le hMeas hΦ hχ hc hsupp hDm hδ hμ hZ hmod))

/-- The centred second moments at one scale, for one sample. -/
theorem secondMoment_close (hUni : UnitaryGroup.Stmt) {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus T Φ) {χ : ℝ → ℝ} {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hpsd : ∀ s, (D s).PosSemidef)
    {E δ r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 1) {x₀ : Site} (hx₀ : Site.norm x₀ ≤ r) {ψ : Hil M} {K Dmax d L : ℝ}
    (hK : 0 ≤ K) (hZ : 0 < filterMass Φ χ E δ ψ)
    (h4 : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂(positionLaw Φ χ E δ r t ψ) ≤ ENNReal.ofReal K)
    (hd : dBL (positionLaw Φ χ E δ r t ψ) (gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E)) ≤ d)
    (hDmax : ‖D E‖ ≤ Dmax) (hL : 2 ≤ L) :
    HasFiniteSqDisplacement M (filteredState Φ χ E δ r t ψ) x₀ ∧
      matOpNorm ((r ^ 2 * filterMass Φ χ E δ ψ)⁻¹ • secondMomentMatrix M (filteredState Φ χ E δ r t ψ) x₀ -
        (2 * |t|) • D E) ≤
        9 * (L ^ 2 * d + 2 / L ^ 2 * (8 * (K + 1) + (2 * Dmax) ^ 2 * ∫ x, ‖x‖ ^ 4 ∂stdGaussian R3)) := by
  set π := positionLaw Φ χ E δ r t ψ
  set m : R3 := r⁻¹ • Site.toE x₀
  set S : Matrix (Fin 3) (Fin 3) ℝ := (2 * |t|) • D E
  have hS : S.PosSemidef := (hpsd E).smul (by positivity)
  have := isProbabilityMeasure_positionLaw (r := r) (t := t) hUni hΦ hZ
  have : IsProbabilityMeasure (gaussianLaw m S) := by rw [gaussianLaw]; infer_instance
  refine ⟨hasFiniteSqDisplacement_of_lintegral hr h4 x₀, ?_⟩
  have hm : ‖m‖ ≤ 1 := by
    rw [norm_smul_toE, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]; exact hx₀
  have hm4 : ‖m‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hm
  obtain ⟨hπi, hπb⟩ := integrable_centred_four hK h4 m
  obtain ⟨hNi, hNb⟩ := integrable_centred_four_gaussian m hS
  have hSn : ‖S‖ ≤ 2 * Dmax := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [abs_nonneg t]) hDmax (norm_nonneg _) (by norm_num)
  have hγ : 0 ≤ ∫ x, ‖x‖ ^ 4 ∂stdGaussian R3 := integral_nonneg fun x => by positivity
  have hS2 : ‖S‖ ^ 2 ≤ (2 * Dmax) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hSn 2
  have hK' : ∫ y, ‖y - m‖ ^ 4 ∂π + ∫ y, ‖y - m‖ ^ 4 ∂gaussianLaw m S ≤
      8 * (K + 1) + (2 * Dmax) ^ 2 * ∫ x, ‖x‖ ^ 4 ∂stdGaussian R3 := by
    have := mul_le_mul_of_nonneg_right hS2 hγ
    linarith
  have hentry : ∀ i j, |((r ^ 2 * filterMass Φ χ E δ ψ)⁻¹ • secondMomentMatrix M (filteredState Φ χ E δ r t ψ) x₀ -
      S) i j| ≤ L ^ 2 * d + 2 / L ^ 2 * (8 * (K + 1) + (2 * Dmax) ^ 2 * ∫ x, ‖x‖ ^ 4 ∂stdGaussian R3) := by
    intro i j
    rw [Matrix.sub_apply, ← integral_cpr_eq hr hZ x₀ i j (integrable_cpr hπi i j), ← integral_cpr_gaussianLaw hS i j]
    refine (abs_integral_cpr_sub_le hπi hNi hK' hL i j).trans ?_
    have : 0 ≤ L ^ 2 := sq_nonneg L
    linarith [mul_le_mul_of_nonneg_left hd this]
  refine (matOpNorm_le_sum_abs _).trans ?_
  simp only [Fin.sum_univ_three]
  linarith [hentry 0 0, hentry 0 1, hentry 0 2, hentry 1 0, hentry 1 1, hentry 1 2, hentry 2 0, hentry 2 1,
    hentry 2 2]

end QD.RandomLocal
