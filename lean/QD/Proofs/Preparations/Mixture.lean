module

public import QD.Defs.M16.Spread
public import QD.Lib.GaussKernel
public import QD.Lib.GaussShift
public import QD.Lib.HeatFlowBasics

/-!
# Proposition 3.8: the mixture `Π_t` as a composition of a Gaussian kernel with a weight

proof of Proposition 3.8: "`Π_t` is a mixture over `λ ∈ E + δ[-1,1]` of `δ_{x₀/r} * N(0, 2|t|𝒟_M(λ))`, and we compare
each with `ν` through one standard Gaussian vector". The mixture of Definition 22.1 is `Z_H⁻¹` times the bind of the weight
`χ²((λ - E)/δ) μ_ψ|_{E+δ[-1,1]}`; where `2|t|𝒟_M` agrees with a measurable `S` on `E + δ[-1,1]`, it is the composition of the
Markov kernel `s ↦ N(x₀/r, S(s))` with the normalized weight `mixWeight`. Its mass is that of the weight, which does not depend
on `r` or `t`; its distance to `ν` is at most a bound on the distances of the components, and its fourth moment is bounded.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace QD.Preparations

variable {M : ℕ}

/-- The normalized weight `Z_H⁻¹ χ²((λ - E)/δ) μ|_{E+δ[-1,1]}` of the mixture `Π_t`. -/
noncomputable def mixWeight (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (μ : Measure ℝ) (χ : ℝ → ℝ) (E δ : ℝ) (ψ : Hil M) :
    Measure ℝ :=
  (ENNReal.ofReal (filterMass Φ χ E δ ψ))⁻¹ •
    (μ.restrict (Set.Icc (E - δ) (E + δ))).withDensity fun s => ENNReal.ofReal (χ ((s - E) / δ) ^ 2)

/-- The mixture is the composition of the Gaussian kernel with the normalized weight. -/
lemma mixtureComparison_eq {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {μ : Measure ℝ} {χ : ℝ → ℝ} {E δ : ℝ} {ψ : Hil M}
    {x₀ : Site} {DM S : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r t : ℝ} (hS : Measurable S)
    (hDS : ∀ s ∈ Set.Icc (E - δ) (E + δ), (2 * |t|) • DM s = S s) :
    mixtureComparison Φ μ χ E δ ψ x₀ DM r t =
      QD.Lib.GaussKernel.gaussKernel (r⁻¹ • Site.toE x₀) S hS ∘ₘ mixWeight Φ μ χ E δ ψ := by
  unfold mixtureComparison mixWeight
  rw [Measure.comp_smul]
  congr 1
  refine QD.Lib.GaussKernel.bind_eq_comp _ hS ?_
  have hmem : ∀ᵐ s ∂((μ.restrict (Set.Icc (E - δ) (E + δ))).withDensity fun s =>
      ENNReal.ofReal (χ ((s - E) / δ) ^ 2)), s ∈ Set.Icc (E - δ) (E + δ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with s hs
  rw [hDS s hs]

/-- If the mixture (at some scale and time) is a probability measure, so is the weight. -/
lemma isProbabilityMeasure_mixWeight {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {μ : Measure ℝ} {χ : ℝ → ℝ} {E δ : ℝ}
    {ψ : Hil M} {x₀ : Site} {DM S : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r t : ℝ} (hS : Measurable S)
    (hDS : ∀ s ∈ Set.Icc (E - δ) (E + δ), (2 * |t|) • DM s = S s)
    (hP : IsProbabilityMeasure (mixtureComparison Φ μ χ E δ ψ x₀ DM r t)) :
    IsProbabilityMeasure (mixWeight Φ μ χ E δ ψ) := by
  constructor
  have h := hP.measure_univ
  rw [mixtureComparison_eq hS hDS, QD.Lib.GaussKernel.comp_univ] at h
  exact h

/-- **One Gaussian comparison**: a coupling of the centred laws with mean square distance at most `(C√u‖S₁ - S₂‖)²` bounds
`d_BL` of the laws with any common mean by `|C|√u‖S₁ - S₂‖`. -/
lemma dBL_gaussianLaw_le_of_coupling (a : R3) (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ) (u C : ℝ) {π : Measure (R3 × R3)}
    (h1 : π.map Prod.fst = gaussianLaw 0 ((2 * u) • S₁)) (h2 : π.map Prod.snd = gaussianLaw 0 ((2 * u) • S₂))
    (hint : Integrable (fun p : R3 × R3 => ‖p.1 - p.2‖ ^ 2) π)
    (hle : ∫ p, ‖p.1 - p.2‖ ^ 2 ∂π ≤ (C * Real.sqrt u * matOpNorm (S₁ - S₂)) ^ 2) :
    dBL (gaussianLaw a ((2 * u) • S₁)) (gaussianLaw a ((2 * u) • S₂)) ≤ |C| * Real.sqrt u * matOpNorm (S₁ - S₂) := by
  refine (QD.Lib.GaussShift.dBL_gaussianLaw_le a _ _).trans ?_
  have hn : 0 ≤ matOpNorm (S₁ - S₂) := norm_nonneg _
  refine QD.Lib.BLDistance.dBL_le_of_coupling_sq h1 h2 hint (fun q => by rw [dist_eq_norm]) (by positivity) ?_
  calc ∫ p, ‖p.1 - p.2‖ ^ 2 ∂π ≤ (C * Real.sqrt u * matOpNorm (S₁ - S₂)) ^ 2 := hle
    _ = (|C| * Real.sqrt u * matOpNorm (S₁ - S₂)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]

/-- **The distance from the mixture** to `N(a, S₀)` is at most a bound on the distances of the components. -/
lemma dBL_comp_gaussKernel_le (a : R3) {S : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hS : Measurable S) (w : Measure ℝ)
    [IsProbabilityMeasure w] (S₀ : Matrix (Fin 3) (Fin 3) ℝ) {B : ℝ}
    (hB : ∀ᵐ s ∂w, dBL (gaussianLaw a (S s)) (gaussianLaw a S₀) ≤ B) :
    dBL (QD.Lib.GaussKernel.gaussKernel a S hS ∘ₘ w) (gaussianLaw a S₀) ≤ B :=
  QD.Lib.BLDistance.dBL_comp_le _ w _ hB

/-- A symmetric matrix with a nonnegative quadratic form is positive semidefinite. -/
lemma posSemidef_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (h : ∀ ξ : Fin 3 → ℝ, 0 ≤ dotProduct ξ (A *ᵥ ξ)) :
    A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  · rw [star_trivial]
    exact h x

/-- The quadratic form of `R3` vectors bounded through `dotProduct`. -/
lemma quadForm_le {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (h : ∀ ξ : Fin 3 → ℝ, dotProduct ξ (A *ᵥ ξ) ≤ c * dotProduct ξ ξ)
    (y : R3) : quadForm A y ≤ c * ‖y‖ ^ 2 := by
  have e : ‖y‖ ^ 2 = dotProduct (WithLp.ofLp y) (WithLp.ofLp y) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [e]
  exact h _

/-- **The fourth moment of the mixture**, for a probability weight, a mean of norm at most one and covariances with
`ξᵀSξ ≤ c|ξ|²`. -/
lemma integral_pow_four_comp_le (a : R3) (ha : ‖a‖ ≤ 1) {S : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hS : Measurable S)
    (hpsd : ∀ s, (S s).PosSemidef) {c : ℝ} (hc : 0 ≤ c) (hSc : ∀ s, ∀ y : R3, quadForm (S s) y ≤ c * ‖y‖ ^ 2)
    (w : Measure ℝ) [IsProbabilityMeasure w] :
    ∫ x, ‖x‖ ^ 4 ∂(QD.Lib.GaussKernel.gaussKernel a S hS ∘ₘ w) ≤
      (ENNReal.ofReal ((2 + Real.sqrt c) ^ 4) *
        ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ 4) ∂(stdGaussian R3)).toReal := by
  have hfin : ENNReal.ofReal ((2 + Real.sqrt c) ^ 4) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ 4) ∂(stdGaussian R3) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (QD.Lib.GaussKernel.lintegral_std_lt_top 4).ne
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => by positivity)
    (by fun_prop : AEStronglyMeasurable (fun x : R3 => ‖x‖ ^ 4) _)]
  refine ENNReal.toReal_mono hfin ?_
  calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂(QD.Lib.GaussKernel.gaussKernel a S hS ∘ₘ w)
      ≤ ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ 4) ∂(QD.Lib.GaussKernel.gaussKernel a S hS ∘ₘ w) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by gcongr; linarith)
    _ ≤ w Set.univ * (ENNReal.ofReal ((1 + ‖a‖ + Real.sqrt c) ^ 4) *
          ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ 4) ∂(stdGaussian R3)) :=
        QD.Lib.GaussKernel.lintegral_comp_moment_le a hS hpsd hc hSc w 4
    _ ≤ _ := by
        rw [measure_univ, one_mul]
        gcongr
        linarith

end QD.Preparations
