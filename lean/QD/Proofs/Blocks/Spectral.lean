module

public import QD.Defs.Observables.Position
public import QD.Lib.PhaseNorm
public import QD.Lib.LorentzPhase
public import QD.Lib.CalcAdjoint
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusMeasures

/-!
# Proposition 21.1: facts of the Borel calculus, and spectral mass from the Lorentz weight

For a Borel calculus `Φ` of a self-adjoint `A` (inputs `UnboundedSpectral.BorelCalculusAlgebra`,
`UnboundedSpectral.BorelCalculusMeasures`):
* norms and adjoints of `Φ g`, of `e^{-itA} = evol Φ t` and of the filters `χ((A - E)/δ)` (proof of Proposition 21.1);
* the spectral measure `μ` of `ψ`, with `⟪ψ, Φ g ψ⟫ = ∫ g dμ`, `‖Φ g ψ‖² = ∫ |g|² dμ`, `IsSpectralMeasureOfCalculus Φ ψ μ`;
* `Im⟪ψ, Φ((s - c - iη)⁻¹) ψ⟫ = ∫ η/((s-c)²+η²) dμ(s)`, and the cover bound `μ[α,β] ≤ K(β - α + 2η)` when these Lorentz
  weights are at most `K` at every centre `c ∈ [α₀, β₀]` (the spectral mass on `I_F`). On
  `[c - η, c + η]` the kernel is at least `1/(2η)`; finitely many such intervals cover `[α, β]`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral QD.Lib.LorentzPhase
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace QD.Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

lemma norm_calc_le (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s, ‖g s‖ ≤ C) : ‖Φ g‖ ≤ C :=
  ((hAlg E A Φ hΦ).2 g g hg ⟨C, hC⟩ hg ⟨C, hC⟩).2.2.2.2 C hC

lemma measurable_evolFn (t : ℝ) : Measurable fun s : ℝ => cexp (-(I * (t : ℂ) * (s : ℂ))) := by
  fun_prop

lemma norm_evol_le (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (t : ℝ) : ‖QD.evol Φ t‖ ≤ 1 :=
  norm_calc_le hAlg hΦ (measurable_evolFn t) fun s => (QD.Lib.PhaseNorm.norm_phase t s).le

lemma measurable_filterFn {χ : ℝ → ℝ} (hχ : Continuous χ) (E₀ δ : ℝ) : Measurable (QD.filterFn χ E₀ δ) := by
  unfold QD.filterFn
  exact Complex.measurable_ofReal.comp (hχ.measurable.comp (by fun_prop))

lemma norm_filterFn_le {χ : ℝ → ℝ} {C : ℝ} (hC : ∀ θ, |χ θ| ≤ C) (E₀ δ s : ℝ) : ‖QD.filterFn χ E₀ δ s‖ ≤ C := by
  rw [QD.filterFn, Complex.norm_real, Real.norm_eq_abs]
  exact hC _

lemma adjoint_filter (hΦ : IsBorelCalculus A Φ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {C : ℝ} (hC : ∀ θ, |χ θ| ≤ C) (E₀ δ : ℝ) :
    ContinuousLinearMap.adjoint (Φ (QD.filterFn χ E₀ δ)) = Φ (QD.filterFn χ E₀ δ) := by
  rw [QD.Lib.CalcAdjoint.adjoint_calc hΦ (measurable_filterFn hχ E₀ δ) ⟨C, norm_filterFn_le hC E₀ δ⟩]
  congr 1
  ext s
  simp [QD.filterFn]

/-- The spectral measure of `ψ` through the calculus. -/
lemma exists_spec (hMeas : BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ) (ψ : E) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ IsSpectralMeasureOfCalculus Φ ψ μ ∧
      ∀ g : ℝ → ℂ, Measurable g → (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) →
        ⟪ψ, Φ g ψ⟫_ℂ = ∫ s, g s ∂μ ∧ ‖Φ g ψ‖ ^ 2 = ∫ s, ‖g s‖ ^ 2 ∂μ := by
  obtain ⟨μ, hsp, -⟩ := hΦ.2 ψ
  obtain ⟨-, -, h3, h4⟩ := hMeas E A Φ hΦ
  exact ⟨μ, hsp.1, (h3 ψ μ).2 hsp, fun g hg hb => ⟨(h4 g hg hb ψ μ hsp).1, (h4 g hg hb ψ μ hsp).2.1⟩⟩

/-- `‖g(A)ψ‖² ≤ C² μ(S)` when `|g| ≤ C` vanishes off the Borel set `S`. -/
lemma sq_le_of_support {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℂ} {x C : ℝ} {S : Set ℝ}
    (hv : x = ∫ s, ‖g s‖ ^ 2 ∂μ) (hC : ∀ s, ‖g s‖ ≤ C) (hS : MeasurableSet S)
    (hsupp : ∀ s ∉ S, g s = 0) : x ≤ C ^ 2 * μ.real S := by
  have hrw : C ^ 2 * μ.real S = ∫ s, S.indicator (fun _ => C ^ 2) s ∂μ := by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
  rw [hv, hrw]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => sq_nonneg _) ?_ ?_
  · exact (integrable_const (C ^ 2)).indicator hS
  · refine Filter.Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC s) 2
    · rw [Set.indicator_of_notMem hs]
      simp [hsupp s hs]

lemma lorK_nonneg {c η : ℝ} (hη : 0 ≤ η) (s : ℝ) : 0 ≤ lorK c η s := by
  unfold lorK
  positivity

lemma integrable_lorK (μ : Measure ℝ) [IsFiniteMeasure μ] {c η : ℝ} (hη : 0 < η) : Integrable (lorK c η) μ := by
  refine (integrable_const η⁻¹).mono' (continuous_lorK hη).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (lorK_nonneg hη.le s)]
  exact lorK_le hη s

/-- The resolvent function `s ↦ (s - z)⁻¹`. -/
noncomputable def resFn (z : ℂ) (s : ℝ) : ℂ :=
  ((s : ℂ) - z)⁻¹

lemma measurable_resFn (z : ℂ) : Measurable (resFn z) := by
  unfold resFn
  fun_prop

lemma norm_resFn_le {c η : ℝ} (hη : 0 < η) (s : ℝ) : ‖resFn ((c : ℂ) + (η : ℂ) * I) s‖ ≤ η⁻¹ := by
  unfold resFn
  rw [norm_inv]
  refine inv_anti₀ hη ?_
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp [abs_of_pos hη]

lemma im_resFn (c η s : ℝ) : (resFn ((c : ℂ) + (η : ℂ) * I) s).im = lorK c η s := by
  unfold resFn lorK
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring_nf

omit [CompleteSpace E] in
/-- `Im⟪ψ, G(c + iη) ψ⟫ = ∫ η/((s - c)² + η²) dμ(s)`. -/
lemma im_inner_res_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {ψ : E} {c η : ℝ} (hη : 0 < η)
    (hform : ⟪ψ, Φ (resFn ((c : ℂ) + (η : ℂ) * I)) ψ⟫_ℂ = ∫ s, resFn ((c : ℂ) + (η : ℂ) * I) s ∂μ) :
    (⟪ψ, Φ (resFn ((c : ℂ) + (η : ℂ) * I)) ψ⟫_ℂ).im = ∫ s, lorK c η s ∂μ := by
  rw [hform]
  have hi : Integrable (resFn ((c : ℂ) + (η : ℂ) * I)) μ := by
    refine (integrable_const (μ := μ) (η⁻¹ : ℝ)).mono' (measurable_resFn _).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun s => norm_resFn_le hη s
  refine (integral_im hi).symm.trans ?_
  congr 1
  ext s
  exact im_resFn c η s

lemma measure_Icc_small_le {μ : Measure ℝ} [IsFiniteMeasure μ] {c η K : ℝ} (hη : 0 < η)
    (hK : ∫ s, lorK c η s ∂μ ≤ K) : μ (Set.Icc (c - η) (c + η)) ≤ ENNReal.ofReal (2 * η * K) := by
  have hI : (2 * η)⁻¹ * μ.real (Set.Icc (c - η) (c + η)) ≤ ∫ s, lorK c η s ∂μ := by
    have hrw : (2 * η)⁻¹ * μ.real (Set.Icc (c - η) (c + η)) =
        ∫ s, (Set.Icc (c - η) (c + η)).indicator (fun _ => (2 * η)⁻¹) s ∂μ := by
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_comm]
    rw [hrw]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => ?_) (integrable_lorK μ hη) ?_
    · by_cases hs : s ∈ Set.Icc (c - η) (c + η)
      · rw [Set.indicator_of_mem hs]
        positivity
      · rw [Set.indicator_of_notMem hs]
        simp
    · refine Filter.Eventually.of_forall fun s => ?_
      by_cases hs : s ∈ Set.Icc (c - η) (c + η)
      · rw [Set.indicator_of_mem hs]
        have h1 : (s - c) ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith [hs.1]) (by linarith [hs.2])
        unfold lorK
        rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      · rw [Set.indicator_of_notMem hs]
        exact lorK_nonneg hη.le s
  have hreal : μ.real (Set.Icc (c - η) (c + η)) ≤ 2 * η * K := by
    have h2 : 0 < 2 * η := by positivity
    have := hI.trans hK
    rw [inv_mul_le_iff₀ h2] at this
    exact this
  rw [← ofReal_measureReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The cover bound**: Lorentz weights at most `K` at every centre of `[α₀, β₀]` give `μ[α, β] ≤ K (β - α + 2η)`. -/
lemma measure_Icc_le_of_lor {μ : Measure ℝ} [IsFiniteMeasure μ] {K α β α₀ β₀ η : ℝ} (hη : 0 < η) (hα : α₀ ≤ α)
    (hαβ : α ≤ β) (hβ : β + 2 * η ≤ β₀) (hK : ∀ c ∈ Set.Icc α₀ β₀, ∫ s, lorK c η s ∂μ ≤ K) :
    μ (Set.Icc α β) ≤ ENNReal.ofReal (K * (β - α + 2 * η)) := by
  have hK0 : 0 ≤ K := (integral_nonneg fun s => lorK_nonneg hη.le s).trans (hK α₀ ⟨le_rfl, by linarith⟩)
  set N : ℕ := ⌊(β - α) / (2 * η)⌋₊ + 1 with hN
  set c : ℕ → ℝ := fun i => α + η + 2 * η * i with hc
  have h2η : 0 < 2 * η := by positivity
  have hfl : (⌊(β - α) / (2 * η)⌋₊ : ℝ) * (2 * η) ≤ β - α := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 hαβ) h2η.le)
    rwa [le_div_iff₀ h2η] at this
  have hcover : Set.Icc α β ⊆ ⋃ i ∈ Finset.range N, Set.Icc (c i - η) (c i + η) := by
    intro s hs
    have hs0 : 0 ≤ (s - α) / (2 * η) := div_nonneg (sub_nonneg.2 hs.1) h2η.le
    set i := ⌊(s - α) / (2 * η)⌋₊
    have hi1 : (i : ℝ) ≤ (s - α) / (2 * η) := Nat.floor_le hs0
    have hi2 : (s - α) / (2 * η) < i + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ h2η] at hi1
    rw [div_lt_iff₀ h2η] at hi2
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨i, ?_, ?_, ?_⟩
    · have : i ≤ ⌊(β - α) / (2 * η)⌋₊ :=
        Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hs.2]) h2η.le)
      omega
    · simp only [hc]
      nlinarith
    · simp only [hc]
      nlinarith
  calc μ (Set.Icc α β) ≤ μ (⋃ i ∈ Finset.range N, Set.Icc (c i - η) (c i + η)) := measure_mono hcover
    _ ≤ ∑ i ∈ Finset.range N, μ (Set.Icc (c i - η) (c i + η)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (2 * η * K) := by
        refine Finset.sum_le_sum fun i hi => measure_Icc_small_le hη (hK (c i) ⟨?_, ?_⟩)
        · simp only [hc]
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          nlinarith
        · have hi' : (i : ℝ) ≤ ⌊(β - α) / (2 * η)⌋₊ := by
            have := Finset.mem_range.1 hi
            exact_mod_cast (by omega : i ≤ ⌊(β - α) / (2 * η)⌋₊)
          simp only [hc]
          nlinarith
    _ = ENNReal.ofReal (N * (2 * η * K)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ N), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (K * (β - α + 2 * η)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hN]
        push_cast
        nlinarith

end QD.Blocks
