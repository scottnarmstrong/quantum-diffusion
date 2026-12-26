module

public import QD.Proofs.Freeze.Calculus
public import QD.Proofs.Freeze.Window
public import QD.Defs.M15.Upsilon
public import QD.Lib.BoundedMul

/-!
# Proposition 20.2: `‖U‖² = Z_H` and (20.3)

proof of Proposition 20.2. "By unitarity and the spectral theorem, `‖U_λ - W_λ‖² = ∫ f((u - λ)/δ')² |F(u) - F(λ)|²
μ_ψ(du)`. … The squared window integrates to one in `λ` against the indicated measure. This proves (20.3) and, with
`|F(u)|²` in place of the squared difference, the identity for `‖U‖²`."
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ContDiff

namespace QD.Freeze

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {f χ : ℝ → ℝ} {E δ δ' : ℝ}

/-! ### Bounded Borel functions -/

lemma measurable_filterFn (hχ : Continuous χ) (E δ : ℝ) : Measurable (filterFn χ E δ) := by
  unfold filterFn
  fun_prop

lemma bdd_filterFn (hχ : Continuous χ) (hc : HasCompactSupport χ) (E δ : ℝ) :
    ∃ C : ℝ, ∀ s, ‖filterFn χ E δ s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ
  exact ⟨C, fun s => by simpa [filterFn] using hC ((s - E) / δ)⟩

lemma bdd_smul' {g : ℝ → ℂ} (hg : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (c : ℂ) : ∃ C : ℝ, ∀ s, ‖(c • g) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨‖c‖ * C, fun s => by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)⟩

/-! ### The measure `dλ/(δ' ∫ f²)` -/

lemma integrable_freezeMeasure {X : Type*} [NormedAddCommGroup X] {g : ℝ → X} (hg : Integrable g)
    (hpos : 0 < δ' * ∫ θ, f θ ^ 2) : Integrable g (freezeMeasure δ' f) :=
  hg.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne')

lemma integral_freezeMeasure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : ℝ → X)
    (hpos : 0 < δ' * ∫ θ, f θ ^ 2) : ∫ s, g s ∂freezeMeasure δ' f = (δ' * ∫ θ, f θ ^ 2)⁻¹ • ∫ s, g s := by
  rw [freezeMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le]

/-! ### The norms at one `λ` -/

section Norms

variable (hA : BorelCalculusAlgebra.Stmt) (hM : BorelCalculusMeasures.Stmt) (hU : UnitaryGroup.Stmt)
  (hΦ : IsBorelCalculus A Φ) (hf : Continuous f) (hfc : HasCompactSupport f) (hχ : Continuous χ)
  (hχc : HasCompactSupport χ)
include hA hM hU hΦ hf hfc hχ hχc

lemma norm_freezeU_sq {ψ : Hil M} {μ : Measure ℝ} (hμ : IsSpectralMeasure A ψ μ) (r t s : ℝ) :
    ‖freezeU Φ χ f E δ δ' r t ψ s‖ ^ 2 = ∫ u, f ((u - s) / δ') ^ 2 * χ ((u - E) / δ) ^ 2 ∂μ := by
  unfold freezeU
  rw [norm_evol_apply hU hΦ, ← calc_mul_apply hA hΦ (measurable_filterFn hf s δ') (bdd_filterFn hf hfc s δ')
    (measurable_filterFn hχ E δ) (bdd_filterFn hχ hχc E δ),
    norm_sq_calc hM hΦ ((measurable_filterFn hf s δ').mul (measurable_filterFn hχ E δ))
      (QD.Lib.BoundedMul.exists_bound_mul (bdd_filterFn hf hfc s δ') (bdd_filterFn hχ hχc E δ)) hμ]
  congr 1
  ext u
  simp only [Pi.mul_apply, filterFn, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

omit hA hχ hχc in
lemma norm_freezeW_sq {ψ : Hil M} {μ : Measure ℝ} (hμ : IsSpectralMeasure A ψ μ) (r t s : ℝ) :
    ‖freezeW Φ χ f E δ δ' r t ψ s‖ ^ 2 = χ ((s - E) / δ) ^ 2 * ∫ u, f ((u - s) / δ') ^ 2 * 1 ∂μ := by
  unfold freezeW
  rw [norm_smul, mul_pow, norm_evol_apply hU hΦ,
    norm_sq_calc hM hΦ (measurable_filterFn hf s δ') (bdd_filterFn hf hfc s δ') hμ]
  simp only [filterFn, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one]

end Norms

/-! ### The pointwise bound -/

/-- "Where the integrand is nonzero, we have `|u - λ| ≤ δ'` and at least one of `u, λ` belongs to `supp F`. Thus
`u ∈ E + δ supp χ + [-δ', δ']` and `|F(u) - F(λ)| ≤ ‖χ'‖_∞ δ'/δ`." -/
lemma window_diff_le (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hfs : tsupport f ⊆ Set.Ioo (-1) 1)
    (hδ' : 0 < δ') (hδ : 0 < δ) (u s : ℝ) :
    f ((u - s) / δ') ^ 2 * (χ ((u - E) / δ) - χ ((s - E) / δ)) ^ 2 ≤
      ((⨆ θ, |deriv χ θ|) * (δ' / δ)) ^ 2 * (f ((u - s) / δ') ^ 2 * (enlargedSupport χ E δ δ').indicator 1 u) := by
  set L := ⨆ θ, |deriv χ θ|
  have hind0 : 0 ≤ (enlargedSupport χ E δ δ').indicator (1 : ℝ → ℝ) u :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) u
  by_cases hfz : f ((u - s) / δ') = 0
  · rw [hfz]
    simp
  by_cases hdz : χ ((u - E) / δ) - χ ((s - E) / δ) = 0
  · rw [hdz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hus := abs_sub_lt_of_window hfs hδ' hfz
  have hmem : u ∈ enlargedSupport χ E δ δ' := by
    by_cases hu : χ ((u - E) / δ) = 0
    · have hs : χ ((s - E) / δ) ≠ 0 := by
        intro h
        exact hdz (by rw [hu, h, sub_zero])
      refine ⟨(s - E) / δ, subset_tsupport χ hs, u - s, hus.le, ?_⟩
      field_simp
      ring
    · refine ⟨(u - E) / δ, subset_tsupport χ hu, 0, by simp [hδ'.le], ?_⟩
      field_simp
      ring
  rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  have hlip := abs_sub_le_profile hχ hχc ((u - E) / δ) ((s - E) / δ)
  have h1 : |(u - E) / δ - (s - E) / δ| ≤ δ' / δ := by
    rw [← sub_div, abs_div, abs_of_pos hδ, sub_sub_sub_cancel_right]
    exact div_le_div_of_nonneg_right hus.le hδ.le
  have hL : 0 ≤ L := iSup_abs_deriv_nonneg
  have h2 : |χ ((u - E) / δ) - χ ((s - E) / δ)| ≤ L * (δ' / δ) :=
    hlip.trans (mul_le_mul_of_nonneg_left h1 hL)
  have h3 : (χ ((u - E) / δ) - χ ((s - E) / δ)) ^ 2 ≤ (L * (δ' / δ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith [sq_nonneg (f ((u - s) / δ'))]

/-- "By unitarity and the spectral theorem, `‖U_λ - W_λ‖² = ∫ f((u - λ)/δ')² |F(u) - F(λ)|² μ_ψ(du)`", bounded by the
pointwise estimate. -/
lemma norm_freezeU_sub_freezeW_sq_le (hA : BorelCalculusAlgebra.Stmt) (hM : BorelCalculusMeasures.Stmt)
    (hU : UnitaryGroup.Stmt) (hΦ : IsBorelCalculus A Φ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Set.Ioo (-1) 1) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hδ' : 0 < δ') (hδ : 0 < δ)
    {ψ : Hil M} {μ : Measure ℝ} (hμ : IsSpectralMeasure A ψ μ) (r t s : ℝ) :
    ‖freezeU Φ χ f E δ δ' r t ψ s - freezeW Φ χ f E δ δ' r t ψ s‖ ^ 2 ≤
      ((⨆ θ, |deriv χ θ|) * (δ' / δ)) ^ 2 *
        ∫ u, f ((u - s) / δ') ^ 2 * (enlargedSupport χ E δ δ').indicator 1 u ∂μ := by
  have : IsFiniteMeasure μ := hμ.1
  have mfs := measurable_filterFn hf s δ'
  have bfs := bdd_filterFn hf hfc s δ'
  have mF := measurable_filterFn hχ.continuous E δ
  have bF := bdd_filterFn hχ.continuous hχc E δ
  set D : ℝ → ℂ := filterFn f s δ' * filterFn χ E δ - filterFn χ E δ s • filterFn f s δ' with hD
  have mD : Measurable D := (mfs.mul mF).sub (mfs.const_smul _)
  have key : freezeU Φ χ f E δ δ' r t ψ s - freezeW Φ χ f E δ δ' r t ψ s = evol Φ (r ^ 2 * t) (Φ D ψ) := by
    unfold freezeU freezeW
    rw [hD, calc_sub hA hΦ (mfs.mul mF) (QD.Lib.BoundedMul.exists_bound_mul bfs bF) (mfs.const_smul _)
      (bdd_smul' bfs _),
      calc_smul hA hΦ mfs bfs, sub_apply, smul_apply, map_sub, map_smul,
      calc_mul_apply hA hΦ mfs bfs mF bF]
  have bD : ∃ C : ℝ, ∀ u, ‖D u‖ ≤ C := by
    obtain ⟨C₁, h₁⟩ := QD.Lib.BoundedMul.exists_bound_mul bfs bF
    obtain ⟨C₂, h₂⟩ := bdd_smul' bfs (filterFn χ E δ s)
    exact ⟨C₁ + C₂, fun u => (norm_sub_le _ _).trans (add_le_add (h₁ u) (h₂ u))⟩
  rw [key, norm_evol_apply hU hΦ, norm_sq_calc hM hΦ mD bD hμ, ← integral_const_mul]
  obtain ⟨Cf, hCf⟩ := hfc.exists_bound_of_continuous hf
  have hSm := measurableSet_enlargedSupport hχc E δ δ'
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity) ?_
    (Filter.Eventually.of_forall fun u => ?_)
  · refine Integrable.of_bound (by fun_prop) (((⨆ θ, |deriv χ θ|) * (δ' / δ)) ^ 2 * Cf ^ 2)
      (Filter.Eventually.of_forall fun u => ?_)
    have h1 : |f ((u - s) / δ')| ≤ Cf := by simpa using hCf ((u - s) / δ')
    have h2 : (enlargedSupport χ E δ δ').indicator (1 : ℝ → ℝ) u ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) u
    have h3 : 0 ≤ (enlargedSupport χ E δ δ').indicator (1 : ℝ → ℝ) u :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) u
    have h4 : f ((u - s) / δ') ^ 2 ≤ Cf ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (f ((u - s) / δ'))]
  · have hDu : D u = ((f ((u - s) / δ') * (χ ((u - E) / δ) - χ ((s - E) / δ)) : ℝ) : ℂ) := by
      simp only [hD, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, filterFn, smul_eq_mul]
      push_cast
      ring
    change ‖D u‖ ^ 2 ≤ _
    rw [hDu, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    exact window_diff_le hχ hχc hfs hδ' hδ u s

end QD.Freeze
