module

public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import QD.Defs.Observables.Position
public import QD.Lib.PhaseNorm

/-!
# Library: the unitary group of a Borel calculus, and quadratic forms against the spectral measure of the calculus

For a Borel calculus `Φ` of `A`:
* `(e^{-isA})* = e^{isA}` and `‖e^{-isA} v‖ = ‖v‖` (from `BorelCalculusAlgebra`);
* for the paper's spectral measure `μ_ψ(B) = ‖1_B(A)ψ‖²` (`IsSpectralMeasureOfCalculus`), `‖f(A)ψ‖² = ∫ |f|² dμ_ψ` and
  `⟪f(A)ψ, g(A) f(A)ψ⟫ = ∫ g |f|² dμ_ψ` (from `BorelCalculusMeasures`).

Written for Proposition 22.3 (proof of Proposition 22.2: the mass of `π_t`, the expansion of `⟪φ_t, 𝗆_q φ_t⟫`, and the measure
identity of Step 4).
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate

namespace QD.Lib.CalcEvol

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

lemma measurable_phase (s : ℝ) : Measurable fun x : ℝ => Complex.exp (-(Complex.I * (s : ℂ) * (x : ℂ))) := by
  fun_prop

lemma bdd_phase (s : ℝ) : ∃ C : ℝ, ∀ x : ℝ, ‖Complex.exp (-(Complex.I * (s : ℂ) * (x : ℂ)))‖ ≤ C :=
  ⟨1, fun x => (QD.Lib.PhaseNorm.norm_phase s x).le⟩

lemma conj_phase (s x : ℝ) : starRingEnd ℂ (Complex.exp (-(Complex.I * (s : ℂ) * (x : ℂ)))) =
    Complex.exp (-(Complex.I * ((-s : ℝ) : ℂ) * (x : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- `(e^{-isA})* = e^{isA}`. -/
lemma adjoint_evol (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (s : ℝ) :
    ContinuousLinearMap.adjoint (QD.evol Φ s) = QD.evol Φ (-s) := by
  have h := ((hAlg E A Φ hΦ).2 _ _ (measurable_phase s) (bdd_phase s) (measurable_phase s) (bdd_phase s)).2.2.2.1
  rw [QD.evol, ← h, QD.evol]
  exact congrArg Φ (funext fun x => conj_phase s x)

/-- `(e^{-isA})* e^{-isA} = 1`. -/
lemma adjoint_evol_comp (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (s : ℝ) :
    ContinuousLinearMap.adjoint (QD.evol Φ s) * QD.evol Φ s = 1 := by
  have h := (hAlg E A Φ hΦ).2 _ _ (measurable_phase (-s)) (bdd_phase (-s)) (measurable_phase s) (bdd_phase s)
  rw [adjoint_evol hAlg hΦ, QD.evol, QD.evol, ← h.2.2.1, ← (hAlg E A Φ hΦ).1]
  refine congrArg Φ (funext fun x => ?_)
  rw [Pi.mul_apply, Pi.one_apply, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- `‖e^{-isA} v‖ = ‖v‖`. -/
lemma norm_evol (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (s : ℝ) (v : E) :
    ‖QD.evol Φ s v‖ = ‖v‖ := by
  have h : ⟪QD.evol Φ s v, QD.evol Φ s v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp, adjoint_evol_comp hAlg hΦ,
      one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖QD.evol Φ s v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The paper's spectral measure is a spectral measure (resolvent characterization). -/
lemma isSpectralMeasure_of_calculus (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    {ψ : E} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) : IsSpectralMeasure A ψ μ :=
  ((hMeas E A Φ hΦ).2.2.1 ψ μ).1 hμ

/-- The paper's spectral measure is finite. -/
lemma isFiniteMeasure_of_calculus (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    {ψ : E} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) : IsFiniteMeasure μ :=
  (isSpectralMeasure_of_calculus hMeas hΦ hμ).1

/-- `‖f(A)ψ‖² = ∫ |f|² dμ_ψ`. -/
lemma norm_sq_calc (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    {ψ : E} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) {f : ℝ → ℂ} (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) : ‖Φ f ψ‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ :=
  ((hMeas E A Φ hΦ).2.2.2 f hf hfb ψ μ (isSpectralMeasure_of_calculus hMeas hΦ hμ)).2.1

/-- `⟪f(A)ψ, g(A) f(A)ψ⟫ = ∫ g |f|² dμ_ψ`. -/
lemma inner_calc_calc (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    {ψ : E} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) {f g : ℝ → ℂ} (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    ⟪Φ f ψ, Φ g (Φ f ψ)⟫_ℂ = ∫ s, ((‖f s‖ ^ 2 : ℝ) : ℂ) * g s ∂μ := by
  have h1 := ((hMeas E A Φ hΦ).2.2.2 f hf hfb ψ μ (isSpectralMeasure_of_calculus hMeas hΦ hμ)).2.2
  rw [((hMeas E A Φ hΦ).2.2.2 g hg hgb _ _ h1).1]
  have hm : Measurable fun s => ENNReal.ofReal (‖f s‖ ^ 2) := (hf.norm.pow_const 2).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]

end QD.Lib.CalcEvol
