module

public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusUnique
public import UnboundedSpectral.Proofs.BorelCalculusExists
public import UnboundedSpectral.Proofs.BorelCalculusAlgebra.Circle

/-!
# Proof that the Borel functional calculus is a norm-decreasing unital *-homomorphism

Let `Φ` be a Borel calculus of the self-adjoint `A`, and `μ ψ` the spectral measure of `ψ` with `⟪ψ, Φ f ψ⟫ = ∫ f dμ ψ`.
Linearity and the *-property: both sides have the same quadratic form (`∫ conj f dμ = conj ∫ f dμ` for the adjoint), and
a bounded operator on a complex Hilbert space is determined by its quadratic form. Unit and multiplicativity: by uniqueness
(`BorelCalculusUnique`), `Φ f` is the operator of the constructed calculus, `f(A) = (f ∘ c)(U)` with `U` the Cayley
transform and `c(w) = i(1 + w)/(1 - w)`; the bounded Borel calculus of `U` is unital (it is `cfcHom` on continuous
functions) and multiplicative (`circCalc_mul`). The norm bound: `‖Φ f ψ‖² = ⟪ψ, Φ (conj f * f) ψ⟫ = ∫ |f|² dμ ψ ≤ C² μ ψ(ℝ)`,
and `μ ψ(ℝ) = ⟪ψ, Φ 1 ψ⟫ = ‖ψ‖²`.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.BorelCalculusAlgebra

open UnboundedSpectral.BorelCalculusExists

section Concrete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}

/-- The constructed calculus `borelCalc` is a Borel calculus of `A`. -/
lemma isBorelCalculus_borelCalc (hA : IsSelfAdjoint A) : IsBorelCalculus A (borelCalc hA) :=
  ⟨hA, fun ψ => ⟨specMeasureReal hA ψ, ⟨inferInstance, fun z hz φ hφ => integral_inv_sub hA ψ z hz φ hφ⟩,
    fun f hf hb => inner_borelCalc hA f hf hb ψ⟩⟩

/-- `f(A) = (f ∘ c)(U)` for the Cayley transform `U` and `c(w) = i(1 + w)/(1 - w)`. -/
lemma borelCalc_eq_circCalc (hA : IsSelfAdjoint A) (f : ℝ → ℂ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) :
    borelCalc hA f = circCalc (isStarNormal_cayley hA) (fun w => f (circleToReal (w : ℂ))) := by
  obtain ⟨C, hC⟩ := hb
  refine ext_of_inner_self fun x => ?_
  rw [inner_borelCalc hA f hf ⟨C, hC⟩,
    inner_circCalc _ (fun w => f (circleToReal (w : ℂ))) (hf.comp (measurable_circleToReal_val hA)) ⟨C, fun w => hC _⟩, specMeasureReal,
    integral_map (measurable_circleToReal_val hA).aemeasurable hf.aestronglyMeasurable]

lemma borelCalc_one (hA : IsSelfAdjoint A) : borelCalc hA 1 = 1 := by
  rw [borelCalc_eq_circCalc hA 1 measurable_const ⟨1, fun s => by simp⟩]
  have e : (fun w : _root_.spectrum ℂ (cayley hA) => (1 : ℝ → ℂ) (circleToReal (w : ℂ))) =
      ⇑(1 : C(_root_.spectrum ℂ (cayley hA), ℂ)) := rfl
  rw [e, circCalc_continuous, map_one]

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma bounded_mul_real {f g : ℝ → ℂ} (hf : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hg : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    ∃ C : ℝ, ∀ s, ‖(f * g) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun s => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC s) (hD s) (norm_nonneg _) ((norm_nonneg _).trans (hC s))

lemma borelCalc_mul (hA : IsSelfAdjoint A) (f g : ℝ → ℂ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C)
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : borelCalc hA (f * g) = borelCalc hA f * borelCalc hA g := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  have hmc := measurable_circleToReal_val hA
  rw [borelCalc_eq_circCalc hA _ (hf.mul hg) (bounded_mul_real ⟨C, hC⟩ ⟨D, hD⟩), borelCalc_eq_circCalc hA f hf ⟨C, hC⟩,
    borelCalc_eq_circCalc hA g hg ⟨D, hD⟩]
  exact circCalc_mul _ _ _ (hf.comp hmc) ⟨C, fun w => hC _⟩ (hg.comp hmc) ⟨D, fun w => hD _⟩

end Concrete

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

omit [CompleteSpace E] in
lemma integrable_of_bounded_real {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ s, ‖f s‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

lemma calc_add (hΦ : IsBorelCalculus A Φ) (f g : ℝ → ℂ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C)
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : Φ (f + g) = Φ f + Φ g := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  refine ext_of_inner_self fun ψ => ?_
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  have := hμ.1
  rw [hint _ (hf.add hg) ⟨C + D, fun s => (norm_add_le _ _).trans (add_le_add (hC s) (hD s))⟩, add_apply,
    inner_add_right, hint f hf ⟨C, hC⟩, hint g hg ⟨D, hD⟩, Pi.add_def,
    integral_add (integrable_of_bounded_real hf hC) (integrable_of_bounded_real hg hD)]

lemma calc_smul (hΦ : IsBorelCalculus A Φ) (f : ℝ → ℂ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C)
    (c : ℂ) : Φ (c • f) = c • Φ f := by
  obtain ⟨C, hC⟩ := hfb
  refine ext_of_inner_self fun ψ => ?_
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  rw [hint _ (hf.const_smul c) ⟨‖c‖ * C, fun s => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg c)⟩,
    smul_apply, inner_smul_right, hint f hf ⟨C, hC⟩, Pi.smul_def, integral_smul, smul_eq_mul]

omit [CompleteSpace E] in
lemma measurable_conj {f : ℝ → ℂ} (hf : Measurable f) : Measurable (fun s => starRingEnd ℂ (f s)) :=
  Complex.continuous_conj.measurable.comp hf

lemma calc_star (hΦ : IsBorelCalculus A Φ) (f : ℝ → ℂ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) :
    Φ (fun s => starRingEnd ℂ (f s)) = ContinuousLinearMap.adjoint (Φ f) := by
  obtain ⟨C, hC⟩ := hfb
  refine ext_of_inner_self fun ψ => ?_
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  rw [hint _ (measurable_conj hf) ⟨C, fun s => by rw [Complex.norm_conj]; exact hC s⟩,
    ContinuousLinearMap.adjoint_inner_right, integral_conj, ← hint f hf ⟨C, hC⟩, inner_conj_symm]

/-- `‖Φ f‖ ≤ C` from `|f| ≤ C`, given `Φ 1 = 1` and multiplicativity at `conj f * f`. -/
lemma calc_norm_le (hΦ : IsBorelCalculus A Φ) (h1 : Φ 1 = 1) (f : ℝ → ℂ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ s, ‖f s‖ ≤ C) (hmul : Φ ((fun s => starRingEnd ℂ (f s)) * f) = Φ (fun s => starRingEnd ℂ (f s)) * Φ f) :
    ‖Φ f‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine (Φ f).opNorm_le_bound hC0 fun ψ => ?_
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  have := hμ.1
  have hmass : μ.real Set.univ = ‖ψ‖ ^ 2 := by
    have h := hint 1 measurable_const ⟨1, fun s => by simp⟩
    rw [h1, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
    simp only [Pi.one_apply, integral_const, Complex.real_smul, mul_one] at h
    have h2 := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using h2.symm
  have hcf : ∀ s, ‖((fun s => starRingEnd ℂ (f s)) * f) s‖ ≤ C * C := fun s => by
    rw [Pi.mul_apply, norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC s) (hC s) (norm_nonneg _) hC0
  have key : (((‖Φ f ψ‖ ^ 2 : ℝ)) : ℂ) = ∫ s, ((fun s => starRingEnd ℂ (f s)) * f) s ∂μ := by
    rw [← hint _ ((measurable_conj hf).mul hf) ⟨C * C, hcf⟩, hmul, mul_apply_eq_comp,
      calc_star hΦ f hf ⟨C, hC⟩, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hle : ‖Φ f ψ‖ ^ 2 ≤ (C * ‖ψ‖) ^ 2 := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hcf)
    rw [← key, hmass, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle

end Abstract

end UnboundedSpectral.BorelCalculusAlgebra

/-- **The Borel functional calculus is a norm-decreasing unital *-homomorphism on bounded Borel functions.** -/
theorem UnboundedSpectral.BorelCalculusAlgebra.proof : UnboundedSpectral.BorelCalculusExists.Stmt →
    UnboundedSpectral.BorelCalculusUnique.Stmt → UnboundedSpectral.BorelCalculusAlgebra.Stmt := by
  intro _ huniq E _ _ _ A Φ hΦ
  have heq : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) →
      Φ f = UnboundedSpectral.BorelCalculusExists.borelCalc hΦ.1 f := fun f hf hb =>
    ((huniq E A Φ hΦ f hf hb).1 _ (UnboundedSpectral.BorelCalculusAlgebra.isBorelCalculus_borelCalc hΦ.1)).symm
  have hmul : ∀ f g : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Measurable g →
      (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) → Φ (f * g) = Φ f * Φ g := fun f g hf hfb hg hgb => by
    rw [heq _ (hf.mul hg) (UnboundedSpectral.BorelCalculusAlgebra.bounded_mul_real hfb hgb), heq f hf hfb, heq g hg hgb,
      UnboundedSpectral.BorelCalculusAlgebra.borelCalc_mul hΦ.1 f g hf hfb hg hgb]
  have h1 : Φ 1 = 1 := by
    rw [heq 1 measurable_const ⟨1, fun s => by simp⟩, UnboundedSpectral.BorelCalculusAlgebra.borelCalc_one]
  refine ⟨h1, fun f g hf hfb hg hgb => ⟨UnboundedSpectral.BorelCalculusAlgebra.calc_add hΦ f g hf hfb hg hgb,
    UnboundedSpectral.BorelCalculusAlgebra.calc_smul hΦ f hf hfb, hmul f g hf hfb hg hgb,
    UnboundedSpectral.BorelCalculusAlgebra.calc_star hΦ f hf hfb, fun C hC => ?_⟩⟩
  obtain ⟨D, hD⟩ := hfb
  have hcb : ∃ C : ℝ, ∀ s, ‖starRingEnd ℂ (f s)‖ ≤ C := ⟨D, fun s => by rw [Complex.norm_conj]; exact hD s⟩
  exact UnboundedSpectral.BorelCalculusAlgebra.calc_norm_le hΦ h1 f hf C hC
    (hmul _ f (UnboundedSpectral.BorelCalculusAlgebra.measurable_conj hf) hcb hf ⟨D, hD⟩)
