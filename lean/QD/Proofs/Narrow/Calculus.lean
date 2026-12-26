module

public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import QD.Lib.BoundedMul
public import QD.Lib.CalcAdjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Proposition 21.4: the algebra of a Borel calculus on bounded Borel functions

proof of Proposition 21.4 ("the spectral theorem"). From `IsBorelCalculus` (one spectral measure per vector computes every
quadratic form) and the formula `‖f(A)ψ‖² = ∫ |f|² dμ_ψ` of `UnboundedSpectral.BorelCalculusMeasures.Stmt`: the calculus is
linear, `f(A)* = f̄(A)`, `f(A)* g(A) = (f̄g)(A)` (polarization) and `(fg)(A) = f(A) g(A)`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate

namespace QD.Narrow

open QD.Lib.CalcAdjoint (eq_of_form adjoint_calc)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E} {f g : ℝ → ℂ}

/-- A bounded Borel function is integrable for a finite measure. -/
lemma integrable_of_bdd (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hfb
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

lemma bdd_add (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    ∃ C : ℝ, ∀ s, ‖(f + g) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  exact ⟨C + D, fun s => (norm_add_le _ _).trans (add_le_add (hC s) (hD s))⟩

lemma bdd_smul (c : ℂ) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) : ∃ C : ℝ, ∀ s, ‖(c • f) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfb
  refine ⟨‖c‖ * C, fun s => ?_⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg c)

lemma bdd_conj (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) : ∃ C : ℝ, ∀ s, ‖conj (f s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfb
  exact ⟨C, fun s => by rw [RCLike.norm_conj]; exact hC s⟩

variable (hΦ : IsBorelCalculus A Φ)
include hΦ

/-- **Additivity** of the calculus. -/
lemma calc_add (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : Φ (f + g) = Φ f + Φ g := by
  refine eq_of_form fun x => ?_
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 x
  have : IsFiniteMeasure μ := hμ.1
  rw [add_apply, inner_add_right, hint _ (hf.add hg) (bdd_add hfb hgb), hint f hf hfb,
    hint g hg hgb]
  exact integral_add (integrable_of_bdd μ hf hfb) (integrable_of_bdd μ hg hgb)

/-- **Homogeneity** of the calculus. -/
lemma calc_smul (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (c : ℂ) : Φ (c • f) = c • Φ f := by
  refine eq_of_form fun x => ?_
  obtain ⟨μ, -, hint⟩ := hΦ.2 x
  rw [smul_apply, inner_smul_right, hint _ (hf.const_smul c) (bdd_smul c hfb), hint f hf hfb]
  exact integral_const_mul c f

/-- `⟪f(A)x, g(A)x⟫ = ∫ f̄ g dμ_x`, by polarization of `‖h(A)x‖² = ∫ |h|² dμ_x`. -/
lemma inner_calc_calc (hM : BorelCalculusMeasures.Stmt) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C)
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (x : E) {μ : Measure ℝ} (hμ : IsSpectralMeasure A x μ) :
    ⟪Φ f x, Φ g x⟫_ℂ = ∫ s, conj (f s) * g s ∂μ := by
  have : IsFiniteMeasure μ := hμ.1
  have hsq : ∀ h : ℝ → ℂ, Measurable h → (∃ C : ℝ, ∀ s, ‖h s‖ ≤ C) →
      ((‖Φ h x‖ : ℂ)) ^ 2 = ∫ s, ((‖h s‖ : ℂ)) ^ 2 ∂μ := by
    intro h hh hhb
    have k := ((hM E A Φ hΦ).2.2.2 h hh hhb x μ hμ).2.1
    have e : (fun s => ((‖h s‖ : ℂ)) ^ 2) = fun s => (((‖h s‖ ^ 2 : ℝ)) : ℂ) := funext fun s => by push_cast; rfl
    rw [e, integral_complex_ofReal, ← k]
    push_cast
    rfl
  have hI : Measurable fun _ : ℝ => (I : ℂ) := measurable_const
  have hIg : Measurable (I • g) := hg.const_smul I
  have hIgb := bdd_smul I hgb
  have hneg : ∀ h : ℝ → ℂ, Measurable h → (∃ C : ℝ, ∀ s, ‖h s‖ ≤ C) → Φ (f - h) = Φ f - Φ h := by
    intro h hh hhb
    have e : f - h = f + (-1 : ℂ) • h := by rw [neg_one_smul, sub_eq_add_neg]
    rw [e, calc_add hΦ hf hfb (hh.const_smul _) (bdd_smul _ hhb), calc_smul hΦ hh hhb, neg_one_smul,
      ← sub_eq_add_neg]
  have m1 := hsq (f + g) (hf.add hg) (bdd_add hfb hgb)
  have m2 := hsq (f - g) (hf.sub hg) (by
    obtain ⟨C, hC⟩ := hfb; obtain ⟨D, hD⟩ := hgb
    exact ⟨C + D, fun s => (norm_sub_le _ _).trans (add_le_add (hC s) (hD s))⟩)
  have m3 := hsq (f - I • g) (hf.sub hIg) (by
    obtain ⟨C, hC⟩ := hfb; obtain ⟨D, hD⟩ := hIgb
    exact ⟨C + D, fun s => (norm_sub_le _ _).trans (add_le_add (hC s) (hD s))⟩)
  have m4 := hsq (f + I • g) (hf.add hIg) (bdd_add hfb hIgb)
  rw [calc_add hΦ hf hfb hg hgb] at m1
  rw [hneg g hg hgb] at m2
  rw [hneg _ hIg hIgb, calc_smul hΦ hg hgb] at m3
  rw [calc_add hΦ hf hfb hIg hIgb, calc_smul hΦ hg hgb] at m4
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)]
  simp only [RCLike.I_to_complex, add_apply, sub_apply,
    smul_apply] at m1 m2 m3 m4 ⊢
  erw [m1, m2, m3, m4]
  have hb : ∀ h : ℝ → ℂ, Measurable h → (∃ C : ℝ, ∀ s, ‖h s‖ ≤ C) →
      Integrable (fun s => ((‖h s‖ : ℂ)) ^ 2) μ := by
    intro h hh hhb
    obtain ⟨C, hC⟩ := hhb
    refine Integrable.of_bound (by fun_prop) (C ^ 2) (ae_of_all _ fun s => ?_)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC s) 2
  have i1 := hb (f + g) (hf.add hg) (bdd_add hfb hgb)
  have i2 := hb (f - g) (hf.sub hg) (by
    obtain ⟨C, hC⟩ := hfb; obtain ⟨D, hD⟩ := hgb
    exact ⟨C + D, fun s => (norm_sub_le _ _).trans (add_le_add (hC s) (hD s))⟩)
  have i3 := hb (f - I • g) (hf.sub hIg) (by
    obtain ⟨C, hC⟩ := hfb; obtain ⟨D, hD⟩ := hIgb
    exact ⟨C + D, fun s => (norm_sub_le _ _).trans (add_le_add (hC s) (hD s))⟩)
  have i4 := hb (f + I • g) (hf.add hIg) (bdd_add hfb hIgb)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at i1 i2 i3 i4 ⊢
  have hpt : (fun s => conj (f s) * g s) = fun s => (((‖f s + g s‖ : ℂ)) ^ 2 - ((‖f s - g s‖ : ℂ)) ^ 2 +
      (((‖f s - I * g s‖ : ℂ)) ^ 2 - ((‖f s + I * g s‖ : ℂ)) ^ 2) * I) / 4 := by
    funext s
    have k := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (f s) (g s)
    simp only [RCLike.I_to_complex, RCLike.inner_apply, smul_eq_mul] at k
    rw [mul_comm, k]
    rfl
  rw [hpt, integral_div, integral_add (by exact i1.sub i2) (by exact (i3.sub i4).mul_const I),
    integral_sub i1 i2, integral_mul_const, integral_sub i3 i4]

/-- `f(A)* g(A) = (f̄g)(A)`. -/
lemma adjoint_calc_comp (hM : BorelCalculusMeasures.Stmt) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C)
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    ContinuousLinearMap.adjoint (Φ f) ∘L Φ g = Φ (fun s => conj (f s) * g s) := by
  refine eq_of_form fun x => ?_
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_calc_calc hΦ hM hf hfb hg hgb x hμ,
    hint (fun s => conj (f s) * g s) ((Complex.continuous_conj.measurable.comp hf).mul hg)
      (QD.Lib.BoundedMul.exists_bound_mul (bdd_conj hfb) hgb)]

/-- **Multiplicativity**: `(fg)(A) = f(A) g(A)`. -/
lemma calc_mul (hM : BorelCalculusMeasures.Stmt) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C)
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : Φ (f * g) = Φ f ∘L Φ g := by
  have hcf : Measurable fun s => conj (f s) := Complex.continuous_conj.measurable.comp hf
  have k := adjoint_calc_comp hΦ hM hcf (bdd_conj hfb) hg hgb
  rw [adjoint_calc hΦ hcf (bdd_conj hfb)] at k
  simp only [RCLike.conj_conj] at k
  rw [k]
  rfl

end QD.Narrow
