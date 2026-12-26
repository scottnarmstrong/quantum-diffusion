module

public import UnboundedSpectral.Defs.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Library: the adjoint of a Borel calculus, `f(A)* = f̄(A)`
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate

namespace QD.Lib.CalcAdjoint

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E} {f g : ℝ → ℂ}

omit [CompleteSpace E] in
/-- A bounded operator is determined by its quadratic form `x ↦ ⟪x, T x⟫`. -/
lemma eq_of_form {S T : E →L[ℂ] E} (h : ∀ x, ⟪x, S x⟫_ℂ = ⟪x, T x⟫_ℂ) : S = T := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map (S : E →ₗ[ℂ] E) T).1 fun x => ?_)
  change ⟪S x, x⟫_ℂ = ⟪T x, x⟫_ℂ
  rw [← inner_conj_symm, h x, inner_conj_symm]

lemma bdd_conj (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) : ∃ C : ℝ, ∀ s, ‖conj (f s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfb
  exact ⟨C, fun s => by rw [RCLike.norm_conj]; exact hC s⟩

variable (hΦ : IsBorelCalculus A Φ)
include hΦ

/-- **The adjoint**: `f(A)* = f̄(A)`. -/
lemma adjoint_calc (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) :
    ContinuousLinearMap.adjoint (Φ f) = Φ (fun s => conj (f s)) := by
  refine eq_of_form fun x => ?_
  obtain ⟨μ, -, hint⟩ := hΦ.2 x
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hint f hf hfb,
    hint (fun s => conj (f s)) (Complex.continuous_conj.measurable.comp hf) (bdd_conj hfb)]
  exact integral_conj.symm

end QD.Lib.CalcAdjoint
