module

public import UnboundedSpectral.Statements.BorelCalculusUnique
public import UnboundedSpectral.Statements.SpectralMeasureUnique
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Proof of the uniqueness of the Borel functional calculus on bounded Borel functions

If `T = f(A)` and `Φ` is a Borel calculus of `A`, then for every `ψ` both `⟪ψ, T ψ⟫` and `⟪ψ, Φ f ψ⟫` are the integral of `f` against a
spectral measure of `ψ`. The spectral measure is unique, so the two quadratic forms agree, and polarization gives `T = Φ f`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnboundedSpectral.BorelCalculusUnique

/-- Any two Borel calculi of `A` agree at a bounded Borel `f`, and `T = f(A)` exactly when `T = Φ f`. -/
theorem proof : UnboundedSpectral.SpectralMeasureUnique.Stmt → UnboundedSpectral.BorelCalculusUnique.Stmt := by
  intro huniq E _ _ _ A Φ hΦ f hf hbdd
  have hfun : ∀ Ψ : (ℝ → ℂ) → E →L[ℂ] E, IsBorelCalculus A Ψ → IsFunctionOf A f (Ψ f) := by
    intro Ψ hΨ
    refine ⟨hΨ.1, fun ψ => ?_⟩
    obtain ⟨μ, hμ, hint⟩ := hΨ.2 ψ
    exact ⟨μ, hμ, hint f hf hbdd⟩
  have heq : ∀ T : E →L[ℂ] E, IsFunctionOf A f T → T = Φ f := by
    intro T hT
    have hdiag : ∀ ψ : E, ⟪ψ, T ψ⟫_ℂ = ⟪ψ, Φ f ψ⟫_ℂ := by
      intro ψ
      obtain ⟨μ, hμ, hTμ⟩ := hT.2 ψ
      obtain ⟨ν, hν, hΦν⟩ := (hfun Φ hΦ).2 ψ
      rw [hTμ, hΦν, huniq E A hΦ.1 ψ μ ν hμ hν]
    refine ContinuousLinearMap.coe_injective ((ext_inner_map (T : E →ₗ[ℂ] E) (Φ f : E →ₗ[ℂ] E)).1 fun ψ => ?_)
    rw [← inner_conj_symm, ← inner_conj_symm ((Φ f : E →ₗ[ℂ] E) ψ)]
    exact congrArg (starRingEnd ℂ) (hdiag ψ)
  refine ⟨fun Ψ hΨ => heq _ (hfun Ψ hΨ), fun T => ⟨heq T, ?_⟩⟩
  rintro rfl
  exact hfun Φ hΦ

end UnboundedSpectral.BorelCalculusUnique
