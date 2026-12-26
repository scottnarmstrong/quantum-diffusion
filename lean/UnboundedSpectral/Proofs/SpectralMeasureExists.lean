module

public import UnboundedSpectral.Statements.SpectralMeasureExists
public import UnboundedSpectral.Statements.BorelCalculusExists
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proof of the existence of the spectral measure of a vector

Take a Borel functional calculus `Φ` of `A`. Its characterizing property gives for every `ψ` a spectral measure `μ` with
`⟪ψ, f(A) ψ⟫ = ∫ f dμ` for bounded Borel `f`. At `f = 1`, with `Φ 1 = 1`, this reads `‖ψ‖² = μ(ℝ)`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

/-- **Every vector has a spectral measure, of mass `‖ψ‖²`.** -/
theorem UnboundedSpectral.SpectralMeasureExists.proof : UnboundedSpectral.BorelCalculusExists.Stmt →
    UnboundedSpectral.BorelCalculusAlgebra.Stmt → UnboundedSpectral.SpectralMeasureExists.Stmt := by
  intro hExists hAlgebra E _ _ _ A hA ψ
  obtain ⟨Φ, hΦ⟩ := hExists E A hA
  have h1 : Φ 1 = 1 := (hAlgebra E A Φ hΦ).1
  obtain ⟨μ, hμ, hf⟩ := hΦ.2 ψ
  have : IsFiniteMeasure μ := hμ.1
  refine ⟨μ, hμ, ?_⟩
  have h := hf 1 measurable_const ⟨1, fun _ => by simp⟩
  simp only [h1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, Pi.one_apply, integral_const,
    Complex.real_smul, mul_one] at h
  have hmass : ‖ψ‖ ^ 2 = μ.real Set.univ := Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  rw [hmass, ofReal_measureReal]
