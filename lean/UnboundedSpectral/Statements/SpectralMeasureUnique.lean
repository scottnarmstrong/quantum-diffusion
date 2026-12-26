module

public import UnboundedSpectral.Defs.Calculus

/-!
# Uniqueness of the spectral measure of a vector (Stieltjes uniqueness)
-/

@[expose] public section

open MeasureTheory

namespace UnboundedSpectral.SpectralMeasureUnique

/-- **Uniqueness of the spectral measure**: for a self-adjoint `A`, two spectral measures of the same vector are equal.

Textbook form: a finite Borel measure on `ℝ` is determined by its Stieltjes transform `z ↦ ∫ (s - z)⁻¹ dμ(s)` on the upper
half-plane (Stieltjes–Perron inversion; e.g. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 3.21); for the
spectral measure, `⟪ψ, (A - z)⁻¹ ψ⟫` determines `μ_ψ`.

Clause map (textbook clause; Lean form; difference and reason):
* "`A` self-adjoint": `IsSelfAdjoint A`. Needed: `IsSpectralMeasure` asks the resolvent identity only at the `z` where some
  `φ ∈ dom A` solves `(A - z) φ = ψ`; self-adjointness gives such a `φ` at every non-real `z` (`SelfAdjointResolvent`), so
  the transform is pinned on the whole upper half-plane. Without it the statement is false (for a non-surjective `A - z` the
  condition can be empty).
* "two finite measures with the same Stieltjes transform on `{Im z > 0}` coincide": `IsSpectralMeasure A ψ μ →
  IsSpectralMeasure A ψ ν → μ = ν` (equality of measures on `ℝ`).

Uses: every place where the paper writes "the" spectral measure `μ_ψ` (§1.1); the main statements read `μ_ψ`
through `∀ μ, IsSpectralMeasureOfCalculus Φ ψ μ → …`, and `BorelCalculusMeasures` identifies those `μ` with the spectral
measures, so this statement makes the quantifier range over one measure. proof of Theorem 1
(`μ_{F₀(H)u} = F₀² μ_u` is an identification of measures), proof of Lemma 15.6 ("This identifies the measure").

About 40 lines plus the 626 vendored lines. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E),
    IsSelfAdjoint A → ∀ (ψ : E) (μ ν : Measure ℝ), IsSpectralMeasure A ψ μ → IsSpectralMeasure A ψ ν → μ = ν

end UnboundedSpectral.SpectralMeasureUnique
